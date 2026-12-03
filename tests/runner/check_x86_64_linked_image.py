#!/usr/bin/env python3
"""Check the modeled x86-64 RLP instruction bytes in linked test runners."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import struct


ROOT = Path(__file__).resolve().parents[2]
SOURCE = ROOT / "lean/Models/RlpModels/X86_64/Image.lean"
ROUTINES = {
    "decode": "rlp_decode", "measure": "rlp_measure",
    "encodeSize": "rlp_encode_size", "encode": "rlp_encode",
}


def chunk(data, start, size):
    if not 0 <= start <= start + size <= len(data):
        raise ValueError("truncated or invalid executable file range")
    return data[start:start + size]


def fields(data, offset, fmt):
    return struct.unpack(fmt, chunk(data, offset, struct.calcsize(fmt)))


def string(data, offset):
    end = data.find(b"\0", offset)
    if offset < 0 or end < offset:
        raise ValueError("invalid executable string table entry")
    return data[offset:end].decode("ascii", errors="replace")


def elf(data):
    if chunk(data, 0, 6) != b"\x7fELF\x02\x01" or fields(data, 18, "<H")[0] != 62:
        raise ValueError("expected a little-endian x86-64 ELF executable")
    program, sections = fields(data, 32, "<QQ")
    psize, pcount, ssize, scount = fields(data, 54, "<HHHH")
    executable = []
    for index in range(pcount):
        kind, flags, file, address, _, size, _, _ = fields(data, program + index * psize, "<IIQQQQQQ")
        if kind == 1 and flags & 1:
            executable.append((address, chunk(data, file, size)))
    headers = [fields(data, sections + index * ssize, "<IIQQQQIIQQ") for index in range(scount)]
    symbols = []
    for _, kind, _, _, file, size, names, _, _, entry in headers:
        if kind != 2:
            continue
        table = chunk(data, headers[names][4], headers[names][5])
        if entry < 24 or size % entry:
            raise ValueError("invalid ELF symbol entry size")
        for start in range(file, file + size, entry):
            name, info, _, section, address, length = fields(data, start, "<IBBHQQ")
            if section and info & 15 == 2:
                symbols.append((string(table, name), address, length))
    return executable, symbols


def macho(data):
    magic, cpu, _, kind, count, length, _, _ = fields(data, 0, "<IIIIIIII")
    if (magic, cpu, kind) != (0xFEEDFACF, 0x01000007, 2):
        raise ValueError("expected an x86-64 Mach-O executable")
    commands = chunk(data, 32, length)
    executable, symbols = [], []
    offset = 0
    for _ in range(count):
        command, size = fields(commands, offset, "<II")
        if size < 8:
            raise ValueError("invalid Mach-O load command size")
        block = chunk(commands, offset, size)
        if command == 0x19:
            _, _, _, address, _, file, length, _, protection, _, _ = fields(block, 0, "<II16sQQQQIIII")
            if protection & 4:
                executable.append((address, chunk(data, file, length)))
        elif command == 2:
            _, _, table, count, names, length = fields(block, 0, "<IIIIII")
            strings = chunk(data, names, length)
            for index in range(count):
                name, kind, section, _, address = fields(data, table + index * 16, "<IBBHQ")
                if kind & 0xE0 == 0 and kind & 0x0E == 0x0E and section:
                    symbols.append((string(strings, name).removeprefix("_"), address, None))
        offset += size
    return executable, symbols


def pe(data):
    header = fields(data, 0x3C, "<I")[0]
    if chunk(data, 0, 2) != b"MZ" or chunk(data, header, 4) != b"PE\0\0":
        raise ValueError("expected a PE executable")
    machine, count, _, table, total, optional, _ = fields(data, header + 4, "<HHIIIHH")
    if machine != 0x8664 or fields(data, header + 24, "<H")[0] != 0x20B:
        raise ValueError("expected an x86-64 PE32+ executable")
    base = fields(data, header + 48, "<Q")[0]
    sections, executable = [], []
    for index in range(count):
        _, length, address, size, file, _, _, _, _, flags = fields(data, header + 24 + optional + index * 40,
                                                                 "<8sIIIIIIHHI")
        sections.append(base + address)
        if flags & 0x20000000:
            executable.append((base + address, chunk(data, file, min(size, length))))
    strings = table + total * 18
    string_table = chunk(data, strings, fields(data, strings, "<I")[0])
    symbols = []
    index = 0
    while index < total:
        name, value, section, kind, _, auxiliary = fields(data, table + index * 18, "<8sIhHBB")
        if 0 < section <= len(sections) and kind == 0x20:
            if name[:4] == b"\0" * 4:
                name = string(string_table, int.from_bytes(name[4:], "little"))
            else:
                name = name.split(b"\0", 1)[0].decode("ascii", errors="replace")
            symbols.append((name, sections[section - 1] + value, None))
        index += 1 + auxiliary
    return executable, symbols


def checked_regions(source):
    text = source.read_text(encoding="utf-8")
    offsets = text.split("def Routine.offset :", 1)[1].split("def Routine.length", 1)[0]
    lengths = text.split("def Routine.length :", 1)[1].split("def routines", 1)[0]

    def entries(body):
        return {name: int(number, 0) for name, number in re.findall(r"\| \.(\w+) => (0x[0-9a-f]+|[0-9]+)", body)}

    geometry = {symbol: (entries(offsets)[name], entries(lengths)[name]) for name, symbol in ROUTINES.items()}
    array = text.split("def image : Array UInt8 := #[", 1)[1].split("]", 1)[0]
    words = [token.strip() for token in array.split(",")]
    if not all(re.fullmatch(r"0x[0-9a-f]{2}", token) for token in words):
        raise ValueError("invalid modeled x86-64 byte array")
    code = bytes(int(token, 16) for token in words)
    return {symbol: (offset, chunk(code, offset, length)) for symbol, (offset, length) in geometry.items()}


def check_runner(path, parse, expected):
    data = path.read_bytes()
    executable, symbols = parse(data)
    addresses = {}
    for name, (_, instructions) in expected.items():
        found = [(address, length) for symbol, address, length in symbols if symbol == name]
        if len(found) != 1 or (found[0][1] is not None and found[0][1] != len(instructions)):
            raise ValueError(f"{path}: unexpected executable symbol {name}")
        addresses[name] = found[0][0]
    base = addresses["rlp_decode"]
    for name, (offset, instructions) in expected.items():
        address = addresses[name]
        if address != base + offset:
            raise ValueError(f"{path}: wrong relative entry address for {name}")
        mapped = [chunk(raw, address - start, len(instructions)) for start, raw in executable
                  if start <= address and address + len(instructions) <= start + len(raw)]
        if mapped != [instructions]:
            raise ValueError(f"{path}: linked bytes differ from the model for {name}")
    return {"runner_sha256": hashlib.sha256(data).hexdigest(), "entries": addresses}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for target, file in (("linux", "runner"), ("macos", "runner"), ("windows", "runner.exe")):
        parser.add_argument(f"--{target}", type=Path, default=ROOT / "build" / f"{target}-x86_64" / file)
    args = parser.parse_args()
    expected = checked_regions(SOURCE)
    reports = {name: check_runner(getattr(args, name), parse, expected)
               for name, parse in (("linux", elf), ("macos", macho), ("windows", pe))}
    print(json.dumps(reports, indent=2))


if __name__ == "__main__":
    main()
