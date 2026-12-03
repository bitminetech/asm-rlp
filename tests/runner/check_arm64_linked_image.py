#!/usr/bin/env python3
"""Compare the modeled AArch64 text with the native runners and archive member."""

import argparse
from pathlib import Path
import re
import subprocess


ROOT = Path(__file__).resolve().parents[2]
IMAGE = ROOT / "lean/Models/RlpModels/ARM64/Image.lean"
SYMBOLS = {
    "rlp_decode": 0x000,
    "rlp_measure": 0x240,
    "rlp_encode_size": 0x350,
    "rlp_encode": 0x390,
}
TARGETS = ("linux-arm64", "macos-arm64", "windows-arm64")


def artifact_words(path, count, nm, objdump):
    names = subprocess.check_output([nm, "--defined-only", str(path)], text=True)
    addresses = {}
    for address, symbol in re.findall(
        r"^([a-fA-F0-9]+) +[Tt] +_?(rlp_(?:decode|measure|encode_size|encode))$",
        names,
        re.MULTILINE,
    ):
        if symbol in addresses:
            raise ValueError(f"{path}: duplicate symbol {symbol}")
        addresses[symbol] = int(address, 16)
    if set(addresses) != set(SYMBOLS):
        raise ValueError(f"{path}: missing AArch64 RLP symbols")
    base = addresses["rlp_decode"]
    if {symbol: address - base for symbol, address in addresses.items()} != SYMBOLS:
        raise ValueError(f"{path}: incorrect linked RLP entry offsets")
    disassembly = subprocess.check_output(
        [
            objdump,
            "-d",
            f"--start-address={base}",
            f"--stop-address={base + 4 * count}",
            str(path),
        ],
        text=True,
    )
    words = re.findall(
        r"^[ \t]*([a-fA-F0-9]+):[ \t]+([a-fA-F0-9]{8}|[a-fA-F0-9]{2}(?: [a-fA-F0-9]{2}){3})(?=[ \t]|$)",
        disassembly,
        re.MULTILINE,
    )
    actual = [
        (int(address, 16), int.from_bytes(bytes.fromhex(word), "little") if " " in word else int(word, 16))
        for address, word in words
    ]
    if [address for address, _ in actual] != list(range(base, base + 4 * count, 4)):
        raise ValueError(f"{path}: noncontiguous or incomplete RLP instruction image")
    return [word for _, word in actual]


def model_words():
    source = IMAGE.read_text(encoding="utf-8")
    entries = ("decode", "measure", "encodeSize", "encode")
    for entry, (symbol, offset) in zip(entries, SYMBOLS.items()):
        if f'  | .{entry} => "{symbol}"\n' not in source or f"  | .{entry} => 0x{offset:03x}\n" not in source:
            raise ValueError(f"Lean entry differs for {symbol}")
    match = re.search(
        r"^def imageWords : Array \(BitVec 32\) := #\[\n(.*?)\n\]",
        source,
        re.MULTILINE | re.DOTALL,
    )
    if match is None:
        raise ValueError("missing Lean image")
    values = [entry.strip() for entry in match[1].split(",")]
    if not all(re.fullmatch(r"0x[0-9a-f]{8}", entry) for entry in values):
        raise ValueError("invalid Lean instruction word")
    return [int(entry, 16) for entry in values]


def relocate_coff_calls(words, path, objdump):
    output = subprocess.check_output([objdump, "-r", str(path)], text=True)
    text = re.search(r"^RELOCATION RECORDS FOR \[\.text\]:\n(.*?)(?:\n\n|\Z)", output, re.M | re.S)
    if text is None:
        raise ValueError(f"{path}: missing COFF text relocations")
    calls = []
    for row in text[1].strip().splitlines()[1:]:
        match = re.fullmatch(r"([a-fA-F0-9]+)\s+IMAGE_REL_ARM64_BRANCH26\s+rlp_measure", row)
        if match is None:
            raise ValueError(f"{path}: unexpected COFF text relocation: {row}")
        offset = int(match[1], 16)
        if offset % 4 or not 0 <= offset < 4 * len(words) or words[offset // 4] != 0x94000000:
            raise ValueError(f"{path}: COFF text relocation is not a BL with a zero addend")
        calls.append(offset)
    if sorted(calls) != [0x364, 0x3B0]:
        raise ValueError(f"{path}: expected calls to rlp_measure from both encode wrappers")
    for offset in calls:
        displacement = (SYMBOLS["rlp_measure"] - offset) // 4
        words[offset // 4] |= displacement & 0x03FFFFFF
    return words


def check(build, nm, objdump, ar):
    expected = model_words()
    for target in TARGETS:
        directory = build / target
        archive = directory / "libasm-rlp.a"
        obj = directory / "rlp.o"
        runner = directory / ("runner.exe" if target == "windows-arm64" else "runner")
        if subprocess.check_output([ar, "p", str(archive), obj.name]) != obj.read_bytes():
            raise ValueError(f"{archive}: AArch64 archive member differs from the checked object")
        for path in (obj, runner):
            actual = artifact_words(path, len(expected), nm, objdump)
            if target == "windows-arm64" and path == obj:
                actual = relocate_coff_calls(actual, path, objdump)
            if actual != expected:
                raise ValueError(f"{path}: AArch64 RLP instruction image differs from Lean")
        print(f"{target}: archive member and linked image match {len(expected)} Lean words")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--nm", default="llvm-nm")
    parser.add_argument("--objdump", default="llvm-objdump")
    parser.add_argument("--ar", default="llvm-ar")
    args = parser.parse_args()
    check(args.build, args.nm, args.objdump, args.ar)
