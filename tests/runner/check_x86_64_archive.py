#!/usr/bin/env python3
"""Bind each x86-64 archive member and its internal calls to the Lean image."""
import argparse
from pathlib import Path
import re
import runpy
import subprocess


def text_section(objdump, obj, section):
    output = subprocess.check_output([objdump, "-s", "-j", section, str(obj)], text=True)
    data = bytearray()
    for line in output.splitlines():
        match = re.fullmatch(r"\s*([0-9a-fA-F]+) ((?:[0-9a-fA-F]{2,8} ){1,4})\s+.*", line)
        if match:
            if int(match[1], 16) != len(data):
                raise ValueError(f"{obj}: noncontiguous text section")
            data.extend(bytes.fromhex(match[2]))
    if not data:
        raise ValueError(f"{obj}: missing section {section}")
    return data


def check_archive(directory, os_name, expected, nm, objdump, ar):
    obj = directory / "rlp.o"
    archive = directory / "libasm-rlp.a"
    if subprocess.check_output([ar, "p", str(archive), "rlp.o"]) != obj.read_bytes():
        raise ValueError(f"{archive}: member differs from the checked object")
    section = "__text" if os_name == "macos" else ".text"
    data = text_section(objdump, obj, section)
    names = subprocess.check_output([nm, "--defined-only", str(obj)], text=True)
    entries = re.findall(r"^([0-9a-fA-F]+) [tT] _?(rlp_(?:decode|measure|encode_size|encode))$", names, re.M)
    if sorted((name, int(address, 16)) for address, name in entries) != sorted(
        (name, off) for name, (off, _) in expected.items()
    ):
        raise ValueError(f"{obj}: routine addresses differ from the Lean image")

    relocations = subprocess.check_output([objdump, "-r", str(obj)], text=True)
    blocks = re.findall(r"^RELOCATION RECORDS FOR \[" + re.escape(section) + r"\]:\n(.*?)(?:\n\n|\Z)",
                        relocations, re.M | re.S)
    if len(blocks) != (0 if os_name == "linux" else 1):
        raise ValueError(f"{obj}: unexpected text relocation table")
    if blocks:
        reloc_type = "X86_64_RELOC_BRANCH" if os_name == "macos" else "IMAGE_REL_AMD64_REL32"
        offsets = []
        for line in blocks[0].strip().splitlines()[1:]:
            match = re.fullmatch(r"([0-9a-fA-F]+)\s+" + reloc_type + r"\s+rlp_measure", line)
            if not match:
                raise ValueError(f"{obj}: unexpected text relocation {line!r}")
            offset = int(match[1], 16)
            offsets.append(offset)
            if offset < 1 or data[offset-1:offset+4] != b"\xe8\x00\x00\x00\x00":
                raise ValueError(f"{obj}: expected a direct call with a zero addend")
            target = expected["rlp_measure"][0]
            data[offset:offset+4] = (target - offset - 4).to_bytes(4, "little", signed=True)
        if sorted(offsets) != [0x36d, 0x3bb]:
            raise ValueError(f"{obj}: missing or duplicate calls to rlp_measure")

    for function, (offset, chunk) in expected.items():
        if data[offset:offset+len(chunk)] != chunk:
            raise ValueError(f"{obj}: bytes differ from the linked image for {function}")
    print(f"{archive}: all four routine images and both call destinations match Lean")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=Path("build"))
    parser.add_argument("--nm", default="llvm-nm")
    parser.add_argument("--objdump", default="llvm-objdump")
    parser.add_argument("--ar", default="llvm-ar")
    args = parser.parse_args()
    linked = runpy.run_path(str(Path(__file__).with_name("check_x86_64_linked_image.py")))
    expected = linked["checked_regions"](linked["SOURCE"])
    for target in ("linux", "macos", "windows"):
        check_archive(args.build / (target + "-x86_64"), target, expected, args.nm, args.objdump, args.ar)
