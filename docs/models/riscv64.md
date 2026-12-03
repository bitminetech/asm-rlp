# RISC-V

Fetch, decode and retirement of the RLP instructions on Linux RV64.

## Source

- The [RV64 instruction module](../../lean/Models/RlpModels/RISCV64/Instructions.lean) uses [Sail's LeanRV64D at 51c635c](https://github.com/opencompl/sail-riscv-lean/tree/51c635c460125ac87955d061fcd902ce03b8011f) and the [asm-crypto Sail platform at c277755](https://github.com/bitminetech/asm-crypto/blob/c277755ea9445bffc28aa2494736050e716c651a/docs/models/riscv64.md).
- The [linked image](../../lean/Models/RlpModels/RISCV64/Image.lean) contains all four [RLP functions](../reference/rlp.md).

## Assumptions

- The linked code, stack and arguments map into ordinary RAM in the pinned Sail board's supported address window. Fetch permissions include the bytes that Sail reads for compressed instructions. The caller supplies LP64D entry registers and stack. Logical caller grants specify the borrowed bytes. The entry memory must supply hardware read permission on granted input, header, stack and mutable bytes, and hardware write permission on granted stack and mutable bytes. Writable mappings must permit stores under the model’s write-versus-execute rule. The linked image supplies the hardware execute permissions.
- The board uses machine mode, bare address translation and disabled PMP. Its correspondence to execution in a Linux process is trusted. The [artifact check](../../tests/runner/check_riscv64_linked_image.py) compares the modeled bytes and function entries against the linked executable. The loader, extraction tools, Lean kernel and hardware correspondence are trusted.
- The scalar timing model charges one unit for each retired instruction. Trace observations include fetch and data addresses. Hardware correspondence for an implementation with operand-independent latency for the admitted scalar instructions is trusted.
