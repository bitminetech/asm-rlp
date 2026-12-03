# ARM64

Fetch and execution of the AArch64 RLP instructions on Linux, macOS and Windows.

## Source

- The [ARM64 execution module](../../lean/Models/RlpModels/ARM64/Execution.lean) uses [code-verification at b0f729a](https://github.com/google-deepmind/code-verification/tree/b0f729accbc21a0413e7ca4e1da43fa45b5f2e1b/arm64-semantics/Arm64/Trusted/ISA).
- The [linked image](../../lean/Models/RlpModels/ARM64/Image.lean) contains all four [RLP functions](../reference/rlp.md).

## Assumptions

- The model and decoder describe the deployed Arm instructions. The caller establishes AAPCS64 entry registers, aligned and accessible buffers, and a prepared stack.
- The loader maps the checked bytes at the model base and keeps them executable and immutable. The [artifact check](../../tests/runner/check_arm64_linked_image.py) uses LLVM to compare the archive and linked runner, including Windows branch relocations. LLVM, the loader, the Lean kernel and hardware correspondence are trusted.
- The timing model observes instruction PCs, fetch and data addresses, the operand of CLZ and both operands of register-controlled LSR. The target profile treats timing within each observed class as independent of other operand values. Hardware correspondence for this profile is trusted.
