# asm-rlp

Recursive-Length Prefix (RLP) for Ethereum, in assembly.

Standard: [asm-standard@0db3e07](https://github.com/bitminetech/asm-standard/blob/0db3e07f58a9ba89c5b6a46925b179de265ee7e8/ARCHITECTURE.md)

<!-- CI generates the supported platforms panel here. -->
<table><tr><td>

<picture><source media="(prefers-color-scheme: dark)" srcset="docs/readme/platforms-dark.svg"><img src="docs/readme/platforms-light.svg" alt="Supported platforms. Linux: x86-64, ARM64, RISC-V; Windows: x86-64, ARM64; macOS 11.0 or later: x86-64, ARM64"></picture>

</td></tr></table>
<!-- End of the supported platforms panel. -->

<!-- CI generates the verification heatmap here. -->
<table><tr><td>

<picture><source media="(prefers-color-scheme: dark)" srcset="docs/heatmap/header-dark.svg"><img src="docs/heatmap/header-light.svg" alt="asm-rlp formal verification: 4 of 4 functions proved"></picture>

<picture><source media="(prefers-color-scheme: dark)" srcset="docs/heatmap/label-rlp-dark.svg"><img src="docs/heatmap/label-rlp-light.svg" alt="rlp"></picture><a href="docs/reference/rlp.md#function-rlp_decode"><picture><source media="(prefers-color-scheme: dark)" srcset="docs/heatmap/cell-3-dark.svg"><img src="docs/heatmap/cell-3-light.svg" alt="rlp_decode" title="rlp_decode: All 3 ISAs"></picture></a><a href="docs/reference/rlp.md#function-rlp_encode_size"><picture><source media="(prefers-color-scheme: dark)" srcset="docs/heatmap/cell-3-dark.svg"><img src="docs/heatmap/cell-3-light.svg" alt="rlp_encode_size" title="rlp_encode_size: All 3 ISAs"></picture></a><a href="docs/reference/rlp.md#function-rlp_encode"><picture><source media="(prefers-color-scheme: dark)" srcset="docs/heatmap/cell-3-dark.svg"><img src="docs/heatmap/cell-3-light.svg" alt="rlp_encode" title="rlp_encode: All 3 ISAs"></picture></a><a href="docs/reference/rlp.md#function-rlp_measure"><picture><source media="(prefers-color-scheme: dark)" srcset="docs/heatmap/cell-3-dark.svg"><img src="docs/heatmap/cell-3-light.svg" alt="rlp_measure" title="rlp_measure: All 3 ISAs"></picture></a>

<picture><source media="(prefers-color-scheme: dark)" srcset="docs/heatmap/legend-dark.svg"><img src="docs/heatmap/legend-light.svg" alt="Legend"></picture>

</td></tr></table>
<!-- End of the verification heatmap. -->

<!-- CI generates the CI panel here. -->
<table><tr><td>

<a href="https://github.com/bitminetech/asm-rlp/actions/runs/47172504946"><picture><source media="(prefers-color-scheme: dark)" srcset="docs/readme/ci-dark.svg"><img src="docs/readme/ci-light.svg" alt="Latest CI run passed: 13 of 13 jobs passed"></picture></a>

</td></tr></table>
<!-- End of the CI panel. -->

<!-- CI generates the docs panel here. -->
<table><tr><td>

<picture><source media="(prefers-color-scheme: dark)" srcset="docs/readme/docs-header-dark.svg"><img src="docs/readme/docs-header-light.svg" alt="asm-rlp docs"></picture><br>
<picture><source media="(prefers-color-scheme: dark)" srcset="docs/readme/docs-docs-dark.svg"><img src="docs/readme/docs-docs-light.svg" alt="Function docs"></picture><br>
<a href="docs/reference/rlp.md"><picture><source media="(prefers-color-scheme: dark)" srcset="docs/readme/docs-doc-rlp-dark.svg"><img src="docs/readme/docs-doc-rlp-light.svg" alt="RLP: Encode and decode RLP"></picture></a>

<picture><source media="(prefers-color-scheme: dark)" srcset="docs/readme/docs-models-dark.svg"><img src="docs/readme/docs-models-light.svg" alt="Lean models"></picture><br>
<a href="docs/models/arm64.md"><picture><source media="(prefers-color-scheme: dark)" srcset="docs/readme/docs-model-arm64-dark.svg"><img src="docs/readme/docs-model-arm64-light.svg" alt="ARM64: Fetch and execution of the AArch64 RLP instructions on Linux, macOS and Windows"></picture></a><a href="docs/models/riscv64.md"><picture><source media="(prefers-color-scheme: dark)" srcset="docs/readme/docs-model-riscv64-dark.svg"><img src="docs/readme/docs-model-riscv64-light.svg" alt="RISC-V: Fetch, decode and retirement of the RLP instructions on Linux RV64"></picture></a><br>
<a href="docs/models/x86-64.md"><picture><source media="(prefers-color-scheme: dark)" srcset="docs/readme/docs-model-x86-64-dark.svg"><img src="docs/readme/docs-model-x86-64-light.svg" alt="x86-64: Fetch and execution of the AMD64 RLP instructions on Linux, macOS and Windows"></picture></a>

<picture><source media="(prefers-color-scheme: dark)" srcset="docs/readme/docs-footer-dark.svg"><img src="docs/readme/docs-footer-light.svg" alt="Select a card to open its doc."></picture>

</td></tr></table>
<!-- End of the docs panel. -->
