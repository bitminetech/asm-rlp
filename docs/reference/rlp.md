# RLP

Encode and decode RLP.

## Contents

### Functions

- [`rlp_decode`](#function-rlp_decode): reads an RLP encoding into records.
- [`rlp_encode_size`](#function-rlp_encode_size): gives the buffer size that `rlp_encode` needs.
- [`rlp_encode`](#function-rlp_encode): writes the RLP encoding of records.
- [`rlp_measure`](#function-rlp_measure): finds the encoded length of every record.

### Types

- [`Items`](#type-items): an RLP value in memory, as records.
- [`Item`](#type-item): one byte string or list.
- [`ByteList`](#type-bytelist): a byte string with a header.
- [`Scratch`](#type-scratch): workspace for one call.

## Spec

- Document: [ethereum-rlp v0.1.6, `rlp.py`](https://github.com/ethereum/ethereum-rlp/blob/9067c50e696a6dbd604a5db6fd1b1aa144792806/src/ethereum_rlp/rlp.py).
- Section: `encode` and `decode` of `Simple` values: byte strings and lists of them.

The ABI uses little-endian u64 fields. The caller grants the full accessible extent of each buffer independently of its contents. Each writable argument is disjoint from every other argument, the stack and the loaded code. Read-only arguments may overlap. For output and scratch buffers the size field must fit and equal the accessible byte count. The other bytes may initially contain anything.

Calls borrow the arguments through return. Concurrent calls may share immutable inputs and must have independent writable regions and stacks. The caller protects the inputs across sizing and encoding, prepares the stack for the selected ISA, and controls invocation timing and access to outputs. A failed call leaves its outputs and scratch invalid; reinitialize their size headers before reuse. The functions have no portable state argument.

For decoding, the wire bytes, addresses and capacities are public. For encoding, the record fields, addresses, capacities and whether a single-byte leaf is below 0x80 are public. Other leaf payload bytes may be private. Successful encoding discloses the byte string that the caller requested. The sizing functions disclose lengths. The caller keeps its stack and volatile registers in the same confidentiality domain as the arguments; they may hold saved registers, buffer addresses or temporary input bytes at return. Only the successful encoding payload may carry private leaf bytes into writable argument memory. Control-flow and address-trace claims use the target's declared instruction timing model.

## Function `rlp_decode`

Reads an RLP encoding into records.

### Signature

```
rlp_decode(encoded, items) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `encoded` | input | `ByteList` |
| `items` | output | `Items` |

### Returns

- `RLP_OK`: the encoding is valid and `items` holds its records.
- A decode refusal constant from [include/rlp.inc](../../include/rlp.inc): the encoding breaks a v0.1.6 rule. It names the first fault that v0.1.6 `decode` raises.
- `RLP_BUFFER_TOO_SMALL`: `items` has no room for the next record, and no fault was found before it.
- After any status other than `RLP_OK`, `items` is invalid.

### Caller must

- Pass a valid `ByteList` header in `encoded`. The bytes in it can be anything.
- Set the `size` field of `items` to its buffer size.
- Keep `items` apart from `encoded`.
- Keep `encoded` while it uses the records. They give positions in it.

### Function does

- Accepts exactly the encodings that v0.1.6 `decode` accepts.
- Checks each byte of the encoding before it uses it.
- Scans the encoding from start to end. A long-form length check may inspect its first length byte twice.
- On nonempty input, reads the `size` field of `items` to determine how many records fit.
- Writes one `Item` for each byte string and list, in pre-order. When closing a nested list, reads fields it previously wrote in `items`.
- Gives each record's `offset` as a position in the bytes of `encoded`.
- Sets `offset` of `items` to 24 and `count` to the number of records.
- Keeps the `size` field of `items`.
- Stops at the first fault, or at the first record that does not fit.

### Function never

- Reads encoded input outside the `ByteList` header or its `count` payload bytes.
- Writes outside `items` and its own stack.
- Copies the bytes of a byte string.
- Keeps a pointer after it returns.
- Makes an OS call.

### Effects

- Borrows both buffers until return. Any partially written records on failure must be discarded. There are no OS operations or pending accesses.

### Limits

- Modeled instruction bound in the expected statement: 2,048 × (1 + input byte count).
- `items`: 24 + 32 × the number of records.
- An extent of 24 + 32 × the byte count is sufficient whenever that extent is representable. Every record consumes at least one input byte.
- Nesting depth: any. The stack use does not grow with depth.
- Stack: 56 bytes on x86-64, return address included, and none on ARM64 and RISC-V.

### ABI

- Role: L2.
- Symbol: `rlp_decode` (`_rlp_decode` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `encoded`, `items`.

### Reference

- [`rlp_decode`](../../lean/Reference/RlpReference/Decode.lean)
- Every successful reference decode returns a well-formed preorder table that reconstructs the exact upstream RLP item. [Record reconstruction theorem](../../lean/Proofs/RlpProofs/DecoderRecords.lean)
- With sufficient output capacity, the ABI reference and the pinned strict decoder accept exactly the same inputs. [Acceptance theorem](../../lean/Proofs/RlpProofs/DecoderComplete.lean)

### Proofs

- `equal` covers decode status and pre-order records for all wire inputs and output capacities and the memory, ABI, bounds, disclosure and effects requirements of the [baseline statement](../../lean/Proofs/RlpProofs/Baseline.lean). Expected statements by ISA: [x86-64](../../lean/Proofs/RlpProofs/X86_64/Expected.lean#L5), [ARM64](../../lean/Proofs/RlpProofs/ARM64/Expected.lean#L5), [RISC-V](../../lean/Proofs/RlpProofs/RISCV64/Expected.lean#L5).
- The x86-64 proof follows the linked decoder from entry through its return, including the six saved registers. For every wire input and output capacity it checks the status, record writes, and the order of reads from the output and stack. The same proof covers the linked Linux, Windows and macOS builds. [x86-64 proof](../../lean/Proofs/RlpProofs/X86_64/DecodeVerified.lean) · [Decoder execution proof](../../lean/Proofs/RlpProofs/X86_64/DecodeRunBody.lean)
- The ARM64 proof follows every wire input to its return. It checks that each parent-link read follows a write to that record, the trace stays inside the linked decoder, and writes on failure stay in the available record slots. The ARM64 receipt checks the linked Linux, Windows and macOS builds. [ARM64 proof](../../lean/Proofs/RlpProofs/ARM64/DecodeEqual.lean) · [Decoder memory-access proof](../../lean/Proofs/RlpProofs/ARM64/DecodeScanAccess.lean)
- The Linux RV64 proof follows the linked decoder through Sail fetch, decode and retirement. For every admitted input and output capacity it proves the returned status, the table writes on success and failure, and the full instruction and memory-access trace under preserving schedules. [RISC-V proof](../../lean/Proofs/RlpProofs/RISCV64/DecodeEqual.lean) · [RISC-V access checks](../../lean/Proofs/RlpProofs/RISCV64/DecodeCheckedTrace.lean)

## Function `rlp_encode_size`

Gives the buffer size that `rlp_encode` needs for records.

### Signature

```
rlp_encode_size(items, data, scratch, size) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `items` | input | `Items` |
| `data` | input | `ByteList` |
| `scratch` | scratch | `Scratch` |
| `size` | output | u64 |

### Returns

- `RLP_OK`: `size` holds the buffer size.
- `RLP_BUFFER_TOO_SMALL`: `scratch` is too small.
- `RLP_LENGTH_OVERFLOW`: the required size, including the 24-byte output header, exceeds the largest u64.

### Caller must

- Pass a valid `Items` value in `items`. It is not checked.
- Pass the bytes of every byte string record in `data`.
- Set the `size` field of `scratch` to its buffer size.
- Keep `size` and `scratch` apart from each other and from the inputs.

### Function does

- Writes 24 plus the length of the RLP encoding of `items` to `size`.

### Function never

- Uses the `offset` and `length` of a list record. They can hold anything.
- Writes outside `size`, `scratch` and its own stack.
- Keeps a pointer after it returns.
- Makes an OS call.

### Effects

- Borrows all four buffers until return. It writes the fixed-size result only on success. There are no OS operations or pending accesses.

### Limits

- Modeled instruction bound in the expected statement: 2,048 × (1 + record count).
- `scratch`: 8 + 8 × the number of records.
- Stack: 40 bytes on x86-64, return addresses included, 32 on ARM64 and 32 on RISC-V.

### ABI

- Role: L2.
- Symbol: `rlp_encode_size` (`_rlp_encode_size` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `items`, `data`, `scratch`, `size`.

### Reference

- [`rlp_encode_size`](../../lean/Reference/RlpReference/Encode.lean)

### Proofs

- `equal` covers status and required ByteList size, including overflow and the memory, ABI, bounds, disclosure and effects requirements of the [baseline statement](../../lean/Proofs/RlpProofs/Baseline.lean). Expected statements by ISA: [x86-64](../../lean/Proofs/RlpProofs/X86_64/Expected.lean#L7), [ARM64](../../lean/Proofs/RlpProofs/ARM64/Expected.lean#L7), [RISC-V](../../lean/Proofs/RlpProofs/RISCV64/Expected.lean#L7).
- All three ISA proofs follow the linked call to `rlp_measure` through its return. They cover every scratch capacity, overflow when adding the 24-byte header, and the eight-byte size store on success. CI checks Linux on RISC-V and Linux, Windows and macOS on ARM64 and x86-64. [ARM64 proof](../../lean/Proofs/RlpProofs/ARM64/EncodeSizeEqual.lean) · [RISC-V proof](../../lean/Proofs/RlpProofs/RISCV64/EncodeSizeEqual.lean) · [x86-64 proof](../../lean/Proofs/RlpProofs/X86_64/EncodeSizeEqual.lean) · [Receipt checker](../../tests/runner/check_equal_receipt.py)

## Function `rlp_encode`

Writes the RLP encoding of records.

### Signature

```
rlp_encode(items, data, scratch, encoded) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `items` | input | `Items` |
| `data` | input | `ByteList` |
| `scratch` | scratch | `Scratch` |
| `encoded` | output | `ByteList` |

### Returns

- `RLP_OK`: `encoded` holds the encoding.
- `RLP_BUFFER_TOO_SMALL`: `scratch` or `encoded` is too small.
- `RLP_LENGTH_OVERFLOW`: the complete encoding or its 24-byte output header and payload together exceed the largest u64.

### Caller must

- Pass a valid `Items` value in `items`. It is not checked.
- Pass the bytes of every byte string record in `data`.
- Set the `size` field of `encoded` and of `scratch` to their buffer sizes.
- Keep `encoded` and `scratch` apart from each other and from the inputs.

### Function does

- Checks scratch capacity, measures all lengths, then checks the output capacity.
- Writes the encoding that v0.1.6 `encode` gives for the byte strings and lists of `items`.
- Writes one byte below 0x80 as itself.
- Sets `offset` of `encoded` to 24 and `count` to the encoding length.
- Keeps the `size` field of `encoded`.

### Function never

- Uses the `offset` and `length` of a list record. They can hold anything.
- Writes outside `encoded`, `scratch` and its own stack.
- Keeps a pointer after it returns.
- Makes an OS call.

### Effects

- Borrows all four buffers until return. Scratch may contain intermediate lengths. There are no OS operations or pending accesses.

### Limits

- Modeled instruction bound in the expected statement: 2,048 × (1 + record count + sum of the lengths of all byte-string records). Repeated references to the same bytes each contribute their length.
- `encoded`: the size that `rlp_encode_size` gives.
- `scratch`: 8 + 8 × the number of records.
- Stack: 72 bytes on x86-64, return addresses included, 48 on ARM64 and 48 on RISC-V.

### ABI

- Role: L2.
- Symbol: `rlp_encode` (`_rlp_encode` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `items`, `data`, `scratch`, `encoded`.

### Reference

- [`rlp_encode`](../../lean/Reference/RlpReference/Encode.lean)

### Proofs

- `equal` covers status and canonical wire bytes and the memory, ABI, bounds, disclosure and effects requirements of the [baseline statement](../../lean/Proofs/RlpProofs/Baseline.lean). Expected statements by ISA: [x86-64](../../lean/Proofs/RlpProofs/X86_64/Expected.lean#L8), [ARM64](../../lean/Proofs/RlpProofs/ARM64/Expected.lean#L8), [RISC-V](../../lean/Proofs/RlpProofs/RISCV64/Expected.lean#L8).
- On x86-64, the native proof covers the linked measurement call, each record and header emitted, refusal paths and the return to the caller. It checks initialized reads, stack restoration, the instruction bound and public trace equality under every permitted schedule. [x86-64 encoder proof](../../lean/Proofs/RlpProofs/X86_64/EncodeEqual.lean)
- The Linux RV64 proof follows Sail through the encoder and its nested call to `rlp_measure`. It proves that the status and wire bytes match the reference, each scratch and stack read is initialized, and every permitted schedule has the required public trace. [RISC-V encoder proof](../../lean/Proofs/RlpProofs/RISCV64/EncodeVerified.lean) · [Encoder trace proof](../../lean/Proofs/RlpProofs/RISCV64/EncodeTraceProof.lean)
- The ARM64 proof covers the linked Linux, Windows and macOS encoders. It follows the nested measurement, each header and payload store, and every return. The access proof tracks which scratch and stack bytes each read may use. [ARM64 encoder proof](../../lean/Proofs/RlpProofs/ARM64/EncodeEqual.lean) · [Encoder access proof](../../lean/Proofs/RlpProofs/ARM64/EncodeSafe.lean)
- A shared theorem shows that visiting the records in order emits exactly the pinned EthLib tree encoding. It covers the single-byte exception, list prefixes, and the output cursor after every complete record. [Forward encoding theorem](../../lean/Proofs/RlpProofs/EncodeStream.lean)

## Function `rlp_measure`

Finds the encoded length of every record.

### Signature

```
rlp_measure(items, data, scratch) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `items` | input | `Items` |
| `data` | input | `ByteList` |
| `scratch` | scratch | `Scratch` |

### Returns

- `RLP_OK`: `scratch` holds the length of every record.
- `RLP_BUFFER_TOO_SMALL`: `scratch` is too small.
- `RLP_LENGTH_OVERFLOW`: an encoded subtree length exceeds the largest u64. Sibling records may refer to the same input bytes.

### Caller must

- Pass a valid `Items` value in `items`.
- Pass the bytes of every byte string record in `data`.
- Set the `size` field of `scratch` to its buffer size.

### Function does

- Walks the records from last to first, so each list finds its children's lengths ready.
- Writes the RLP encoding length of record `i` to entry `i` of `lengths` in `scratch`.

### Function never

- Writes outside `scratch`.
- Keeps a pointer after it returns.
- Makes an OS call.

### Effects

- Borrows all three buffers until return. A failed call may leave partial lengths in scratch. There are no OS operations or pending accesses.

### Limits

- Modeled instruction bound in the expected statement: 2,048 × (1 + record count).
- `scratch`: 8 + 8 × the record count.
- Stack of its own: 8 bytes on x86-64 (the return address), 0 bytes on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `rlp_measure`, local to the library.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `items`, `data`, `scratch`.

### Reference

- [`rlp_measure`](../../lean/Reference/RlpReference/Encode.lean)

### Proofs

- `equal` covers status and every subtree length and the memory, ABI, bounds, disclosure and effects requirements of the [baseline statement](../../lean/Proofs/RlpProofs/Baseline.lean). Expected statements by ISA: [x86-64](../../lean/Proofs/RlpProofs/X86_64/Expected.lean#L6), [ARM64](../../lean/Proofs/RlpProofs/ARM64/Expected.lean#L6), [RISC-V](../../lean/Proofs/RlpProofs/RISCV64/Expected.lean#L6).
- All three ISA theorems cover every caller-provided scratch capacity, including partial writes before overflow. CI publishes `equal-arm64-checked`, `equal-riscv64-checked` and `equal-x86_64-checked` with the statement revision, fresh kernel replay module and archive and runner digests for each supported OS. [ARM64 proof](../../lean/Proofs/RlpProofs/ARM64/MeasurePublicTrace.lean) · [RISC-V proof](../../lean/Proofs/RlpProofs/RISCV64/MeasureEqual.lean) · [x86-64 proof](../../lean/Proofs/RlpProofs/X86_64/MeasureEqual.lean) · [Receipt checker](../../tests/runner/check_equal_receipt.py)

## Type `Items`

An RLP value in memory: one `Item` record for each byte string and list.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Total buffer size in bytes |
| 8 | `offset` | u64 | Where the records start, from the buffer start |
| 16 | `count` | u64 | Number of records |

### Rules

- The buffer starts at a multiple of 8.
- `offset` is at least 24 and a multiple of 8.
- `offset + 32 × count` is at most `size`.
- The records are in pre-order: a list comes before its children.
- The first record is the whole value.
- The first child of the list at index `i` is at index `i + 1`.
- Each next child is at the index of the one before plus that one's `items`.
- Valid when these rules hold, `count` is at least 1, and the `items` of the first record is `count`.

## Type `Item`

One byte string or list.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `kind` | u64 | `RLP_KIND_BYTES` or `RLP_KIND_LIST` |
| 8 | `offset` | u64 | Where its payload starts in the data bytes |
| 16 | `length` | u64 | Payload length in bytes |
| 24 | `items` | u64 | Records in its subtree, itself included |

### Rules

- 32 bytes.
- The payload of a byte string is the string.
- The payload of a list is the encodings of its children.
- A byte string has `items` 1.
- A one byte string below 0x80 is encoded as that byte, so its `offset` is that byte.

## Type `ByteList`

A byte string with a 24 byte header.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Total buffer size in bytes |
| 8 | `offset` | u64 | Where the bytes start, from the buffer start |
| 16 | `count` | u64 | Number of bytes in use |

### Rules

- The buffer starts at a multiple of 8.
- `offset` is at least 24 and a multiple of 8.
- `offset + count` is at most `size`.
- Bytes after `count` are unused. Functions do not read them.

## Type `Scratch`

Workspace for one call.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Total buffer size in bytes, this field included |
| 8 | `lengths` | u64 for each record | The encoded length of each record |

### Rules

- The buffer starts at a multiple of 8.
- The caller sets only `size`. The rest is workspace.
- The old contents of the workspace do not change any result.

## Test vectors

- ethereum/tests v17.2, `RLPTests`.
  - Commit: [c67e485](https://github.com/ethereum/tests/tree/c67e485ff8b5be9abc8ad15345ec21aa22e290d9/RLPTests)
  - `rlptest.json`, SHA-256: `dd11055db749a21d8ee7aae7810ac30d19a89e2c6dadba9967f7bd567ad5fc00`
  - `invalidRLPTest.json`, SHA-256: `f90bf5745d21bfa7fbfeabaf5b6d1c66bae10051b1c0a054eecd424d488385d7`
  - `RandomRLPTests/example.json`, SHA-256: `1000fba8f0b749abb16af29a44ef0ab13b54b5ef35a93088d2c6988c8adfbe7f`
  - Check: v0.1.6 `encode` of each valid `in` gives its `out`.
  - Expected records: v0.1.6 `decode` of `out`.
  - Expected refusals: the constant of the `DecodingError` that v0.1.6 `decode` raises.
- The [Lean reference runner](../../tests/runner/lean/RlpVectors.lean) checks all four files, including the exact error status, records, subtree lengths, required buffer size and wire bytes. It also runs the pinned [EthLib encoder](https://github.com/ethereum/EthLib/blob/784bccaf1632af158cbe8fd7c056137cfd6c47b8/EthLib/Serialization/Rlp/Encode.lean) and [decoder](https://github.com/ethereum/EthLib/blob/784bccaf1632af158cbe8fd7c056137cfd6c47b8/EthLib/Serialization/Rlp/Decode.lean). Agreement with the Python specification is reviewed and checked on these vectors.
- Generated vectors: [tests/generator/generate.py](../../tests/generator/generate.py).
  - Inputs: byte strings and lists at every header boundary, nesting up to 3000 levels, ENR and discv5 shaped values, 3000 random values, crafted refusals, and cut, extended and one byte changed copies of small encodings.
  - Expected results: v0.1.6 `decode`, and v0.1.6 `encode` of what it decodes.
  - Every decode refusal constant has cases.
  - Nesting stops at 3000 levels: v0.1.6 fails with a `RecursionError` at 4000 levels in Python 3.13.

## Results

<!-- CI generates the tick table for each function here. -->

### `rlp_decode`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `rlp_encode_size`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `rlp_encode`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `rlp_measure`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |
