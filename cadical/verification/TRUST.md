# CaDiCaL verification boundary

This snapshot vendors CaDiCaL 3.1.0 from upstream commit
`e4d9bd93af444c6575a908a24da2c4130cb2a1c7` with local changes for BRiCk
extraction and the optional verified kernel. The master specifications in
[`TopLevelTheorem.v`](theories/TopLevelTheorem.v) refer to methods in the two
`cpp2v`-generated C++17 ASTs. [`SHA256SUMS`](SHA256SUMS) pins the local
translation-unit inputs, extraction scripts, and resulting ASTs.

- The checked semantics rely on the Rocq kernel, the loaded Stdlib and
  BRiCk/Iris foundations, and the C++ semantics and program logic supplied by
  BRiCk. The connection from C++ source to those semantics relies on Clang,
  `cpp2v`, its extraction flags, and the SDK headers. The ASTs were reproduced
  on ARM64 macOS with SDK 26.5 and SkyLabs workspace commit
  `52fb758996f241779b31d1ac9179b1f5199be701`.
- The solve theorems start from their specified kernel representations. The
  incremental theorem assumes `cadical_inc_prepared_kernelR`, including
  `IncPrepared` and its arena and resource conditions. The host dispatcher,
  allocation and arena preparation, and cached-result handling in
  [`internal.cpp`](../src/internal.cpp) are outside that theorem. The theorem
  specifies SAT and UNSAT from the prepared state. Host-level allocation,
  input, and limit errors and interruption are outside its result contract.
- The public API and CLI integration, proof logging, external propagation,
  the default `--verifiedkernel=0` solver path, and compiler and executable
  behavior are outside the kernel theorems. The dispatcher selects the
  incremental kernel for eligible `--verifiedkernel` solves. Exact search and
  inprocessing progress parity with `--verifiedkernel=0` remains open.
