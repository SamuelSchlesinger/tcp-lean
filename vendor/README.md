# Vendored dependencies

Both subtrees are copied from DeepMind's public Signal protocol/libsignal crypto
verification repository `https://github.com/google-deepmind/code-verification`
at tag `v0.4.0` (commit `72cffaefbd014bdc9dea1765251eb851cf02914a`, arm64-semantics v0.80.0):

- `arm64-semantics/` — Apache 2.0 trusted AArch64 semantics + ProofLib + tools.
  Only local edit: appended `!ProofLib/Testing/Effects/Fixtures/*.elf` to its
  `.gitignore` so `git add` picks up fixtures upstream force-added.
- `third_party/iris-lean-391b22c6/` — required by ProofLib's lean_lib paths
  relative to `arm64-semantics/`. Unmodified (see bundled LICENSE/NOTICE/MODIFICATIONS).
