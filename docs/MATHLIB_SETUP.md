# Optional mathlib environment

This branch adds a Lake dependency on mathlib4 tag `v4.37.0`, matching the repository's existing `lean-toolchain`. The original Std-only Lean files remain unchanged.

With Lean/elan and network access:

```sh
lake update
lake exe cache get
lake env lean RankExact.lean
```

Existing proofs are not automatically converted to mathlib definitions. For new files, use `import Mathlib` where needed and prove bridges to the original definitions separately.

**Verification status:** The upstream mathlib tag was confirmed to exist. Dependency download, cache retrieval, and compilation have not yet been executed in this environment. Do not claim the mathlib adapter is verified until CI or a local build passes. Keep original Std-only proof logs and hashes intact.
