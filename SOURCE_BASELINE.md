# Source Baseline — GRH-Compact Mathematical Reconstruction

- **Upstream Repository:** <https://github.com/lsernau/grh-lean>
- **Frozen Source Tree:** `grh-lean/grh-compact/` at commit `72fead102f663d5c7a407964a13dc0cf9d977207` ([browse commit](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact))
- **Exclusive Reconstruction Scope:** `grh-compact/` only. The readable edition (`grh/`), the original large formalization, and unverified third-party expositions are excluded from the baseline.
- **Lean Toolchain** (`grh-compact/lean-toolchain`): `leanprover/lean4:v4.35.0`
- **Mathlib Revision** (`grh-compact/lake-manifest.json`): `56a005855ea17e0b0958f73ec801ae140b0a1679`
- **Upstream License:** Apache License, Version 2.0 (Copyright 2026 Anthropic, PBC; see [`NOTICE`](NOTICE))
- **Lake Configuration** (`grh-compact/lakefile.toml`):
  - `defaultTargets = ["Lib", "New", "Main"]`
  - `moreLeanArgs = ["--tstack=400000"]`, `maxHeartbeats = 4000000`
  - `Challenge.lean` is a separate `lean_lib` outside `src/` used only for external Comparator verification and is not imported by `Main` or `defaultTargets`.

## Source Inspection vs. Formal Verification

- **Static source scan (not a Lean kernel build):** A Python token/AST scan across all **794 `.lean` files (112,827 total lines; ~76,000 non-blank, non-comment lines)** in `grh-compact/src/` (`src/Statements.lean`, `src/Main.lean`, `src/New/**`, `src/Lib/**`) found:
  - `0` occurrences of `sorry` or `admit`;
  - `0` custom `axiom` declarations;
  - `0` `unsafe` or `implemented_by` overrides.
- **Reported axiom footprint:** Upstream provides `scripts/PrintAxioms.lean` to inspect `#print axioms` on the five exported theorems in `src/Main.lean` (`riemannHypothesis`, `riemannZeta_eq_zero_re`, `LFunction_ne_zero_of_half_lt_re`, `LFunction_eq_zero_re`, `LFunction_eq_zero_re_of_isPrimitive`), reporting only the standard Lean/Mathlib axioms `propext`, `Classical.choice`, and `Quot.sound`.
- **No locally reproduced Lean build:** Upstream reports machine verification with Lean `v4.35.0` and Comparator. This reconstruction project checked the frozen Git commit identity and performed the static scan above, but **did not independently execute a full local `lake build` or Lean kernel check**. A static source scan does not substitute for reproduced kernel verification.

See [`RESEARCH_STATUS.md`](RESEARCH_STATUS.md), [`RELEASE_MANIFEST.md`](RELEASE_MANIFEST.md), and [`verification/SOURCE_FIDELITY_COMPLETION_REPORT.md`](verification/SOURCE_FIDELITY_COMPLETION_REPORT.md) for the complete verification boundaries.
