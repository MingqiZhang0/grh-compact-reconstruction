# Research Status — GRH-Compact Mathematical Reconstruction

**Release:** `v0.1.2 — Arithmetic Erratum` (localized arithmetic correction to `v0.1.1`; see [`ERRATUM.md`](ERRATUM.md))  
**Governing Disposition:** **Outcome C — Working conventional reconstruction; mathematical completeness undetermined at specified interfaces.**  
**Last Updated:** 2026-11-28

This document is the concise authoritative public status statement for the `grh-compact` conventional mathematical reconstruction. For the full technical evaluation, see [`verification/SOURCE_FIDELITY_COMPLETION_REPORT.md`](verification/SOURCE_FIDELITY_COMPLETION_REPORT.md).

---

## 1. Frozen Formal Source Baseline

- **Upstream Repository:** <https://github.com/lsernau/grh-lean>
- **Exclusive Reconstruction Scope:** `grh-compact/` only
- **Frozen Commit:** `72fead102f663d5c7a407964a13dc0cf9d977207`
- **Lean Toolchain:** `leanprover/lean4:v4.35.0`
- **Mathlib Revision:** `56a005855ea17e0b0958f73ec801ae140b0a1679`
- **Upstream License:** Apache License, Version 2.0 (Copyright 2026 Anthropic, PBC; see [`NOTICE`](NOTICE))

See [`SOURCE_BASELINE.md`](SOURCE_BASELINE.md) for full provenance details.

---

## 2. What Has Been Reconstructed and Corrected

The repository provides a full-length conventional mathematical exposition ([`paper/main.pdf`](paper/main.pdf)), standalone expositions of Theorems A, B, and C ([`paper/Theorem_A.pdf`](paper/Theorem_A.pdf), [`paper/Theorem_B.pdf`](paper/Theorem_B.pdf), [`paper/Theorem_C.pdf`](paper/Theorem_C.pdf)), supporting notes in [`research/`](research/), and a 93-declaration proof mapping in [`verification/proof_mapping.csv`](verification/proof_mapping.csv).

Substantive mathematical repairs verified and incorporated into the current manuscripts (documented in [`verification/FINAL_ADJUDICATION_AND_REPAIR.md`](verification/FINAL_ADJUDICATION_AND_REPAIR.md) and [`verification/SOURCE_FIDELITY_COMPLETION_REPORT.md`](verification/SOURCE_FIDELITY_COMPLETION_REPORT.md)) include:

- The corrected polar-window removability condition.
- The corrected crystalline letter-root compatibility argument and branch inequalities.
- The combined-character normalization for Galois attachment.
- The spherical attachment argument through discrete constituents, including residual constituents.
- The corrected archimedean compressed Gram estimate using the conjugated embedding $c\sigma c$.
- The corrected finite-place height normalization.
- The checked admissible-data and analytic endgame arguments.

---

## 3. Interfaces With Undetermined Completeness

The mathematical completeness of the conventional reconstruction remains **undetermined** (neither certified complete nor demonstrated missing) at the following interfaces:

1. Full short-forms estimates (Theorem A).
2. Full enough-forms second-moment estimates (Theorem B).
3. Exact real inner-form trace comparison.
4. Crude-row height construction.
5. Complementary theta exchange and volume factorization.
6. Sharp single-lift height estimate.
7. Labelled ramified Galois compatibility.
8. Parts of the integral fit-family construction.

The final analytic deductions of the five RH and Dirichlet-GRH exports have conventional derivations **conditional** on their required quantitative inputs.

---

## 4. Distinct Verification Categories

To avoid conflating different forms of evidence, the project distinguishes seven separate categories:

1. **Upstream reported formal verification:** Upstream reports machine verification of `grh-compact` with Lean `v4.35.0` and Comparator.
2. **Checked identity of the frozen Lean source:** Confirmed at commit `72fead102f663d5c7a407964a13dc0cf9d977207` with a static token scan of `grh-compact/src/` (see [`SOURCE_BASELINE.md`](SOURCE_BASELINE.md)).
3. **Existence of substantial conventional mathematical arguments:** Present across the main manuscript, standalone Theorems A–C, and [`research/`](research/).
4. **Mathematical reconstruction sufficiency:** Assessed as Outcome C in [`verification/SOURCE_FIDELITY_COMPLETION_REPORT.md`](verification/SOURCE_FIDELITY_COMPLETION_REPORT.md); undetermined at the interfaces listed in Section 3.
5. **Independent AI verification coverage:** Limited; recorded in [`verification/CROSS_MODEL_AUDIT_COMPARISON.md`](verification/CROSS_MODEL_AUDIT_COMPARISON.md) and [`verification/FINAL_ADJUDICATION_AND_REPAIR.md`](verification/FINAL_ADJUDICATION_AND_REPAIR.md).
6. **Independently reproduced local Lean verification:** **None** (no full local `lake build` was executed).
7. **Human mathematical peer review:** **None** (all audits were AI-assisted internal reviews).

Earlier internal audit drafts that claimed unconditional or transitive closure of all nine original gaps are superseded by this status statement and by [`verification/SOURCE_FIDELITY_COMPLETION_REPORT.md`](verification/SOURCE_FIDELITY_COMPLETION_REPORT.md).
