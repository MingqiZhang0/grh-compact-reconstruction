# GRH-Compact Mathematical Reconstruction

**v0.1.2 · Arithmetic Erratum · 2026-11-28**

This repository publishes an AI-assisted conventional mathematical reconstruction of the frozen [compact Lean 4 formal proof](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact) (`grh-compact`) of the Riemann Hypothesis (RH) and Dirichlet Generalized Riemann Hypothesis (Dirichlet GRH). It translates the compact formalization into a unified LaTeX manuscript, standalone expositions of the three principal automorphic pillars (Theorems A, B, and C), supporting mathematical notes, and a declaration-level proof mapping for specialist examination.

> **Current Status ([`RESEARCH_STATUS.md`](RESEARCH_STATUS.md)):** **Outcome C — Working conventional reconstruction; mathematical completeness undetermined at specified interfaces.** Release `v0.1.2` corrects a localized arithmetic exposition error in `v0.1.1` (see [`ERRATUM.md`](ERRATUM.md)) without introducing new proof claims or altering the verification boundaries.

---

## Reading Path for New Visitors

### 1. First Reading
- **Overview & Central Idea:** [`teaching/central_mathematical_idea.md`](teaching/central_mathematical_idea.md) and [`teaching/lecture_notes.pdf`](teaching/lecture_notes.pdf)
- **Chinese Research Guide:** [`CHINESE_RESEARCH_GUIDE.md`](CHINESE_RESEARCH_GUIDE.md)
- **Main Manuscript:** [`paper/main.pdf`](paper/main.pdf) ([LaTeX source](paper/main.tex)) — presents the analytic reduction to one-sided prime sums, the A–B–C proof architecture, and the final zero-exclusion endgame.

### 2. Detailed Mathematical Reading (The A–B–C Architecture)
The proof balances an analytic upper bound (Theorem A), a spanning/covering count (Theorem B), and an arithmetic lower bound (Theorem C) on a theta-lift chain between unitary groups:

| Deliverable | Role in the Proof | PDF | LaTeX |
|---|---|---|---|
| **Main manuscript** | Full exposition: analytic reduction, A–B–C assembly, and endgame | [PDF](paper/main.pdf) | [Source](paper/main.tex) |
| **Theorem A · Short forms** | Upper bound on archimedean norms and $\ell$-adic denominators (`Data.short_forms`) | [PDF](paper/Theorem_A.pdf) | [Source](paper/Theorem_A.tex) |
| **Theorem B · Enough forms** | Second-moment estimate and greedy covering (`Data.enough_forms`) | [PDF](paper/Theorem_B.pdf) | [Source](paper/Theorem_B.tex) |
| **Theorem C · Integral forms are long** | Global family height, trace transfer, Galois attachment, and fit-family lower bound (`Data.integral_forms_long`) | [PDF](paper/Theorem_C.pdf) | [Source](paper/Theorem_C.tex) |
| **Lecture notes** | Compact seminar handout summarizing the main argument | [PDF](teaching/lecture_notes.pdf) | [Source](teaching/lecture_notes.tex) |

Additional detailed derivations and technical lemmas are organized in [`research/`](research/), [`mathematical_ideas/`](mathematical_ideas/), and [`seminar/`](seminar/), with full citations in [`paper/references.bib`](paper/references.bib).

### 3. Source-Level Examination
- **Frozen Formal Source Baseline:** [`SOURCE_BASELINE.md`](SOURCE_BASELINE.md) (upstream commit `72fead102f663d5c7a407964a13dc0cf9d977207`, Lean `v4.35.0`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`)
- **Declaration-Level Proof Mapping:** [`verification/proof_mapping.csv`](verification/proof_mapping.csv) (93 mapped declarations)

### 4. Verification Boundaries and Scientific Provenance
- **Current Status Summary:** [`RESEARCH_STATUS.md`](RESEARCH_STATUS.md)
- **Governing Source-Fidelity Assessment:** [`verification/SOURCE_FIDELITY_COMPLETION_REPORT.md`](verification/SOURCE_FIDELITY_COMPLETION_REPORT.md)
- **Mathematical Corrections and Repairs:** [`verification/FINAL_ADJUDICATION_AND_REPAIR.md`](verification/FINAL_ADJUDICATION_AND_REPAIR.md) and [`verification/CROSS_MODEL_AUDIT_COMPARISON.md`](verification/CROSS_MODEL_AUDIT_COMPARISON.md)
- **Erratum (`v0.1.2`):** [`ERRATUM.md`](ERRATUM.md)
- **Release Manifest & Checksums:** [`RELEASE_MANIFEST.md`](RELEASE_MANIFEST.md) and [`RELEASE_SHA256.txt`](RELEASE_SHA256.txt)

---

## Verification Boundaries

The governing assessment ([`verification/SOURCE_FIDELITY_COMPLETION_REPORT.md`](verification/SOURCE_FIDELITY_COMPLETION_REPORT.md)) evaluates reconstruction sufficiency separately from independent AI verification coverage:

- **Substantive repairs incorporated:** corrected polar-window removability condition, crystalline letter-root compatibility and branch inequalities, combined-character normalization for Galois attachment, spherical attachment through discrete (including residual) constituents, archimedean compressed Gram estimate using the conjugated embedding $c\sigma c$, finite-place height normalization, and checked admissible-data and analytic endgame arguments.
- **Interfaces with undetermined completeness:** full short-forms estimates, full enough-forms second-moment estimates, exact real inner-form trace comparison, crude-row height construction, complementary theta exchange and volume factorization, sharp single-lift height estimate, labelled ramified Galois compatibility, and parts of the integral fit-family construction.
- **Conditional endgame:** the conventional derivations of the five RH and Dirichlet-GRH exports remain conditional on their required quantitative inputs.

Upstream reports machine verification of the compact formal proof. This project verified the frozen source identity at commit `72fead102f663d5c7a407964a13dc0cf9d977207`, but **did not independently reproduce a full local Lean build** and **has not undergone human mathematical peer review**. This release makes no claim of independent discovery of GRH or unconditional certification of the conventional proof.

---

## Building the Manuscripts

To rebuild the four primary PDFs from a checkout with TeX, BibTeX, and Latexmk installed:

```sh
cd paper
latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex Theorem_A.tex Theorem_B.tex Theorem_C.tex
```

To rebuild the lecture notes:

```sh
cd teaching
latexmk -pdf -interaction=nonstopmode -halt-on-error lecture_notes.tex
```

---

## Attribution and Licensing

- **Original formal proof:** Levent Alpöge, with Claude ([original proof announcement](https://alpo.ge/remark.pdf)).
- **Compact formalization:** Luke Sernau, colleagues at Anthropic, and Claude. The upstream source is Copyright 2026 Anthropic, PBC, under the Apache License, Version 2.0 ([frozen compact source](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact) · [`NOTICE`](NOTICE)).
- **Conventional reconstruction:** Coordinated under the `MingqiZhang0/grh-compact-reconstruction` repository with substantial AI assistance from Gemini and Codex. Reused external mathematical arguments retain attribution in the manuscript, bibliography, and supporting notes (including José Brox's reconstruction notes and the Harris–Labesse, Guerberoff, and Chenevier–Harris references documented in [`verification/SOURCE_FIDELITY_COMPLETION_REPORT.md`](verification/SOURCE_FIDELITY_COMPLETION_REPORT.md)).

This repository contains reconstruction materials only; the upstream Lean source and Mathlib build artifacts are distributed separately. No separate license has been selected for the newly authored reconstruction documents.
