# Release Manifest — GRH-Compact v0.1.2

**v0.1.2 · Arithmetic Erratum · 2026-11-28**

This release publishes a narrowly scoped arithmetic erratum to `v0.1.1` (commit `9868f105aef5beedef1a8b3df788238b17e39b4e`), correcting the prime factorization of $18480$ ($2^4 \cdot 3 \cdot 5 \cdot 7 \cdot 11$) and deriving the universally valid congruence $d \equiv 7 \pmod 8$ directly from $16 \mid N_0$. See [`ERRATUM.md`](ERRATUM.md) for the exact scope and affected locations. **It introduces no new mathematical proof results and does not alter the verification boundaries.**

## Frozen Upstream Source

- **Repository and scope:** [lsernau/grh-lean, compact edition](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact)
- **Commit:** `72fead102f663d5c7a407964a13dc0cf9d977207`
- **Lean Toolchain:** `leanprover/lean4:v4.35.0`
- **Mathlib Revision:** `56a005855ea17e0b0958f73ec801ae140b0a1679`
- **Provenance and attribution:** [`SOURCE_BASELINE.md`](SOURCE_BASELINE.md) and [`NOTICE`](NOTICE)

## Deliverables

| Item | Files |
|---|---|
| Main manuscript | [PDF](paper/main.pdf) (67 pages), [LaTeX](paper/main.tex), [chapters](paper/chapters/), [appendices](paper/appendices/), [bibliography](paper/references.bib) |
| Theorem A · `Data.short_forms` | [PDF](paper/Theorem_A.pdf) (24 pages), [LaTeX](paper/Theorem_A.tex) |
| Theorem B · `Data.enough_forms` | [PDF](paper/Theorem_B.pdf) (26 pages), [LaTeX](paper/Theorem_B.tex) |
| Theorem C · `Data.integral_forms_long` | [PDF](paper/Theorem_C.pdf) (24 pages), [LaTeX](paper/Theorem_C.tex) |
| Supporting conventional arguments | [Research notes](research/), [mathematical overview](mathematical_ideas/), [seminar materials](seminar/), [lecture notes PDF](teaching/lecture_notes.pdf) (3 pages) and [LaTeX](teaching/lecture_notes.tex) |
| Current status and source traceability | [Research status](RESEARCH_STATUS.md), [Chinese guide](CHINESE_RESEARCH_GUIDE.md), [proof mapping](verification/proof_mapping.csv), [source-fidelity report](verification/SOURCE_FIDELITY_COMPLETION_REPORT.md), [adjudication & repairs](verification/FINAL_ADJUDICATION_AND_REPAIR.md), [cross-model comparison](verification/CROSS_MODEL_AUDIT_COMPARISON.md) |

[`RELEASE_SHA256.txt`](RELEASE_SHA256.txt) covers the five rebuilt PDFs and their LaTeX inputs. Text files are hashed after normalizing line endings to LF; PDFs are hashed byte for byte.

## Verification Boundaries (Outcome C)

Upstream reports machine verification of the compact formal proof. Local Git inspection confirmed the frozen checkout identity and a clean compact source tree. This release includes a conventional reconstruction and recorded independent AI review with limited coverage. **A full local Lean build was not independently reproduced, and no human expert peer review is recorded.**

Under [`verification/SOURCE_FIDELITY_COMPLETION_REPORT.md`](verification/SOURCE_FIDELITY_COMPLETION_REPORT.md), mathematical completeness remains undetermined at specified interfaces across Theorems A–C, inner-form transfer, labelled ramified compatibility, and fit-family arithmetic. The five RH and Dirichlet-GRH deductions in the reconstruction remain conditional on the quantitative input theorems. This release makes no claim of independent discovery or unconditional conventional certification.

## Rebuild Results

The two affected PDFs (`paper/main.pdf` and `paper/Theorem_A.pdf`) were rebuilt cleanly from their corrected LaTeX sources using `pdflatex` + `bibtex` (exit code `0`, temporary build files removed). The three unaffected PDFs (`paper/Theorem_B.pdf`, `paper/Theorem_C.pdf`, and `teaching/lecture_notes.pdf`) are preserved byte-for-byte from `v0.1.1`:

- `paper/main.pdf`: 67 pages (rebuilt for `v0.1.2`)
- `paper/Theorem_A.pdf`: 24 pages (rebuilt for `v0.1.2`)
- `paper/Theorem_B.pdf`: 26 pages (unchanged from `v0.1.1`)
- `paper/Theorem_C.pdf`: 24 pages (unchanged from `v0.1.1`)
- `teaching/lecture_notes.pdf`: 3 pages (unchanged from `v0.1.1`)

These checks establish correspondence between the release LaTeX sources and PDFs; compilation is not mathematical proof certification.
