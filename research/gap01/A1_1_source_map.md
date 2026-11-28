# GAP-1 (A1.1) — Source Map

Baseline commit: `72fead102f663d5c7a407964a13dc0cf9d977207` (`grh-lean/grh-compact/src/`).

| Declaration | File | Lines | Role in A1.1 |
|---|---|---|---|
| `exists_norm_eq_inv_pow_bounds` | `New/Curve/FormalParameter.lean` | 59–66 | Arithmetic valuation bound for Block F |
| `norm_coeff_le_of_deriv` | `New/Curve/FormalParameter.lean` | 72–95 | Out of scope (GAP-1 (A1.2), Line 217) |
| `coeff_subst_tangent` | `New/Curve/FormalParameter.lean` | 119–123 | First-order Taylor substitution identity for Block D |
| `CMLattice.exists_formal_parameter` | `New/Curve/FormalParameter.lean` | 132–248 | Target theorem (foundational part: Lines 132–135, 141–211) |
| `primeNorm`, `nonsplitWeight`, `chiK_cases` | `Lib/General/NumberTheory/QuadFieldSplitting.lean` | 63–71 | Prime classification & weight definitions (Block A) |
| `valRingCp`, `seriesToCp` | `Lib/CM/Sigma/PadicSeriesDefs.lean` | 121–128 | Valuation ring $\mathcal{O}_p$ and $\mathcal{O}_p[[X]] \hookrightarrow \mathbb{C}_p[[X]]$ |
| `congruencePart`, `congruencePart_eq_sum` | `Lib/CM/LocalHeight/IsogenyIntegrality.lean` | 122–129 | Roots-of-unity projection operator (Block B) |
| `normPairClosure`, `sqrt_neg_mem_quadInt`, `mem_normPairClosure_of_pow_eq`, `CMLattice.exists_log_theta` | `Lib/CM/KroneckerLimit/LogTheta.lean` | 97–178 | CM rescaling integrality (Blocks B, D) |
| `norm_lt_one_of_eq_mul_add_mul` | `Lib/CM/LocalHeight/IntegralParameter.lean` | 139–141 | Ultrametric helper (Block D) |
| `IsSeriesGenerator` + `.exists_subst_inverse`, `.of_mem`, `.smul_mem`, `.exists_mul_eq_one`, `.rescale_mem` | `Lib/CM/LocalHeight/IntegralParameter.lean` | 222–278 | Formal series generator algebra (Blocks B, C, D, G) |
| `CMLattice.phiSeriesRing`, `.isSeriesGenerator_translatedWpDeriv`, `.deriv_mem_phiSeriesRing` | `Lib/CM/LocalHeight/IntegralParameter.lean` | 284–306 | Subring $\mathcal{O}_p[[\varphi]]$ and $d/dX$-stability (Blocks B, D) |
| `CMLattice.one_le_norm_coeff_translatedWp_nonsplit` | `Lib/CM/FormalGroup/FormalHeight.lean` | 135–161 | Split-case unit/nonsplit contradiction (Blocks D, E) |
| `CMLattice.exists_unit_coeff_degree_le` | `Lib/CM/FormalGroup/FormalHeight.lean` | 172–204 | Nonsplit-case unit coefficient existence (Block E) |
| `IsAIC.exists_pow_eq` | `Lib/General/Algebra/AdicRingHomExt.lean` | 38 | Existence of $m$-th roots in $\mathbb{C}_p$ (Block E) |
