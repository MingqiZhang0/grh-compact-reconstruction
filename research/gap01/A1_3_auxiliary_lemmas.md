# GAP-1 (A1.3) — Auxiliary Lemma Register (`A1_3_auxiliary_lemmas.md`)

**Baseline Commit**: `72fead102f663d5c7a407964a13dc0cf9d977207` (`grh-compact/` only)

This register records all auxiliary lemmas invoked by the A1.3 declarations (`IsIntegralOnNullCone`, `Parameters.thetaProducts_normal_form`, `CMLattice.jet_theta_prod_integral`), updated after Pass 2 Priority 1 & Priority 2 reconstruction.

---

## Priority 1 — Core A1.3 Mechanism (Pass 2 Reconstructed)

| Declaration | Source Location | Role in A1.3 | Status |
|---|---|---|---|
| `sum_pow_eq_zero_of_null` | `src/New/Curve/ThetaProducts.lean`, L19–25 | Characteristic-$p$ cancellation of $\sum t_i^{p+1}$ and $\sum t_i^{p+p^e}$ via diagonal induction | `MATHEMATICALLY_RECONSTRUCTED` (`A1_3_parent_proof.md`, Lemma 4.2) |
| `coeff_sum_frob_ne_zero_iff` | `src/New/Curve/ThetaProducts.lean`, L30–39 | Exact support of $\sum_i r_{x, i} t_i^p$ in char $p$ | `MATHEMATICALLY_RECONSTRUCTED` (`A1_3_parent_proof.md`, Lemma 4.3) |
| `Parameters.exists_frame_rows_frob` | `src/New/Curve/ThetaProducts.lean`, L57–77 | Tight-frame row Frobenius pairings mod $v_p \ge (1-\chi_K(p))/2$ | `RECONSTRUCTED_WITH_SOURCE_LEMMAS` (`A1_3_parent_proof.md`, Lemma 4.4; depends on `frob_ext`, `N₁_mul_α_mem`) |
| `eq_sum_pow_of_sub_pow_eq` | `src/Lib/CM/LocalHeight/IsogenyIntegrality.lean`, L131–133 | Telescoping identity $s = \sum_{l < B} x^{p^{el}} + s^{p^{eB}}$ in char $p$ | `MATHEMATICALLY_RECONSTRUCTED` (`A1_3_parent_proof.md`, Lemma 4.1) |
| `padicValNat_factorial_mem_Icc`, `rpow_le_norm_factorial` | `src/Lib/CM/LocalHeight/IntegralParameter.lean`, L51–59 | Legendre bound $p^{-n/(p-1)} \le |n!|_p$ | `MATHEMATICALLY_RECONSTRUCTED` (`A1_3_parent_proof.md`, Lemma 4.5) |

## Priority 2 — Supporting Algebraic / Arithmetic Lemmas

| Declaration | Source Location | Role in A1.3 | Status |
|---|---|---|---|
| `expSubst_add`, `expSubst_sum` | `src/Lib/CM/LocalHeight/IntegralParameter.lean`, L37–44 | $\exp(\sum a_i) = \prod \exp(a_i)$ for zero-constant-term series | `MATHEMATICALLY_RECONSTRUCTED` (`A1_3_parent_proof.md`, Lemma 4.6) |
| `Parameters.chiK_eq_one_of_dvd`, `thirteen_le_of_chiK_ne_one` | `src/New/Data/Different.lean`, L55–61 | $\chi_K(p) \neq 1 \implies p \nmid N_1$ and $p \ge 13$ (every $p \mid N_1$ divides $(d+1)/4$, hence splits in $K$) | `MATHEMATICALLY_RECONSTRUCTED` (also verified in Chapter 4, Lemma 4.2) |
| `Parameters.frob_ext` | `src/New/Data/WeilDataOfE.lean`, L46–56 | For $p \nmid N_1$ and $\varphi : \mathcal{O}_E \to R$ ($\operatorname{char} R = p$), $\varphi(\sigma_v x) = \varphi(c x)^{p^n}$ iff it holds on $\zeta_{N_1}$ and $\sqrt{-d}$ | `SOURCE_SUPPORTED_LEMMA` (proof present in `WeilDataOfE.lean`, L48–56) |
| `Parameters.N₁_mul_α_mem` | `src/New/Data/WeilDataOfE.lean`, L219 | $N_1 \alpha \in \widehat{\mathcal{O}}_E$ | `SOURCE_SUPPORTED_LEMMA` (proof present in `WeilDataOfE.lean`, L219) |

## Priority 3 — Inherited A1.1 / A1.2 and Deep CM Background (Level 4 Deferred)

| Declaration | Source Location | Role in A1.3 | Status |
|---|---|---|---|
| `CMLattice.exists_formal_parameter` | `src/New/Curve/FormalParameter.lean`, L132–248 | Inherited A1.1 + A1.2 three-term normal form | `RECONSTRUCTED_WITH_SOURCE_LEMMAS` (Level 3 in A1.1/A1.2) |
| `CMLattice.exists_log_theta`, `deriv_mem_phiSeriesRing`, `isSeriesGenerator_translatedWpDeriv`, `taylorVia_translatedWp_mem_phiSeriesRing`, `norm_le_one_of_isogeny`, `rescale_translate_eq_theta_pow_mul` | `src/Lib/CM/...` | Used in `CMLattice.jet_theta_prod_integral` | `SOURCE_SUPPORTED_LEMMA` (inherited from A1.1/A1.2) |
