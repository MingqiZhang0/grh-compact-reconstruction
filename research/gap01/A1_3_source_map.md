# GAP-1 (A1.3) — Source Map (`A1_3_source_map.md`)

**Baseline Commit**: `72fead102f663d5c7a407964a13dc0cf9d977207` (`grh-compact/` only)

| Mathematical Object / Proof Block | Lean Declaration | File & Exact Line Range | Status |
|---|---|---|---|
| Definition of null-cone integrality (Block A) | `IsIntegralOnNullCone` | `src/New/Curve/FormalParameter.lean`, L101–105 | `EXACT_STATEMENT_RECOVERED` |
| Prime-agnostic jet integrality (Block G.2) | `CMLattice.jet_theta_prod_integral` | `src/New/Curve/FormalParameter.lean`, L27–55 | `RECONSTRUCTED_WITH_SOURCE_LEMMAS` |
| Definition of multivariable theta products (Block B.1) | `Parameters.thetaProducts` | `src/New/Curve/ThetaProducts.lean`, L48–51 | `EXACT_STATEMENT_RECOVERED` |
| Tight frame definition (Block B.1) | `IsTightFrame` | `src/Lib/Weil/Construction/ConjugateJetDefs.lean`, L17–22 | `EXACT_STATEMENT_RECOVERED` |
| Telescoping identity in char $p$ (Block D.2) | `eq_sum_pow_of_sub_pow_eq` | `src/Lib/CM/LocalHeight/IsogenyIntegrality.lean`, L131–133 | `MATHEMATICALLY_RECONSTRUCTED` |
| Char-$p$ cancellation of $\sum t_i^{p+1}, \sum t_i^{p+p^e}$ (Block D.2) | `sum_pow_eq_zero_of_null` | `src/New/Curve/ThetaProducts.lean`, L19–25 | `MATHEMATICALLY_RECONSTRUCTED` |
| Inert derivative support lemma (Block G.1) | `coeff_sum_frob_ne_zero_iff` | `src/New/Curve/ThetaProducts.lean`, L30–39 | `MATHEMATICALLY_RECONSTRUCTED` |
| Tight-frame row Frobenius pairings (Block D.1) | `Parameters.exists_frame_rows_frob` | `src/New/Curve/ThetaProducts.lean`, L57–77 | `RECONSTRUCTED_WITH_SOURCE_LEMMAS` |
| Main null-cone integrality & inert normal form (Blocks B, C, E, F, G.1) | `Parameters.thetaProducts_normal_form` | `src/New/Curve/ThetaProducts.lean`, L86–143 | `RECONSTRUCTED_WITH_SOURCE_LEMMAS` |
| — Setup & multivariable factorization | `thetaProducts_normal_form` | `src/New/Curve/ThetaProducts.lean`, L93–107 | `RECONSTRUCTED_WITH_SOURCE_LEMMAS` |
| — Nonreduced quotient $Q = \mathcal{O}_p[[\tau]]/\mathfrak{a}_{m,\pi}$ & cancellation | `thetaProducts_normal_form` | `src/New/Curve/ThetaProducts.lean`, L108–127 | `MATHEMATICALLY_RECONSTRUCTED` |
| — Formal exponential integrality via Legendre bound | `thetaProducts_normal_form` | `src/New/Curve/ThetaProducts.lean`, L128–135 | `MATHEMATICALLY_RECONSTRUCTED` |
| — Inert-case sharp derivative characterization | `thetaProducts_normal_form` | `src/New/Curve/ThetaProducts.lean`, L136–143 | `MATHEMATICALLY_RECONSTRUCTED` |
| Legendre factorial valuation bounds (Block F.1) | `padicValNat_factorial_mem_Icc`, `rpow_le_norm_factorial` | `src/Lib/CM/LocalHeight/IntegralParameter.lean`, L51–59 | `MATHEMATICALLY_RECONSTRUCTED` |
| Formal exponential product identity (Block B.2) | `expSubst_add`, `expSubst_sum` | `src/Lib/CM/LocalHeight/IntegralParameter.lean`, L37–44 | `MATHEMATICALLY_RECONSTRUCTED` |
| Non-split primes satisfy $p \nmid N_1$ and $p \ge 13$ | `Parameters.chiK_eq_one_of_dvd`, `thirteen_le_of_chiK_ne_one` | `src/New/Data/Different.lean`, L55–61 | `MATHEMATICALLY_RECONSTRUCTED` |
| Cyclotomic Frobenius criterion in char $p$ | `Parameters.frob_ext` | `src/New/Data/WeilDataOfE.lean`, L46–56 | `SOURCE_SUPPORTED_LEMMA` |
| Adelic integrality $N_1 \alpha \in \widehat{\mathcal{O}}_E$ | `Parameters.N₁_mul_α_mem` | `src/New/Data/WeilDataOfE.lean`, L219 | `SOURCE_SUPPORTED_LEMMA` |
| Downstream call site (Schur-jet valuation, A1.5) | `norm_schurJet_le` | `src/New/Curve/JetDivisibility.lean`, L65–111; `src/New/Columns/LocalStatement.lean`, L122–130 | Interface verified only (A1.5 excluded) |
| Downstream call site (Katz sharpness) | `exists_hasLargeSplit_of_pairs` | `src/New/Curve/DepthPairs.lean`, L101–125 | Interface verified only |
| Downstream call site (`jet_theta_prod_integral`) | `norm_jet_jetSeries_le_one` | `src/New/Curve/ConjugatesOfJets.lean`, L89–96 | Interface verified only |
