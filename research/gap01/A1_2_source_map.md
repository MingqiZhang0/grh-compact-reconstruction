# GAP-1 (A1.2) — Source Map

Baseline commit: `72fead102f663d5c7a407964a13dc0cf9d977207` (`grh-lean/grh-compact/src/`).

| Declaration | File | Lines | Role in A1.2 | Status |
|---|---|---|---|---|
| `exists_norm_eq_inv_pow_bounds` | `New/Curve/FormalParameter.lean` | 59–66 | Valuation & congruence bounds for $v_p(p+1+QI)$ and $v_p(i+1)$ in Block C | `MATHEMATICALLY_RECONSTRUCTED` (A1.1) |
| `norm_coeff_le_of_deriv` | `New/Curve/FormalParameter.lean` | 72–95 | Uniform coefficient bound isolating $p+1$ and $p+p^e$ modulo $\varpi^Q$ (Block C) | `MATHEMATICALLY_RECONSTRUCTED` (A1.2) |
| `CMLattice.exists_formal_parameter` (statement, nonsplit conjunct) | `New/Curve/FormalParameter.lean` | 136–140 | Exact target statement for $\chi_K(p) \neq 1, p \ge 13$ | Verified |
| `CMLattice.exists_formal_parameter` (proof, nonsplit conjunct) | `New/Curve/FormalParameter.lean` | 212–248 | Parent proof: Blocks A–G (case reduction, $L_1$, $\psi$, $u_0/u_1$, $\kappa$, $N$, $V$) | `RECONSTRUCTED_WITH_SOURCE_LEMMAS` |
| `congruencePart_eq_sum` | `Lib/CM/LocalHeight/IsogenyIntegrality.lean` | 125–129 | Commuting `congruencePart` with $Z$ (Block D) and averaging $\theta^m$ (Block G) | `MATHEMATICALLY_RECONSTRUCTED` (A1.1) |
| `CMLattice.rescale_translate_eq_theta_pow_mul` | `Lib/CM/LocalHeight/IsogenyIntegrality.lean` | 140–145 | $\operatorname{rescale}_{nm}(\theta_y) = \theta^{(nm)^2} u$ with $u \in C.\mathrm{phiSeriesRing}$ (Block G) | `SOURCE_SUPPORTED_LEMMA` |
| `CMLattice.exists_log_theta` | `Lib/CM/KroneckerLimit/LogTheta.lean` | 144–178 | $L'' = L_2 + \xi$, $|\iota_p(i\sqrt{d}) L_2|_p \le 1$, $\theta = \exp(-L)$, and part (2) on `normPairClosure` (Blocks A, B, E, G) | `SOURCE_SUPPORTED_LEMMA` |
| `CMLattice.taylorVia_translatedWp_mem_phiSeriesRing` | `Lib/CM/LocalHeight/IntegralParameter.lean` | 293–298 | $\xi \in C.\mathrm{phiSeriesRing} \implies (L_1'(Z))' \in \mathcal{O}_p[[X]]$ (Block B) | `SOURCE_SUPPORTED_LEMMA` |
| `CMLattice.one_le_norm_coeff_translatedWp_nonsplit` | `Lib/CM/FormalGroup/FormalHeight.lean` | 135–161 | Proves $1 \le |[X^{p-1}]\xi|_p = |u_1|_p$ in inert case $e = 2$ (Block E) | `RECONSTRUCTED_WITH_SOURCE_LEMMAS` (A1.1 Pass 2) |
| `thetaProducts_normal_form` (downstream A1.3 consumer) | `New/Curve/ThetaProducts.lean` | 86–135 | Consumes `exists_formal_parameter` to prove `IsIntegralOnNullCone` and inert Katz sharpness | Out of scope (A1.3 interface) |
