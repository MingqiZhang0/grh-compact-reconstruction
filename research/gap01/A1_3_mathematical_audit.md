# GAP-1 (A1.3) — Mathematical Audit (`A1_3_mathematical_audit.md`)

**Date**: 2026-11-27  
**Baseline Commit**: `72fead102f663d5c7a407964a13dc0cf9d977207` (`grh-compact/` only)  
**Scope Audited**: `research/gap01/A1_3_parent_proof.md`, `research/gap01/null_cone_integrality.md`, `research/gap01/A1_3_auxiliary_lemmas.md`, and `research/gap01/A1_3_source_map.md` against `src/New/Curve/FormalParameter.lean` (L27–55, L101–105) and `src/New/Curve/ThetaProducts.lean` (L19–143).

---

## 19.1 Definitions and Quantifiers Audit

| Item | Verification Against Lean Source | Verdict |
|---|---|---|
| `IsIntegralOnNullCone` quantifiers | `∀ {τ} (Z : Φ × c → MvPowerSeries τ (valRingCp p))`, `∀ x, (Z x).constantCoeff = 0`, `∀ {Q : Type} [CommRing Q] [CharP Q p] (φ : _ →+* Q), φ (.C θ) = 0 → ∀ j ∈ S, φ (∑ x, Z x ^ p ^ j * Z (pr j x.1, x.2)) = 0`, `∀ ⦃m⦄, m.degree ≤ B → ‖(Θ.subst fun x ↦ ϖ • seriesToCp (Z x)).coeff m‖ ≤ 1`. Arbitrary `τ` (not necessarily finite); arbitrary `pr : ℕ → Φ → Φ` (not required to be a permutation). | **PASS** |
| `Parameters.thetaProducts` quantifiers | `∃ J [Fintype J] (w : J → P.E s) M n b (y : J × c → ℂ)` with `IsTightFrame w 1 M`, `p.Coprime M ∧ p.Coprime n`, `‖ιₚ b‖ = r`, `∀ i, n * δ * y i ∈ P.cmCurve.Λ`. Product over `i : J × c` with linear form supported only on column `k = i.2`. | **PASS** |
| `thetaProducts_normal_form` quantifier order | `∃ ϖ π` **outside** `∀ {I} [Fintype I], ∀ r ≤ 1, ∀ Θ ∈ P.thetaProducts s 1 r I`, so $\varpi, \pi$ are uniform over all $I, r \le 1, \Theta$. Within Conjunct 1, `∀ B` is universal with $S_B = \{j \le \lfloor \log_p B \rfloor \mid \mathrm{Odd}(j) \lor p = d\}$ and $\mathrm{pr}_j(v) = \mathrm{placeOfInt}_s(-p^j) \cdot v$. Within Conjunct 2, `κ, Ψ, V` depend on $\Theta$ (via $n, J, w, b, y$). | **PASS** |
| `CMLattice.jet_theta_prod_integral` quantifiers | Valid for **all** primes $p$ (no $\chi_K(p) \neq 1$ or $p \ge 13$ restriction), $0 \neq \delta \in \mathcal{O}_K$, $\delta y_i \in C.\Lambda$, $\|(\iota_p(\bar\delta))^{-1} c_{i,x}/d\|_p \le 1$, any $Q \in (\iota_p^{-1}\mathcal{O}_p)[\sigma]$. | **PASS** |

---

## 19.2 Residue-Ring Audit

1. **Quotient ring in `thetaProducts_normal_form` (L109–118)**:
   - Ideal: $\mathfrak{a}_{m, \pi} = \{F \in \mathcal{O}_p[[\tau]] \mid \forall d \le m,\; |\operatorname{coeff}_d(F)|_p \le |\pi|_p\}$ (`MvPowerSeries.LinearTopology.basis`).
   - Ideal closure verified: for $F \in \mathfrak{a}_{m,\pi}$, $G \in \mathcal{O}_p[[\tau]]$, and $d \le m$, every $d_1 \le d \le m$ satisfies $|F_{d_1} G_{d-d_1}|_p \le |\pi|_p \cdot 1 = |\pi|_p$, so $(FG)_d$ has norm $\le |\pi|_p$ by the ultrametric inequality.
   - Characteristic $p$ verified: $|p|_p = p^{-1} \le |\pi|_p$ (from A1.1) implies $C(p) \in \mathfrak{a}_{m,\pi}$; combined with `nontriviality` of $Q$, `CharP.of_eq_zero` gives $\operatorname{char}(Q) = p$.
   - Nonreducedness preserved: $Q$ is **not** reduced (neither in constants nor in power-series variables); nilpotent elements are explicitly permitted and actively exploited via `t0` ($\varphi(f)^{p^n} = 0$ for $n \ge \lfloor \log_p B \rfloor + 1$ whenever $f(0) = 0$).
2. **Residue field in Conjunct 2 (L137–143)**:
   - Uses $k_p = \mathcal{O}_p / \mathfrak{m}_p$ (`residue (valRingCp p)`), which IS a field of characteristic $p$.
   - Since $|\pi|_p < 1$, every $x \in \mathcal{O}_p$ with $|x|_p \le |\pi|_p$ is a non-unit, hence maps to $0$ in $k_p$.
   - Distinct from $Q$ in Conjunct 1: no confusion between $Q$ and $k_p$ occurs anywhere in the reconstruction.

**Verdict**: **PASS**.

---

## 19.3 Arithmetic Audit

1. **Condition $p \ge 13$**: Deduced from $\chi_K(p) \neq 1$ via `Parameters.thirteen_le_of_chiK_ne_one` (`Different.lean`, L60–61), since every prime dividing $N_1$ splits in $K$ and $2, 3, 5, 7, 11 \mid N_0 \mid N_1$.
2. **Ramified case ($p = d$, $\chi_K(p) = 0$, $e = 1$)**:
   - $|\pi|_p = p^{-1/2}$, $|\kappa|_p = p^{1/2 - 1/(p-1)}$, $|\kappa \pi|_p = p^{-1/(p-1)}$.
   - In `exists_frame_rows_frob`, $|\iota_p(\sqrt{-d})|_p = p^{-1/2} = |\pi|_p$, so $g(f_v(\sqrt{-d})) = 0$ kills the $\sqrt{-d}$ condition in `frob_ext` for **all** $j \ge 0$ (both even and odd).
   - $S_B = \{0, 1, \dots, \lfloor \log_p B \rfloor\}$ includes $j = 0$, which kills $\sum L_i^2 = \sum L_i^{p^0} L_i = 0$ directly.
3. **Inert case ($\chi_K(p) = -1$, $e = 2$)**:
   - $|\pi|_p = p^{-1}$, $|\kappa|_p = p^{1 - 1/(p-1)}$, $|\kappa \pi|_p = p^{-1/(p-1)}$.
   - Inherited from A1.2: $u_0 = 0$ and $|u_1|_p = 1$.
   - In `exists_frame_rows_frob`, $(-1)^j(-1) = 1$ holds for **odd** $j$.
   - $S_B = \{j \le \lfloor \log_p B \rfloor \mid \mathrm{Odd}(j)\}$ excludes $j = 0$; $u_0 = 0$ kills the $X^2$ term without needing $j = 0$.
   - In Conjunct 2, $r = 1$ gives $|\beta|_p = |N|_p \cdot r = 1$, $\gcd(p, M) = 1$ gives $\mathrm{res}(M) \neq 0$, and $|u_1|_p = 1$ gives $\mathrm{res}(u_1) \neq 0$ in $k_p$.
4. **Unit condition $p \nmid N_1$**: Deduced from $\chi_K(p) \neq 1$ via `chiK_eq_one_of_dvd`, ensuring $N_1 \in \mathcal{O}_p^\times$ and $-p^j$ is a unit mod $N_1$ (so $\mathrm{placeOfInt}_s(-p^j) \in \Phi$ is genuinely the cyclotomic class of $-p^j$).

**Verdict**: **PASS**.

---

## 19.4 Formal-Series Audit

1. **Constant terms**: $S(0) = 0$, $\psi_{\mathcal{O}}(0) = 0$, $\Psi(0) = 0$, $c_i(S)(0) = 0$, $Z_x(0) = 0$, $\sigma(\Psi)(0) = 0$, $\sigma(c_i(S))(0) = 0$ — all verified before every substitution (`HasSubst`) and every `expSubst_sum` / `PowerSeries.coeff_subst` call.
2. **Rescaling and substitution**: $\operatorname{rescale}_\varpi(\Theta)$ absorbs $\varpi$ into $\ell_i$, then A1.2 yields $\operatorname{rescale}_N(\exp(\kappa \psi) v_i)$, then $\operatorname{rescale}_N$ absorbs $N$ into $\ell_i$ giving $N \ell_i = \sum_v z_{v, j} X_{v, k}$ with $z_{v, j} \in \mathcal{O}_p$ (using $|N|_p = 1$ and $r \le 1$).
3. **Integral factors**: $V = \prod_i c_i(v_i) \in \mathcal{O}_p[[\Phi \times I]]$ and $\sigma(V) \in \mathcal{O}_p[[\tau]]$ remain integral under substitution by $Z_x \in \mathcal{O}_p[[\tau]]$.
4. **Degree and truncation**: `hT` holds for all $d \le m$ (componentwise), where $|m| \le B$. Every $k$-fold Cauchy product index $\ell(j)$ satisfies $\ell(j) \le d \le m$, so `hT` applies to every factor. No global (untruncated) integrality of $\Theta(\varpi Z)$ is falsely claimed.
5. **Formal vs. analytic exponential**: Explicitly distinguished; no analytic convergence at $v_p(\kappa\pi) = 1/(p-1)$ is claimed.

**Verdict**: **PASS**.

---

## 19.5 Cancellation Audit

Every term of $\psi_{\mathcal{O}} = u_0 X^2 + u_1 S^{p+1} + u_2 S^{p+p^e} + \pi R$ is accounted for in $\varphi(\sigma(\Psi))$:

| Term in $\psi_{\mathcal{O}}$ | Contribution to $\varphi(\sigma(\Psi))$ | Controlling Mechanism |
|---|---|---|
| $u_0 X^2$ | $g(u_0) \sum_i L_i^2$ | **Ramified ($p = d$)**: killed by $j = 0 \in S_B$ via $\sum_i L_i^{p^0} L_i = 0$. **Inert ($e = 2$)**: killed by $u_0 = 0$ (from A1.2). |
| $u_1 S^{p+1}$ | $g(u_1) \sum_i t_i^{p+1}$ | Killed by `sum_pow_eq_zero_of_null` using $S_B$ (for $j \le \lfloor \log_p B \rfloor$) and nilpotence `t0` (for $j > \lfloor \log_p B \rfloor$). |
| $u_2 S^{p+p^e}$ | $g(u_2) \sum_i t_i^{p+p^e}$ | Killed by `sum_pow_eq_zero_of_null` using $S_B$ and nilpotence `t0` (note: in Conjunct 2, $\partial_x(\overline{S}^{p+p^2}) = 0$ in char $p$). |
| $\pi R$ | $g(\pi) \varphi(\sigma(\sum_i c_i(R)))$ | Killed by `K0` since $|\pi|_p \le |\pi|_p \implies \varphi(C(\pi)) = 0$. |

No exceptional term is silently discarded. **Verdict**: **PASS**.

---

## 19.6 Dependency Audit

- **Completely reconstructed (self-contained conventional proofs in A1.3)**:
  - `eq_sum_pow_of_sub_pow_eq`, `sum_pow_eq_zero_of_null`, `coeff_sum_frob_ne_zero_iff`, `padicValNat_factorial_mem_Icc`, `rpow_le_norm_factorial`, `expSubst_add`, `expSubst_sum`, `Parameters.chiK_eq_one_of_dvd`, `Parameters.thirteen_le_of_chiK_ne_one`, plus the entire core cancellation, exponential-integrality, and inert-derivative-support arguments of `Parameters.thetaProducts_normal_form`.
- **Remaining source-supported dependencies (explicitly recorded, NOT claimed closed at Level 4)**:
  1. New in A1.3 (used in `Parameters.exists_frame_rows_frob`):
     - `Parameters.frob_ext` (`src/New/Data/WeilDataOfE.lean`, L46–56);
     - `Parameters.N₁_mul_α_mem` (`src/New/Data/WeilDataOfE.lean`, L219).
  2. Inherited from A1.1 / A1.2 (used in `thetaProducts_normal_form` via `CMLattice.exists_formal_parameter` and in `CMLattice.jet_theta_prod_integral`):
     - `CMLattice.exists_log_theta`, `deriv_mem_phiSeriesRing`, `isSeriesGenerator_translatedWpDeriv`, `taylorVia_translatedWp_mem_phiSeriesRing`, `norm_le_one_of_isogeny`, `rescale_translate_eq_theta_pow_mul`, and the deeper A1.1 CM background lemmas (`exists_eq_theta_pow_mul_of_norm_le`, `rescale_translatedWpDeriv_mem`, `norm_translate_le_naiveHeight_pow`, `norm_disc_eq_one`, `taylorVia_curve_eq`, `QuadField.exists_map_eq_and_map_star_eq_pow`).

**Overall Audit Verdict**: **PASS at Level 3** (`A1.3 PARENT PROOF RECONSTRUCTED WITH SOURCE-SUPPORTED LEMMAS`). Independent human peer review remains required; upstream formal verification does not independently certify our conventional exposition.
