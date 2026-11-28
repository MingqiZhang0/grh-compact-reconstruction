# GAP-1 (A1.2) — Mathematical Audit (`A1_2_mathematical_audit.md`)

**Date**: 2026-11-27  
**Scope**: `norm_coeff_le_of_deriv` (`FormalParameter.lean`, L72–95), nonsplit-prime conjunct of `CMLattice.exists_formal_parameter` (`FormalParameter.lean`, L136–140, L212–248), and combined A1.1 + A1.2 audit of `CMLattice.exists_formal_parameter`.

---

## 10.1 Statement Fidelity Audit

| Item | Lean Source (`FormalParameter.lean`, L136–140) | Reconstruction (`A1_2_parent_proof.md`) | Verdict |
|---|---|---|---|
| Nonsplit & prime hypotheses | `chiK d p ≠ 1 → 13 ≤ p →` | $\chi_K(p) \neq 1$ and $p \ge 13$ (attached ONLY to second conjunct, preserving A1.1 correction) | **PASS** |
| Existential witnesses | `∃ u₀ u₁ u₂ : valRingCp p, ∃ R ψ` | $u_0, u_1, u_2 \in \mathcal{O}_p$, $R \in \mathcal{O}_p[[X]]$, $\psi \in \mathbb{C}_p[[X]]$ | **PASS** |
| Norm of $\pi$ | `‖π.1‖ = p ^ ((chiK d p - 1) / 2 : ℝ)` | $|\pi|_p = p^{(\chi_K(p)-1)/2}$ (both $e=1 \Rightarrow p^{-1/2}$ and $e=2 \Rightarrow p^{-1}$) | **PASS** |
| Case distinction | `e = 1 ∧ p = d ∨ e = 2 ∧ u₀ = 0 ∧ ‖u₁.1‖ = 1` | Exact match; $u_0 = 0$ and $|u_1|_p = 1$ proved ONLY in $e = 2$ (inert), not over-claimed for $e = 1$ | **PASS** |
| Normal-form identity | `ψ = seriesToCp (u₀ • X^2 + u₁ • S^(p+1) + u₂ • S^(p+p^e) + π • R)` | Exact match; $X^2$ is in $X$, while $S^{p+1}, S^{p+p^e}$ are in $S$ | **PASS** |
| Constant term | `ψ.constantCoeff = 0` | $\psi(0) = 0$ | **PASS** |
| Quantifier order for $n, N, \kappa, y, V$ | `∀ n, p.Coprime n → ∃ N κ, (...) ∧ ∀ y, n*y ∈ C.Λ → ∃ V, ...` | Exact match: $(N, \kappa)$ depend on $n$ (specifically $N = (nm)^{-1}$, $\kappa = -(nm)^2 \varpi^{p+1}/p$) and are uniform over all $y$ with $ny \in C.\Lambda$; $V$ depends on $y$ | **PASS** |
| Twisted-translate identity | `rescale ϖ (taylorVia ιₚ (C.twistedTranslate 1 y C.θ)) = rescale N (expSubst (κ • ψ) * seriesToCp V)` | Exact match, including the outer `rescale N`! (Note: `ch05_cm_theta_divisibility.tex` omitted `rescale N` and the twisted translate `y` — recorded below as a manuscript precision note.) | **PASS** |

---

## 10.2 Coefficient and Valuation Audit

1. **Derivative relation in `norm_coeff_le_of_deriv`**:
   - $(p + 1 + QI)[X^{p+1+QI}]\mu = p P^I [X^{p+QI}](m') = p P^I \sum_{u+j=p+QI} ([X^u]n)([X^j]Z')$. Checked: $\mu = \frac{p}{\varpi^{p+1}}\sum_{k \equiv p+1 \pmod Q} \varpi^k ([X^k]m) X^k$, and for $k = p + 1 + QI$, $\frac{p}{\varpi^{p+1}} \varpi^{p+1+QI} = p (\varpi^Q)^I = p P^I$. **PASS**.
2. **Indices $k > 2$ and $k \equiv p+1 \pmod Q \implies k = p + 1 + QI$**:
   - Checked for $e = 1$ ($Q = p - 1$, only smaller residue is $2$) and $e = 2$ ($Q = p^2 - 1 > p + 1$). **PASS**.
3. **Bound $J \le I + 1$**:
   - $i + 1 + QJ = p + QI \implies Q(J - I) = p - (i + 1) < p$. Since $2Q \ge 2(p - 1) > p$ for $p \ge 13$, $J - I \le 1$. **PASS**.
4. **Extra $|P|_p$ factor at $J = 1$**:
   - $[X^Q]Z' = (Q+1)[X^{Q+1}]Z = p^e (-P^{-1})$, so $|[X^Q]Z'|_p^2 = p^{-2e} / p^{-e} = p^{-e} = |P|_p^2$. **PASS**.
5. **Exponent inequalities (2a) and (2b) with sign check**:
   - With $|p|_p = p^{-1}$: LHS$^2 \le p^{-(2 + eI + e\mathbf{1}_{J=1} - 2c)}$ and RHS$^2 = p^{-(2a + e\delta_I)}$. Since $p > 1$, $p^{-A} \le p^{-B} \iff A \ge B$, giving $2 + eI + e\mathbf{1}_{J=1} - 2c \ge 2a + e\delta_I \iff 2a + 2c + e\delta_I \le 2 + e(I + \mathbf{1}_{J=1})$. Sign verified!
   - $I \ge 5$: $13(2a + 2c + e) \le 65e + 4 + 4I < 26 + 13eI$ (margin $+2$ at $I = 5$ for both $e = 1$ and $e = 2$). **PASS**.
   - $I \in \{0, 1, 2, 3, 4\}$: all subcases verified explicitly, including tight equality at $(I, J) = (0, 0)$ and $(1, 1)$. **PASS**.
6. **Ramified $u_0$ bound**:
   - $u_0 = \frac{p}{\varpi^{p-1}} [X^2]L = \frac{p}{\pi} \cdot \frac{L_2}{2}$. $|2|_p = 1$, $|p/\pi|_p = p^{-1}/p^{-1/2} = p^{-1/2} = |\iota_p(i\sqrt{d})|_p$, so $|u_0|_p = |\iota_p(i\sqrt{d}) L_2|_p \le 1$. **PASS**.
7. **Inert $u_1$ unit check**:
   - $p + 1 < p^2 = m + 1 \implies [X^{p+1}](L_1(Z)) = [X^{p+1}]L_1$, $u_1 = p[X^{p+1}]L_1$, $|u_1|_p = |p(p+1)[X^{p+1}]L_1|_p = |[X^{p-1}]\xi|_p \ge 1$ via `U` (since $[X^p](Z - X) = 0$). **PASS**.
8. **Norm of $\kappa$**:
   - $|\kappa|_p = |\varpi|_p^{p+1} / |p|_p = p^{1 - e(p+1)/(2(p^e - 1))} = p^{(1 - \chi_K(p))/2 - 1/(p - 1)}$. Sign and algebra verified for both $e = 1$ and $e = 2$. **PASS**.

---

## 10.3 Formal-Series Audit

1. **Constant terms**: $Z(0) = 0$, $S(0) = 0$, $L(0) = 0$, $L_1(0) = 0$, $\psi(0) = 0$, $\operatorname{congruencePart}_m(p+1, L)(0) = 0$. Every substitution (`L_1(Z)`, `μ(S)`, `r_ser(S)`, `F(Z)`) and formal exponential (`expSubst`) has zero constant term, so all formal power series compositions and exponentials are unconditionally well-defined without analytic convergence hypotheses. **PASS**.
2. **Commutation of `congruencePart` with $Z$**: Verified via `congruencePart_eq_sum` and $Z(\zeta^i X) = \zeta^i Z(X)$. **PASS**.
3. **Cancellation of $Z$ via $S$**: Verified via $Z(\varpi S(X)) = \varpi X$ (`ZS`). **PASS**.
4. **Twisted-translate rescaling**: $\operatorname{rescale}_\varpi \circ \operatorname{rescale}_{(nm)^{-1}} \circ \operatorname{rescale}_{nm} = \operatorname{rescale}_\varpi$ and $\operatorname{rescale}_\varpi \circ \operatorname{rescale}_N = \operatorname{rescale}_N \circ \operatorname{rescale}_\varpi$. **PASS**.
5. **Integrality of $V$**: $F \in C.\mathrm{phiSeriesRing} \implies F(Z) \in \mathcal{O}_p[[X]]$; $|\varpi|_p^m = |\pi|_p < 1 \implies |\varpi|_p \le 1 \implies \operatorname{rescale}_\varpi(F(Z)) \in \mathcal{O}_p[[X]]$; $S \in \mathcal{O}_p[[X]], S(0) = 0 \implies V = (\operatorname{rescale}_\varpi(F(Z)))(S) \in \mathcal{O}_p[[X]]$. **PASS**.

---

## 10.4 Dependency Audit

- **Fully reconstructed (self-contained)**: `exists_norm_eq_inv_pow_bounds`, `norm_coeff_le_of_deriv`, `congruencePart_eq_sum`, `coeff_subst_tangent`, `IsSeriesGenerator` algebra.
- **Reconstructed in A1.1 Pass 2 relative to CM background**: `CMLattice.one_le_norm_coeff_translatedWp_nonsplit` (used in Block E for $|u_1|_p = 1$).
- **Source-supported CM background lemmas (Level 4 deferred)**:
  1. `CMLattice.exists_log_theta` (`LogTheta.lean`, L144–178);
  2. `CMLattice.taylorVia_translatedWp_mem_phiSeriesRing` (`IntegralParameter.lean`, L293–298);
  3. `CMLattice.rescale_translate_eq_theta_pow_mul` (`IsogenyIntegrality.lean`, L140–145).

All three have verified exact statements, source locations, and hypothesis checks. None is falsely claimed to have a self-contained conventional proof.

---

## 10.5 Combined A1.1 + A1.2 Audit of `CMLattice.exists_formal_parameter`

The **entire** declaration `CMLattice.exists_formal_parameter` (`FormalParameter.lean`, Lines 132–248) — both the foundational normalized formal parameter (A1.1, Lines 132–135, 141–211) and the nonsplit-prime three-term theta normal form (A1.2, Lines 136–140, 212–248), together with all local helper lemmas in `FormalParameter.lean` (`exists_norm_eq_inv_pow_bounds`, `norm_coeff_le_of_deriv`, `coeff_subst_tangent`) and both `FormalHeight.lean` theorems (`exists_unit_coeff_degree_le`, `one_le_norm_coeff_translatedWp_nonsplit`) — is now:

- **Reconstructed completely at the parent-proof + Pass 2 Priority 1 level** (**Level 3** in the hierarchical framework);
- **Relative to explicitly listed source-supported CM curve/local-height/log-theta background lemmas** (Level 4 closure remains open only for those deeper `Lib/CM/` background theorems).

**Manuscript precision note (`ch05_cm_theta_divisibility.tex`)**: Theorem 5.3 in the current preprint states $\theta(\varpi X) = \exp(\kappa \psi(X)) V(X)$ without the twisted translate $U_y\theta$ ($ny \in \Lambda$), the outer unit rescaling $\operatorname{rescale}_N$ ($N = (nm)^{-1}$), or the inert-case condition $u_0 = 0, |u_1|_p = 1$. These should be refined when Chapter 5 is updated after A1.3.
