# Graduate Seminar Material — GAP-1 (A1.2): The Three-Term CM Theta Normal Form

**Source**: `grh-compact/src/New/Curve/FormalParameter.lean` (`norm_coeff_le_of_deriv`, L72–95; `CMLattice.exists_formal_parameter`, L136–140, L212–248)  
**Prerequisites**: GAP-1 (A1.1) (`seminar/research_materials/A1_1_formal_parameter.md`)

---

## 1. Mathematical Motivation

In GAP-1 (A1.1), we constructed an integral formal parameter $S \in \mathcal{O}_p[[X]]$ ($S(0) = 0$) satisfying the Artin–Schreier relation
$$S - S^{p^e} = X + \pi E, \qquad |\varpi|_p = p^{-\rho_p}, \quad \pi = \varpi^{p^e - 1}, \quad |\pi|_p = p^{-e/2},$$
for every nonsplit prime $p$ ($e = 1$ if $p = d$ ramifies; $e = 2$ if $\chi_K(p) = -1$ is inert).

To prove $p$-adic divisibility of multivariable Schur jets of products of CM theta functions (GAP-1 (A1.3), `ThetaProducts.lean` and `JetDivisibility.lean`), we need to understand **all** $p$-adic denominators of the rescaled twisted theta translates $\theta_y(\varpi X)$. Naively, $\theta(z) = \exp(-L(z))$ has infinitely many non-integral coefficients after rescaling $z \mapsto \varpi X$.

The **Three-Term CM Theta Normal Form** shows that for every nonsplit prime $p \ge 13$, after multiplying by a $p$-adically integral factor $V(X) \in \mathcal{O}_p[[X]]$ and rescaling by a $p$-adic unit $N = (nm)^{-1}$, ALL non-integral arithmetic behavior of $\theta_y(\varpi X)$ collapses into a single formal exponential $\exp(\kappa \psi(X))$ whose exponent $\psi$ has **at most three exceptional monomials** modulo $\pi$:
$$\psi = u_0 X^2 + u_1 S^{p+1} + u_2 S^{p+p^e} + \pi R, \qquad u_0, u_1, u_2 \in \mathcal{O}_p,\quad R \in \mathcal{O}_p[[X]],$$
with $|\kappa|_p = p^{(1 - \chi_K(p))/2 - 1/(p-1)} = |\pi|_p^{-1} p^{-1/(p-1)}$.

---

## 2. The Decisive Mechanism: Why Precisely $2$, $p+1$, and $p+p^e$?

1. **Roots-of-unity projection (`congruencePart`)**: Averaging $\exp((\zeta^i)^{-(p+1)} \operatorname{rescale}_{\zeta^i}(L)) \cdot \theta \in C.\mathrm{phiSeriesRing}$ over $i = 0, \dots, m - 1$ ($m = p^e - 1$) absorbs every coefficient of $L$ in degrees $k \not\equiv p+1 \pmod m$ into an integral series in $C.\mathrm{phiSeriesRing}$. Only degrees $k \equiv p+1 \pmod m$ survive in $\psi = \kappa_0^{-1} \operatorname{rescale}_\varpi(\operatorname{congruencePart}_m(p+1, L))$, where $\kappa_0 = \varpi^{p+1}/p$.
2. **Why power $2$ survives (ramified case only)**: From `exists_log_theta`, $L'' = L_2 + \xi$ with $\xi(0) = 0$ and $|\iota_p(i\sqrt{d}) L_2|_p \le 1$, so $L_2 = 2[X^2]L$. Subtracting $([X^2]L) X^2$ produces $L_1 = O(X^3)$ with $L_1'' = \xi \in C.\mathrm{phiSeriesRing}$.
   - When $e = 1$ ($p = d$, $m = p - 1$), $2 \equiv p + 1 \pmod m$, so the stripped term survives as $u_0 X^2$ with $|u_0|_p = |\frac{p}{\pi}[X^2]L|_p = |\iota_p(i\sqrt{d}) L_2|_p \le 1$.
   - When $e = 2$ (inert, $m = p^2 - 1$), $2 \not\equiv p + 1 \pmod m$, so $u_0 = 0$.
3. **Why powers $p+1$ and $p+p^e$ survive (`norm_coeff_le_of_deriv`)**: Write $k = p + 1 + mI$ ($I \ge 0$) for $k > 2$, $k \equiv p+1 \pmod m$. Working in the coordinate $Z$ (where $L_1'(Z)' = \xi(Z)Z' \in \mathcal{O}_p[[X]]$ and $Z' \in \mathcal{O}_p[[X]]$), differentiating $\mu = \kappa_0^{-1}\operatorname{rescale}_\varpi(\operatorname{congruencePart}_m(p+1, L_1(Z)))$ yields
   $$(p + 1 + mI)[X^{p+1+mI}]\mu = p \pi^I \sum_{i + 1 + mJ = p + mI} ([X^{i+1}]L_1'(Z)) ([X^{mJ}]Z').$$
   With $a = v_p(p + 1 + mI)$, $c = v_p(i + 1)$, and $\delta_I = \mathbf{1}_{I \ge 2}$, the required bound $|[X^{p+1+mI}]\mu|_p \le |\pi|_p^{\delta_I}$ reduces to
   $$2a + 2c + e\delta_I \le 2 + e(I + \mathbf{1}_{J=1}),$$
   where the extra $+e$ at $J = 1$ comes from the exact value $[X^m]Z' = (m+1)[X^{m+1}]Z = -p^e \pi^{-1}$ (norm $|\pi|_p = p^{-e/2}$).
   - At $I = 0$ ($k = p + 1$, $J = 0$): $a = 0, c = 1$ gives $2 = 2$ (tight equality, $\delta_0 = 0$).
   - At $I = 1$ ($k = p + p^e$, $J = 1$): $a = 1, c = 1$ gives $4 \le 2 + 2e$ (tight equality for $e = 1$, $\delta_1 = 0$).
   - For $I \ge 2$: $p \ge 13$ forces $2a + 2c + e \le 2 + eI$, so every term with $I \ge 2$ is divisible by $\pi$!
4. **Switching back from $Z$ to $S$**: Because $Z(\zeta^i X) = \zeta^i Z(X)$ and $Z(\varpi S) = \varpi X$, substituting $X \mapsto S$ into $\mu = u_1 X^{p+1} + u_2 X^{p+p^e} + \pi r_{\mathrm{ser}}$ cancels $Z$ completely and yields $\psi = u_0 X^2 + u_1 S^{p+1} + u_2 S^{p+p^e} + \pi R$.

---

## 3. Valuation of $\kappa$, Integrality of the Remainder, and Interface to A1.3

- For $n$ coprime to $p$, $N = (nm)^{-1}$ has $|N|_p = 1$, and $\kappa = -(nm)^2 \varpi^{p+1}/p$ has
  $$|\kappa|_p = \frac{|\varpi|_p^{p+1}}{|p|_p} = p^{1 - \frac{e(p+1)}{2(p^e - 1)}} = p^{(1 - \chi_K(p))/2 - 1/(p - 1)}.$$
- **The magic cancellation**: Since $|\pi|_p = p^{(\chi_K(p) - 1)/2}$,
  $$|\kappa \cdot \pi|_p = p^{-1/(p - 1)}.$$
  Because $|k!|_p \ge p^{-k/(p-1)}$, ANY power series of the form $\pi R$ contributes $\exp(\kappa \pi R) \in \mathcal{O}_p[[X]]$!
- **Interface to A1.3 (`ThetaProducts.lean`)**: Modulo $\pi$, iterating $S - S^{p^e} \equiv X \pmod \pi$ gives $S \equiv \sum_{l \ge 0} X^{p^{el}} \pmod \pi$. Thus $S^{p+1}$ and $S^{p+p^e}$ expand into Frobenius pairings $X^{p^{el+1}} X^{p^{el'}}$ and $X^{p^{el+1}} X^{p^{el'+e}}$. On the **null cone** where these Frobenius pairings vanish modulo $\pi$, the entire exponent $\Psi = \sum_i \psi(\ell_i(z))$ is divisible by $\pi$, so $|\kappa \Psi|_p \le p^{-1/(p-1)}$ makes $\exp(\kappa \Psi)$ integral! In the inert case ($e = 2$), $u_0 = 0$ ensures only **odd** Frobenius exponents $j$ appear, while $|u_1|_p = 1$ provides the non-vanishing unit derivatives needed for Katz sharpness.

---

## 4. Concise Answers to Supervisor Questions

1. **Why do precisely $2$, $p+1$, and $p+p^e$ appear?**  
   The $m$-th roots-of-unity filter restricts to $k \equiv p+1 \pmod{p^e-1}$. Degree $2$ is in this class only for $e = 1$ ($2 \equiv p+1 \pmod{p-1}$) and must be stripped because $L_2 = 2[X^2]L$ has a $\sqrt{-d}$ denominator. Degrees $p+1$ ($I=0$) and $p+p^e$ ($I=1$) are the exact two indices where $2a + 2c \le 2 + e(I + \mathbf{1}_{J=1})$ is tight and cannot absorb an extra $+e$ for $\pi$-divisibility.
2. **Why does the proof require a nonsplit prime?**  
   In the split case ($e = 1, s = 2$), $|\pi|_p = p^{-1}$ and $|\varpi|_p = p^{-1/(p-1)}$, so $\frac{1}{p-1} - \rho_p = 0$ (no valuation gain to extract, and $s \neq e$ breaks the $|\varpi^m|_p^2 = p^{-e}$ hypothesis of `norm_coeff_le_of_deriv`).
3. **Where does $p \ge 13$ enter?**  
   Inside `norm_coeff_le_of_deriv` (`FormalParameter.lean`, L72–95): choosing $r = 13 \le p$ in `exists_norm_eq_inv_pow_bounds` gives $13(2a + 2c + e) \le 65e + 4I + 4 < 26 + 13eI$ uniformly for all $I \ge 5$ and $e \in \{1, 2\}$, while $0 \le I \le 4$ satisfies $I + 1 \le 5 < 13 \le p$, forcing $a = 0$ (for $I \neq 1$) and $c = 0$ (for $J \neq I$).
4. **Why is the remainder integral after division by $\pi$?**  
   Because for every $I \ge 2$, `norm_coeff_le_of_deriv` proves $|[X^{p+1+mI}]\mu|_p \le |P|_p = |\pi|_p$, so $\pi^{-1}(\mu - u_1 X^{p+1} - u_2 X^{p+p^e}) \in \mathcal{O}_p[[X]]$, and substituting the integral series $S \in \mathcal{O}_p[[X]]$ preserves integrality.
5. **Why is the inert case different from the ramified case?**  
   When $e = 2$, $m = p^2 - 1 > p$. This simultaneously gives $2 \not\equiv p+1 \pmod m$ (killing $u_0 = 0$) and $p + 1 < m + 1$, which implies $[X^p](Z - X) = 0$ and $[X^{p+1}](L_1(Z)) = [X^{p+1}]L_1$, allowing `one_le_norm_coeff_translatedWp_nonsplit` to prove $|u_1|_p = |[X^{p-1}]\xi|_p = 1$. Neither holds when $e = 1$ ($m = p - 1 < p$).
6. **Which parts still depend on source-supported lemmas?**  
   The three CM background theorems `CMLattice.exists_log_theta` (`LogTheta.lean`), `CMLattice.taylorVia_translatedWp_mem_phiSeriesRing` (`IntegralParameter.lean`), and `CMLattice.rescale_translate_eq_theta_pow_mul` (`IsogenyIntegrality.lean`), plus the deeper CM curve inputs of `FormalHeight.lean` inherited from A1.1. The core normal-form mechanism (`norm_coeff_le_of_deriv` and Blocks A–G) is completely reconstructed.
