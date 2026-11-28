# Graduate Research Seminar Material — GAP-1 (A1.3): Null-Cone Integrality and Frobenius-Pairing Cancellation

**Source Basis**: `grh-compact/` (`72fead102f663d5c7a407964a13dc0cf9d977207`), `src/New/Curve/FormalParameter.lean` (L27–55, L101–105) and `src/New/Curve/ThetaProducts.lean` (L19–143).

---

## 1. The Mathematical Problem: Nonintegral CM Theta Expressions

At a non-split prime $p$ ($\chi_K(p) \neq 1$, $p \ge 13$) of $K = \mathbb{Q}(\sqrt{-d})$, the three-term normal form from A1.2 writes every translated CM theta series (rescaled by $\varpi$ with $|\varpi|_p = p^{-\rho_p}$) as
$$\operatorname{rescale}_\varpi(U_y \theta) = \operatorname{rescale}_N\!\bigl(\exp(\kappa \psi) \cdot V\bigr),$$
where $V \in \mathcal{O}_p[[X]]$ is integral, $|N|_p = 1$, $\psi = u_0 X^2 + u_1 S^{p+1} + u_2 S^{p+p^e} + \pi R \in \mathcal{O}_p[[X]]$ with $S - S^{p^e} = X + \pi E$, and
$$|\pi|_p = p^{(\chi_K(p) - 1)/2}, \qquad |\kappa|_p = p^{(1 - \chi_K(p))/2 - 1/(p - 1)} > 1.$$
Because $|\kappa|_p > 1$, the factor $\exp(\kappa \psi)$ is **not integral**! For a single variable, this obstruction is unavoidable. However, in the global proof we take a **multivariable product** $\Theta \in P.\mathrm{thetaProducts}(s, 1, r, I)$ over a tight frame $(w_j)_{j \in J}$ in $E = K(\zeta_{N_1})$:
$$\operatorname{rescale}_\varpi(\Theta) = \exp(\kappa \Psi) \cdot V_{\mathrm{prod}}, \qquad \Psi = \sum_{i = (j, k) \in J \times I} \psi\!\left(\sum_{v \in \Phi} z_{v, j} X_{v, k}\right).$$
The central question of A1.3 is: **under what algebraic conditions on a substitution $X \mapsto Z$ does $\Theta(\varpi Z)$ become integral up to degree $B$?**

---

## 2. The Role of Frobenius and Tight-Frame Pairings

The key arithmetic bridge is `Parameters.exists_frame_rows_frob`: for any ring homomorphism $g : \mathcal{O}_p \to Q$ into a commutative characteristic-$p$ ring $Q$ killing all elements of norm $\le |\pi|_p = p^{(\chi_K(p)-1)/2}$, and any $j \in \mathbb{N}$ with $\mathrm{Odd}(j) \lor p = d$,
$$\sum_{i \in J} g(z_{v, i})^{p^j} g(z_{v', i}) = \delta_{\mathrm{placeOfInt}_s(-p^j) \cdot v,\, v'} \cdot g(\beta)^{p^j} g(\beta) \cdot M.$$
Why does $\mathrm{placeOfInt}_s(-p^j) \cdot v$ appear? Because $z_{v, i} = \beta \iota_p(\overline{\Phi_v(w_i)})$ involves complex conjugation, and the $p^j$-th Frobenius on $\mathcal{O}_E$ acts on $\zeta_{N_1} \mapsto \zeta_{N_1}^{-p^j}$ (combining $\zeta \mapsto \zeta^{p^j}$ with conjugation $\zeta \mapsto \zeta^{-1}$) and on $\sqrt{-d}$ by $(-1) \cdot \chi_K(p)^j$ — which equals $+1$ when $\chi_K(p) = -1$ and $j$ is odd, and vanishes when $p = d$ because $|\sqrt{-d}|_p = p^{-1/2} = |\pi|_p$.

---

## 3. Exact Definition of Null-Cone Integrality (`IsIntegralOnNullCone`)

$\Theta \in \mathbb{C}_p[[\Phi \times c]]$ satisfies `IsIntegralOnNullCone(pr, S, ϖ, θ, B, Θ)` if for every index type $\tau$ and every family $Z : \Phi \times c \to \mathcal{O}_p[[\tau]]$ with $Z_x(0) = 0$:
- Whenever **every** ring homomorphism $\varphi : \mathcal{O}_p[[\tau]] \to Q$ into **any** commutative characteristic-$p$ ring $Q$ with $\varphi(C(\theta)) = 0$ kills the Frobenius pairings
  $$\varphi\!\left(\sum_{x = (\sigma, k) \in \Phi \times c} Z_{\sigma, k}^{p^j} Z_{\mathrm{pr}_j(\sigma), k}\right) = 0 \qquad (\forall j \in S),$$
- Every coefficient of $\Theta(\varpi \cdot \mathrm{seriesToCp}(Z))$ of total degree $|m| \le B$ lies in $\mathcal{O}_p$.

---

## 4. Cancellation of Exceptional Terms and Exponential Integrality

Given a multi-index $m$ with $|m| \le B$, the proof constructs the **nonreduced** quotient ring
$$Q := \mathcal{O}_p[[\tau]] / \mathfrak{a}_{m, \pi}, \qquad \mathfrak{a}_{m, \pi} = \{F \in \mathcal{O}_p[[\tau]] \mid \forall d \le m,\; |F_d|_p \le |\pi|_p\}.$$
1. Since $|p|_p = p^{-1} \le |\pi|_p$, $\operatorname{char}(Q) = p$ and $\varphi(C(\pi)) = 0$.
2. For any $f$ with $f(0) = 0$ and $n > \lfloor \log_p B \rfloor$, $p^n > B \ge |m|$, so $\varphi(f)^{p^n} = 0$ in $Q$.
3. By `exists_frame_rows_frob`, $\sum_i L_i^{p^j} L_i$ is a multiple of $\varphi(\sum Z_{v, k}^{p^j} Z_{\mathrm{pr}_j(v), k})$, which vanishes for $j \le \lfloor \log_p B \rfloor$ by the null-cone hypothesis and for $j > \lfloor \log_p B \rfloor$ by nilpotence!
4. Telescoping $t_i - t_i^{p^e} = L_i$ into $t_i = \sum_{l} L_i^{p^{el}}$ and using diagonal induction on $(a, b)$ (`sum_pow_eq_zero_of_null`) kills both $\sum t_i^{p+1} = 0$ and $\sum t_i^{p+p^e} = 0$.
5. The remaining term $g(u_0) \sum L_i^2$ vanishes by $j = 0 \in S_B$ in the ramified case ($p = d$) and by $u_0 = 0$ in the inert case ($e = 2$).
6. Thus $\sigma(\Psi) \in \mathfrak{a}_{m, \pi}$, meaning $|\operatorname{coeff}_d(\sigma(\Psi))|_p \le |\pi|_p$ for all $d \le m$.
7. **Critical Valuation Cancellation**: $|\kappa|_p |\pi|_p = p^{-1/(p-1)}$. For every $d \le m$, $\operatorname{coeff}_d(\exp(\kappa \sigma(\Psi)))$ is a finite sum of $k$-fold Cauchy products $\frac{\kappa^k}{k!} \prod_{j=0}^{k-1} \operatorname{coeff}_{\ell(j)}(\sigma(\Psi))$ with $\ell(j) \le d \le m$. By Legendre's bound $|k!|_p \ge p^{-k/(p-1)}$, every summand has norm $\le \frac{(|\kappa|_p |\pi|_p)^k}{p^{-k/(p-1)}} = 1$.

---

## 5. Illustrative Model (Rigorous Toy Example)

Take $p = 5$ ($p \equiv 1 \pmod 4$), $\mathcal{O}_5 = \mathbb{Z}_5$, $\pi = 5$, $|\kappa|_5 = 5^{3/4}$, $S(X) = \sum_{l \ge 0} X^{5^{2l}}$, and $\Theta_{\mathrm{toy}}(X_1, X_2) = \exp(\kappa (S(X_1)^6 + S(X_2)^6))$. Before substitution, $[X_1^6]\Theta_{\mathrm{toy}} = \kappa$ has $|\kappa|_5 = 5^{3/4} > 1$. Substituting $Z_1(T) = T$, $Z_2(T) = 2T$ ($2^2 \equiv -1 \pmod 5$) kills $Z_1^{5^j+1} + Z_2^{5^j+1} \equiv 0 \pmod 5$ for all odd $j$, forcing $S(T)^6 + S(2T)^6 = 5 H(T)$ with $H \in \mathbb{Z}_5[[T]]$, $H(0) = 0$. Then $|\kappa \cdot 5|_5 = 5^{-1/4}$ cancels $|k!|_5 \ge 5^{-k/4}$, making $\Theta_{\mathrm{toy}}(T, 2T) \in \mathcal{O}_5[[T]]$ formally integral. *(This diagonal model omits nontrivial Frobenius partner permutations $\mathrm{pr}_j(v) = -p^j v$, the nonreduced truncated quotient $\mathcal{O}_p[[\tau]]/\mathfrak{a}_{m,\pi}$, the $u_2 S^{p+p^e}$ term, and the ramified $u_0 X^2$ term.)*

---

## 6. Interface to Schur Jets (A1.4 / A1.5)

`thetaProducts_normal_form` outputs `IsIntegralOnNullCone` with $\varpi$ ($|\varpi|_p = p^{-\rho_p}$), $\pi$ ($|\pi|_p = p^{(\chi_K(p)-1)/2}$), $\mathrm{pr}_j(v) = \mathrm{placeOfInt}_s(-p^j) \cdot v$, and $S_B = \{j \le \lfloor \log_p B \rfloor \mid \mathrm{Odd}(j) \lor p = d\}$. In A1.4/A1.5, null-coupling frames construct linear forms $Z$ satisfying the universal characteristic-$p$ null-cone condition mod $(p, \pi)$, feeding directly into `norm_schurJet_le`.

---

## 7. Rigorous Answers to Likely Supervisor Questions

1. **Why does cancellation modulo $\pi$ suffice?** Because $|\kappa|_p = p^{(1-\chi_K(p))/2 - 1/(p-1)}$ misses the exponential-integrality threshold $p^{-1/(p-1)}$ by **exactly** one factor of $|\pi|_p^{-1} = p^{(1-\chi_K(p))/2}$. Gaining $|\operatorname{coeff}_d(\sigma(\Psi))|_p \le |\pi|_p$ gives $|\kappa \cdot \operatorname{coeff}_d(\sigma(\Psi))|_p \le p^{-1/(p-1)}$, which is cancelled by $|k!|_p \ge p^{-k/(p-1)}$ for every $k \ge 0$.
2. **Which Frobenius pairings actually occur?** For each $j \in S_B = \{j \le \lfloor \log_p B \rfloor \mid \mathrm{Odd}(j) \lor p = d\}$, the pairing is $\sum_{(\sigma, k) \in \Phi \times I} Z_{\sigma, k}^{p^j} Z_{\mathrm{placeOfInt}_s(-p^j) \cdot \sigma,\, k}$, coupling each infinite place $\sigma \in \Phi$ to its translate by the cyclotomic unit class of $-p^j \pmod{N_1}$ within the same column $k \in I$.
3. **Why must the source's ring-theoretic generality be preserved?** Because the proof instantiates $Q = \mathcal{O}_p[[\tau]] / \mathfrak{a}_{m,\pi}$, which is **nonreduced** (containing both nilpotent variables and nilpotent constants). Pointwise vanishing over fields would only yield radical ideal membership, which is strictly weaker than membership in $\mathfrak{a}_{m,\pi}$.
4. **Why does the exponential remain formally integral?** Because $\sigma(\Psi)(0) = 0$, the $d$-th coefficient of $\exp(\kappa \sigma(\Psi))$ is a **finite** sum over $k \le |d|$ of $k$-fold Cauchy products, and every summand has $p$-adic norm $\le 1$ by the ultrametric inequality and $|k!|_p \ge p^{-k/(p-1)}$.
5. **Does the argument imply analytic exponential convergence?** **No.** At $v_p(\kappa\pi) = \frac{1}{p-1}$, the $p$-adic exponential series lies on the boundary of its disk of convergence and does not converge analytically in general. Only formal power-series coefficient integrality (up to degree $B$) is proved and needed.
6. **What is the distinction between ramified and inert primes?** At ramified primes ($p = d$, $e = 1$, $|\pi|_p = p^{-1/2}$), $u_0$ may be nonzero and all $j \ge 0$ (including $j = 0$, which kills $u_0 X^2$) appear in $S_B$. At inert primes ($\chi_K(p) = -1$, $e = 2$, $|\pi|_p = p^{-1}$), $u_0 = 0$ (so $j = 0$ is omitted), $|u_1|_p = 1$, only odd $j$ appear in $S_B$, and one additionally gets the sharp derivative-support characterization of $\partial_x \overline{\Psi}$ when $r = 1$.
7. **Which theorem is actually proved?** Two distinct theorems: (1) `Parameters.thetaProducts_normal_form` (`ThetaProducts.lean`, L86–143), proving `IsIntegralOnNullCone` for all $\Theta \in P.\mathrm{thetaProducts}(s, 1, r, I)$ ($r \le 1$, $\chi_K(p) \neq 1$) and all $B$, plus the inert-case sharp normal form when $r = 1$; and (2) `CMLattice.jet_theta_prod_integral` (`FormalParameter.lean`, L27–55), a separate prime-agnostic jet integrality theorem valid for all primes $p$ without any null-cone hypothesis.
8. **Which conventional mathematical dependencies remain unresolved?** Two cyclotomic/Weil lemmas (`Parameters.frob_ext` and `Parameters.N₁_mul_α_mem` in `WeilDataOfE.lean`) and the inherited A1.1/A1.2 `Lib/CM/` background lemmas (`exists_log_theta`, `rescale_translate_eq_theta_pow_mul`, `deriv_mem_phiSeriesRing`, etc.). All core A1.3 lemmas in `ThetaProducts.lean` and `IntegralParameter.lean` are completely reconstructed.
