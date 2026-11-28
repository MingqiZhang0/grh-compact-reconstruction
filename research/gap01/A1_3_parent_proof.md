# GAP-1 (A1.3) — Complete Parent-Level Proof and Pass 2 Auxiliary Reconstructions (`A1_3_parent_proof.md`)

**Baseline Commit**: `72fead102f663d5c7a407964a13dc0cf9d977207` (`grh-compact/` only; Lean `v4.35.0`; Mathlib `56a00585`)  
**Reconstruction Level**: **Level 3** (Complete parent-level proof of `Parameters.thetaProducts_normal_form` and `CMLattice.jet_theta_prod_integral`, plus complete conventional proofs of all Priority 1 and Priority 2 auxiliary lemmas in `ThetaProducts.lean`, `IntegralParameter.lean`, `IsogenyIntegrality.lean`, and `Different.lean`, relative to explicitly listed source-supported CM/cyclotomic lemmas).

---

## 1. Exact Mathematical Definitions

### 1.1 Null-Cone Integrality (`IsIntegralOnNullCone`)
**Source**: `src/New/Curve/FormalParameter.lean`, Lines 101–105.

Let $p$ be a rational prime, $\Phi$ and $c$ be finite index sets, $\mathrm{pr} : \mathbb{N} \to \Phi \to \Phi$ a family of partner maps, $S \subset \mathbb{N}$ a finite set of Frobenius exponents, $\varpi \in \mathbb{C}_p$, $\theta \in \mathcal{O}_p = \{x \in \mathbb{C}_p \mid |x|_p \le 1\}$, $B \in \mathbb{N}$, and $\Theta \in \mathbb{C}_p[[\Phi \times c]]$.

We say that **`IsIntegralOnNullCone(pr, S, \varpi, \theta, B, \Theta)`** holds if for every index type $\tau$ and every family $Z : \Phi \times c \to \mathcal{O}_p[[\tau]]$ satisfying:
1. $Z_x(0) = 0$ for every $x \in \Phi \times c$;
2. For every commutative ring $Q$ of characteristic $p$ and every ring homomorphism $\varphi : \mathcal{O}_p[[\tau]] \to Q$ with $\varphi(C(\theta)) = 0$ (where $C : \mathcal{O}_p \hookrightarrow \mathcal{O}_p[[\tau]]$ is the constant-series embedding), and every $j \in S$,
   $$\varphi\!\left(\sum_{x = (\sigma, k) \in \Phi \times c} Z_{\sigma, k}^{p^j} \cdot Z_{\mathrm{pr}_j(\sigma), k}\right) = 0;$$

one has for every multi-index $m : \tau \to_0 \mathbb{N}$ of total degree $|m| \le B$:
$$\left|\operatorname{coeff}_m\!\Bigl(\Theta\bigl(\varpi \cdot \mathrm{seriesToCp}(Z)\bigr)\Bigr)\right|_p \le 1.$$

### 1.2 Multivariable Theta Products (`Parameters.thetaProducts`)
**Source**: `src/New/Curve/ThetaProducts.lean`, Lines 48–51; `src/Lib/Weil/Construction/ConjugateJetDefs.lean`, Lines 17–22.

Fix base parameters $P$ (giving $K = \mathbb{Q}(\sqrt{-d})$ with $d \equiv 7 \pmod 8$ prime), tower level $s \in \mathbb{N}$, $N_1 = P.N_1(s)$, $E = K(\zeta_{N_1})$, $\Phi = \mathrm{InfinitePlace}(E) \cong \operatorname{Gal}(E/K) \cong (\mathbb{Z}/N_1\mathbb{Z})^\times$, and CM curve $C = P.\mathrm{cmCurve}$. Fix a prime $p$, a $p$-adic place $\iota_p : \mathbb{C} \hookrightarrow \mathbb{C}_p$, $\delta \in \mathcal{O}_K$, $r \in \mathbb{R}$, and a finite set $I$.

A series $\Theta \in \mathbb{C}_p[[\Phi \times I]]$ belongs to $P.\mathrm{thetaProducts}(s, \delta, r, I)$ if there exist a finite set $J$, a map $w : J \to E$, integers $M, n \in \mathbb{N}$ with $\gcd(p, M) = \gcd(p, n) = 1$, $b \in \mathbb{C}$ with $|\iota_p(b)|_p = r$, and $y : J \times I \to \mathbb{C}$ with $n \delta y_i \in C.\Lambda$ for all $i \in J \times I$, such that:
1. **Tight frame** (`IsTightFrame w 1 M`): $\alpha^{-1} w_j \in \widehat{\mathcal{O}}_E$ for all $j \in J$ and $\sum_{j \in J} \Phi_\sigma(w_j) \overline{\Phi_\tau(w_j)} = M \delta_{\sigma, \tau}$ for all $\sigma, \tau \in \Phi$;
2. **Product formula**:
   $$\Theta = \prod_{i = (j, k) \in J \times I} \operatorname{taylorVia}_{\iota_p}\!\bigl(C.\mathrm{twistedTranslate}(1, y_i, C.\theta)\bigr)\!\left(\sum_{v \in \Phi} \iota_p\!\bigl(b \cdot \overline{\Phi_v(w_j)}\bigr) X_{v, k}\right).$$

---

## 2. Exact Statements of the Principal Theorems

### Theorem 1 — Null-Cone Integrality and Inert Normal Form (`Parameters.thetaProducts_normal_form`)
**Source**: `src/New/Curve/ThetaProducts.lean`, Lines 86–143.

Let $p$ be a rational prime with $\chi_K(p) \neq 1$, and fix a $p$-adic place $\iota_p : \mathbb{C} \hookrightarrow \mathbb{C}_p$. Then there exist $\varpi \in \mathbb{C}_p$ and $\pi \in \mathcal{O}_p$ with
$$|\varpi|_p = p^{-\mathrm{nonsplitWeight}(d, p)}, \qquad |\pi|_p = p^{(\chi_K(p) - 1)/2},$$
such that for every finite index set $I$, every real $r \le 1$, and every $\Theta \in P.\mathrm{thetaProducts}(s, 1, r, I)$:
1. **(Null-Cone Integrality)** For every $B \in \mathbb{N}$,
   $$\mathrm{IsIntegralOnNullCone}\!\Bigl((j, v) \mapsto \mathrm{placeOfInt}_s(-p^j) \cdot v,\; \{j \le \lfloor \log_p B \rfloor \mid \mathrm{Odd}(j) \lor p = d\},\; \varpi,\; \pi,\; B,\; \Theta\Bigr)$$
   holds.
2. **(Inert-Case Sharp Exponential Normal Form)** If $\chi_K(p) = -1$ and $r = 1$, then there exist $\kappa \in \mathbb{C}_p$ and $\Psi, V \in \mathcal{O}_p[[\Phi \times I]]$ such that:
   - $|\kappa|_p = p^{1 - 1/(p - 1)}$;
   - $\Psi(0) = 0$;
   - $\operatorname{rescale}_\varpi(\Theta) = \exp\!\bigl(\kappa \cdot \mathrm{seriesToCp}(\Psi)\bigr) \cdot \mathrm{seriesToCp}(V)$;
   - Writing $\overline{\Psi} := \Psi.\mathrm{map}(\mathrm{res}) \in k_p[[\Phi \times I]]$ (reduction modulo $\mathfrak{m}_p$), for every $x \in \Phi \times I$ and multi-index $d : \Phi \times I \to_0 \mathbb{N}$,
     $$\operatorname{coeff}_d\!\bigl(\partial_x \overline{\Psi}\bigr) \neq 0 \iff \exists j \in \mathbb{N},\; \exists y \in \Phi \times I,\quad \mathrm{Odd}(j) \;\land\; (\mathrm{placeOfInt}_s(-p^j) \cdot y_1, y_2) = x \;\land\; d = \mathbf{e}_y \cdot p^j.$$

### Theorem 2 — Prime-Agnostic Jet Integrality (`CMLattice.jet_theta_prod_integral`)
**Source**: `src/New/Curve/FormalParameter.lean`, Lines 27–55.

Let $C$ be a CM lattice for $K = \mathbb{Q}(\sqrt{-d})$, $p$ **any** rational prime, $\iota_p : \mathbb{C} \hookrightarrow \mathbb{C}_p$ a $p$-adic place, $I$ and $\sigma$ finite sets, $c : I \to \sigma \to \mathbb{C}_p$, $0 \neq \delta \in \mathcal{O}_K$, and $y : I \to \mathbb{C}$ such that $\bigl|(\iota_p(\bar\delta))^{-1} c_{i, x} / d\bigr|_p \le 1$ for all $i, x$ and $\delta y_i \in C.\Lambda$ for all $i$. Then for every $Q \in (\iota_p^{-1}\mathcal{O}_p)[\sigma]$,
$$\operatorname{jet}_{\mathbb{C}_p}\!\bigl(\iota_p(Q)\bigr)\!\left(\prod_{i \in I} \operatorname{taylorVia}_{\iota_p}\!\bigl(C.\mathrm{twistedTranslate}(1, y_i, C.\theta)\bigr)\!\left(\sum_{x \in \sigma} c_{i, x} X_x\right)\right) \in \mathcal{O}_p.$$

---

## 3. Inherited A1.1/A1.2 Inputs and Source-Supported Lemmas

1. **Inherited from A1.1 + A1.2** (`CMLattice.exists_formal_parameter`, `FormalParameter.lean`, L132–248; reconstructed at Level 3 in `A1_1_parent_proof.md` and `A1_2_parent_proof.md`): For $\chi_K(p) \neq 1$ and $p \ge 13$, gives $(e, \varpi, \pi, S, E, u_0, u_1, u_2, R)$ with $|\varpi|_p = p^{-\rho_p}$, $|\pi|_p = p^{(\chi_K(p)-1)/2}$, $p^{-1} \le |\pi|_p < 1$, $S(0) = 0$, $S - S^{p^e} = X + \pi E$, $(e = 1 \land p = d) \lor (e = 2 \land u_0 = 0 \land |u_1|_p = 1)$, $\psi_{\mathcal{O}} = u_0 X^2 + u_1 S^{p+1} + u_2 S^{p+p^e} + \pi R$ with $\psi_{\mathcal{O}}(0) = 0$, and for every $n$ coprime to $p$, uniform $(N, \kappa)$ with $|N|_p = 1$, $|\kappa|_p = p^{(1 - \chi_K(p))/2 - 1/(p-1)}$ such that $\operatorname{rescale}_\varpi(\operatorname{taylorVia}_{\iota_p}(U_y\theta)) = \operatorname{rescale}_N(\exp(\kappa \cdot \mathrm{seriesToCp}(\psi_{\mathcal{O}})) \cdot \mathrm{seriesToCp}(v_y))$ whenever $n y \in C.\Lambda$.
2. **Source-supported cyclotomic/Weil lemmas (new in A1.3)**:
   - `Parameters.frob_ext` (`src/New/Data/WeilDataOfE.lean`, L46–56);
   - `Parameters.N₁_mul_α_mem` (`src/New/Data/WeilDataOfE.lean`, L219).
3. **Source-supported CM background lemmas (inherited from A1.1/A1.2, used in Theorem 2)**:
   - `CMLattice.exists_log_theta`, `CMLattice.deriv_mem_phiSeriesRing`, `CMLattice.isSeriesGenerator_translatedWpDeriv`, `CMLattice.taylorVia_translatedWp_mem_phiSeriesRing`, `CMLattice.norm_le_one_of_isogeny`, `CMLattice.rescale_translate_eq_theta_pow_mul`.

---

## 4. Complete Proofs of Priority 1 & Priority 2 Auxiliary Lemmas

### Lemma 4.1 (`eq_sum_pow_of_sub_pow_eq`, `IsogenyIntegrality.lean`, L131–133)
In any commutative ring $R$ of prime characteristic $p$, if $s - s^{p^e} = x$, then for every $B \in \mathbb{N}$,
$$s = \sum_{l = 0}^{B - 1} x^{p^{el}} + s^{p^{eB}}.$$
*Proof*: In characteristic $p$, $(a - b)^{p^k} = a^{p^k} - b^{p^k}$, so $x^{p^{el}} = s^{p^{el}} - s^{p^{e(l+1)}}$. Summing over $l = 0, \dots, B - 1$ telescopes to $s^{p^0} - s^{p^{eB}} = s - s^{p^{eB}}$. $\square$

### Lemma 4.2 (`sum_pow_eq_zero_of_null`, `ThetaProducts.lean`, L19–25)
Let $Q$ be a commutative ring of prime characteristic $p$, $J$ a finite set, $B, e \in \mathbb{N}$, $\rho$ a proposition, and $t, L : J \to Q$ satisfying $(e = 1 \land \rho) \lor e = 2$, $t_i - t_i^{p^e} = L_i$, $t_i^{p^n} = 0$ for all $n \ge B$, and $\sum_{i \in J} L_i^{p^j} L_i = 0$ whenever $\mathrm{Odd}(j) \lor \rho$. Then $\sum_{i \in J} t_i^{p+1} = 0$ and $\sum_{i \in J} t_i^{p+p^e} = 0$.

*Proof*: Since $e \ge 1$, $eB \ge B$, so $t_i^{p^{eB}} = 0$ and Lemma 4.1 gives $t_i = \sum_{l=0}^{B-1} L_i^{p^{el}}$. Raising to powers $p$ and $p^e$ via Freshman's Dream and expanding:
$$\sum_{i \in J} t_i^{p+1} = \sum_{a=0}^{B-1} \sum_{b=0}^{B-1} \sum_{i \in J} L_i^{p^{ea+1}} L_i^{p^{eb}}, \qquad \sum_{i \in J} t_i^{p+p^e} = \sum_{a=0}^{B-1} \sum_{b=0}^{B-1} \sum_{i \in J} L_i^{p^{ea+1}} L_i^{p^{e(b+1)}}.$$
We claim $\sum_{i \in J} L_i^{p^a} L_i^{p^b} = 0$ for all $a, b \in \mathbb{N}$ with $\mathrm{Odd}(a+b) \lor \rho$. By diagonal induction on $(a, b)$: if $b = 0$ or $a = 0$, this is the hypothesis (using commutativity when $a = 0$). For $(a+1, b+1)$, $(a+1)+(b+1)$ has the same parity as $a+b$, so the induction hypothesis gives $\sum_i L_i^{p^a} L_i^{p^b} = 0$; raising to the $p$-th power in characteristic $p$ yields $\sum_i L_i^{p^{a+1}} L_i^{p^{b+1}} = (\sum_i L_i^{p^a} L_i^{p^b})^p = 0^p = 0$. Since $(2a+1)+2b$ and $(2a+1)+2(b+1)$ are both odd when $e = 2$, and $\rho$ holds when $e = 1$, every inner sum vanishes. $\square$

### Lemma 4.3 (`coeff_sum_frob_ne_zero_iff`, `ThetaProducts.lean`, L30–39)
Over a commutative ring $Q$ of prime characteristic $p$, let $\Phi, J$ be finite, $r : \Phi \to J \to Q$, $t : J \to Q[[\Phi \times I]]$ with $t_i(0) = 0$ and $t_i - t_i^{p^2} = \sum_{v \in \Phi} C(r_{v, i}) X_{v, c}$. Then for all $x \in \Phi$ and $d : \Phi \times I \to_0 \mathbb{N}$,
$$\operatorname{coeff}_d\!\left(\sum_{i \in J} t_i^p C(r_{x, i})\right) \neq 0 \iff \exists n \in \mathbb{N},\; \exists y \in \Phi,\quad \sum_{i \in J} r_{y, i}^{p^{2n+1}} r_{x, i} \neq 0 \;\land\; d = \mathbf{e}_{(y, c)} \cdot p^{2n+1}.$$

*Proof*: Applying Lemma 4.1 with $e = 2$ and $B = |d|$ in $Q[[\Phi \times I]]$ and raising to the $p$-th power yields $t_i^p = \sum_{l=0}^{|d|-1} \sum_{v \in \Phi} C(r_{v, i}^{p^{2l+1}}) X_{v, c}^{p^{2l+1}} + t_i^{p^{2|d|+1}}$. Since $t_i(0) = 0$ and $p^{2|d|+1} > |d|$, $\operatorname{coeff}_d(t_i^{p^{2|d|+1}}) = 0$. Thus
$$\operatorname{coeff}_d\!\left(\sum_{i \in J} t_i^p C(r_{x, i})\right) = \sum_{l=0}^{|d|-1} \sum_{v \in \Phi} \left(\sum_{i \in J} r_{v, i}^{p^{2l+1}} r_{x, i}\right) \delta_{d,\, \mathbf{e}_{(v, c)} \cdot p^{2l+1}}.$$
Nonvanishing of the LHS forces some $(l, v)$ to be nonzero; conversely, if $d = \mathbf{e}_{(y, c)} \cdot p^{2n+1}$ with $\sum_i r_{y, i}^{p^{2n+1}} r_{x, i} \neq 0$, then $n < p^{2n+1} = |d|$ and $(l, v) \mapsto \mathbf{e}_{(v, c)} \cdot p^{2l+1}$ is injective ($p > 1$), so the sum equals the single nonzero term $(n, y)$. $\square$

### Lemma 4.4 (`Parameters.exists_frame_rows_frob`, `ThetaProducts.lean`, L57–77)
Let $\chi_K(p) \neq 1$, `IsTightFrame w 1 M`, and $\beta \in \mathcal{O}_p$. Then there exist $z : \Phi \to J \to \mathcal{O}_p$ with $z_{v, i} = \beta \iota_p(\overline{\Phi_v(w_i)})$ in $\mathbb{C}_p$, such that for every commutative characteristic-$p$ ring $Q$, every $g : \mathcal{O}_p \to Q$ killing $\{x \in \mathcal{O}_p \mid |x|_p \le p^{(\chi_K(p)-1)/2}\}$, every $j$ with $\mathrm{Odd}(j) \lor p = d$, and all $v, v' \in \Phi$:
$$\sum_{i \in J} g(z_{v, i})^{p^j} g(z_{v', i}) = \delta_{\mathrm{placeOfInt}_s(-p^j) \cdot v,\, v'} \cdot g(\beta)^{p^j} g(\beta) \cdot M.$$

*Proof* (relative to `Parameters.frob_ext` and `Parameters.N₁_mul_α_mem`):
Let $N_1 = P.N_1(s)$. Since $\alpha^{-1} w_i \in \widehat{\mathcal{O}}_E$ and $N_1 \alpha \in \widehat{\mathcal{O}}_E$, we have $x_i := N_1 w_i \in \mathcal{O}_E$. Since $\chi_K(p) \neq 1$, $p \nmid N_1$ (`chiK_eq_one_of_dvd`), so $N_1 \in \mathcal{O}_p^\times$ and $\beta = N_1 \alpha'$ for some $\alpha' \in \mathcal{O}_p$. Define $f_v := (\iota_p \circ \Phi_v)|_{\mathcal{O}_E} : \mathcal{O}_E \to \mathcal{O}_p$ and $z_{v, i} := f_v(\overline{x_i}) \alpha' \in \mathcal{O}_p$; then $z_{v, i} = \beta \iota_p(\overline{\Phi_v(w_i)})$. Let $u := \mathrm{placeOfInt}_s(-p^j)$. By `frob_ext` with $(c, e) = (\mathrm{star}, -1)$, $(g \circ f_v)(\sigma_u(y)) = (g \circ f_v)(\bar y)^{p^j}$ holds for all $y \in \mathcal{O}_E$ iff $\chi_K(p)^j (-1) g(f_v(\sqrt{-d})) = g(f_v(\sqrt{-d}))$: in the inert case ($\chi_K(p) = -1$, $j$ odd), $(-1)^j(-1) = 1$; in the ramified case ($\chi_K(p) = 0$, $p = d$), $|f_v(\sqrt{-d})|_p = p^{-1/2} = p^{(\chi_K(p)-1)/2}$, so $g(f_v(\sqrt{-d})) = 0$. Now the tight-frame identity gives $\sum_i f_v(\sigma_u(x_i)) f_{v'}(\overline{x_i}) = N_1^2 M \delta_{u \cdot v, v'}$ in $\mathcal{O}_p$. Applying $g$, multiplying by $g(\alpha')^{p^j} g(\alpha')$, and using Fermat's Little Theorem $g(N_1)^{p^j} = g(N_1)$ in $\operatorname{char} Q = p$ yields $g(\alpha')^{p^j} g(\alpha') g(N_1)^2 = g(\beta)^{p^j} g(\beta)$ and completes the proof. $\square$

### Lemma 4.5 (`padicValNat_factorial_mem_Icc` & `rpow_le_norm_factorial`, `IntegralParameter.lean`, L51–59)
For any prime $p$ and $n \in \mathbb{N}$, $v_p(n!) \le \frac{n}{p - 1}$ and hence $p^{-n/(p - 1)} \le |n!|_p$.
*Proof*: By Legendre's formula, $(p - 1) v_p(n!) = n - s_p(n) \le n$ since the base-$p$ digit sum $s_p(n) \ge 0$. Thus $|n!|_p = p^{-v_p(n!)} \ge p^{-n/(p - 1)}$. $\square$

### Lemma 4.6 (`expSubst_sum`, `IntegralParameter.lean`, L37–44)
If $a_i \in \mathbb{C}_p[[\sigma]]$ satisfy $a_i(0) = 0$ for all $i \in t$ (finite), then $\exp(\sum_{i \in t} a_i) = \prod_{i \in t} \exp(a_i)$.
*Proof*: For two series $a, b$ with zero constant term, both $\exp(a + b)$ and $\exp(a)\exp(b)$ are inverses of $\exp(-a - b)$ (checked by taking partial derivatives $\partial_x$ and constant terms, using $\exp' = \exp$ and the chain rule). Induction on the finite set $t$ gives the product formula. $\square$

---

## 5. Complete Proof of Theorem 1 (`Parameters.thetaProducts_normal_form`)

**Step 1 (A1.2 Input and Multivariable Factorization, L93–107).**
Since $\chi_K(p) \neq 1$, `thirteen_le_of_chiK_ne_one` gives $p \ge 13$. Apply `CMLattice.exists_formal_parameter` to $C = P.\mathrm{cmCurve}$ to obtain $(e, \varpi, \pi, S, E, u_0, u_1, u_2, R)$ and $\psi_{\mathcal{O}} = u_0 X^2 + u_1 S^{p+1} + u_2 S^{p+p^e} + \pi R \in \mathcal{O}_p[[X]]$ with $\psi_{\mathcal{O}}(0) = 0$.

Fix $I$, $r \le 1$, and $\Theta \in P.\mathrm{thetaProducts}(s, 1, r, I)$ with witnesses $(J, w, M, n, b, y)$. Since $\gcd(p, n) = 1$ and $n y_i \in C.\Lambda$, A1.2 provides uniform $(N, \kappa)$ with $|N|_p = 1$, $|\kappa|_p = p^{(1 - \chi_K(p))/2 - 1/(p-1)}$, and $v_i \in \mathcal{O}_p[[X]]$ for each $i \in J \times I$. Set $\beta := N \iota_p(b) \in \mathcal{O}_p$ (as $|\beta|_p = r \le 1$) and apply Lemma 4.4 to obtain $z_{v, j} \in \mathcal{O}_p$ with $z_{v, j} = \beta \iota_p(\overline{\Phi_v(w_j)})$. Define $c_i(f) := f(\sum_{v \in \Phi} z_{v, j} X_{v, k})$ for $i = (j, k) \in J \times I$, and
$$\Psi := \sum_{i \in J \times I} c_i(\psi_{\mathcal{O}}) \in \mathcal{O}_p[[\Phi \times I]], \qquad V := \prod_{i \in J \times I} c_i(v_i) \in \mathcal{O}_p[[\Phi \times I]].$$
Then $\Psi(0) = 0$, $c_i(S)(0) = 0$, and absorbing $\operatorname{rescale}_N$ into the linear forms $\ell_i$ turns the $i$-th factor of $\operatorname{rescale}_\varpi(\Theta)$ into $\exp(\kappa \cdot \mathrm{seriesToCp}(c_i(\psi_{\mathcal{O}}))) \cdot \mathrm{seriesToCp}(c_i(v_i))$. By Lemma 4.6,
$$\operatorname{rescale}_\varpi(\Theta) = \exp\!\bigl(\kappa \cdot \mathrm{seriesToCp}(\Psi)\bigr) \cdot \mathrm{seriesToCp}(V).$$

**Step 2 (Null-Cone Cancellation Modulo $\mathfrak{a}_{m, \pi}$, L108–127).**
Fix $B \in \mathbb{N}$, an index type $\tau$, $Z : \Phi \times I \to \mathcal{O}_p[[\tau]]$ with $Z_x(0) = 0$ satisfying the universal null-cone condition for $S_B = \{j \le \lfloor \log_p B \rfloor \mid \mathrm{Odd}(j) \lor p = d\}$ and $\theta = \pi$, and a multi-index $m : \tau \to_0 \mathbb{N}$ with $|m| \le B$. Let $\sigma(f) := f(Z)$ be the substitution $\mathcal{O}_p[[\Phi \times I]] \to \mathcal{O}_p[[\tau]]$.

Form the ideal $\mathfrak{a}_{m, \pi} := \{F \in \mathcal{O}_p[[\tau]] \mid \forall d \le m,\; |\operatorname{coeff}_d(F)|_p \le |\pi|_p\}$ and quotient $\varphi : \mathcal{O}_p[[\tau]] \to Q := \mathcal{O}_p[[\tau]] / \mathfrak{a}_{m, \pi}$. Assuming $Q$ is nontrivial (else $\varphi(\sigma(\Psi)) = 0$ trivially):
- Any $x \in \mathcal{O}_p$ with $|x|_p \le |\pi|_p$ satisfies $\varphi(C(x)) = 0$. Since $|p|_p = p^{-1} \le |\pi|_p$, $\operatorname{char}(Q) = p$.
- Any $f \in \mathcal{O}_p[[\tau]]$ with $f(0) = 0$ satisfies $\varphi(f)^{p^n} = 0$ for all $n \ge \lfloor \log_p B \rfloor + 1$ (since $d \le m \implies |d| \le B < p^n \implies \operatorname{coeff}_d(f^{p^n}) = 0$).

Set $t_i := \varphi(\sigma(c_i(S)))$ and $L_i := \varphi(\sigma(c_i(X)))$ in $Q$. From $S - S^{p^e} = X + \pi E$ and $\varphi(C(\pi)) = 0$, we have $t_i - t_i^{p^e} = L_i$, and $t_i^{p^n} = 0$ for all $n \ge \lfloor \log_p B \rfloor + 1$. For any $j \in \mathbb{N}$ with $\mathrm{Odd}(j) \lor p = d$, Lemma 4.4 applied to $g := \varphi \circ C : \mathcal{O}_p \to Q$ gives
$$\sum_{i \in J \times I} L_i^{p^j} L_i = g(\beta)^{p^j} g(\beta) \cdot M \cdot \varphi\!\left(\sum_{(v, k) \in \Phi \times I} Z_{v, k}^{p^j} Z_{(\mathrm{placeOfInt}_s(-p^j) \cdot v,\, k)}\right) = 0,$$
using the null-cone hypothesis on $(Q, \varphi)$ when $j \le \lfloor \log_p B \rfloor$, and nilpotence $\varphi(Z_{v, k})^{p^j} = 0$ when $j > \lfloor \log_p B \rfloor$.

By Lemma 4.2, $\sum_i t_i^{p+1} = 0$ and $\sum_i t_i^{p+p^e} = 0$. Hence $\varphi(\sigma(\Psi)) = g(u_0) \sum_i L_i^2$. In the ramified case ($e = 1 \land p = d$), the $j = 0$ pairing above gives $\sum_i L_i^2 = \sum_i L_i^{p^0} L_i = 0$; in the inert case ($e = 2 \land u_0 = 0$), $g(u_0) = 0$. Thus $\varphi(\sigma(\Psi)) = 0$, i.e.
$$\forall d \le m,\qquad \bigl|\operatorname{coeff}_d(\sigma(\Psi))\bigr|_p \le |\pi|_p = p^{(\chi_K(p) - 1)/2}.$$

**Step 3 (Exponential Integrality via Factorial Bounds, L128–135).**
Substituting $X_x \mapsto \mathrm{seriesToCp}(Z_x)$ into Step 1 yields $\Theta(\varpi \cdot \mathrm{seriesToCp}(Z)) = \exp(\kappa \cdot \mathrm{seriesToCp}(\sigma(\Psi))) \cdot \mathrm{seriesToCp}(\sigma(V))$. Since $\sigma(V) \in \mathcal{O}_p[[\tau]]$, by the Cauchy product it suffices to show $\operatorname{coeff}_d(\exp(\kappa \cdot \mathrm{seriesToCp}(\sigma(\Psi)))) \in \mathcal{O}_p$ for every $d \le m$. Since $\sigma(\Psi)(0) = 0$, this is a finite sum over $k$ of $k$-fold Cauchy products $\frac{\kappa^k}{k!} \prod_{j=0}^{k-1} \operatorname{coeff}_{\ell(j)}(\sigma(\Psi))$ with $\sum_{j=0}^{k-1} \ell(j) = d$. Since every $\ell(j) \le d \le m$, Step 2, $|\kappa|_p |\pi|_p = p^{-1/(p-1)}$, and Lemma 4.5 ($|k!|_p \ge p^{-k/(p-1)}$) give
$$\left|\frac{\kappa^k}{k!} \prod_{j=0}^{k-1} \operatorname{coeff}_{\ell(j)}(\sigma(\Psi))\right|_p \le \frac{|\kappa|_p^k |\pi|_p^k}{p^{-k/(p-1)}} = 1.$$
By ultrametric closure of $\mathcal{O}_p$ under finite sums, $|\operatorname{coeff}_m(\Theta(\varpi \cdot \mathrm{seriesToCp}(Z)))|_p \le 1$.

**Step 4 (Inert-Case Sharp Derivative Support, L136–143).**
If $\chi_K(p) = -1$ and $r = 1$, then $e = 2$, $u_0 = 0$, $|u_1|_p = 1$, and $|\kappa|_p = p^{1 - 1/(p-1)}$. Reducing $\Psi$ modulo $\mathfrak{m}_p$ via $\mathrm{res} : \mathcal{O}_p \to k_p$ (which kills all $x$ with $|x|_p \le |\pi|_p < 1$) and differentiating in characteristic $p$ yields $\partial_x(\overline{\Psi}) = \mathrm{res}(u_1) \sum_{j \in J} \overline{S}_{(j, x_2)}^p C(\mathrm{res}(z_{x_1, j}))$. Applying Lemma 4.3 and Lemma 4.4 (with $g = \mathrm{res}$), and noting that $\mathrm{res}(u_1) \neq 0$, $\mathrm{res}(\beta) \neq 0$ (since $|\beta|_p = r = 1$), and $\mathrm{res}(M) \neq 0$ (since $\gcd(p, M) = 1$), gives the exact support equivalence. $\square$

---

## 6. Complete Proof of Theorem 2 (`CMLattice.jet_theta_prod_integral`)

*(Full derivation in `null_cone_integrality.md`, Block G.2.)*
Let $s_i(f) := f((\iota_p(\bar\delta))^{-1} \sum_x c_{i, x} X_x)$ and $S := \mathcal{O}_p[s_i(f) \mid i \in I,\, f \in C.\mathrm{phiSeriesRing} \cup \{L', \exp(-L)\}]$. By the chain rule, $\partial_x(s_i(f)) = ((\iota_p(\bar\delta))^{-1} c_{i, x} / d) \cdot s_i(d \cdot f')$, where the prefactor lies in $\mathcal{O}_p$ by hypothesis and $s_i(d \cdot f') \in S$ for all three generator classes (using $d L_2 = -(i\sqrt{d})((i\sqrt{d})L_2) \in \mathcal{O}_p$ for $f = L'$). Hence $S$ is closed under all $\partial_x$ and has constant terms in $\mathcal{O}_p$, so $\operatorname{jet}_{\mathbb{C}_p}(\iota_p(Q))(F) \in \mathcal{O}_p$ for every $F \in S$ by induction on $Q$. Finally, `C.rescale_translate_eq_theta_pow_mul` places each factor of the theta product in $S$, so their product lies in $S$. $\square$

---

## 7. Mathematically Valid Illustrative Model

Let $p \equiv 1 \pmod 4$ be prime (e.g. $p = 5$), $\mathcal{O}_p = \mathbb{Z}_p$, $\pi = p$ (modeling the inert case $|\pi|_p = p^{-1}$, $e = 2$), and $\kappa \in \mathbb{C}_p$ with $|\kappa|_p = p^{1 - 1/(p-1)}$ (so $|\kappa \pi|_p = p^{-1/(p-1)}$). Let $S(X) := \sum_{l = 0}^\infty X^{p^{2l}} \in \mathbb{Z}_p[[X]]$, which satisfies $S(0) = 0$ and $S - S^{p^2} = X$ identically. Set
$$\Theta_{\mathrm{toy}}(X_1, X_2) := \exp\!\bigl(\kappa (S(X_1)^{p+1} + S(X_2)^{p+1})\bigr) \in \mathbb{C}_p[[X_1, X_2]].$$
- **Nonintegrality before restriction**: The coefficient of $X_1^{p+1}$ in $\Theta_{\mathrm{toy}}$ is $\kappa$, with $|\kappa|_p = p^{1 - 1/(p-1)} > 1$, so $\Theta_{\mathrm{toy}} \notin \mathcal{O}_p[[X_1, X_2]]$.
- **Nontrivial null-cone substitution**: Since $p \equiv 1 \pmod 4$, there exists $c \in \mathbb{Z}_p$ with $c^2 \equiv -1 \pmod p$ (e.g. $c = 2$ for $p = 5$). Define $Z_1(T) := T$ and $Z_2(T) := c T \in \mathbb{Z}_p[[T]]$ (both have zero constant term). For every odd $j \in \mathbb{N}$, $p^j \equiv 1 \pmod 4$, so $p^j + 1 \equiv 2 \pmod 4$ and $c^{p^j + 1} \equiv c^2 \equiv -1 \pmod p$; thus the diagonal Frobenius pairing vanishes modulo $p$:
  $$Z_1(T)^{p^j + 1} + Z_2(T)^{p^j + 1} = (1 + c^{p^j + 1}) T^{p^j + 1} \equiv 0 \pmod{p \mathbb{Z}_p[[T]]}.$$
- **Cancellation and formal exponential integrality**: Modulo $p$, $c^{p^{2l}} \equiv c \pmod p$ by Fermat's Little Theorem, so $S(cT) \equiv c S(T) \pmod p$ and
  $$\Psi(T, cT) = S(T)^{p+1} + S(cT)^{p+1} \equiv (1 + c^{p+1}) S(T)^{p+1} \equiv 0 \pmod{p \mathbb{Z}_p[[T]]}.$$
  Hence $\Psi(T, cT) = p H(T)$ for $H \in \mathbb{Z}_p[[T]]$ with $H(0) = 0$. Therefore $\kappa \Psi(T, cT) = (\kappa p) H(T)$ with $|\kappa p|_p = p^{-1/(p-1)}$, and for every $m \ge 0$, every $k$-th term of $\operatorname{coeff}_m(\exp((\kappa p) H(T)))$ has norm $\le |\kappa p|_p^k / |k!|_p \le p^{-k/(p-1)} / p^{-k/(p-1)} = 1$. Thus $\Theta_{\mathrm{toy}}(T, cT) \in \mathcal{O}_p[[T]]$.
- **What this model omits from the source theorem**: (i) nontrivial Frobenius partner permutations $\mathrm{pr}_j(v) = \mathrm{placeOfInt}_s(-p^j) \cdot v$ arising from tight-frame orthogonality via `exists_frame_rows_frob`; (ii) the nonreduced quotient $Q = \mathcal{O}_p[[\tau]]/\mathfrak{a}_{m,\pi}$ (needed for truncated $j \le \lfloor \log_p B \rfloor$ and fractional-valuation $\pi$ when $p = d$); (iii) the second term $u_2 S^{p+p^e}$ and ramified quadratic term $u_0 X^2$.

---

## 8. Mathematical Understanding (Six Core Questions)

1. **Why a null cone?** The single-variable normal form leaves an exponential prefactor $\exp(\kappa \psi)$ whose exponent has norm $|\kappa|_p = p^{(1-\chi_K(p))/2 - 1/(p-1)} > 1$ (since $p \ge 13$). In a multivariable product $\Theta(\varpi Z) = \exp(\kappa \Psi(Z)) V(Z)$, integrality up to degree $B$ is obstructed precisely by the failure of $\Psi(Z)$ to be divisible by $\pi$ in degrees $\le B$. The null-cone pairing equations are the exact algebraic locus on which the leading terms of $\Psi(Z)$ cancel modulo $\pi$.
2. **Why Frobenius pairings?** In A1.2, the only nonintegral terms of $\psi \bmod \pi$ are $u_0 X^2$, $u_1 S^{p+1}$, and $u_2 S^{p+p^e}$, where $S - S^{p^e} \equiv X \pmod \pi$. Telescoping $S \equiv \sum_{l} X^{p^{el}}$ expresses $S^{p+1}$ and $S^{p+p^e}$ as bilinear sums of Frobenius powers $X^{p^a} X^{p^b}$. Summing over a tight frame converts these via `exists_frame_rows_frob` into Frobenius pairings $\sum Z_{v, k}^{p^j} Z_{\mathrm{pr}_j(v), k}$ coupling each place $v$ to its Frobenius-conjugate partner $\mathrm{placeOfInt}_s(-p^j) \cdot v$.
3. **Why universal ring-theoretic conditions in `IsIntegralOnNullCone`?** The proof of `thetaProducts_normal_form` instantiates $Q$ as the **nonreduced** quotient $\mathcal{O}_p[[\tau]]/\mathfrak{a}_{m,\pi}$, which contains nilpotent power-series variables (killing $Z^{p^j}$ for $j > \lfloor \log_p B \rfloor$) and nilpotent constants (whenever $|\pi|_p < 1$). Pointwise vanishing over fields would only force membership in the radical $\sqrt{(p, C(\pi))}$, which would NOT imply $\varphi(\sigma(\Psi)) = 0$ in the nonreduced ring $Q$.
4. **Why does one factor of $\pi$ matter?** Because $|\kappa|_p = p^{(1-\chi_K(p))/2 - 1/(p-1)}$ and $|\pi|_p = p^{(\chi_K(p)-1)/2}$, gaining a single factor of $\pi$ lowers the exponent's norm to $|\kappa \pi|_p = p^{-1/(p-1)}$, which is the **exact** threshold where $|(\kappa\pi)^k / k!|_p \le 1$ for all $k \ge 0$ by Legendre's bound $|k!|_p \ge p^{-k/(p-1)}$.
5. **Why are ramified and inert cases different?**
   - **Ramified ($p = d$, $\chi_K(p) = 0$, $e = 1$)**: $|\pi|_p = p^{-1/2}$, $u_0$ may be nonzero, and $p = d$ enables ALL $j \ge 0$ (including $j = 0$ and all even $j$) in $S_B$ and in `exists_frame_rows_frob` (because $g(\sqrt{-d}) = 0$). In particular, $j = 0$ directly kills $\sum L_i^2$ (the $u_0 X^2$ term), and all $j \le \lfloor \log_p B \rfloor$ kill both $\sum t_i^{p+1}$ and $\sum t_i^{2p}$.
   - **Inert ($\chi_K(p) = -1$, $e = 2$)**: $|\pi|_p = p^{-1}$, $u_0 = 0$ (so the $j = 0$ pairing is NOT needed and NOT imposed!), $|u_1|_p = 1$, and only **odd** $j$ appear in $S_B$ because $(-1)^j(-1) = 1$ holds precisely for odd $j$ and $e = 2$ makes every exponent sum $(2a+1)+2b$ and $(2a+1)+2(b+1)$ odd. Moreover, $u_0 = 0$ and $|u_1|_p = 1$ yield the sharp derivative-support characterization (Conjunct 2).
6. **Why is this useful for Schur jets?** Downstream in `JetDivisibility.lean` (`norm_schurJet_le`, A1.5) and `LocalStatement.lean` (L122–130), `thetaProducts_normal_form` supplies `IsIntegralOnNullCone` for $\Theta \in P.\mathrm{thetaProducts}(s, 1, r, I)$ with $\varpi$ ($|\varpi|_p = p^{-\rho_p}$), $\pi$ ($|\pi|_p = p^{(\chi_K(p)-1)/2}$), partner map $\mathrm{pr}_j(v) = \mathrm{placeOfInt}_s(-p^j) \cdot v$, and $S_B = \{j \le \lfloor \log_p B \rfloor \mid \mathrm{Odd}(j) \lor p = d\}$. In A1.4/A1.5, null-coupling tilted matrices $M_{\sigma, h}$ will construct linear forms $Z$ satisfying the universal characteristic-$p$ null-cone condition mod $(p, \pi)$ at controlled determinant cost, converting `IsIntegralOnNullCone` into the Schur-jet $p$-adic valuation lower bound. Separately, Conjunct 2 is consumed in `DepthPairs.lean` (L107) for Katz divisibility sharpness.
