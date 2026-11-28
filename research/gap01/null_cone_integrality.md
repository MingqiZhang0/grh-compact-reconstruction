# GAP-1 (A1.3) — Null-Cone Integrality and Frobenius-Pairing Cancellation (`null_cone_integrality.md`)

**Baseline Commit**: `72fead102f663d5c7a407964a13dc0cf9d977207` (`grh-compact/` only)  
**Status**: `MATHEMATICALLY_RECONSTRUCTED` (Blocks A–G complete and cross-audited against commit `72fead102f663d5c7a407964a13dc0cf9d977207`).  
**Principal Source Files**:
- `src/New/Curve/FormalParameter.lean` (L27–55: `CMLattice.jet_theta_prod_integral`; L101–105: `IsIntegralOnNullCone`)
- `src/New/Curve/ThetaProducts.lean` (L19–143: `sum_pow_eq_zero_of_null`, `coeff_sum_frob_ne_zero_iff`, `Parameters.thetaProducts`, `Parameters.exists_frame_rows_frob`, `Parameters.thetaProducts_normal_form`)

---

## 0. Scope and Key Structural Discovery

Targeted inspection of the frozen Lean source establishes the exact architecture of GAP-1 (A1.3):

1. **`IsIntegralOnNullCone`** (`FormalParameter.lean`, L101–105) defines universal ring-theoretic integrality of $\Theta(\varpi Z)$ in total degree $\le B$ for all substitutions $Z : \Phi \times c \to \mathcal{O}_p[[\tau]]$ with zero constant term whose Frobenius pairings vanish under every ring homomorphism $\varphi : \mathcal{O}_p[[\tau]] \to Q$ into any commutative characteristic-$p$ ring $Q$ killing $\theta$.
2. **`Parameters.thetaProducts_normal_form`** (`ThetaProducts.lean`, L86–143) is the **principal null-cone integrality theorem**. It proves both:
   - For all non-split primes $p$ ($\chi_K(p) \neq 1$), every $r \le 1$, every $\Theta \in P.\mathrm{thetaProducts}(s, 1, r, I)$, and every $B \in \mathbb{N}$, `IsIntegralOnNullCone` holds with partner map $v \mapsto \mathrm{placeOfInt}_s(-p^j) \cdot v$ and exponent set $\{j \le \lfloor \log_p B \rfloor \mid \mathrm{Odd}(j) \lor p = d\}$;
   - In the inert case $\chi_K(p) = -1$ with $r = 1$, a sharp global exponential normal form $\Theta(\varpi z) = \exp(\kappa \Psi) V$ with exact characterization of the nonzero coefficients of $\partial_x \overline{\Psi}$ (via `coeff_sum_frob_ne_zero_iff`).
3. **`CMLattice.jet_theta_prod_integral`** (`FormalParameter.lean`, L27–55) is a **separate, prime-agnostic** jet integrality theorem (valid for every prime $p$, split or non-split, with no null-cone hypothesis), proved by constructing an explicit $\mathcal{O}_p$-subalgebra closed under all partial derivatives $\partial_x$ and having integral constant terms.

*(Detailed reconstructions of Blocks A–G follow below.)*

---

## Block A — Exact Mathematical Definition of `IsIntegralOnNullCone`

**Source**: `src/New/Curve/FormalParameter.lean`, Lines 101–105.

### A.1 Formal Definition

Let $p$ be a rational prime, $\Phi$ and $c$ be finite index sets, $\mathrm{pr} : \mathbb{N} \to \Phi \to \Phi$ be a family of maps (for each $j \in \mathbb{N}$, a partner map $\mathrm{pr}_j : \Phi \to \Phi$), $S \subset \mathbb{N}$ be a finite set of Frobenius exponents, $\varpi \in \mathbb{C}_p$, $\theta \in \mathcal{O}_p = \{x \in \mathbb{C}_p \mid |x|_p \le 1\}$, $B \in \mathbb{N}$, and $\Theta \in \mathbb{C}_p[[\Phi \times c]]$.

We say that $\Theta$ satisfies **`IsIntegralOnNullCone(pr, S, \varpi, \theta, B, \Theta)`** if for every index type $\tau$ (not required to be finite) and every family of formal power series
$$Z = (Z_{\sigma, k})_{(\sigma, k) \in \Phi \times c}, \qquad Z_{\sigma, k} \in \mathcal{O}_p[[\tau]],$$
satisfying:
1. **Zero constant terms**: for every $x = (\sigma, k) \in \Phi \times c$,
   $$Z_x(0) = 0;$$
2. **Universal characteristic-$p$ null-cone vanishing**: for every commutative ring $Q$ of characteristic $p$ and every ring homomorphism $\varphi : \mathcal{O}_p[[\tau]] \to Q$ such that $\varphi(C(\theta)) = 0$ (where $C : \mathcal{O}_p \hookrightarrow \mathcal{O}_p[[\tau]]$ is the constant-series embedding), one has for every $j \in S$:
   $$\varphi\!\left(\sum_{(\sigma, k) \in \Phi \times c} Z_{\sigma, k}^{p^j} \cdot Z_{\mathrm{pr}_j(\sigma), k}\right) = 0;$$

one has the **truncated integrality conclusion**: for every multi-index $m : \tau \to_0 \mathbb{N}$ of total degree $|m| := \sum_{t \in \tau} m(t) \le B$,
$$\left| \operatorname{coeff}_m\!\Bigl(\Theta\bigl(\varpi \cdot \mathrm{seriesToCp}(Z)\bigr)\Bigr) \right|_p \le 1.$$

### A.2 Ring-Theoretic Analysis: Universal Vanishing vs. Pointwise Vanishing

1. **Well-definedness of substitution**: Because $Z_x(0) = 0$ for all $x \in \Phi \times c$, the formal substitution $X_x \mapsto \varpi \cdot \mathrm{seriesToCp}(Z_x)$ into $\Theta \in \mathbb{C}_p[[\Phi \times c]]$ is well-defined (`HasSubst`): for every multi-index $m$, only finitely many monomials of $\Theta$ contribute to the $m$-th coefficient.
2. **Universal ideal membership**: Because $Q$ ranges over **all** commutative rings of characteristic $p$ (in particular, over the universal quotient $\mathcal{O}_p[[\tau]] / (p, C(\theta))$, which is a commutative ring of characteristic $p$ in which $C(\theta) \mapsto 0$), the universal condition (2) is algebraically equivalent to
   $$\sum_{(\sigma, k) \in \Phi \times c} Z_{\sigma, k}^{p^j} \cdot Z_{\mathrm{pr}_j(\sigma), k} \in (p, C(\theta)) \cdot \mathcal{O}_p[[\tau]] \qquad (\forall j \in S).$$
3. **Why nonreduced rings $Q$ are essential**: The definition does **not** restrict $Q$ to fields, integral domains, or reduced rings. In the proof of `thetaProducts_normal_form`, $Q$ is instantiated as the **nonreduced** quotient ring
   $$Q = \mathcal{O}_p[[\tau]] / \mathfrak{a}_{m, \pi}, \qquad \mathfrak{a}_{m, \pi} = \{F \in \mathcal{O}_p[[\tau]] \mid \forall d \le m,\; |F_d|_p \le |\pi|_p\},$$
   which has both nilpotent power-series variables (every $F$ with $F(0) = 0$ satisfies $F^{|m|+1} \in \mathfrak{a}_{m,\pi}$) and nilpotent constants (whenever $|\pi|_p < 1$, any $x \in \mathcal{O}_p$ with $|\pi|_p < |x|_p < 1$ is a nonzero nilpotent in $Q$). Pointwise vanishing over fields would only force membership in the radical $\sqrt{(p, C(\theta))}$, which does not imply membership in $\mathfrak{a}_{m, \pi}$.
4. **No assumption on $\mathrm{pr}_j$**: In the definition, $\mathrm{pr}_j : \Phi \to \Phi$ is an arbitrary map (not required to be a permutation, though in the application $\mathrm{pr}_j(v) = \mathrm{placeOfInt}_s(-p^j) \cdot v$ is translation in the finite abelian group $\Phi$).

---

## Block B — Multivariable Theta Products and Global Factorization

**Sources**: `src/New/Curve/ThetaProducts.lean`, Lines 48–51 (`Parameters.thetaProducts`) and Lines 93–107 (`Parameters.thetaProducts_normal_form` setup); `src/Lib/Weil/Construction/ConjugateJetDefs.lean`, Lines 17–22 (`IsTightFrame`); `src/Lib/CM/LocalHeight/IntegralParameter.lean`, Lines 37–44 (`expSubst_add`, `expSubst_sum`).

### B.1 Definition of `Parameters.thetaProducts`

Fix base parameters $P$, tower index $s \in \mathbb{N}$, rational prime $p$, $p$-adic place $\iota_p : \mathbb{C} \hookrightarrow \mathbb{C}_p$, $\delta \in \mathcal{O}_K$, $r \in \mathbb{R}$, and a finite index set $c$ (written $I$ in `thetaProducts_normal_form`). Let $E = P.E(s) = K(\zeta_{N_1})$, $\Phi = \mathrm{InfinitePlace}(E) \cong \operatorname{Gal}(E/K) \cong (\mathbb{Z}/N_1\mathbb{Z})^\times$, and $C = P.\mathrm{cmCurve}$ (the CM curve $\mathcal{E} = \mathbb{C}/\Omega_0 \mathcal{O}_K$).

A multivariable formal power series $\Theta \in \mathbb{C}_p[[\Phi \times c]]$ belongs to $P.\mathrm{thetaProducts}(s, \delta, r, c)$ if there exist:
- a finite index set $J$;
- a family $w : J \to E$;
- integers $M, n \in \mathbb{N}$ with $\gcd(p, M) = 1$ and $\gcd(p, n) = 1$;
- a scalar $b \in \mathbb{C}$ with $|\iota_p(b)|_p = r$;
- a family of complex translation points $y : J \times c \to \mathbb{C}$ with $n \delta y_i \in C.\Lambda$ for all $i \in J \times c$;

such that:
1. **Tight frame condition** (`IsTightFrame w 1 M`):
   - $\forall j \in J,\; \alpha^{-1} w_j \in \widehat{\mathcal{O}}_E$ (where $\alpha$ is the Weil-data idele of $E$), and
   - $\forall \sigma, \tau \in \Phi,\; \sum_{j \in J} \Phi_\sigma(w_j) \cdot \overline{\Phi_\tau(w_j)} = M \cdot \delta_{\sigma, \tau}$;
2. **Product representation**:
   $$\Theta = \prod_{i = (j, k) \in J \times c} \operatorname{taylorVia}_{\iota_p}\!\bigl(C.\mathrm{twistedTranslate}(1, y_i, C.\theta)\bigr)\!\left( \sum_{\tau \in \Phi} \iota_p\!\bigl(b \cdot \overline{\Phi_\tau(w_j)}\bigr)\, X_{\tau, k} \right).$$

### B.2 Multivariable Factorization (L93–107)

Assume $\chi_K(p) \neq 1$. By `Parameters.thirteen_le_of_chiK_ne_one` (`Different.lean`, L60–61), $p \ge 13$. Applying `CMLattice.exists_formal_parameter` (inherited from A1.1 + A1.2) to $C = P.\mathrm{cmCurve}$, we obtain $e \in \{1,2\}$, $\varpi \in \mathbb{C}_p$, $\pi \in \mathcal{O}_p$, $S, E, R \in \mathcal{O}_p[[X]]$, $u_0, u_1, u_2 \in \mathcal{O}_p$ with:
- $|\varpi|_p = p^{-\rho_p}$, $|\pi|_p = p^{(\chi_K(p)-1)/2}$, $p^{-1} \le |\pi|_p < 1$;
- $S(0) = 0$, $S - S^{p^e} = X + \pi E$ in $\mathcal{O}_p[[X]]$;
- $(e = 1 \land p = d) \lor (e = 2 \land u_0 = 0 \land |u_1|_p = 1)$;
- $\psi_{\mathcal{O}} := u_0 X^2 + u_1 S^{p+1} + u_2 S^{p+p^e} + \pi R \in \mathcal{O}_p[[X]]$ with $\psi_{\mathcal{O}}(0) = 0$.

Now fix a finite set $I$, $r \le 1$, and $\Theta \in P.\mathrm{thetaProducts}(s, 1, r, I)$ with witnesses $(J, w, M, n, b, y)$. Since $\delta = 1$, we have $n y_i \in C.\Lambda$ for all $i \in J \times I$, and $\gcd(p, n) = 1$. By the uniform twisted-translate factorization of A1.2, there exist $N, \kappa \in \mathbb{C}_p$ (independent of $i$) with $|N|_p = 1$ and $|\kappa|_p = p^{(1 - \chi_K(p))/2 - 1/(p-1)}$, together with $v_i \in \mathcal{O}_p[[X]]$ for each $i \in J \times I$, such that
$$\operatorname{rescale}_\varpi\!\bigl(\operatorname{taylorVia}_{\iota_p}(C.\mathrm{twistedTranslate}(1, y_i, C.\theta))\bigr) = \operatorname{rescale}_N\!\bigl(\exp(\kappa \cdot \mathrm{seriesToCp}(\psi_{\mathcal{O}})) \cdot \mathrm{seriesToCp}(v_i)\bigr).$$

Set $\beta := N \cdot \iota_p(b) \in \mathbb{C}_p$. Since $|N|_p = 1$ and $|\iota_p(b)|_p = r \le 1$, we have $|\beta|_p \le 1$, so $\beta \in \mathcal{O}_p$. By `Parameters.exists_frame_rows_frob` (Block D below) applied to $(w, M, \beta)$, there exist integral elements $z_{v, j} \in \mathcal{O}_p$ ($v \in \Phi, j \in J$) satisfying
$$z_{v, j} = \beta \cdot \iota_p\!\bigl(\overline{\Phi_v(w_j)}\bigr) = N \cdot \iota_p\!\bigl(b \cdot \overline{\Phi_v(w_j)}\bigr) \quad \text{in } \mathbb{C}_p.$$

For each $i = (j, k) \in J \times I$, let $c_i : \mathcal{O}_p[[X]] \to \mathcal{O}_p[[\Phi \times I]]$ be the $\mathcal{O}_p$-algebra substitution homomorphism
$$c_i(f) := f\!\left(\sum_{v \in \Phi} z_{v, j}\, X_{v, k}\right),$$
and define
$$\Psi := \sum_{i \in J \times I} c_i(\psi_{\mathcal{O}}) \in \mathcal{O}_p[[\Phi \times I]], \qquad V := \prod_{i \in J \times I} c_i(v_i) \in \mathcal{O}_p[[\Phi \times I]].$$

Then:
1. $\Psi(0) = \sum_i \psi_{\mathcal{O}}(0) = 0$ and $c_i(S)(0) = S(0) = 0$ for all $i$.
2. For each $i = (j, k)$, rescaling $\Theta$ by $\varpi$ replaces $\ell_i(X) = \sum_v \iota_p(b \overline{\Phi_v(w_j)}) X_{v,k}$ by $\varpi \ell_i(X)$. Applying the single-variable identity, the outer $\operatorname{rescale}_N$ absorbs $N$ into $\ell_i(X)$, producing $N \ell_i(X) = \sum_v z_{v,j} X_{v,k} = \mathrm{seriesToCp}(c_i(X))$. Thus the $i$-th factor of $\operatorname{rescale}_\varpi(\Theta)$ equals
   $$\exp\!\bigl(\kappa \cdot \mathrm{seriesToCp}(c_i(\psi_{\mathcal{O}}))\bigr) \cdot \mathrm{seriesToCp}(c_i(v_i)).$$
3. Since every $\kappa \cdot \mathrm{seriesToCp}(c_i(\psi_{\mathcal{O}}))$ has zero constant term, `expSubst_sum` (`IntegralParameter.lean`, L42–44) yields $\prod_i \exp(\kappa \cdot \mathrm{seriesToCp}(c_i(\psi_{\mathcal{O}}))) = \exp(\kappa \cdot \mathrm{seriesToCp}(\Psi))$.
4. Therefore, we obtain the exact global multivariable factorization:
   $$\operatorname{rescale}_\varpi(\Theta) = \exp\!\bigl(\kappa \cdot \mathrm{seriesToCp}(\Psi)\bigr) \cdot \mathrm{seriesToCp}(V).$$

---

## Block C & Block D — Residue-Ring Reduction and Frobenius-Pairing Equations

**Sources**:
- `src/New/Curve/ThetaProducts.lean`, Lines 19–25 (`sum_pow_eq_zero_of_null`), Lines 57–77 (`Parameters.exists_frame_rows_frob`), Lines 108–127 (`thetaProducts_normal_form` cancellation block);
- `src/Lib/CM/LocalHeight/IsogenyIntegrality.lean`, Lines 131–133 (`eq_sum_pow_of_sub_pow_eq`);
- `src/New/Data/WeilDataOfE.lean`, Lines 46–56 (`Parameters.frob_ext`, source-supported).

### D.1 Tight-Frame Row Frobenius Pairings (`Parameters.exists_frame_rows_frob`, L57–77)

**Theorem** (`Parameters.exists_frame_rows_frob`). Let $\chi_K(p) \neq 1$, let $w : J \to E$ satisfy `IsTightFrame w 1 M`, and let $\beta \in \mathcal{O}_p$. Then there exist $z : \Phi \to J \to \mathcal{O}_p$ such that:
1. For all $v \in \Phi$ and $i \in J$, $z_{v, i} = \beta \cdot \iota_p(\overline{\Phi_v(w_i)})$ in $\mathbb{C}_p$;
2. For every commutative ring $Q$ of characteristic $p$ and every ring homomorphism $g : \mathcal{O}_p \to Q$ satisfying
   $$\forall x \in \mathcal{O}_p,\quad |x|_p \le p^{(\chi_K(p) - 1)/2} \implies g(x) = 0,$$
   for every $j \in \mathbb{N}$ with $\mathrm{Odd}(j) \lor p = d$, and for all $v, v' \in \Phi$,
   $$\sum_{i \in J} g(z_{v, i})^{p^j} \cdot g(z_{v', i}) = \begin{cases} g(\beta)^{p^j} g(\beta) \cdot M & \text{if } \mathrm{placeOfInt}_s(-p^j) \cdot v = v', \\ 0 & \text{otherwise.} \end{cases}$$

**Reconstructed Proof**:
1. Set $N_1 := P.N_1(s) \in \mathbb{N}$. Since `IsTightFrame w 1 M` gives $\alpha^{-1} w_i \in \widehat{\mathcal{O}}_E$ and `N₁_mul_α_mem` (`WeilDataOfE.lean`, L219) gives $N_1 \alpha \in \widehat{\mathcal{O}}_E$, we have $N_1 w_i \in E \cap \widehat{\mathcal{O}}_E = \mathcal{O}_E$. Let $x_i \in \mathcal{O}_E$ be the corresponding algebraic integer ($x_i = N_1 w_i$ in $E$).
2. Since $\chi_K(p) \neq 1$, `chiK_eq_one_of_dvd` (`Different.lean`, L55) gives $p \nmid N_1$. Hence $N_1$ is a unit in $\mathcal{O}_p$, so $\beta = N_1 \alpha'$ for some $\alpha' \in \mathcal{O}_p$.
3. For each $v \in \Phi$, the embedding $\iota_p \circ \Phi_v : E \hookrightarrow \mathbb{C}_p$ restricts to a ring homomorphism $f_v : \mathcal{O}_E \to \mathcal{O}_p$ (as $\mathcal{O}_p$ is integrally closed in $\mathbb{C}_p$). Set $z_{v, i} := f_v(\overline{x_i}) \cdot \alpha' \in \mathcal{O}_p$. Since $E$ is a CM field, $\Phi_v(\overline{x_i}) = \overline{\Phi_v(x_i)} = N_1 \overline{\Phi_v(w_i)}$, so in $\mathbb{C}_p$,
   $$z_{v, i} = \iota_p(\overline{\Phi_v(w_i)}) \cdot N_1 \alpha' = \beta \cdot \iota_p(\overline{\Phi_v(w_i)}).$$
4. Let $Q$ be a commutative ring of characteristic $p$, $g : \mathcal{O}_p \to Q$ a ring homomorphism killing all $x \in \mathcal{O}_p$ with $|x|_p \le p^{(\chi_K(p)-1)/2}$, and $j \in \mathbb{N}$ with $\mathrm{Odd}(j) \lor p = d$. Let $u := \mathrm{placeOfInt}_s(-p^j) \in \Phi$ (well-defined as a unit class mod $N_1$ since $p \nmid N_1$).
5. Apply `Parameters.frob_ext` (`WeilDataOfE.lean`, L46–56, source-supported) to $p \nmid N_1$, $g \circ f_v : \mathcal{O}_E \to Q$, exponent $j$, and $(c, e) = (\mathrm{star}, -1)$: the Frobenius identity
   $$\forall y \in \mathcal{O}_E,\qquad (g \circ f_v)(\sigma_u(y)) = (g \circ f_v)(\bar{y})^{p^j}$$
   is equivalent to the two conditions:
   - $(g \circ f_v)(\sigma_u(\zeta_{N_1})) = (g \circ f_v)(\sigma_{\mathrm{placeOfInt}_s(-p^j)}(\zeta_{N_1}))$, which is tautological by definition of $u$;
   - $\chi_K(p)^j \cdot (-1) \cdot (g \circ f_v)(\sqrt{-d}) = (g \circ f_v)(\sqrt{-d})$.
   Check the second condition in both arithmetic cases:
   - **Inert ($p \neq d$, $\chi_K(p) = -1$, $j$ odd)**: $\chi_K(p)^j (-1) = (-1)^j (-1) = 1$.
   - **Ramified ($p = d$, $\chi_K(p) = 0$)**: $|\iota_p(\sqrt{-d})|_p = \sqrt{|{-d}|_p} = p^{-1/2} = p^{(\chi_K(p)-1)/2}$, so $g(f_v(\sqrt{-d})) = 0$ by hypothesis on $g$.
   Thus $g(f_v(\overline{x_i}))^{p^j} = g(f_v(\sigma_u(x_i)))$ for all $i \in J$.
6. Using $\Phi_v \circ \sigma_u = \Phi_{u \cdot v}$ (`phi_mul`) and the tight-frame identity $\sum_{i \in J} \Phi_{u \cdot v}(w_i) \overline{\Phi_{v'}(w_i)} = M \cdot \delta_{u \cdot v, v'}$, we obtain in $\mathcal{O}_p$ (since $\mathcal{O}_p \hookrightarrow \mathbb{C}_p$ is injective):
   $$\sum_{i \in J} f_v(\sigma_u(x_i)) \cdot f_{v'}(\overline{x_i}) = N_1^2 M \cdot \delta_{u \cdot v, v'}.$$
7. Applying $g$ and multiplying by $g(\alpha')^{p^j} g(\alpha')$, and using Fermat's Little Theorem $g(N_1)^{p^j} = g(N_1)$ in $\operatorname{char} Q = p$ (so $g(\alpha')^{p^j} g(\alpha') g(N_1)^2 = (g(N_1) g(\alpha'))^{p^j} (g(N_1) g(\alpha')) = g(\beta)^{p^j} g(\beta)$), we conclude:
   $$\sum_{i \in J} g(z_{v, i})^{p^j} g(z_{v', i}) = \delta_{u \cdot v, v'} \cdot g(\beta)^{p^j} g(\beta) \cdot M. \qquad \square$$

### D.2 Characteristic-$p$ Cancellation Lemma (`sum_pow_eq_zero_of_null`, L19–25)

**Lemma** (`sum_pow_eq_zero_of_null`). Let $Q$ be a commutative ring of characteristic $p$, $J$ a finite index set, $B, e \in \mathbb{N}$, $\rho$ a proposition, and $t, L : J \to Q$ such that:
1. $(e = 1 \land \rho) \lor e = 2$;
2. $\forall i \in J,\; t_i - t_i^{p^e} = L_i$;
3. $\forall i \in J,\; \forall n \ge B,\; t_i^{p^n} = 0$;
4. $\forall j \in \mathbb{N},\; (\mathrm{Odd}(j) \lor \rho) \implies \sum_{i \in J} L_i^{p^j} L_i = 0$.

Then $\sum_{i \in J} t_i^{p+1} = 0$ and $\sum_{i \in J} t_i^{p + p^e} = 0$.

**Reconstructed Proof**:
1. **Telescoping identity** (`eq_sum_pow_of_sub_pow_eq`, `IsogenyIntegrality.lean`, L131–133): In characteristic $p$, raising $t_i - t_i^{p^e} = L_i$ to the $p^{el}$-th power gives $t_i^{p^{el}} - t_i^{p^{e(l+1)}} = L_i^{p^{el}}$. Summing over $0 \le l < B$ telescopes to
   $$t_i = \sum_{l = 0}^{B - 1} L_i^{p^{el}} + t_i^{p^{eB}}.$$
   Since $e \ge 1$, we have $eB \ge B$, so $t_i^{p^{eB}} = 0$ by (3), leaving $t_i = \sum_{l = 0}^{B - 1} L_i^{p^{el}}$.
2. **Diagonal induction claim**: For all $a, b \in \mathbb{N}$ with $\mathrm{Odd}(a + b) \lor \rho$,
   $$\sum_{i \in J} L_i^{p^a} L_i^{p^b} = 0.$$
   *Proof*: By induction on $\min(a, b)$ (`Nat.recDiagAux`):
   - If $b = 0$: $\mathrm{Odd}(a) \lor \rho$, so $\sum_i L_i^{p^a} L_i = 0$ by (4).
   - If $a = 0$: $\mathrm{Odd}(b) \lor \rho$, so $\sum_i L_i L_i^{p^b} = \sum_i L_i^{p^b} L_i = 0$ by (4).
   - Inductive step $(a+1, b+1)$: $\mathrm{Odd}((a+1)+(b+1)) \lor \rho \implies \mathrm{Odd}(a+b) \lor \rho$, so by the induction hypothesis $\sum_i L_i^{p^a} L_i^{p^b} = 0$. Raising to the $p$-th power in characteristic $p$ gives
     $$\sum_{i \in J} L_i^{p^{a+1}} L_i^{p^{b+1}} = \left(\sum_{i \in J} L_i^{p^a} L_i^{p^b}\right)^p = 0^p = 0.$$
3. **Conclusion**: Using Freshman's Dream $t_i^p = \sum_{a < B} L_i^{p^{ea + 1}}$ and $t_i^{p^e} = \sum_{b < B} L_i^{p^{e(b+1)}}$, expand and interchange finite sums:
   $$\sum_{i \in J} t_i^{p+1} = \sum_{a = 0}^{B-1} \sum_{b = 0}^{B-1} \sum_{i \in J} L_i^{p^{ea+1}} L_i^{p^{eb}}, \qquad \sum_{i \in J} t_i^{p+p^e} = \sum_{a = 0}^{B-1} \sum_{b = 0}^{B-1} \sum_{i \in J} L_i^{p^{ea+1}} L_i^{p^{e(b+1)}}.$$
   When $e = 2$, both exponent sums $(2a+1) + 2b$ and $(2a+1) + 2(b+1)$ are odd; when $e = 1 \land \rho$, $\rho$ holds. In either case, every inner sum over $i \in J$ vanishes by Step 2. $\square$

---

## Block E — Cancellation of the Exceptional Exponent Modulo $\mathfrak{a}_{m, \pi}$

**Source**: `src/New/Curve/ThetaProducts.lean`, Lines 108–127.

Fix $B \in \mathbb{N}$, an index type $\tau$, a family $Z : \Phi \times I \to \mathcal{O}_p[[\tau]]$ with $Z_x(0) = 0$ satisfying the universal null-cone hypothesis for $S_B := \{j \le \lfloor \log_p B \rfloor \mid \mathrm{Odd}(j) \lor p = d\}$ and $\theta = \pi$, and a multi-index $m : \tau \to_0 \mathbb{N}$ with $|m| \le B$.

Let $\sigma : \mathcal{O}_p[[\Phi \times I]] \to \mathcal{O}_p[[\tau]]$ be the substitution homomorphism $f \mapsto f(Z)$.

**Proposition (Divisibility of $\sigma(\Psi)$ on multi-indices $d \le m$, `hT` at L112)**.
For every multi-index $d \le m$ (componentwise),
$$\bigl|\operatorname{coeff}_d(\sigma(\Psi))\bigr|_p \le |\pi|_p = p^{(\chi_K(p) - 1)/2}.$$

**Reconstructed Proof**:
1. **Construction of the nonreduced quotient ring $Q$** (L109–111): Define the ideal
   $$\mathfrak{a}_{m, \pi} := \bigl\{ F \in \mathcal{O}_p[[\tau]] \;\big|\; \forall d \le m,\; |\operatorname{coeff}_d(F)|_p \le |\pi|_p \bigr\} \trianglelefteq \mathcal{O}_p[[\tau]],$$
   (corresponding to the Mathlib `MvPowerSeries.LinearTopology.basis` neighborhood for the valuation ideal $\{x \in \mathcal{O}_p \mid |x|_p \le |\pi|_p\}$ and multi-index $m$). Let $Q := \mathcal{O}_p[[\tau]] / \mathfrak{a}_{m, \pi}$ with quotient homomorphism $\varphi : \mathcal{O}_p[[\tau]] \to Q$, so $\ker \varphi = \mathfrak{a}_{m, \pi}$. We must show $\varphi(\sigma(\Psi)) = 0$.
2. **Nontriviality and characteristic $p$** (L113–115): If $Q$ is trivial, $\varphi(\sigma(\Psi)) = 0$ is immediate. Assume $Q$ is nontrivial. For any $x \in \mathcal{O}_p$, $|x|_p \le |\pi|_p \implies C(x) \in \mathfrak{a}_{m,\pi} \implies \varphi(C(x)) = 0$ (call this `K0`). Since $|p|_p = p^{-1} \le |\pi|_p$ (inherited from A1.1), `K0` gives $\varphi(C(p)) = 0$, so $\operatorname{char}(Q) = p$.
3. **Nilpotence above $\lfloor \log_p B \rfloor$** (`t0`, L116–118): Let $f \in \mathcal{O}_p[[\tau]]$ satisfy $f(0) = 0$, and let $n \ge \lfloor \log_p B \rfloor + 1$. Then $B < p^n$ (since $p > 1$). For every $d \le m$, $|d| \le |m| \le B < p^n$, hence $\operatorname{coeff}_d(f^{p^n}) = 0$. Thus $f^{p^n} \in \ker \varphi$, i.e. $\varphi(f)^{p^n} = 0$.
4. **Setup for `sum_pow_eq_zero_of_null`** (L119–122): For each $i = (j', k) \in J \times I$, set
   $$t_i := \varphi(\sigma(c_i(S))) \in Q, \qquad L_i := \varphi(\sigma(c_i(X))) = \sum_{v \in \Phi} (\varphi \circ C)(z_{v, j'}) \cdot \varphi(Z_{v, k}) \in Q.$$
   - Applying $\varphi \circ \sigma \circ c_i$ to $S - S^{p^e} = X + \pi E$ and using $\varphi(C(\pi)) = 0$ gives $t_i - t_i^{p^e} = L_i$.
   - Since $\sigma(c_i(S))(0) = 0$, `t0` gives $t_i^{p^n} = 0$ for all $n \ge \lfloor \log_p B \rfloor + 1$.
5. **Verification of all Frobenius pairings $\sum_i L_i^{p^j} L_i = 0$ for $\mathrm{Odd}(j) \lor p = d$** (L122–125):
   Using Freshman's Dream in $\operatorname{char} Q = p$ and applying `exists_frame_rows_frob` to $g := \varphi \circ C : \mathcal{O}_p \to Q$ (which kills all $x$ with $|x|_p \le |\pi|_p = p^{(\chi_K(p)-1)/2}$ by `K0`):
   $$\sum_{i = (j', k) \in J \times I} L_i^{p^j} L_i = \sum_{k \in I} \sum_{v, v' \in \Phi} \left(\sum_{j' \in J} g(z_{v, j'})^{p^j} g(z_{v', j'})\right) \varphi(Z_{v, k})^{p^j} \varphi(Z_{v', k})$$
   $$= g(\beta)^{p^j} g(\beta) \cdot M \cdot \varphi\!\left(\sum_{(v, k) \in \Phi \times I} Z_{v, k}^{p^j} Z_{(\mathrm{placeOfInt}_s(-p^j) \cdot v,\, k)}\right).$$
   - If $j \le \lfloor \log_p B \rfloor$, then $j \in S_B$, so the last factor vanishes by the universal null-cone hypothesis applied to $(Q, \varphi)$ (since $\varphi(C(\pi)) = 0$).
   - If $j > \lfloor \log_p B \rfloor$, then $j \ge \lfloor \log_p B \rfloor + 1$, so every $\varphi(Z_{v, k})^{p^j} = 0$ by `t0` (as $Z_{v, k}(0) = 0$).
   Hence $\sum_{i \in J \times I} L_i^{p^j} L_i = 0$ for all $j$ with $\mathrm{Odd}(j) \lor p = d$.
6. **Cancellation of $\varphi(\sigma(\Psi))$ in both arithmetic cases** (L121, L126–127):
   By `sum_pow_eq_zero_of_null` (with $B_{\text{nil}} = \lfloor \log_p B \rfloor + 1$ and $\rho = (p = d)$), we have $\sum_i t_i^{p+1} = 0$ and $\sum_i t_i^{p+p^e} = 0$. Therefore:
   $$\varphi(\sigma(\Psi)) = g(u_0) \sum_{i \in J \times I} L_i^2 + g(u_1) \sum_{i \in J \times I} t_i^{p+1} + g(u_2) \sum_{i \in J \times I} t_i^{p+p^e} + g(\pi) \varphi(\sigma(\sum_i c_i(R))) = g(u_0) \sum_{i \in J \times I} L_i^2.$$
   - **Ramified case ($e = 1 \land p = d$)**: Since $p = d$ holds, Step 5 applies to $j = 0$, giving $\sum_i L_i^2 = \sum_i L_i^{p^0} L_i = 0$ directly (via the $j = 0$ pairing $\sum Z_{v,k} Z_{-v, k} = 0$ in $Q$). Thus $\varphi(\sigma(\Psi)) = 0$.
   - **Inert case ($e = 2 \land u_0 = 0 \land |u_1|_p = 1$)**: Since $u_0 = 0$, $g(u_0) = 0$, so $\varphi(\sigma(\Psi)) = 0$ directly.

   Hence $\sigma(\Psi) \in \ker \varphi = \mathfrak{a}_{m, \pi}$, proving $|\operatorname{coeff}_d(\sigma(\Psi))|_p \le |\pi|_p$ for all $d \le m$. $\square$

---

## Block F — Exponential Integrality and Factorial Denominators

**Sources**:
- `src/New/Curve/ThetaProducts.lean`, Lines 128–135;
- `src/Lib/CM/LocalHeight/IntegralParameter.lean`, Lines 51–59 (`padicValNat_factorial_mem_Icc`, `rpow_le_norm_factorial`).

### F.1 Legendre Bound for Factorial Norms (`padicValNat_factorial_mem_Icc` & `rpow_le_norm_factorial`)

**Lemma** (`padicValNat_factorial_mem_Icc`, `IntegralParameter.lean`, L51–55). Let $p$ be prime and $n, K \in \mathbb{N}$ with $n < p^K$. Then
$$\frac{n}{p - 1} - K \le v_p(n!) \le \frac{n}{p - 1}.$$

**Reconstructed Proof**: By Legendre's formula, $(p - 1) v_p(n!) = n - s_p(n)$, where $s_p(n) = \sum_{j=0}^{L-1} a_j$ is the sum of the base-$p$ digits of $n$ (with $L \le K$ since $n < p^K$, and $0 \le a_j \le p - 1$). Since $0 \le s_p(n) \le L (p - 1) \le K (p - 1)$, we have
$$n - K(p - 1) \le (p - 1) v_p(n!) \le n,$$
and dividing by $p - 1 > 0$ yields the result. $\square$

**Corollary** (`rpow_le_norm_factorial`, `IntegralParameter.lean`, L57–59). For every $n \in \mathbb{N}$ and prime $p$,
$$p^{-n/(p - 1)} \le |n!|_p.$$

**Proof**: Choosing $K = n$ (so $n < p^n$ as $p \ge 2$), the upper bound $v_p(n!) \le n/(p - 1)$ gives $|n!|_p = p^{-v_p(n!)} \ge p^{-n/(p - 1)}$. $\square$

### F.2 Formal Exponential Integrality Up to Degree $B$ (`ThetaProducts.lean`, L128–135)

Applying the formal substitution $X_x \mapsto \mathrm{seriesToCp}(Z_x)$ (well-defined since $Z_x(0) = 0$) to the global factorization $\operatorname{rescale}_\varpi(\Theta) = \exp(\kappa \cdot \mathrm{seriesToCp}(\Psi)) \cdot \mathrm{seriesToCp}(V)$ from Block B gives
$$\Theta\bigl(\varpi \cdot \mathrm{seriesToCp}(Z)\bigr) = \exp\!\bigl(\kappa \cdot \mathrm{seriesToCp}(\sigma(\Psi))\bigr) \cdot \mathrm{seriesToCp}(\sigma(V)),$$
where $\sigma(\Psi)(0) = 0$ and $\sigma(V) \in \mathcal{O}_p[[\tau]]$.

For any multi-index $m : \tau \to_0 \mathbb{N}$ with $|m| \le B$:
1. By the Cauchy product formula,
   $$\operatorname{coeff}_m\!\Bigl(\Theta\bigl(\varpi \cdot \mathrm{seriesToCp}(Z)\bigr)\Bigr) = \sum_{d_1 + d_2 = m} \operatorname{coeff}_{d_1}\!\Bigl(\exp\!\bigl(\kappa \cdot \mathrm{seriesToCp}(\sigma(\Psi))\bigr)\Bigr) \cdot \operatorname{coeff}_{d_2}\!\bigl(\mathrm{seriesToCp}(\sigma(V))\bigr).$$
   Since $\sigma(V) \in \mathcal{O}_p[[\tau]]$, every $\operatorname{coeff}_{d_2}(\mathrm{seriesToCp}(\sigma(V))) \in \mathcal{O}_p$. By closure of $\mathcal{O}_p$ under finite sums and products, it suffices to prove that for every $d \le m$, $\operatorname{coeff}_d(\exp(\kappa \cdot \mathrm{seriesToCp}(\sigma(\Psi)))) \in \mathcal{O}_p$.
2. Because $(\kappa \cdot \mathrm{seriesToCp}(\sigma(\Psi)))(0) = 0$, the formal power-series substitution formula (`PowerSeries.coeff_subst`) expresses the $d$-th coefficient as a **finite** sum over $k \in \mathbb{N}$ (terms with $k > |d|$ vanish identically):
   $$\operatorname{coeff}_d\!\Bigl(\exp\!\bigl(\kappa \cdot \mathrm{seriesToCp}(\sigma(\Psi))\bigr)\Bigr) = \sum_{k \ge 0}^{\mathrm{fin}} \frac{\kappa^k}{k!} \operatorname{coeff}_d\!\bigl(\mathrm{seriesToCp}(\sigma(\Psi))^k\bigr).$$
3. Expanding $\operatorname{coeff}_d(\sigma(\Psi)^k)$ via the $k$-fold Cauchy product (`coeff_pow`) yields
   $$\frac{\kappa^k}{k!} \operatorname{coeff}_d\!\bigl(\sigma(\Psi)^k\bigr) = \sum_{\substack{\ell : \mathrm{Fin}\, k \to (\tau \to_0 \mathbb{N}) \\ \sum_{j=0}^{k-1} \ell(j) = d}} \frac{\kappa^k}{k!} \prod_{j = 0}^{k - 1} \operatorname{coeff}_{\ell(j)}\!\bigl(\sigma(\Psi)\bigr).$$
4. For every tuple $\ell$ with $\sum_{j=0}^{k-1} \ell(j) = d$ and every $j \in \mathrm{Fin}\, k$, we have $\ell(j) \le d \le m$ componentwise. Therefore Block E (`hT`) gives $|\operatorname{coeff}_{\ell(j)}(\sigma(\Psi))|_p \le |\pi|_p = p^{(\chi_K(p)-1)/2}$. Combining this with $|\kappa|_p = p^{(1 - \chi_K(p))/2 - 1/(p-1)}$ (so $|\kappa|_p |\pi|_p = p^{-1/(p-1)}$) and `rpow_le_norm_factorial` ($|k!|_p \ge p^{-k/(p-1)}$):
   $$\left|\frac{\kappa^k}{k!} \prod_{j = 0}^{k - 1} \operatorname{coeff}_{\ell(j)}\!\bigl(\sigma(\Psi)\bigr)\right|_p \le \frac{|\kappa|_p^k \cdot |\pi|_p^k}{p^{-k/(p-1)}} = \frac{p^{-k/(p-1)}}{p^{-k/(p-1)}} = 1.$$
5. Since $\mathcal{O}_p$ is closed under finite sums, $\operatorname{coeff}_d(\exp(\kappa \cdot \mathrm{seriesToCp}(\sigma(\Psi)))) \in \mathcal{O}_p$ for all $d \le m$, and hence
   $$\left|\operatorname{coeff}_m\!\Bigl(\Theta\bigl(\varpi \cdot \mathrm{seriesToCp}(Z)\bigr)\Bigr)\right|_p \le 1.$$

**Remark (Formal vs. Analytic Exponential)**: At the critical valuation $v_p(\kappa\pi) = \frac{1}{p-1}$, the $p$-adic exponential series $\exp(T)$ does **not** converge analytically on the closed disk $|T|_p \le p^{-1/(p-1)}$ (its radius of convergence is strictly $p^{-1/(p-1)}$). The argument above proves **formal power-series integrality** for each fixed multi-index $m$ with $|m| \le B$: because $\sigma(\Psi)(0) = 0$, only finitely many powers $k \le |d| \le |m|$ contribute to the $d$-th coefficient, so no convergence of an infinite series in $\mathbb{C}_p$ is required or claimed.

---

## Block G.1 — Inert-Case Derivative Support Characterization (`coeff_sum_frob_ne_zero_iff` & `thetaProducts_normal_form` L136–143)

**Sources**: `src/New/Curve/ThetaProducts.lean`, Lines 30–39 and 136–143.

### Lemma (`coeff_sum_frob_ne_zero_iff`, L30–39)
Let $Q$ be a commutative ring of prime characteristic $p$, $\Phi, J$ finite index sets, $I$ an index set, $r : \Phi \to J \to Q$, $t : J \to Q[[\Phi \times I]]$, $x \in \Phi$, $c \in I$, such that $t_i(0) = 0$ and $t_i - t_i^{p^2} = \sum_{v \in \Phi} C(r_{v, i}) X_{v, c}$ for all $i \in J$. Then for every multi-index $d : \Phi \times I \to_0 \mathbb{N}$,
$$\operatorname{coeff}_d\!\left(\sum_{i \in J} t_i^p \cdot C(r_{x, i})\right) \neq 0 \iff \exists n \in \mathbb{N},\; \exists y \in \Phi,\quad \sum_{i \in J} r_{y, i}^{p^{2n+1}} r_{x, i} \neq 0 \;\land\; d = \mathbf{e}_{(y, c)} \cdot p^{2n+1}.$$

**Reconstructed Proof**:
1. Since $Q[[\Phi \times I]]$ has characteristic $p$, applying `eq_sum_pow_of_sub_pow_eq` with $e = 2$ and $B = |d|$, and raising to the $p$-th power via Freshman's Dream, gives
   $$t_i^p = \sum_{l = 0}^{|d|-1} \sum_{v \in \Phi} C(r_{v, i}^{p^{2l+1}}) X_{v, c}^{p^{2l+1}} + t_i^{p^{2|d|+1}}.$$
2. Since $t_i(0) = 0$ and $|d| < p^{|d|} \le p^{2|d|+1}$, $\operatorname{coeff}_d(t_i^{p^{2|d|+1}}) = 0$.
3. Multiplying by $C(r_{x, i})$, summing over $i \in J$, and interchanging sums gives
   $$\operatorname{coeff}_d\!\left(\sum_{i \in J} t_i^p \cdot C(r_{x, i})\right) = \sum_{l = 0}^{|d|-1} \sum_{v \in \Phi} \left(\sum_{i \in J} r_{v, i}^{p^{2l+1}} r_{x, i}\right) \delta_{d,\, \mathbf{e}_{(v, c)} \cdot p^{2l+1}}.$$
4. If the LHS is nonzero, some term $(l, v)$ is nonzero, giving $n = l, y = v$. Conversely, if $d = \mathbf{e}_{(y, c)} \cdot p^{2n+1}$ with $\sum_i r_{y, i}^{p^{2n+1}} r_{x, i} \neq 0$, then $|d| = p^{2n+1} > n$ so $(n, y)$ lies in the summation range, and the map $(l, v) \mapsto \mathbf{e}_{(v, c)} \cdot p^{2l+1}$ is injective (since $p > 1$), so the sum equals $\sum_i r_{y, i}^{p^{2n+1}} r_{x, i} \neq 0$. $\square$

### Completion of the Inert-Case Conjunct of `thetaProducts_normal_form` (L136–143)
Assume $\chi_K(p) = -1$ and $r = 1$. From Block B we already have $\kappa, \Psi, V$ with $|\kappa|_p = p^{1 - 1/(p-1)}$, $\Psi(0) = 0$, and $\operatorname{rescale}_\varpi(\Theta) = \exp(\kappa \cdot \mathrm{seriesToCp}(\Psi)) \cdot \mathrm{seriesToCp}(V)$.
1. Since $\chi_K(p) = -1 \implies p \neq d$, the A1.2 dichotomy yields $e = 2$, $u_0 = 0$, and $|u_1|_p = 1$.
2. Let $\mathrm{res} : \mathcal{O}_p \to k_p$ be the residue-field map. Since $|\pi|_p < 1$, every $x \in \mathcal{O}_p$ with $|x|_p \le |\pi|_p$ is a non-unit, so $\mathrm{res}(x) = 0$.
3. Fix $x = (x_1, x_2) \in \Phi \times I$ and $d : \Phi \times I \to_0 \mathbb{N}$. Write $\overline{\Psi} = \Psi.\mathrm{map}(\mathrm{res}) \in k_p[[\Phi \times I]]$ and $\overline{S}_i = c_i(S).\mathrm{map}(\mathrm{res})$. Reducing $c_i(S - S^{p^2}) = c_i(X + \pi E)$ modulo $\mathfrak{m}_p$ gives $\overline{S}_{(j, k)} - \overline{S}_{(j, k)}^{p^2} = \sum_{v \in \Phi} C(\mathrm{res}(z_{v, j})) X_{v, k}$.
4. Differentiating with respect to $X_x$ in $\operatorname{char} k_p = p$ kills $\overline{S}_i^{p^2}$ and yields $\partial_x(\overline{S}_{(j, k)}) = \delta_{k, x_2} C(\mathrm{res}(z_{x_1, j}))$.
5. Similarly, since $u_0 = 0$, $\mathrm{res}(\pi) = 0$, $\partial_x(\overline{S}_i^{p+1}) = \overline{S}_i^p \partial_x(\overline{S}_i)$, and $\partial_x(\overline{S}_i^{p+p^2}) = 0$ in characteristic $p$, we obtain
   $$\partial_x(\overline{\Psi}) = \mathrm{res}(u_1) \sum_{j \in J} \overline{S}_{(j, x_2)}^p \cdot C(\mathrm{res}(z_{x_1, j})).$$
6. Since $|u_1|_p = 1$, $\mathrm{res}(u_1) \neq 0$ in the field $k_p$. By `coeff_sum_frob_ne_zero_iff` and `exists_frame_rows_frob` (applied to $g = \mathrm{res}$), $\operatorname{coeff}_d(\partial_x \overline{\Psi}) \neq 0$ iff there exist $n \in \mathbb{N}$ and $y_1 \in \Phi$ such that $d = \mathbf{e}_{(y_1, x_2)} \cdot p^{2n+1}$ and
   $$\delta_{\mathrm{placeOfInt}_s(-p^{2n+1}) \cdot y_1,\, x_1} \cdot \mathrm{res}(\beta)^{p^{2n+1}+1} \cdot \mathrm{res}(M) \neq 0.$$
7. Since $|\beta|_p = |N|_p \cdot r = 1$ and $\gcd(p, M) = 1$, both $\mathrm{res}(\beta)$ and $\mathrm{res}(M)$ are nonzero in $k_p$. Writing $j = 2n+1$ and $y = (y_1, x_2)$, this is equivalent to
   $$\exists j \in \mathbb{N},\; \exists y \in \Phi \times I,\quad \mathrm{Odd}(j) \;\land\; (\mathrm{placeOfInt}_s(-p^j) \cdot y_1, y_2) = x \;\land\; d = \mathbf{e}_y \cdot p^j. \qquad \square$$

---

## Block G.2 — Prime-Agnostic Jet Integrality Theorem (`CMLattice.jet_theta_prod_integral`)

**Source**: `src/New/Curve/FormalParameter.lean`, Lines 27–55.  
**Downstream Call Site**: `src/New/Curve/ConjugatesOfJets.lean`, Lines 89–96 (`norm_jet_jetSeries_le_one`).

### Exact Statement
Let $C$ be a CM lattice for $K = \mathbb{Q}(\sqrt{-d})$ ($d \equiv 7 \pmod 8$ prime), $p$ **any** rational prime (split, inert, or ramified), $\iota_p : \mathbb{C} \hookrightarrow \mathbb{C}_p$ a $p$-adic place, $I$ and $\sigma$ finite index sets, $c : I \to \sigma \to \mathbb{C}_p$, $\delta \in \mathcal{O}_K \subset \mathbb{C}$ with $\delta \neq 0$, and $y : I \to \mathbb{C}$ such that:
1. $\forall i \in I,\; \forall x \in \sigma,\; \bigl|(\iota_p(\bar\delta))^{-1} c_{i, x} / d\bigr|_p \le 1$;
2. $\forall i \in I,\; \delta \cdot y_i \in C.\Lambda$.

Then for every multivariable polynomial $Q \in (\iota_p^{-1}\mathcal{O}_p)[\sigma]$ (mapped into $\mathbb{C}_p[\sigma]$ via $\iota_p$),
$$\operatorname{jet}_{\mathbb{C}_p}\!\bigl(\iota_p(Q)\bigr)\!\left(\prod_{i \in I} \operatorname{taylorVia}_{\iota_p}\!\bigl(C.\mathrm{twistedTranslate}(1, y_i, C.\theta)\bigr)\!\left(\sum_{x \in \sigma} c_{i, x} X_x\right)\right) \in \mathcal{O}_p.$$

### Reconstructed Proof (L31–55)
1. **Log-theta data**: By `C.exists_log_theta` (`LogTheta.lean`, L144–178, source-supported), there exist $L \in \mathbb{C}_p[[X]]$ and $L_2 \in \mathbb{C}_p$ such that $L(0) = 0$, $L'(0) = 0$, $\operatorname{taylorVia}_{\iota_p}(C.\theta) = \exp(-L)$, $L'' = L_2 + \operatorname{taylorVia}_{\iota_p}(C.\mathrm{translatedWp})$, and $|\iota_p(i\sqrt{d}) L_2|_p \le 1$.
2. **Differential-closed $\mathcal{O}_p$-subalgebra $S$**: For each $i \in I$, let $s_i : \mathbb{C}_p[[X]] \to \mathbb{C}_p[[\sigma]]$ be the substitution homomorphism
   $$s_i(f) := f\!\left((\iota_p(\bar\delta))^{-1} \sum_{x \in \sigma} c_{i, x} X_x\right)$$
   (well-defined since the substituted linear series has zero constant term). Define the $\mathcal{O}_p$-subalgebra
   $$S := \mathcal{O}_p\!\left[\, s_i(f) \;\big|\; i \in I,\; f \in C.\mathrm{phiSeriesRing} \cup \{L',\, \exp(-L)\} \,\right] \subset \mathbb{C}_p[[\sigma]].$$
3. **Closure of $S$ under constant-term integrality and partial derivatives** (`h`, L36–51): We prove by $\mathcal{O}_p$-algebra induction that every $F \in S$ satisfies $F(0) \in \mathcal{O}_p$ and $\partial_x F \in S$ for all $x \in \sigma$.
   - Constants $a \in \mathcal{O}_p$ satisfy $a(0) = a \in \mathcal{O}_p$ and $\partial_x a = 0 \in S$; sums and products are preserved by evaluation at $0$ and the Leibniz rule.
   - For a generator $s_i(f)$, the chain rule gives
     $$\partial_x(s_i(f)) = \left(\frac{(\iota_p(\bar\delta))^{-1} c_{i, x}}{d}\right) \cdot s_i(d \cdot f').$$
     By hypothesis (1), $(\iota_p(\bar\delta))^{-1} c_{i, x} / d \in \mathcal{O}_p$, so it suffices to check $f(0) \in \mathcal{O}_p$ and $s_i(d \cdot f') \in S$ for each generator type:
     - **$f \in C.\mathrm{phiSeriesRing}$**: $f(0) \in \mathcal{O}_p$ (by `C.isSeriesGenerator_translatedWpDeriv.norm_coeff_le_one`) and $f' \in C.\mathrm{phiSeriesRing}$ (by `C.deriv_mem_phiSeriesRing`), hence $d \cdot f' \in C.\mathrm{phiSeriesRing}$ and $s_i(d \cdot f') \in S$.
     - **$f = L'$**: $L'(0) = 0 \in \mathcal{O}_p$. For $d \cdot L'' = d L_2 + d \cdot \operatorname{taylorVia}_{\iota_p}(C.\mathrm{translatedWp})$, write $d L_2 = -(i\sqrt{d}) \cdot ((i\sqrt{d}) L_2)$: since $|\iota_p(i\sqrt{d})|_p \le 1$ (`C.norm_le_one_of_isogeny`) and $|\iota_p(i\sqrt{d}) L_2|_p \le 1$, we have $d L_2 \in \mathcal{O}_p$, hence $d L_2 \in C.\mathrm{phiSeriesRing}$. Since $\operatorname{taylorVia}_{\iota_p}(C.\mathrm{translatedWp}) \in C.\mathrm{phiSeriesRing}$ (`taylorVia_translatedWp_mem_phiSeriesRing`), we get $d \cdot L'' \in C.\mathrm{phiSeriesRing}$, so $s_i(d \cdot L'') \in S$.
     - **$f = \exp(-L)$**: $\exp(-L)(0) = 1 \in \mathcal{O}_p$, and $(\exp(-L))' = -L' \cdot \exp(-L)$, so $s_i(d \cdot (\exp(-L))') = -d \cdot s_i(L') \cdot s_i(\exp(-L)) \in S$.
4. **Jet integrality on $S$** (L52): By induction on the polynomial $Q \in (\iota_p^{-1}\mathcal{O}_p)[\sigma]$, using $\operatorname{jet}(P \cdot X_x, F) = \operatorname{jet}(P, \partial_x F)$ and $\operatorname{jet}(a, F) = a \cdot F(0)$, Step 3 implies $\operatorname{jet}_{\mathbb{C}_p}(\iota_p(Q))(F) \in \mathcal{O}_p$ for all $F \in S$.
5. **Membership of the theta product in $S$** (L53–55): Since $0 \neq \delta \in \mathcal{O}_K$, $\bar\delta \in \mathcal{O}_K$ defines an isogeny $C.\mathrm{IsIsogeny}(C.1, \bar\delta, N)$ ($N = \delta \bar\delta$). For each $i \in I$, since $\delta y_i \in C.\Lambda$, `C.rescale_translate_eq_theta_pow_mul` (`IsogenyIntegrality.lean`, L140–145, inherited from A1.2) provides $u_i \in C.\mathrm{phiSeriesRing}$ such that
   $$\operatorname{rescale}_{\iota_p(\bar\delta)}\!\bigl(\operatorname{taylorVia}_{\iota_p}(C.\mathrm{twistedTranslate}(1, y_i, C.\theta))\bigr) = \exp(-L)^N \cdot u_i.$$
   Applying $s_i$ cancels $\iota_p(\bar\delta)$ against $(\iota_p(\bar\delta))^{-1}$ (as $\delta \neq 0$), showing that
   $$\operatorname{taylorVia}_{\iota_p}\!\bigl(C.\mathrm{twistedTranslate}(1, y_i, C.\theta)\bigr)\!\left(\sum_{x \in \sigma} c_{i, x} X_x\right) = s_i(\exp(-L))^N \cdot s_i(u_i) \in S.$$
   Since $S$ is an $\mathcal{O}_p$-subalgebra, the finite product over $i \in I$ lies in $S$, and Step 4 yields the theorem. $\square$
