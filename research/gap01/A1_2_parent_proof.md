# GAP-1 (A1.2) — Parent Proof of the Three-Term CM Theta Normal Form

**Target Declaration**: `CMLattice.exists_formal_parameter` (nonsplit-prime conjunct, Lines 136–140, 212–248) and `norm_coeff_le_of_deriv` (Lines 72–95)  
**Primary Source**: `grh-lean/grh-compact/src/New/Curve/FormalParameter.lean` (commit `72fead102f663d5c7a407964a13dc0cf9d977207`)  
**Status**: `A1.2 PARENT PROOF RECONSTRUCTED WITH SOURCE-SUPPORTED LEMMAS` (with complete self-contained conventional proof of `norm_coeff_le_of_deriv` and complete Pass 1 Blocks A–G)

---

## 1. Exact Mathematical Theorem (`CMLattice.exists_formal_parameter`, Nonsplit Conjunct)

Let $d \equiv 7 \pmod 8$ be a prime, $K = \mathbb{Q}(\sqrt{-d})$, $C$ a CM lattice for $K$, $p$ a rational prime, and $\iota_p : \mathbb{C} \hookrightarrow \mathbb{C}_p$ a $p$-adic place with valuation ring $\mathcal{O}_p = \{x \in \mathbb{C}_p : |x|_p \le 1\}$ and $|p|_p = p^{-1}$.

From GAP-1 (A1.1) (`research/gap01/A1_1_parent_proof.md`), there exist $e \in \mathbb{N}_{>0}$, $\varpi \in \mathbb{C}_p^\times$, $\pi = \varpi^m \in \mathcal{O}_p$ (with $m = p^e - 1$), $S, E \in \mathcal{O}_p[[X]]$, and $T \in C.\mathrm{phiSeriesRing}$ satisfying $|\varpi|_p = p^{-\operatorname{nonsplitWeight}(d, p)}$, $p^{-1} \le |\pi|_p < 1$, $S(0) = 0$, $S - S^{p^e} = X + \pi E$, and $T(\varpi X) = \varpi S(X)$, together with the compositional inverse $Z$ of $T$ and log-theta series $L$ from `CMLattice.exists_log_theta`.

**Theorem (Three-Term CM Theta Normal Form, Lines 136–140).**  
Suppose $\chi_K(p) \neq 1$ and $p \ge 13$. Then there exist $u_0, u_1, u_2 \in \mathcal{O}_p$, $R \in \mathcal{O}_p[[X]]$, and $\psi \in \mathbb{C}_p[[X]]$ such that:
1. $|\pi|_p = p^{(\chi_K(p) - 1)/2}$;
2. Either ($e = 1$ and $p = d$) [ramified case], or ($e = 2$, $u_0 = 0$, and $|u_1|_p = 1$) [inert case];
3. $\psi = \mathrm{seriesToCp}\!\left(u_0 X^2 + u_1 S^{p+1} + u_2 S^{p+p^e} + \pi R\right)$;
4. $\psi(0) = 0$;
5. For every $n \in \mathbb{N}$ coprime to $p$, there exist $N, \kappa \in \mathbb{C}_p$ such that
   $$|N|_p = 1, \qquad |\kappa|_p = p^{(1 - \chi_K(p))/2 - 1/(p - 1)},$$
   and for every $y \in \mathbb{C}$ with $n y \in C.\Lambda$, there exists $V \in \mathcal{O}_p[[X]]$ such that
   $$\operatorname{rescale}_\varpi\!\bigl(\operatorname{taylorVia}_{\iota_p}(C.\mathrm{twistedTranslate}(1, y, C.\theta))\bigr) = \operatorname{rescale}_N\!\bigl(\exp(\kappa \psi) \cdot \mathrm{seriesToCp}(V)\bigr).$$

---

## 2. Explicit Auxiliary Lemmas Used

### 2.1 Self-Contained Reconstructed Lemmas
- **Lemma C1 (`exists_norm_eq_inv_pow_bounds`, `FormalParameter.lean`, L59–66)** — `MATHEMATICALLY_RECONSTRUCTED` (A1.1): If $p^e = Q + 1$, $e \neq 0$, $\varepsilon \le 1$, and $x + 1 + Q J = p t + \varepsilon + Q k$, then $a := v_p(x + 1)$ satisfies $|x+1|_p = p^{-a}$, $(1 < a \implies p < x+1)$, $(a = 0 \lor k \equiv \varepsilon + J \pmod p)$, and $\forall r \le p,\; r(a - e) \le k + t$.
- **Lemma C2 (`norm_coeff_le_of_deriv`, `FormalParameter.lean`, L72–95)** — `MATHEMATICALLY_RECONSTRUCTED` (Section 3 below).
- **Inherited A1.1 algebraic lemmas**: `congruencePart_eq_sum`, `coeff_subst_tangent`, `IsSeriesGenerator` algebra (`MATHEMATICALLY_RECONSTRUCTED`).

### 2.2 Reconstructed Relative to CM Background (Pass 2 of A1.1)
- **Lemma E2 (`CMLattice.one_le_norm_coeff_translatedWp_nonsplit`, `FormalHeight.lean`, L135–161)** — `RECONSTRUCTED_WITH_SOURCE_LEMMAS`: If $\forall f \in C.\mathrm{phiSeriesRing},\; |[X^{p-1}]f'|_p < 1$, then $1 \le |[X^{p-1}]\xi|_p$ (where $\xi = \operatorname{taylorVia}_{\iota_p}(C.\mathrm{translatedWp})$) and $\chi_K(p) \neq 1$.

### 2.3 Source-Supported CM Background Lemmas (Deferred to Level 4)
- **Lemma B1 (`CMLattice.exists_log_theta`, `LogTheta.lean`, L144–178)**: Provides $L \in \mathbb{C}_p[[X]]$, $L_2 \in \mathbb{C}_p$ with $L(0) = [X^1]L = 0$, $\theta = \exp(-L)$, $L'' = L_2 + \xi$, $|\iota_p(i\sqrt{d}) L_2|_p \le 1$, and $\exp(x_2 L)\operatorname{rescale}_{x_1}(\theta) \in C.\mathrm{phiSeriesRing}$ for all $(x_1, x_2) \in \operatorname{normPairClosure}(d)$.
- **Lemma B2 (`CMLattice.taylorVia_translatedWp_mem_phiSeriesRing`, `IntegralParameter.lean`, L293–298)**: $\xi \in C.\mathrm{phiSeriesRing}$.
- **Lemma G1 (`CMLattice.rescale_translate_eq_theta_pow_mul`, `IsogenyIntegrality.lean`, L140–145)**: If $0 \neq \delta \in \mathcal{O}_K$ satisfies `C.IsIsogeny C.1 (conj δ) N_deg` and $\delta y \in C.\Lambda$, then $\operatorname{rescale}_{\iota_p(\bar{\delta})}(\theta_y) = \theta^{N_{\mathrm{deg}}} \cdot u$ for some $u \in C.\mathrm{phiSeriesRing}$.

---

## 3. Core Coefficient Bound: Complete Proof of `norm_coeff_le_of_deriv` (Lines 72–95)

**Lemma (`norm_coeff_le_of_deriv`).**  
Let $p \ge 13$ be prime, $e \in \{1, 2\}$, $Q \in \mathbb{N}$ with $p^e = Q + 1$, and $\varpi \in \mathbb{C}_p^\times$ with $|P|_p^2 = p^{-e}$ where $P := \varpi^Q$. Let $m, n, Z \in \mathbb{C}_p[[X]]$ satisfy:
(i) $n', Z' \in \mathcal{O}_p[[X]]$; (ii) $[X^0]n = 0$; (iii) $Q \nmid j \implies [X^{j+1}]Z = 0$; (iv) $[X^{Q+1}]Z = -P^{-1}$; (v) $\forall k \le 2,\; [X^k]m = 0$; (vi) $m' = n Z'$.
Set $\mu := (\varpi^{p+1}/p)^{-1} \operatorname{rescale}_\varpi(\operatorname{congruencePart}_Q(p+1, m))$. Then:
$$|[X^{p+1}]\mu|_p \le 1, \qquad |[X^{p+p^e}]\mu|_p \le 1, \qquad P^{-1}\bigl(\mu - ([X^{p+1}]\mu) X^{p+1} - ([X^{p+p^e}]\mu) X^{p+p^e}\bigr) \in \mathcal{O}_p[[X]].$$

**Proof.** All three conclusions follow from the single uniform bound
$$|[X^k]\mu|_p \le \begin{cases} 1 & k \in \{p+1,\; p+p^e\}, \\ |P|_p & \text{otherwise.} \end{cases} \tag{1}$$
If $k \not\equiv p+1 \pmod Q$ or $k \le 2$, then $[X^k]\mu = 0$ by (v) and the definition of `congruencePart`. Suppose $k \equiv p+1 \pmod Q$ and $k > 2$. Since $Q = p^e - 1$, if $e = 2$ then $Q > p+1$ so $k \ge p+1$; if $e = 1$ then $p+1 = Q+2$ so the only nonnegative residue $< p+1$ is $2$, excluded by $k > 2$. Hence $k = p + 1 + QI$ for some $I \in \mathbb{N}$, with $I = 0 \iff k = p+1$, $I = 1 \iff k = p + p^e$, and $\delta_I := \mathbf{1}_{I \ge 2}$.

Applying Lemma C1 with $(x, t, \varepsilon, J, k_{\mathrm{param}}) = (p + QI, 1, 1, 0, I)$ yields $a = v_p(p + 1 + QI)$ satisfying $|p+1+QI|_p = p^{-a}$, $(a = 0 \lor I \equiv 1 \pmod p)$, and $\forall r \le p,\; r(a - e) \le I + 1$.

Since $[X^{p+1+QI}]\mu = p P^I [X^{p+1+QI}]m$, multiplying by $p + 1 + QI$ and using (vi) gives
$$(p + 1 + QI)[X^{p+1+QI}]\mu = \sum_{u + j = p + QI} p P^I ([X^u]n)([X^j]Z').$$
By the ultrametric inequality, it suffices to bound each summand by $p^{-a}|P|_p^{\delta_I}$. Summands with $u = 0$ vanish by (ii), and writing $u = i + 1$, summands with $Q \nmid j$ vanish by (iii). Writing $j = QJ$, we have $i + 1 + QJ = p + QI$; since $2Q \ge 2(p-1) > p$, this forces $J \le I + 1$. Applying Lemma C1 with $(i, 1, 0, J, I)$ yields $c = v_p(i+1)$ with $|i+1|_p = p^{-c}$, $(1 < c \implies p < i+1)$, $(c = 0 \lor I \equiv J \pmod p)$, and $\forall r \le p,\; r(c - e) \le I + 1$. From $n' \in \mathcal{O}_p[[X]]$, $|[X^{i+1}]n|_p \le |i+1|_p^{-1} = p^c$.

Squaring both sides (using $|p|_p^2 = p^{-2}$ and $|P|_p^2 = p^{-e}$):
- **If $J \neq 1$**: $Z' \in \mathcal{O}_p[[X]]$ gives $|[X^{QJ}]Z'|_p \le 1$, reducing the target to
  $$2a + 2c + e\delta_I \le 2 + eI. \tag{2a}$$
- **If $J = 1$**: Hypothesis (iv) gives $[X^Q]Z' = (Q+1)[X^{Q+1}]Z = -p^e P^{-1}$, so $|[X^Q]Z'|_p^2 = p^{-2e} \cdot p^e = p^{-e} = |P|_p^2$, reducing the target to
  $$2a + 2c + e\delta_I \le 2 + e(I + 1). \tag{2b}$$

We check (2a)–(2b) for all $I \in \mathbb{N}$ using $p \ge 13$ and $e \in \{1, 2\}$:
- **$I \ge 5$**: Taking $r = 13 \le p$ gives $13(a - e) \le I + 1$ and $13(c - e) \le I + 1$, so $13(2a + 2c + e) \le 65e + 4 + 4I$. Since $13(2 + eI) - (65e + 4 + 4I) = (13e - 4)I - (65e - 22) \ge 2 > 0$ for both $e = 1$ ($9 \cdot 5 - 43 = 2$) and $e = 2$ ($22 \cdot 5 - 108 = 2$), (2a) and (2b) hold.
- **$0 \le I \le 4$**: Here $0 \le J \le I + 1 \le 5 < 13 \le p$, so $I \equiv 1 \pmod p \iff I = 1$ and $I \equiv J \pmod p \iff J = I$ (in which case $i + 1 = p$, forcing $c \le 1$).
  - $I = 0$ ($\delta_0 = 0$): $a = 0$, $c \le 1 \implies 2c \le 2 \le 2 + e$.
  - $I = 1$ ($\delta_1 = 0$): $13(a - e) \le 2 \implies a \le e$. If $J \neq 1$ then $c = 0$ and $2a \le 2e \le 2 + e$; if $J = 1$ then $c \le 1$ and $2a + 2c \le 2e + 2$, satisfying (2b) with tight equality!
  - $I \in \{2, 3, 4\}$ ($\delta_I = 1$): $a = 0$, $c \le 1 \implies 2a + 2c + e \le 2 + e \le 2 + eI$. $\blacksquare$

---

## 4. Conventional Parent Proof of the Three-Term Normal Form (Lines 212–248)

Assume $\chi_K(p) \neq 1$ and $p \ge 13$.

**Step 1 (Arithmetic case reduction, Lines 212–213).**  
From A1.1 Block A, $\chi_K(p) = 1 + s - 2e \neq 1$ rules out the split branch $(e = 1, s = 2)$, leaving $s = e$, $p$ odd, $\chi_K(p) = 1 - e$, and $(e = 1 \land p = d) \lor e = 2$. From $|\pi|_p^2 = p^{-s} = p^{-e}$, we obtain Conclusion (1): $|\pi|_p = p^{-e/2} = p^{(\chi_K(p) - 1)/2}$. Comparing constant terms in $L'' = L_2 + \xi$ (where $\xi(0) = 0$) gives $L_2 = 2\,[X^2]L$.

**Step 2 (Stripping $X^2$ and applying `norm_coeff_le_of_deriv`, Lines 214–221).**  
Define $L_1 := L - ([X^2]L) X^2$. Then $[X^k]L_1 = 0$ for $k \le 2$ and $L_1'' = \xi \in C.\mathrm{phiSeriesRing}$ (Lemma B2). Since $X^{m+1} \mid (Z - X)$ with $m = p^e - 1 \ge 12 > 2$, we have $[X^k](L_1(Z)) = 0$ for $k \le 2$, $[X^0](L_1'(Z)) = 0$, $(L_1(Z))' = L_1'(Z) Z'$, and $(L_1'(Z))' = \xi(Z) Z' \in \mathcal{O}_p[[X]]$ (as $\xi(Z), Z' \in \mathcal{O}_p[[X]]$).

Set $\kappa_0 := \varpi^{p+1}/p$ and $\mu := \kappa_0^{-1} \operatorname{rescale}_\varpi(\operatorname{congruencePart}_m(p+1, L_1(Z)))$. By `norm_coeff_le_of_deriv` applied to $(L_1(Z), L_1'(Z), Z)$ with $Q = m$, the coefficients $u_1 := [X^{p+1}]\mu$ and $u_2 := [X^{p+p^e}]\mu$ lie in $\mathcal{O}_p$, and
$$r_{\mathrm{ser}} := \pi^{-1}\bigl(\mu - u_1 X^{p+1} - u_2 X^{p+p^e}\bigr) \in \mathcal{O}_p[[X]].$$

**Step 3 (Constructing $\psi$ and proving the three-term decomposition, Lines 221–227).**  
Define $\psi := \kappa_0^{-1} \operatorname{rescale}_\varpi(\operatorname{congruencePart}_m(p+1, L))$ and $u_0 := [X^2]\psi$. Since $L(0) = 0$, we have $\psi(0) = 0$ (Conclusion (4)). Because $Z(\zeta^i X) = \zeta^i Z(X)$ (A1.1 Block C), `congruencePart_eq_sum` commutes with $Z$:
$$\operatorname{congruencePart}_m(p+1, L_1(Z)) = \bigl(\operatorname{congruencePart}_m(p+1, L_1)\bigr)(Z).$$
Substituting $S$ into $\mu = u_1 X^{p+1} + u_2 X^{p+p^e} + \pi r_{\mathrm{ser}}$ and using $(\operatorname{rescale}_\varpi(f(Z)))(S) = \operatorname{rescale}_\varpi(f)$ (A1.1 Block G, since $Z(\varpi S) = \varpi X$) yields
$$\kappa_0^{-1}\operatorname{rescale}_\varpi\!\bigl(\operatorname{congruencePart}_m(p+1, L_1)\bigr) = \mu(S) = u_1 S^{p+1} + u_2 S^{p+p^e} + \pi R,$$
where $R := r_{\mathrm{ser}}(S) \in \mathcal{O}_p[[X]]$. Adding back $\kappa_0^{-1}\operatorname{rescale}_\varpi(\operatorname{congruencePart}_m(p+1, ([X^2]L) X^2)) = ([X^2]\psi) X^2 = u_0 X^2$ yields Conclusion (3):
$$\psi = u_0 X^2 + u_1 S^{p+1} + u_2 S^{p+p^e} + \pi R.$$

**Step 4 (Ramified vs. inert case analysis, Lines 222, 238–247).**  
- **Ramified case ($e = 1, p = d$)**: Here $m = p - 1$, $2 \equiv p+1 \pmod m$, $a = i\sqrt{d}$, $|\pi|_p = |\iota_p(i\sqrt{d})|_p$, and $|\pi|_p^2 = p^{-1} = |p|_p$. Thus $u_0 = [X^2]\psi = \frac{p}{\pi}[X^2]L$. Since $2[X^2]L = L_2$ and $|2|_p = 1$, $|u_0|_p = |p/\pi|_p |L_2|_p = |\iota_p(i\sqrt{d}) L_2|_p \le 1$ by Lemma B1. Thus $u_0 \in \mathcal{O}_p$ and $(e = 1 \land p = d)$ holds.
- **Inert case ($e = 2$)**: Here $m = p^2 - 1 > p$. Since $0 < p - 1 < m$, $2 \not\equiv p+1 \pmod m$, so $u_0 = 0 \in \mathcal{O}_p$. Moreover, $p + 1 < m + 1$ gives $u_1 = p[X^{p+1}](L_1(Z)) = p[X^{p+1}]L_1$, whence $|u_1|_p = |p(p+1)[X^{p+1}]L_1|_p = |[X^{p-1}]\xi|_p$ (as $|p+1|_p = 1$). Since $p < m + 1$, $[X^p](Z - X) = 0$, so Lemma E2 (`U` in A1.1) yields $1 \le |[X^{p-1}]\xi|_p = |u_1|_p$. Together with $|u_1|_p \le 1$, we get $|u_1|_p = 1$, proving $(e = 2 \land u_0 = 0 \land |u_1|_p = 1)$. This establishes Conclusion (2).

**Step 5 (Exponential coefficient and twisted-translate factorization, Lines 227–238, 248).**  
Let $n \in \mathbb{N}$ be coprime to $p$ (so $n \neq 0$), and set $N := (nm)^{-1}$ and $\kappa := -(nm)^2 \kappa_0$. Since $|n|_p = |m|_p = 1$, we have $|N|_p = 1$ and
$$|\kappa|_p = |\kappa_0|_p = \frac{|\varpi|_p^{p+1}}{|p|_p} = p^{1 - \frac{e(p+1)}{2(p^e - 1)}} = p^{(1 - \chi_K(p))/2 - 1/(p - 1)}$$
(checked directly for $e = 1$: $1 - \frac{p+1}{2(p-1)} = \frac{1}{2} - \frac{1}{p-1}$; and for $e = 2$: $1 - \frac{2(p+1)}{2(p^2-1)} = 1 - \frac{1}{p-1}$).

Now let $y \in \mathbb{C}$ satisfy $ny \in C.\Lambda$. Set $\delta := nm \in \mathbb{N}_{>0} \subseteq \mathcal{O}_K$; then $\delta y = m(ny) \in C.\Lambda$ and $\delta\bar{\delta} = (nm)^2$. By Lemma G1, there exists $u \in C.\mathrm{phiSeriesRing}$ such that $\operatorname{rescale}_{nm}(\theta_y) = \theta^{(nm)^2} u$.

For each $i \in \{0, \dots, m-1\}$, applying $\operatorname{rescale}_{\zeta^i}$ (which preserves $C.\mathrm{phiSeriesRing}$) to $\exp((\zeta^{-i})^{p+1} L)\operatorname{rescale}_{\zeta^{-i}}(\theta) \in C.\mathrm{phiSeriesRing}$ (from Lemma B1) yields $\exp((\zeta^i)^{-(p+1)}\operatorname{rescale}_{\zeta^i}(L)) \cdot \theta \in C.\mathrm{phiSeriesRing}$. Taking the product over $i = 0, \dots, m-1$ and using `congruencePart_eq_sum` gives
$$W_{\mathrm{avg}} := \theta^m \exp\!\bigl(m \operatorname{congruencePart}_m(p+1, L)\bigr) \in C.\mathrm{phiSeriesRing}.$$
Hence $F := W_{\mathrm{avg}}^{n^2 m} u = \operatorname{rescale}_{nm}(\theta_y) \cdot \exp((nm)^2 \operatorname{congruencePart}_m(p+1, L)) \in C.\mathrm{phiSeriesRing}$, so
$$\operatorname{rescale}_{nm}(\theta_y) = \exp\!\bigl(-(nm)^2 \operatorname{congruencePart}_m(p+1, L)\bigr) \cdot F.$$
Applying $\operatorname{rescale}_\varpi \circ \operatorname{rescale}_N = \operatorname{rescale}_N \circ \operatorname{rescale}_\varpi$ (with $N = (nm)^{-1}$) cancels $\operatorname{rescale}_{nm}$ on the left, turns the exponent into $-(nm)^2 \kappa_0 \psi = \kappa \psi$, and transforms $\operatorname{rescale}_\varpi(F)$ into $\mathrm{seriesToCp}(V)$ where $V := (\operatorname{rescale}_\varpi(F(Z)))(S) \in \mathcal{O}_p[[X]]$ (since $F(Z) \in \mathcal{O}_p[[X]]$ and $|\varpi|_p \le 1$). This yields Conclusion (5) and completes the proof. $\blacksquare$

---

## 5. Mathematical Understanding and Interpretation (Section 9 Questions)

### Question 1 — Why do precisely the three exceptional powers $2, p+1, p+p^e$ occur?
1. **The congruence filter $\operatorname{congruencePart}_m(p+1, L)$** restricts $L$ to degrees $k \equiv p+1 \pmod m$ ($m = p^e - 1$).
2. **Power $2$**: In the ramified case $e = 1$ ($m = p - 1$), $2 \equiv p + 1 \pmod{p - 1}$, so $X^2$ survives the congruence filter. Because $L'' = L_2 + \xi$ has constant term $L_2 = 2[X^2]L$ bounded only by $|\iota_p(i\sqrt{d}) L_2|_p \le 1$, the $X^2$ term must be stripped off before applying `norm_coeff_le_of_deriv` (so that $L_1'' = \xi$ is purely integral in $C.\mathrm{phiSeriesRing}$). It survives as $u_0 X^2$ with $|u_0|_p = |\iota_p(i\sqrt{d}) L_2|_p \le 1$. In the inert case $e = 2$, $2 \not\equiv p+1 \pmod{p^2-1}$, so $u_0 = 0$.
3. **Powers $p+1$ ($I = 0$) and $p+p^e$ ($I = 1$)**: For $k = p + 1 + m I > 2$, `norm_coeff_le_of_deriv` bounds $[X^k]\mu$ via $(p + 1 + mI)[X^k]\mu = p \pi^I \sum_{i+1+mJ = p+mI} ([X^{i+1}]n)([X^{mJ}]Z')$, reducing integrality modulo $\pi^{\delta_I}$ to $2a + 2c + e\delta_I \le 2 + e(I + \mathbf{1}_{J=1})$.
   - At $I = 0$ ($k = p + 1$), the $J = 0$ term has $a = 0, c = 1$ ($i + 1 = p$), giving $2a + 2c = 2 = 2 + 0$: tight equality with $\delta_0 = 0$, so it is integral but CANNOT be divided by $\pi$.
   - At $I = 1$ ($k = p + p^e$), the $J = 1$ term has $i + 1 = p$ ($c = 1$) and $p \mid (p + p^e)$ ($a \ge 1$), giving $2a + 2c = 2 + 2e$ (tight for $e = 1$ with $a=1$, and for $e = 2$ with the bound $a \le 2$), relying crucially on the extra $|P|_p$ from $[X^m]Z' = -p^e \pi^{-1}$: again integral with $\delta_1 = 0$, but CANNOT be divided by $\pi$.
   - For all $I \ge 2$, the geometric gain $|\pi|_p^I = p^{-eI/2}$ strictly dominates the $p$-adic denominators $p^{a+c}$ (with $p \ge 13$ handling $I \ge 5$ uniformly and $I \in \{2,3,4\}$ having $a = 0, c \le 1$), forcing divisibility by $\pi$.

### Question 2 — Why the normalized coordinate $S$?
Working in $X$ via $Z$ (`L_1(Z)`) makes $L_1''(Z) = \xi(Z)$ and $Z'$ integral over $\mathcal{O}_p$, enabling `norm_coeff_le_of_deriv` to isolate $X^{p+1}$ and $X^{p+p^e}$. Substituting $X \mapsto S$ then simultaneously (a) cancels $Z$ (via $Z(\varpi S) = \varpi X$ and $Z(\zeta^i X) = \zeta^i Z(X)$) to recover the original log-theta projection $\psi$, and (b) exposes the Artin–Schreier relation $S - S^{p^e} = X + \pi E$, which expands $S \equiv \sum_{l \ge 0} X^{p^{el}} \pmod \pi$ as a pure Frobenius-power series!

### Question 3 — Why are the ramified and inert cases different?
- In the **ramified case** ($e = 1, p = d$): $m = p - 1$, so $2 \equiv p + 1 \pmod m$ allows $u_0 \neq 0$ (giving a $j = 0$ pairing $X^2$), and $p = m + 1$ means $[X^p](Z - X) = -\pi^{-1} \neq 0$, so `one_le_norm_coeff_translatedWp_nonsplit` does not force $|u_1|_p = 1$.
- In the **inert case** ($e = 2, p \neq d$): $m = p^2 - 1 > p$, which simultaneously kills $u_0 = 0$ (as $2 \not\equiv p+1 \pmod{p^2-1}$) and forces $[X^p](Z - X) = 0$ and $[X^{p+1}](L_1(Z)) = [X^{p+1}]L_1$, allowing `one_le_norm_coeff_translatedWp_nonsplit` to prove $|u_1|_p = |[X^{p-1}]\xi|_p = 1$.

### Question 4 — Why is the error divisible by $\pi$?
Precisely because $|\kappa|_p \cdot |\pi|_p = p^{(1 - \chi_K(p))/2 - 1/(p-1)} \cdot p^{(\chi_K(p) - 1)/2} = p^{-1/(p-1)}$. Thus whenever $\psi \equiv 0 \pmod \pi$ (which occurs on the null cone where the three exceptional terms cancel modulo $\pi$), $\kappa \psi$ has coefficients of norm $\le p^{-1/(p-1)}$, which cancels the $p$-adic denominators of $1/k!$ in $\exp(\kappa \psi) = \sum_{k \ge 0} (\kappa \psi)^k / k!$, making $\exp(\kappa \psi)$ $p$-adically integral!

### Question 5 — Interface to A1.3 (`ThetaProducts.lean`, `thetaProducts_normal_form`)
In `ThetaProducts.lean` (Lines 86–135), a product $\Theta$ of twisted theta translates is rescaled by $\varpi$ into $\exp(\kappa \Psi) \cdot V$ where $\Psi = \sum_i \psi(\ell_i(z))$. Modulo $\pi$, iterating $S - S^{p^e} \equiv X \pmod \pi$ expands $S^{p+1}$ and $S^{p+p^e}$ into sums of Frobenius pairings $X^{p^{el+1}} X^{p^{el'}}$ and $X^{p^{el+1}} X^{p^{el'+e}}$.
- In the inert case ($e = 2$, $u_0 = 0$), every pairing has **odd** Frobenius exponent $j$, and $|u_1|_p = 1$ gives unit partial derivatives $\partial_x \overline{\Psi}$ at $z_y^{p^j}$ ($j$ odd), needed for Katz sharpness (`KatzDivisibility.lean`).
- In the ramified case ($e = 1$), $u_0 X^2$ plus $S^{p+1}, S^{2p}$ involve all Frobenius exponents $j$.
When the Frobenius couplings vanish modulo $\pi$ (on the null cone), $\Psi \equiv 0 \pmod \pi$, so $|\kappa \Psi|_p \le p^{-1/(p-1)}$ makes $\exp(\kappa \Psi) V$ integral (`IsIntegralOnNullCone`), feeding directly into `norm_schurJet_le` (`JetDivisibility.lean`).
