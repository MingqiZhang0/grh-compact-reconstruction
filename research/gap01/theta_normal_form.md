# GAP-1 (A1.2) — Working Derivation: Three-Term CM Theta Normal Form

**Target Declaration**: `CMLattice.exists_formal_parameter` (nonsplit-prime conjunct, `src/New/Curve/FormalParameter.lean`, Lines 136–140, 212–248) and `norm_coeff_le_of_deriv` (Lines 72–95).  
**Baseline Commit**: `72fead102f663d5c7a407964a13dc0cf9d977207`  
**Status**: `MATHEMATICALLY_RECONSTRUCTED` (Blocks A–G and closure pass complete and independently cross-audited against commit `72fead102f663d5c7a407964a13dc0cf9d977207`).

---

## 0. Exact Target Statement (Lines 136–140)

In addition to the foundational data $(e, \varpi, \pi, S, E, T)$ constructed in A1.1 for every prime $p$, the second conjunct of `CMLattice.exists_formal_parameter` asserts:

Suppose $\chi_K(p) \neq 1$ and $p \ge 13$. Then there exist $u_0, u_1, u_2 \in \mathcal{O}_p$, $R \in \mathcal{O}_p[[X]]$, and $\psi \in \mathbb{C}_p[[X]]$ such that:
1. $|\pi|_p = p^{(\chi_K(p) - 1)/2}$;
2. Either ($e = 1$ and $p = d$) [ramified case], or ($e = 2$, $u_0 = 0$, and $|u_1|_p = 1$) [inert case];
3. $\psi = \mathrm{seriesToCp}\!\left(u_0 X^2 + u_1 S^{p+1} + u_2 S^{p+p^e} + \pi R\right)$;
4. $\psi(0) = 0$;
5. For every $n \in \mathbb{N}$ coprime to $p$, there exist $N, \kappa \in \mathbb{C}_p$ such that:
   - $|N|_p = 1$ and $|\kappa|_p = p^{(1 - \chi_K(p))/2 - 1/(p-1)}$, and
   - for every $y \in \mathbb{C}$ with $n y \in C.\Lambda$, there exists $V \in \mathcal{O}_p[[X]]$ such that
     $$\operatorname{rescale}_{\varpi}\!\bigl(\operatorname{taylorVia}_{\iota_p}(C.\mathrm{twistedTranslate}(1, y, C.\theta))\bigr) = \operatorname{rescale}_N\!\bigl(\exp(\kappa \psi) \cdot \mathrm{seriesToCp}(V)\bigr).$$

*(Blocks A–G complete below.)*

---

## Block A — Inherited Data and Arithmetic Case Reduction (`FormalParameter.lean`, Lines 212–213)

Assume $\chi_K(p) \neq 1$ and $p \ge 13$.

From A1.1 Block A (Lines 141–149), we have $a = \operatorname{ite}(p = d, i\sqrt{d}, p) \in \mathcal{O}_K$, integers $e, s \ge 1$, $m = p^e - 1$, $\operatorname{primeNorm}(d, p) = p^e$, $|\iota_p(a)|_p^2 = p^{-s}$, $\operatorname{nonsplitWeight}(d, p) = \frac{s}{2(p^e - 1)}$, $\chi_K(p) = 1 + s - 2e$, and the dichotomy:
- Split branch: $e = 1,\; a = p,\; s = 2$ (which yields $\chi_K(p) = 1 + 2 - 2 = 1$);
- Nonsplit branch: $a\bar{a} = p^e$, $p$ odd, $p > 2$, $e = s$, and $(e = 1 \land p = d) \lor e = 2$.

Since $\chi_K(p) \neq 1$, the split branch is ruled out (`K.resolve_left (by omega)`). Hence $s = e$, $p$ is odd (so $|2|_p = 1$), $\chi_K(p) = 1 - e$, and we have exactly two nonsplit cases:
1. **Ramified case**: $e = 1$, $p = d$, $\chi_K(p) = 0$, $m = p - 1$, $a = i\sqrt{d}$, $|\pi|_p = |\iota_p(i\sqrt{d})|_p = p^{-1/2} = p^{(\chi_K(p)-1)/2}$, $|\varpi|_p = p^{-1/(2(p-1))}$.
2. **Inert case**: $e = 2$, $p \neq d$, $\chi_K(p) = -1$, $m = p^2 - 1$, $a = p$, $|\pi|_p = |\iota_p(p)|_p = p^{-1} = p^{(\chi_K(p)-1)/2}$, $|\varpi|_p = p^{-1/(p^2-1)}$.

In both cases, $|\pi|_p^2 = p^{-e}$ (from A1.1 `hs : ‖ϖ^m‖^2 = p^{-s}` with $s = e$), which immediately gives the required norm formula:
$$|\pi|_p = p^{-e/2} = p^{(\chi_K(p) - 1)/2}.$$

Furthermore, from `CMLattice.exists_log_theta`, $L'' = L_2 + \xi$, where $\xi := \operatorname{taylorVia}_{\iota_p}(C.\mathrm{translatedWp})$. Because $C.\mathrm{translatedWp}(z) = \wp(z + t) - \wp(t)$ vanishes at $z = 0$, we have $[X^0]\xi = 0$. Comparing constant terms of $L'' = L_2 + \xi$ yields:
$$L_2 = [X^0](L'') = 2\,[X^2]L.$$

---

## Block B — Modified Log-Theta Series $L_1$ and Its Derivatives (`FormalParameter.lean`, Lines 214–216)

Define the quadratic-stripped log-theta series
$$L_1 := L - ([X^2]L)\, X^2 \in \mathbb{C}_p[[X]].$$
Using $L(0) = 0$, $[X^1]L = 0$, and $2\,[X^2]L = L_2$, we obtain:
1. $[X^k]L_1 = 0$ for all $k \le 2$ (i.e., $L_1 = O(X^3)$);
2. $L_1'' = L'' - 2([X^2]L) = L'' - L_2 = \xi = \operatorname{taylorVia}_{\iota_p}(C.\mathrm{translatedWp})$.

Now compose $L_1$ and $L_1'$ with the compositional inverse $Z$ of $T$ (from A1.1 Blocks C–D):
- Since $X^{m+1} \mid (Z - X)$ and $m = p^e - 1 \ge 12 > 2$, for every $k \le 2$ we have $[X^k](L_1(Z)) = [X^k]L_1 = 0$ (by `coeff_subst_tangent` / `cZ`).
- Similarly, $[X^0](L_1'(Z)) = [X^0](L_1') = [X^1]L_1 = 0$.
- By the formal chain rule (`derivative_subst sZ`),
  $$\frac{d}{dX}\bigl(L_1(Z)\bigr) = L_1'(Z) \cdot Z', \qquad \frac{d}{dX}\bigl(L_1'(Z)\bigr) = L_1''(Z) \cdot Z' = \xi(Z) \cdot Z'.$$
- By the source-supported lemma `CMLattice.taylorVia_translatedWp_mem_phiSeriesRing`, $\xi \in C.\mathrm{phiSeriesRing}$, so by A1.1 Block C (`hZ.1`), $\xi(Z) \in \mathcal{O}_p[[X]]$. Since $Z' \in \mathcal{O}_p[[X]]$ (`wi`, A1.1 Block D), the product satisfies
  $$\frac{d}{dX}\bigl(L_1'(Z)\bigr) \in \mathcal{O}_p[[X]].$$

Thus the triple $(m_{\mathrm{ser}}, n_{\mathrm{ser}}, Z) := (L_1(Z),\, L_1'(Z),\, Z)$ satisfies every hypothesis of `norm_coeff_le_of_deriv`.

---

## Block C — Complete Proof of `norm_coeff_le_of_deriv` (`FormalParameter.lean`, Lines 72–95)

### Theorem (`norm_coeff_le_of_deriv`)
Let $p \ge 13$ be prime, $e \in \{1, 2\}$, and $Q \in \mathbb{N}$ with $p^e = Q + 1$. Let $\varpi \in \mathbb{C}_p^\times$ satisfy $|\varpi^Q|_p^2 = p^{-e}$, and set $P := \varpi^Q$ (so $|P|_p = p^{-e/2}$). Let $m, n, Z \in \mathbb{C}_p[[X]]$ satisfy:
1. $n' \in \mathcal{O}_p[[X]]$ and $Z' \in \mathcal{O}_p[[X]]$;
2. $[X^0]n = 0$;
3. $\forall j \in \mathbb{N},\; Q \nmid j \implies [X^{j+1}]Z = 0$;
4. $[X^{Q+1}]Z = -P^{-1}$;
5. $\forall k \le 2,\; [X^k]m = 0$;
6. $m' = n \cdot Z'$.

Set
$$\mu := \left(\frac{\varpi^{p+1}}{p}\right)^{-1} \operatorname{rescale}_\varpi\!\bigl(\operatorname{congruencePart}_Q(p+1, m)\bigr) \in \mathbb{C}_p[[X]].$$
Then:
1. $|[X^{p+1}]\mu|_p \le 1$;
2. $|[X^{p+p^e}]\mu|_p \le 1$;
3. $P^{-1} \cdot \bigl(\mu - ([X^{p+1}]\mu) X^{p+1} - ([X^{p+p^e}]\mu) X^{p+p^e}\bigr) \in \mathcal{O}_p[[X]]$.

### Proof (Complete Conventional Reconstruction — `MATHEMATICALLY_RECONSTRUCTED`)
Since $p^e = Q + 1 > 1$, the indices $p + 1$ and $p + p^e$ are distinct. All three conclusions follow immediately from the uniform coefficient bound:
$$\forall k \in \mathbb{N},\qquad |[X^k]\mu|_p \le \begin{cases} 1 & \text{if } k \in \{p+1,\; p+p^e\}, \\ |P|_p & \text{otherwise.} \end{cases} \tag{C.1}$$
Indeed, for $k \in \{p+1, p+p^e\}$, (C.1) gives conclusions (1) and (2) while the $X^k$-coefficient of $\mu - ([X^{p+1}]\mu)X^{p+1} - ([X^{p+p^e}]\mu)X^{p+p^e}$ vanishes; for $k \notin \{p+1, p+p^e\}$, (C.1) gives $|P^{-1}[X^k]\mu|_p \le 1$, proving conclusion (3).

Fix $k \in \mathbb{N}$. If $k \not\equiv p+1 \pmod Q$ or $k \le 2$, then $[X^k]\mu = 0$ (by definition of `congruencePart` and hypothesis (5)), so (C.1) holds trivially.

Assume now that $k \equiv p+1 \pmod Q$ and $k > 2$. We claim $k \ge p+1$:
- If $e = 2$, then $Q = p^2 - 1 > p + 1$, so any nonnegative $k \equiv p+1 \pmod Q$ satisfies $k \ge p+1$.
- If $e = 1$, then $Q = p - 1$ and $p + 1 = Q + 2$, so the only nonnegative integer $< p+1$ congruent to $p+1 \pmod Q$ is $2$, which is excluded by $k > 2$.

Hence there exists $I \in \mathbb{N}$ such that
$$k = p + 1 + Q I.$$
Note that $I = 0 \iff k = p+1$, $I = 1 \iff k = p + 1 + Q = p + p^e$, and $I \ge 2 \iff k \notin \{p+1, p+p^e\}$. Let $\delta_I := \mathbf{1}_{I \ge 2} \in \{0, 1\}$, so the desired bound (C.1) reads $|[X^{p+1+QI}]\mu|_p \le |P|_p^{\delta_I}$.

Apply `exists_norm_eq_inv_pow_bounds` (A1.1 Lemma F1) with $(x, t, \varepsilon, J, k_{\mathrm{param}}) = (p + QI, 1, 1, 0, I)$ (satisfying $(p + QI) + 1 + Q \cdot 0 = p \cdot 1 + 1 + Q \cdot I$). We obtain $a = v_p(p + 1 + QI) \in \mathbb{N}$ such that:
$$|p + 1 + QI|_p = p^{-a}, \qquad a = 0 \lor I \equiv 1 \pmod p, \qquad \forall r \le p,\; r(a - e) \le I + 1. \tag{C.2}$$

By definition of $\mu$, $[X^{p+1+QI}]\mu = \frac{p}{\varpi^{p+1}}\varpi^{p+1+QI}[X^{p+1+QI}]m = p P^I [X^{p+1+QI}]m$. Multiplying by $p + 1 + QI$ and using $(p + 1 + QI)[X^{p+1+QI}]m = [X^{p+QI}](m') = [X^{p+QI}](n Z')$ gives
$$(p + 1 + QI)[X^{p+1+QI}]\mu = \sum_{u + j = p + QI} p P^I \cdot ([X^u]n) \cdot ([X^j]Z').$$
Since $|p + 1 + QI|_p = p^{-a} > 0$, by the ultrametric triangle inequality it suffices to show that for every $(u, j)$ with $u + j = p + QI$,
$$\bigl|p P^I ([X^u]n)([X^j]Z')\bigr|_p \le p^{-a} |P|_p^{\delta_I}. \tag{C.3}$$

If $u = 0$, then $[X^0]n = 0$ by hypothesis (2), so the LHS of (C.3) is $0$. Write $u = i + 1$ with $i \in \mathbb{N}$, so $i + 1 + j = p + QI$. Since $[X^j]Z' = (j+1)[X^{j+1}]Z$, if $Q \nmid j$ then $[X^j]Z' = 0$ by hypothesis (3). Thus we may write $j = Q J$ for $J \in \mathbb{N}$, so
$$i + 1 + Q J = p + Q I.$$
Since $Q = p^e - 1 \ge p - 1$ and $2Q > p$ (as $p \ge 13$), we cannot have $J \ge I + 2$ (otherwise $i + 1 + QJ \ge 1 + QI + 2Q > p + QI$); hence $J \le I + 1$.

Apply `exists_norm_eq_inv_pow_bounds` with $(x, t, \varepsilon, J, k_{\mathrm{param}}) = (i, 1, 0, J, I)$ (satisfying $i + 1 + QJ = p \cdot 1 + 0 + Q \cdot I$). We obtain $c = v_p(i + 1) \in \mathbb{N}$ such that:
$$|i + 1|_p = p^{-c}, \qquad (1 < c \implies p < i + 1), \qquad c = 0 \lor I \equiv J \pmod p, \qquad \forall r \le p,\; r(c - e) \le I + 1. \tag{C.4}$$
Because $n' \in \mathcal{O}_p[[X]]$, $|(i+1)[X^{i+1}]n|_p = |[X^i](n')|_p \le 1$, so $|[X^{i+1}]n|_p \le |i+1|_p^{-1} = p^c$.

Now square both sides of (C.3) (using $|p|_p^2 = p^{-2}$ and $|P|_p^2 = p^{-e}$), and split on whether $J \neq 1$ or $J = 1$:
- **Subcase $J \neq 1$**: From $Z' \in \mathcal{O}_p[[X]]$, $|[X^{QJ}]Z'|_p \le 1$, so LHS$^2 \le p^{-(2 + eI - 2c)}$. Comparing with RHS$^2 = p^{-(2a + e\delta_I)}$, (C.3) reduces to
  $$2a + 2c + e\delta_I \le 2 + eI. \tag{C.5a}$$
- **Subcase $J = 1$**: By hypothesis (4), $[X^Q]Z' = (Q+1)[X^{Q+1}]Z = p^e(-P^{-1})$, so $|[X^Q]Z'|_p^2 = p^{-2e} \cdot p^e = p^{-e} = |P|_p^2$. Thus LHS$^2 \le p^{-(2 + e(I+1) - 2c)}$, and (C.3) reduces to
  $$2a + 2c + e\delta_I \le 2 + e(I + 1). \tag{C.5b}$$

We verify (C.5a) and (C.5b) for all $I \in \mathbb{N}$ using $p \ge 13$ and $e \in \{1, 2\}$:
- **Large $I$ ($I \ge 5$)**: Choosing $r = 13 \le p$ in (C.2) and (C.4) gives $13(a - e) \le I + 1$ and $13(c - e) \le I + 1$. Since $\delta_I = 1$,
  $$13(2a + 2c + e) \le 65e + 4(I + 1) = 65e + 4 + 4I.$$
  Meanwhile, $13(2 + eI) = 26 + 13eI$. The difference satisfies
  $$(26 + 13eI) - (65e + 4 + 4I) = (13e - 4)I - (65e - 22),$$
  which is $\ge 9 \cdot 5 - 43 = 2 > 0$ for $e = 1$, and $\ge 22 \cdot 5 - 108 = 2 > 0$ for $e = 2$. Hence (C.5a) (and a fortiori (C.5b)) holds for all $I \ge 5$.
- **Small $I$ ($0 \le I \le 4$)**: Since $0 \le J \le I + 1 \le 5 < 13 \le p$:
  - $I \equiv 1 \pmod p \iff I = 1$; thus $a = 0$ for $I \in \{0, 2, 3, 4\}$.
  - $I \equiv J \pmod p \iff J = I$; thus $c = 0$ whenever $J \neq I$, while for $J = I$ we have $i + 1 = p + Q(I - J) = p$, so $(1 < c \implies p < i + 1)$ forces $c \le 1$.
  - Checking each $I \in \{0, 1, 2, 3, 4\}$:
    - $I = 0$ ($\delta_0 = 0$): $a = 0$, $c \le 1$. Both (C.5a) ($2c \le 2$) and (C.5b) ($2c \le 2 + e$) hold.
    - $I = 1$ ($\delta_1 = 0$): from $13(a - e) \le 2$ we have $a \le e$. If $J \neq 1$, then $J \neq I$, so $c = 0$, and (C.5a) asks $2a \le 2 + e$, which holds since $a \le e \in \{1, 2\}$ ($2 \le 3$ for $e = 1$, $4 \le 4$ for $e = 2$). If $J = 1$, then $J = I$, so $c \le 1$, and (C.5b) asks $2a + 2c \le 2 + 2e$, which holds since $2a + 2c \le 2e + 2$!
    - $I \in \{2, 3, 4\}$ ($\delta_I = 1$): $a = 0$ and $c \le 1$, so $2a + 2c + e \le 2 + e \le 2 + eI$, proving (C.5a) (and (C.5b)).

This completes the proof of (C.1) and of `norm_coeff_le_of_deriv`. $\blacksquare$

---

## Block D — Isolation of the Exceptional Powers $2, p+1, p+p^e$ (`FormalParameter.lean`, Lines 217–226)

Applying `norm_coeff_le_of_deriv` (Block C) to $(m_{\mathrm{ser}}, n_{\mathrm{ser}}, Z) = (L_1(Z), L_1'(Z), Z)$ with $Q = m = p^e - 1$, $p \ge 13$, $e \in \{1, 2\}$, $|\varpi^m|_p^2 = p^{-e}$ (from A1.1 `hs` with $s = e$), $\varpi \neq 0$, and the derivative/vanishing hypotheses verified in Block B (plus $R$ and $\tau t$ from A1.1 Blocks C and E), define
$$\kappa_0 := \frac{\varpi^{p+1}}{p}, \qquad \mu := \kappa_0^{-1} \operatorname{rescale}_\varpi\!\bigl(\operatorname{congruencePart}_m(p+1, L_1(Z))\bigr).$$
`norm_coeff_le_of_deriv` yields:
1. $u_1 := [X^{p+1}]\mu \in \mathcal{O}_p$ (`b : ‖coeff (p+1) μ‖ ≤ 1`),
2. $u_2 := [X^{p+p^e}]\mu \in \mathcal{O}_p$ (`v : ‖coeff (p+p^e) μ‖ ≤ 1`),
3. $r_{\mathrm{ser}} := \pi^{-1}\bigl(\mu - u_1 X^{p+1} - u_2 X^{p+p^e}\bigr) \in \mathcal{O}_p[[X]]$ (`r`), where $\pi = \varpi^m$.

Define the normalized projected log-theta series
$$\psi := \kappa_0^{-1} \operatorname{rescale}_\varpi\!\bigl(\operatorname{congruencePart}_m(p+1, L)\bigr) \in \mathbb{C}_p[[X]].$$

### Commutation of `congruencePart` with $Z$ and Cancellation via $S$
From A1.1 Block C (`z i`, Lines 165–167), $Z$ commutes with $\zeta^i$-rescaling: $\operatorname{rescale}_{\zeta^i}(Z) = \zeta^i Z$ for all $i \in \mathbb{Z}$. Hence for any $f \in \mathbb{C}_p[[X]]$,
$$\operatorname{rescale}_{\zeta^i}(f(Z)) = f(Z(\zeta^i X)) = f(\zeta^i Z(X)) = (\operatorname{rescale}_{\zeta^i} f)(Z).$$
Summing over $i = 0, \dots, m - 1$ via `congruencePart_eq_sum` gives
$$\operatorname{congruencePart}_m(p+1, L_1(Z)) = \bigl(\operatorname{congruencePart}_m(p+1, L_1)\bigr)(Z).$$
Applying $\kappa_0^{-1}\operatorname{rescale}_\varpi$ and substituting $S$ (using the A1.1 Block G identity `ZS`, namely $(\operatorname{rescale}_\varpi(f(Z)))(S) = \operatorname{rescale}_\varpi(f)$ since $Z(\varpi S) = \varpi X$), we obtain:
$$\mu(S) = \kappa_0^{-1} \operatorname{rescale}_\varpi\!\bigl(\operatorname{congruencePart}_m(p+1, L_1)\bigr). \tag{D.1}$$

On the other hand, since $r_{\mathrm{ser}} \in \mathcal{O}_p[[X]]$ and $S \in \mathcal{O}_p[[X]]$ with $S(0) = 0$, the substituted remainder $R := r_{\mathrm{ser}}(S)$ lies in $\mathcal{O}_p[[X]]$ (constructed via `c r` in Line 222). Substituting $X \mapsto S$ into $\mu = u_1 X^{p+1} + u_2 X^{p+p^e} + \pi r_{\mathrm{ser}}$ gives
$$\mu(S) = u_1 S^{p+1} + u_2 S^{p+p^e} + \pi R. \tag{D.2}$$

Finally, since $L = L_1 + ([X^2]L) X^2$, linearity of $\operatorname{congruencePart}_m(p+1, -)$ and $\operatorname{rescale}_\varpi$ yields:
$$\psi - \mu(S) = \kappa_0^{-1} \operatorname{rescale}_\varpi\!\bigl(\operatorname{congruencePart}_m(p+1, ([X^2]L) X^2)\bigr) = ([X^2]\psi)\, X^2. \tag{D.3}$$
(Explicitly, if $2 \equiv p+1 \pmod m$ both sides equal $\kappa_0^{-1}\varpi^2([X^2]L)X^2$; if $2 \not\equiv p+1 \pmod m$ both sides are $0$.)

Setting $u_0 := [X^2]\psi$, combining (D.1)–(D.3) gives the exact three-term normal-form decomposition:
$$\psi = u_0 X^2 + u_1 S^{p+1} + u_2 S^{p+p^e} + \pi R. \tag{D.4}$$
Moreover, $\psi(0) = 0$ because $[X^0]L = 0$.

---

## Block E — Integrality of $u_0$, Ramified vs. Inert Case Distinction, and Unit Condition $|u_1|_p = 1$ (`FormalParameter.lean`, Lines 222, 238–247)

We verify $u_0 \in \mathcal{O}_p$ and the case-specific condition $(e = 1 \land p = d) \lor (e = 2 \land u_0 = 0 \land |u_1|_p = 1)$:

### Case 1: Ramified Case ($e = 1$, $p = d$) (Lines 240–243)
Here $m = p - 1$, $a = i\sqrt{d}$, $|\pi|_p = |\iota_p(i\sqrt{d})|_p$ (from `nπ`), and $|\pi|_p^2 = p^{-1} = |p|_p$ (from `hs`). Since $2 \equiv p + 1 \pmod{p - 1}$,
$$u_0 = [X^2]\psi = \kappa_0^{-1} \varpi^2 [X^2]L = \frac{p}{\varpi^{p+1}} \varpi^2 [X^2]L = \frac{p}{\pi} [X^2]L.$$
Because $L_2 = 2\,[X^2]L$ (Block A) and $p$ is odd (so $|2|_p = 1$), $|[X^2]L|_p = |L_2|_p$. Also $|p/\pi|_p = |p|_p / |\pi|_p = |\pi|_p = |\iota_p(i\sqrt{d})|_p$. Therefore,
$$|u_0|_p = |\iota_p(i\sqrt{d}) L_2|_p \le 1$$
by `nL` from `CMLattice.exists_log_theta`. Thus $u_0 \in \mathcal{O}_p$, and the first disjunct $(e = 1 \land p = d)$ holds.

### Case 2: Inert Case ($e = 2$) (Lines 244–247)
Here $m = p^2 - 1 > p$ (as $p > 1$).
1. **Vanishing of $u_0$**: If $2 \equiv p + 1 \pmod m$, then $m \mid (p - 1)$, contradicting $0 < p - 1 < m$. Hence $2 \not\equiv p + 1 \pmod m$, so $u_0 = [X^2]\psi = 0$ (and $|u_0|_p = 0 \le 1$).
2. **Unit property $|u_1|_p = 1$**: By definition of $\mu$,
   $$u_1 = [X^{p+1}]\mu = \frac{p}{\varpi^{p+1}} \varpi^{p+1} [X^{p+1}](L_1(Z)) = p\,[X^{p+1}](L_1(Z)).$$
   Since $p + 1 < m + 1$, A1.1 Block D (`cZ`) gives $[X^{p+1}](L_1(Z)) = [X^{p+1}]L_1$. Differentiating twice, $[X^{p-1}]\xi = [X^{p-1}](L_1'') = p(p + 1)[X^{p+1}]L_1$. Since $\gcd(p, p + 1) = 1$, $|p + 1|_p = 1$, and thus
   $$|u_1|_p = \bigl|p\,[X^{p+1}]L_1\bigr|_p = \bigl|p(p+1)[X^{p+1}]L_1\bigr|_p = \bigl|[X^{p-1}]\xi\bigr|_p.$$
   Because $p < m + 1$, A1.1 Block C (`hX`) gives $[X^p](Z - X) = 0$. Therefore the hypothesis $|-[X^p](Z - X)\cdot p|_p < 1$ of `U` (derived from `CMLattice.one_le_norm_coeff_translatedWp_nonsplit` at Line 178) holds trivially, yielding $1 \le |[X^{p-1}]\xi|_p = |u_1|_p$. Combined with $|u_1|_p \le 1$ (`b`), we conclude $|u_1|_p = 1$.

Thus the second disjunct $(e = 2 \land u_0 = 0 \land |u_1|_p = 1)$ holds.

---

## Block F — The Exponential Coefficient $\kappa$ and Its Valuation (`FormalParameter.lean`, Lines 221, 228, 248)

Given any $n \in \mathbb{N}$ coprime to $p$, define
$$N := (n m)^{-1} \in \mathbb{C}_p, \qquad \kappa := -(n m)^2 \kappa_0 = -(n m)^2 \frac{\varpi^{p+1}}{p} \in \mathbb{C}_p.$$
Since $\gcd(p, n) = 1$ and $\gcd(p, m) = 1$ ($m = p^e - 1$), we have $|n|_p = |m|_p = 1$, hence $|nm|_p = 1$, so:
- $|N|_p = |(nm)^{-1}|_p = 1$;
- $|\kappa|_p = |\kappa_0|_p = \dfrac{|\varpi|_p^{p+1}}{|p|_p}$.

Using $|p|_p = p^{-1}$ and $|\varpi|_p = p^{-\operatorname{nonsplitWeight}(d, p)} = p^{-\frac{e}{2(p^e - 1)}}$ (since $s = e$), we obtain
$$|\kappa|_p = p^{1 - \frac{e(p + 1)}{2(p^e - 1)}}.$$
Evaluating the exponent in both nonsplit cases (where $\chi_K(p) = 1 - e$, so $\frac{1 - \chi_K(p)}{2} = \frac{e}{2}$):
- **Ramified case ($e = 1$, $\chi_K(p) = 0$)**:
  $$1 - \frac{p + 1}{2(p - 1)} = \frac{2p - 2 - p - 1}{2(p - 1)} = \frac{p - 3}{2(p - 1)} = \frac{1}{2} - \frac{1}{p - 1} = \frac{1 - \chi_K(p)}{2} - \frac{1}{p - 1}.$$
- **Inert case ($e = 2$, $\chi_K(p) = -1$)**:
  $$1 - \frac{2(p + 1)}{2(p^2 - 1)} = 1 - \frac{1}{p - 1} = \frac{1 - (-1)}{2} - \frac{1}{p - 1} = \frac{1 - \chi_K(p)}{2} - \frac{1}{p - 1}.$$

Hence in both cases,
$$|\kappa|_p = p^{(1 - \chi_K(p))/2 - 1/(p - 1)}.$$

---

## Block G — Twisted Translates and the Integral Factorization (`FormalParameter.lean`, Lines 227–238)

Fix $n \in \mathbb{N}$ coprime to $p$ (so $n \neq 0$ since $p > 1$), with $N = (nm)^{-1}$ and $\kappa = -(nm)^2 \kappa_0$, and let $y \in \mathbb{C}$ satisfy $n y \in C.\Lambda$. Abbreviate $\theta := \operatorname{taylorVia}_{\iota_p}(C.\theta) = \exp(-L)$ and $\theta_y := \operatorname{taylorVia}_{\iota_p}(C.\mathrm{twistedTranslate}(1, y, C.\theta))$.

1. **Isogeny pullback of the twisted translate**: Set $\delta := nm \in \mathbb{N}_{>0} \subseteq \mathcal{O}_K$. Then $\bar{\delta} = \delta$, $\delta\bar{\delta} = (nm)^2$, $\bar{\delta} C.\Lambda \subseteq C.\Lambda$ (so `C.IsIsogeny C.1 (conj δ) ((n*m)^2)`), and $\delta y = m(ny) \in C.\Lambda$. By the source-supported lemma `CMLattice.rescale_translate_eq_theta_pow_mul`, there exists $u \in C.\mathrm{phiSeriesRing}$ such that
   $$\operatorname{rescale}_{nm}(\theta_y) = \theta^{(nm)^2} \cdot u. \tag{G.1}$$

2. **Absorption of the non-projected log-theta terms**: For each $i \in \mathbb{Z}$, A1.1 Block B (`hi i`) gives:
   - $\operatorname{rescale}_{\zeta^i}(\varphi) \in C.\mathrm{phiSeriesRing}$, so $C.\mathrm{phiSeriesRing}$ is closed under $\operatorname{rescale}_{\zeta^i}$ (`IsSeriesGenerator.rescale_mem`);
   - $\exp\!\bigl((\zeta^{-i})^{p+1} L\bigr) \cdot \operatorname{rescale}_{\zeta^{-i}}(\theta) \in C.\mathrm{phiSeriesRing}$ (`exists_log_theta` part (2) applied to $(\zeta^{-i}, (\zeta^{-i})^{p+1})$).

   Applying $\operatorname{rescale}_{\zeta^i}$ to the second series yields
   $$w_i := \exp\!\bigl((\zeta^i)^{-(p+1)} \operatorname{rescale}_{\zeta^i}(L)\bigr) \cdot \theta \in C.\mathrm{phiSeriesRing}.$$
   Multiplying over $i = 0, \dots, m - 1$ and using `congruencePart_eq_sum` ($\sum_{i=0}^{m-1} (\zeta^i)^{-(p+1)} \operatorname{rescale}_{\zeta^i}(L) = m \operatorname{congruencePart}_m(p+1, L)$) gives
   $$W_{\mathrm{avg}} := \prod_{i=0}^{m-1} w_i = \theta^m \cdot \exp\!\bigl(m \operatorname{congruencePart}_m(p+1, L)\bigr) \in C.\mathrm{phiSeriesRing}.$$
   Since $m \cdot (n^2 m) = (nm)^2$, forming $F := W_{\mathrm{avg}}^{n^2 m} \cdot u \in C.\mathrm{phiSeriesRing}$ and substituting (G.1) yields
   $$F = \theta^{(nm)^2} u \cdot \exp\!\bigl((nm)^2 \operatorname{congruencePart}_m(p+1, L)\bigr) = \operatorname{rescale}_{nm}(\theta_y) \cdot \exp\!\bigl((nm)^2 \operatorname{congruencePart}_m(p+1, L)\bigr).$$
   Multiplying both sides by $\exp\!\bigl(-(nm)^2 \operatorname{congruencePart}_m(p+1, L)\bigr)$ (valid as a formal power series identity since $\operatorname{congruencePart}_m(p+1, L)$ has zero constant term) gives
   $$\operatorname{rescale}_{nm}(\theta_y) = \exp\!\bigl(-(nm)^2 \operatorname{congruencePart}_m(p+1, L)\bigr) \cdot F. \tag{G.2}$$

3. **Rescaling to $\varpi X$ and integrality of $V$**: Apply $\operatorname{rescale}_\varpi \circ \operatorname{rescale}_N$ (where $N = (nm)^{-1}$) to (G.2).
   - On the LHS, $\operatorname{rescale}_\varpi(\operatorname{rescale}_{(nm)^{-1}}(\operatorname{rescale}_{nm}(\theta_y))) = \operatorname{rescale}_\varpi(\theta_y)$.
   - On the RHS, since $\operatorname{rescale}_\varpi$ and $\operatorname{rescale}_N$ commute,
     $$\operatorname{rescale}_\varpi(\theta_y) = \operatorname{rescale}_N\!\Bigl(\exp\!\bigl(-(nm)^2 \operatorname{rescale}_\varpi(\operatorname{congruencePart}_m(p+1, L))\bigr) \cdot \operatorname{rescale}_\varpi(F)\Bigr).$$
   - By definition of $\psi$ and $\kappa = -(nm)^2 \kappa_0$, $-(nm)^2 \operatorname{rescale}_\varpi(\operatorname{congruencePart}_m(p+1, L)) = \kappa \psi$, so the exponential factor is $\exp(\kappa \psi)$.
   - For the second factor: $F \in C.\mathrm{phiSeriesRing} \implies F(Z) \in \mathcal{O}_p[[X]]$ (`hZ.1`). Since $|\varpi|_p^m = |\pi|_p < 1$, we have $|\varpi|_p \le 1$, so $\operatorname{rescale}_\varpi(F(Z)) \in \mathcal{O}_p[[X]]$ (`g.rescale_mem`). Substituting $S \in \mathcal{O}_p[[X]]$ (`c`) produces $V \in \mathcal{O}_p[[X]]$ satisfying
     $$\mathrm{seriesToCp}(V) = \bigl(\operatorname{rescale}_\varpi(F(Z))\bigr)(S) = \operatorname{rescale}_\varpi(F)$$
     by A1.1 Block G (`ZS`).

Therefore,
$$\operatorname{rescale}_\varpi(\theta_y) = \operatorname{rescale}_N\!\bigl(\exp(\kappa \psi) \cdot \mathrm{seriesToCp}(V)\bigr),$$
completing Block G and the entire proof of `CMLattice.exists_formal_parameter`! $\blacksquare$

## Closure pass: the height-to-integrality factorization

In exists_eq_theta_pow_mul_of_norm_le, for \(f\) a section of degree \(m\) and \(|\iota f(z)|\le H(z)^m\) everywhere, the compact monomial section spanning result writes \(f/\theta^m=A(\xi)+\phi B(\xi)\), with \(\deg A\le\lfloor m/2\rfloor\). For even \(f\), reflection fixes \(\xi\) and interchanges the two roots for \(\phi\), so the odd component forces \(B=0\), and evaluation at the zero of \(\theta\) gives \(f(t)=[X^{m/2}]A\cdot\sigma(t)^m\) when \(m\) is even. This last formula also follows directly from the spanning monomials.

Choose \(|\iota x|\le1\) simultaneously attaining the coefficient norms of \(A,B,\Delta(X)=4X^3+a_1^2X^2+4X\) by the residue evaluation argument applied to \(\mathbb C\) with the valuation pulled back via \(\iota\). The pullback has algebraically closed residue field. The model discriminant satisfies \(|\iota(a_1^4-64)|=1\). At odd \(p\) the coefficient 4 is a unit; at \(2\) the discriminant forces \(a_1\) a unit. Thus \(|\iota\Delta(x)|=1\). Uniformization supplies \(z,-z\) with \(\xi(z)=\xi(-z)=x\) and \(\phi(z)-\phi(-z)\) a square root of \(\Delta(x)\), of norm one. Both roots are integral by the monic curve equation. Consequently \(H(\pm z)=|\iota\theta(\pm z)|\) by the height formula. The two equations for \(f/\theta^m\) have integral right hand sides and a unit determinant, so \(A(x),B(x)\) are integral. Maximal evaluation gives integrality of all coefficients. Substituting \(\xi,\phi\in O[[\phi]]\) proves the claimed factorization.

The torsion translate theorem applies this with the section \((U_y\theta)(\bar\delta X)\) of degree \(N=\delta\bar\delta\). Here \(\bar\delta\) is the given self-isogeny and \(\delta y\in\Lambda\). Its height bound is the degree-one case of Tate's trick. For a general isogeny \(a:C\to C'\) of degree \(N\), applying the same argument separately to the target monomial sections \(\theta',\sigma'^2,\phi'\theta'^3\) gives the three quotients by \(\theta^N,\theta^{2N},\theta^{3N}\) in the source parameter ring. The first quotient has constant one, so it is a unit there. Dividing the third by its cube yields \(\phi'(aX)\) in the source ring (here the prime on \(\phi'\) labels the target curve). Its linear coefficient is \(a\), hence \(|\iota a|\le1\).

Sources: Lib/CM/LocalHeight/IsogenyIntegrality.lean, exists_eq_theta_pow_mul_of_norm_le, rescale_translate_eq_theta_pow_mul, rescale_translatedWpDeriv_mem and norm_le_one_of_isogeny. The section spanning, compact model discriminant, and height bound are supplied by the subsequent closure-pass arguments.

### Tate's doubling argument

For the target translate write \(U_y f(w)=b_y(w)f(w+y)\). The multiplier is the exponential of an additive real-linear functional of \(w\) plus half its value at \(y\), as in the source's theta shift. Thus
\[
b_y(w)^4=b_y(2w)b_y(2w+y).
\]
Define \(R(z)=|\iota b_y(az)|H'(az+y)/H(z)^N\) and \(T(w)=|\iota b_y(w)|H'(w+y)/H'(w)\), where \(H'\) is the target height. The height doubling identity implies \(R(z)^4=R(2z)T(2az+y)\).

Both ratios are bounded: for either target section \(f=\sigma'\) or \(\theta'\), raise the translated expression to the \(2n\)-th power, where \(ny\in\Lambda'\). The torsion shift of \(f^{2n}\) satisfies the degree-\(2n\) Appell–Humbert multiplier because \(2ny\) is in the requisite multiplied dual lattice. Pullback by \(a\) gives degree \(2nN\). Express this section as a finite linear combination of source monomial sections; each is bounded by the corresponding power of the height. Taking the \(2n\)-th root and the maximum for \(\sigma',\theta'\) bounds \(R\). The identity-isogeny case bounds \(T\). First use the doubling identity for \(T\), giving \((\sup T)^4\le(\sup T)^2\), hence \(\sup T\le1\); then \((\sup R)^4\le\sup R\) gives \(\sup R\le1\). Multiplicativity of the degree-\(m\) translate multiplier and the hypothesis on \(g\) yield the exact norm bound \(|\iota (U_y^m g)(az)|\le H(z)^{mN}\). This is norm_translate_le_naiveHeight_pow with the source height identities and section spanning as inputs.

### Norm-pair closure in exists_log_theta

Write \(A=O[[\phi]]\) for the compact integral parameter ring. Its reversion criterion makes it closed for coefficientwise convergence: after substituting the formal inverse of \(\phi\), each resulting coefficient depends on finitely many original coefficients and must lie in the closed valuation ring. Let \(L=-\log\theta\) with zero constant term; evenness gives \(L'(0)=0\). For a nonzero quadratic integer \(a\), with \(b=a\bar a\) and both read through \(\iota\), the isogeny assertions just reconstructed give \(\phi(aX)\in A\) and \(F=\exp(bL)\theta(aX)\in A\). Also \(F(0)=1\), so the unit criterion and derivative stability give \(F'/F=(bL-L(aX))'\in A\). Every coefficient in these three tests depends continuously on \(a,b\) because the substituted series and the exponent have zero constant term. The three tests extend to the closure of the norm pairs, including the zero pair by direct substitution.

Differentiating the theta addition identity twice in its shift variable at zero gives \(L''=L_2+\xi\) with \(L_2=-\theta''(0)\). For \(a=c_0\) and \(a=\bar c_0\) the embedded norm parameter \(b\) is identical. Subtract the two logarithmic derivatives just shown to be in \(A\). Their linear coefficients differ by \(\pm(a^2-\bar a^2)L_2=\pm(a-\bar a)L_2\), since \(a+\bar a=1\) and \(\xi(0)=0\). Every element of \(A\) has integral linear coefficient because \(\phi'(0)=1\). This gives \(|\iota(\sqrt{-d})L_2|\le1\). The closure and coefficient bound of LogTheta.lean are therefore reduced to the geometric section and height inputs above.

### The naive height identities used above

The height is \(\max(|\iota\sigma(z)|,|\iota\theta(z)|)>0\), since the two functions have distinct zero cosets. Divide \(\iota\sigma,\iota\theta\) by a value \(c\) attaining the height, giving \(a,b\in O\), one equal to one. Write \(w=(ab)^2\), \(X=\iota\sigma(2z)/c^4\), and \(D=\iota(a_1)^2-8w\). The duplication formulas in CurveTheta.lean give \(X^2=w(4(1+w^2)+\iota(a_1)^2w)\) and \(\iota\theta(2z)/c^4=b^4-a^4=\pm(1-w^2)\). Both normalized values are integral. They cannot both be nonunits, since
\[
\iota(a_1^4-64)=D X^2+(D(D+12w)-64)(1-w^2)
\]
is a unit by the model discriminant theorem. The resulting maximum is one, giving exact height doubling. Likewise the normalized \(G=\iota(\phi\theta^3)/c^3\) satisfies \(G^2+\iota(a_1)a^2bG=a^6+a^2b^4\), so the monic equation makes \(G\) integral. This proves the height identities used in Tate's argument, conditional on the two compact model coefficient bounds and the theta duplication formulas.

One simplification in the preceding factorization is that the polynomial \(\Delta=4X^3+a_1^2X^2+4X\) has coefficient norm one directly: at odd primes \(4\) is a unit, and at \(2\) the discriminant unit forces \(a_1\) to be a unit. No intermediate factorization of the discriminant is needed.

The monomial spanning needed in both height arguments follows by division at the zero coset \(t+\Lambda\) of the degree-one section \(\theta\). Degrees zero and one are constants and multiples of \(\theta\), respectively, by compactness and the degree-one theta dimension. In each degree \(m\ge2\), choose the monomial with no \(\theta\) factor, namely \(\sigma^{m}\) for even \(m\) and \(\sigma^{m-3}G\) for odd \(m\), where \(G=\phi\theta^3\). It is nonzero at \(t\): \(\sigma(t)\ne0\) and \(G(t)^2=\sigma(t)^6\). Subtract its multiple to make a given section vanish at \(t\). Quasiperiodicity propagates the zero to the full coset, so dividing by \(\theta\), whose zeros are simple, gives an entire section of degree \(m-1\). Induction after multiplying back by \(\theta\) proves sections_le_span_monomialSection, with pole order on the zero coset explaining the degree bound on the even polynomial.
