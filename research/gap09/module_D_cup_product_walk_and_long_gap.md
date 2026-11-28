# GAP-9 Module D — Integral Cup Products, Safety, the Frobenius Walk, and Long Gaps

**Authoritative Frozen Source:** `grh-lean/grh-compact/` at commit `72fead102f663d5c7a407964a13dc0cf9d977207`  
**External Cross-Reference:** Bartosz Naskręcki, *grh-compact — a Lean artifact read back into mathematics* (`https://nasqret.github.io/riemann-rev/writeup/browse/note-cup-product-walk.html`, Chapter VIII, Section 0.46; metadata verified via web index; full proofs reconstructed and independently verified directly from the frozen Lean source).  
**Principal Source Files:** `New/Lift/CupProductBound.lean`, `New/Lift/LongGap.lean`, `Lib/PadicHodge/WachGamma/KisinModuleDefs.lean`.

---

## D1. Pairing Sides, Third Side, and Safety (`CupProductBound.lean`)

Let $k$ be a `KummerChart Γ` and $S, S'$ two `PairingSide O`'s with kernel lattices $Y, Y'$, trivial-action lattices $C, C'$, cocycle maps $\alpha : C \to Z_f(Y)$, $\alpha' : C' \to Z_f(Y')$, and extension lattices $\widetilde{Y} = Y \oplus C$, $\widetilde{Y}' = Y' \oplus C'$.
- `wittFst`: $W(C^\flat) \otimes \widetilde{Y} \to W(C^\flat) \otimes Y$ is induced by $(y, c) \mapsto y$. By `wittFst_smul`, for any $n = (a, g) \in \mathbb{Z} \times \Gamma$ and $x \in W(C^\flat) \otimes \widetilde{Y}$,
  $$\mathrm{wittFst}(n \cdot x) = n \cdot \mathrm{wittFst}(x) + (1 \otimes \alpha(\cdot)(g))\bigl(n \cdot \mathrm{projTriv}(x)\bigr).$$
- A **side pairing** $P : S.\mathrm{SidePairing}\,S'$ consists of a modulus $m \ge 1$, an equivariant $O$-bilinear pairing $P.\mathrm{modPairing} : Y \times Y' \to \mathbb{Z}/p^m(1)$ (extended $W(C^\flat)$-bilinearly to `P.wittPairing`), a $\mathbb{Z}_p$-linear map $P.\mathrm{toZp} : O \to \mathbb{Z}_p$, and a crystalline cocycle $P.\mathrm{thirdClass} \in Z_f((Y \otimes_O Y')^\vee(1))$ whose pairing $P.\mathrm{thirdPairing} : (Y \otimes_O Y')^\vee(1) \times (Y \otimes_O Y') \to O(1)$ lifts $P.\mathrm{modPairing}$ modulo $p^m$ via $P.\mathrm{toZp}$.
- **Third side (`P.thirdSide`)**: kernel lattice $(Y \otimes_O Y')^\vee(1)$ with jump sets
  $$U_3(i) = \{0\} \cup \{-u - u' - 1 : u \in S.U(i),\; u' \in S'.U(i)\}$$
  (incorporating the exact Tate-dual shift $-u - u' - 1$), trivial lattice $C_3 = O$, and $\alpha_3(o) = o \cdot P.\mathrm{thirdClass}$.
- **`smallPart m`** (`KisinModuleDefs.lean:82`): the $A_{\mathrm{inf}}$-submodule $W(\mathfrak{m}^\flat) \cdot (1 \otimes 1) \subset W(C^\flat) \otimes \mathbb{Z}/p^m(1)$.
- **`P.IsSafe e w y`**: $p^e \cdot P.\mathrm{wittPairing}(\mathrm{wittFst}(w), \mathrm{wittFst}(y)) \in \mathrm{smallPart}(m)$.
- **`P.ScaledCupBounds e c c'`**: for every topology on $\Gamma$ making $j : \Gamma \to G_p$ an open embedding, the cup product of $\alpha(c)$ and $p^e \alpha'(c')$ under $P.\mathrm{modPairing}$ is a continuous coboundary in $B^2(\Gamma, \mu_{p^m}(\overline{\mathbb{Q}}_p))$.

---

## D2. Safety Implies Integral Cup-Product Vanishing (`Pairing.ScaledCupBounds.of_isSafe`)

**Theorem D1 (`Pairing.ScaledCupBounds.of_isSafe`, `CupProductBound.lean:83`).** *Let $e_1 + e_2 + e_3 \le e$, and let $x, w \in W(C^\flat) \otimes \widetilde{Y}$ and $x' \in W(C^\flat) \otimes \widetilde{Y}'$ satisfy:*
$$\mathrm{projTriv}(x) = \mathrm{projTriv}(w) = p^{e_1}(1 \otimes c), \qquad \mathrm{projTriv}(x') = p^{e_2}(1 \otimes c').$$
*Suppose that for all $g, h \in \Gamma'$, all four pairs*
$$(gx - x,\; g(hx' - x')), \quad (w - x,\; gx' - x'), \quad (gw - w,\; g(\varphi x' - x')), \quad (\varphi x - w,\; g\varphi x' - \varphi x')$$
*satisfy `P.IsSafe e₃`. Then `P.ScaledCupBounds e c c'` holds.*

*Proof.* Fix any topology on $\Gamma$ for which $j : \Gamma \to G_p$ is an open embedding. Write $B(u, v) = p^{e_3} P.\mathrm{wittPairing}(\mathrm{wittFst}(u), v)$ and $p^e = r \cdot p^{e_1 + e_2 + e_3}$ ($r \in \mathbb{N}$).
1. *Artin–Schreier–Witt primitive (`TateTwist.smallPart_spec`, Herr 1998):* On $W(C^\flat) \otimes \mathbb{Z}/p^m(1)$, $\varphi - 1$ is surjective, $\varphi(d) - d \in \mathrm{smallPart}(m) \implies \exists k \in \mathbb{Z}/p^m(1)$ with $d - (1 \otimes k) \in \mathrm{smallPart}(m)$, and $\mathrm{smallPart}(m) \cap (1 \otimes \mathbb{Z}/p^m(1)) = 0$. Pick $y \in W(C^\flat) \otimes \mathbb{Z}/p^m(1)$ solving
   $$\varphi(y) - y = B(w,\; \mathrm{wittFst}(\varphi x' - x')).$$
2. *Constructing the cochain $\kappa : \Gamma' \to \mathbb{Z}/p^m(1)$:* For each $g \in \Gamma'$, define
   $$D_g := B(gx,\; g\,\mathrm{wittFst}(x')) - g\bigl(B(x,\; \mathrm{wittFst}(x')) - y\bigr) - B(x,\; \mathrm{wittFst}(gx' - x')) - y.$$
   Using $\varphi g = g \varphi$, equivariance of $B$ (`smul_wittPairing`), `wittFst_smul` (noting $\varphi$ acts trivially on $\mathrm{projTriv}(x), \mathrm{projTriv}(w), \mathrm{projTriv}(x')$ and $g$ fixes $1 \otimes c, 1 \otimes c'$), and $\varphi(y) - y = B(w, \mathrm{wittFst}(\varphi x' - x'))$, a direct expansion gives
   $$(\varphi - 1) D_g = B(\varphi x - w,\; \mathrm{wittFst}(g\varphi x' - \varphi x')) - B(gw - w,\; g\,\mathrm{wittFst}(\varphi x' - x')) - B(w - x,\; \mathrm{wittFst}(gx' - x')) \in \mathrm{smallPart}(m)$$
   by the second, third, and fourth safety hypotheses. Hence by `smallPart_spec`, there is a unique $\kappa(g) \in \mathbb{Z}/p^m(1)$ such that $D_g - (1 \otimes \kappa(g)) \in \mathrm{smallPart}(m)$.
3. *Coboundary identity on $\Gamma'$:* For any $g, h \in \Gamma'$, compute $g D_h - D_{gh} + D_g$. By `wittFst_smul`,
   $$\mathrm{wittFst}(gx) = g\,\mathrm{wittFst}(x) + p^{e_1}(1 \otimes \alpha(c)(g)), \qquad \mathrm{wittFst}(hx' - x') = h\,\mathrm{wittFst}(x') - \mathrm{wittFst}(x') + p^{e_2}(1 \otimes \alpha'(c')(h)).$$
   All terms involving $y$ and $B(x, \mathrm{wittFst}(x'))$ telescope identically, leaving
   $$g D_h - D_{gh} + D_g + B(gx - x,\; g\,\mathrm{wittFst}(hx' - x')) = p^{e_1 + e_2 + e_3} \cdot 1 \otimes P.\mathrm{modPairing}\bigl(\alpha(c)(g),\; \rho'(g)\alpha'(c')(h)\bigr).$$
   By the first safety hypothesis, $B(gx - x, g\,\mathrm{wittFst}(hx' - x')) \in \mathrm{smallPart}(m)$. Multiplying by $r$ and using $\mathrm{smallPart}(m) \cap (1 \otimes \mathbb{Z}/p^m(1)) = 0$ yields the exact identity in $\mathbb{Z}/p^m(1)$ (and hence in $\mu_{p^m}(\overline{\mathbb{Q}}_p)$):
   $$p^e P.\mathrm{modPairing}\bigl(\alpha(c)(g),\; \rho'(g)\alpha'(c')(h)\bigr) = r\bigl(\chi(g)\kappa(h) - \kappa(gh) + \kappa(g)\bigr) \qquad (\forall g, h \in \Gamma').$$
4. *Continuity of $r\kappa$:* Since $Y, Y'$ are potentially crystalline and $\alpha(c), \alpha'(c')$ are crystalline cocycles, for $h \in \Gamma'$ in a sufficiently small neighborhood $U$ of $1$ we have $\alpha(c)(h) \in p^m Y$, $\alpha'(c')(h) \in p^m Y'$, $B(x, \mathrm{wittFst}(hx' - x')) \in \mathrm{smallPart}(m)$, and $hy - y \in \mathrm{smallPart}(m)$ (by the last clause of `smallPart_spec`). Then $D_h \in \mathrm{smallPart}(m)$, so $\kappa(h) = 0$ for $h \in U$; combined with the coboundary identity, $r\kappa$ is locally constant on $\Gamma'$.
5. *Restriction–transfer to $\Gamma$:* Thus the continuous $2$-cocycle $(g, h) \mapsto p^e P(\alpha(c)(g), \rho'(g)\alpha'(c')(h))$ defines a class $\xi \in H^2_{\mathrm{cont}}(\Gamma, \mu_{p^m})$ whose restriction to the open finite-index subgroup $\Gamma' \le \Gamma$ is $0$. By corestriction–restriction (`index_smul_eq_zero_of_resH2`), $[\Gamma : \Gamma']\xi = 0$. Since $p^m \xi = 0$ and $\gcd([\Gamma : \Gamma'], p) = 1$ (`index_coprime`), we conclude $\xi = 0$. $\square$

---

## D3. Exponent Safety (`isSafe_sum`, `isSafe_of_exponents`, `isSafe_smul_sub`)

**Lemma D2 (`isSafe_sum`, `LongGap.lean:91`).** *If $u_i \in \widetilde{Y}.\mathrm{letterPart}(i)$, $v_i \in \widetilde{Y}'.\mathrm{letterPart}(i)$, and `P.IsSafe κ (u_i) (v_i)` for every letter $i$, then `P.IsSafe κ (∑_i u_i) (∑_i v_i)`.*

*Proof.* For $j \ne i$, $\zeta$ acts on $u_j$ as $\omega(j)$ and on $v_i$ as $\omega(i)$; since $P.\mathrm{wittPairing}$ is $O$-bilinear, $(\omega(j) - \omega(i)) P.\mathrm{wittPairing}(\mathrm{wittFst}(u_j), \mathrm{wittFst}(v_i)) = 0$. As $\omega(j) - \omega(i) \in \Lambda^\times$ (`isUnit_teichmuller_sub`), all off-diagonal terms vanish, leaving $\sum_i p^\kappa P.\mathrm{wittPairing}(\mathrm{wittFst}(u_i), \mathrm{wittFst}(v_i)) \in \mathrm{smallPart}(m)$. $\square$

**Lemma D3 (Strictness, `exists_inclKer_eq_of_projTriv_eq_zero`, `LongGap.lean:132`).** *If $w \in S.\mathrm{kerWithExponents}(i, o)$, then $w = \mathrm{inclKer}(y)$ for a unique $y \in Y.\mathrm{withExponents}(i, o)$, and $w \in \mathcal{N}_{\widetilde{Y}} \implies y \in \mathcal{N}_Y$.*

*Proof.* Exactness of $0 \to W(C^\flat) \otimes Y \to W(C^\flat) \otimes \widetilde{Y} \to W(C^\flat) \otimes C \to 0$ gives $w = \mathrm{inclKer}(y)$. By `exists_extend_form` (which uses Ax–Sen–Tate on $B_{\mathrm{dR}}$ and the crystalline cocycle property of $\alpha(c)$ to extend any $\mu \in Y.\mathrm{forms}$ mapping $1 \otimes Y \to W$ to $\nu \in \widetilde{Y}.\mathrm{forms}$ mapping $A_{\mathrm{inf}} \otimes \widetilde{Y} \to W$), $y$ inherits all Hodge-filtration bounds of $w$, hence $y \in Y.\mathrm{withExponents}(i, o)$; and `coordRetract` compatibility gives $w \in \mathcal{N}_{\widetilde{Y}} \implies y \in \mathcal{N}_Y$. $\square$

**Proposition D4 (`SidePairing.isSafe_of_exponents`, `SidePairing.isSafe_smul_sub`, `LongGap.lean:244, 265`).** *Let $w \in S.\mathrm{kerWithExponents}(i, o)$, $y \in S'.\mathrm{kerWithExponents}(i, o')$, and $n \in P.\mathrm{thirdSide}.\mathrm{pointsOver}(1, \sigma^{-l} i, \kappa, o_2, o_3)$ with $o_2(a, \cdot)$ antitone for each $a \ge 0$. Assume*
$$o(a, u) + o'(a, u') + \mathrm{frobExponent}(l, 0, o_2)(a, -u - u' - 1) > 0 \qquad (\forall a \ge 0,\; u \in S.U(\sigma^{-a}i),\; u' \in S'.U(\sigma^{-a}i)).$$
*Then `P.IsSafe κ (zτ w) y` and `P.IsSafe κ w (zτ y)` hold. Consequently, if $x \in S.\mathrm{pointsOver}(c, i, e, o_1, o)$, then `P.IsSafe κ (gx - x) (gy)` holds for all $g \in \Gamma'$.*

*Proof.* By Lemma D3, lift $w, y$ to $Y, Y'$ with exponents $o, o'$. Transport $n$ via $\varphi^l$ (`phi_pow_smul_mem_pointsOver`) to $\varphi^l n \in P.\mathrm{thirdSide}.\mathrm{pointsOver}(1, i, \kappa, \mathrm{frobExponent}(l, 0, o_2), \mathrm{frobExponent}(l, 1, o_3))$. By antitonicity of $o_2(a, \cdot)$ and the assumed strict inequality, for any $u \in S.U(\sigma^{-a}i)$, $u' \in S'.U(\sigma^{-a}i)$, and $v \in (S.U + S'.U)(\sigma^{-a}i)$ with $u + u' \le v$, we have $1 - \mathrm{frobExponent}(l, 0, o_2)(a, -v-1) \le o(a, u) + o'(a, u')$. By `wittPairing_mem_withExponents` (Module B3), $w \otimes y \in (Y \otimes Y').\mathrm{withExponents}(i, (a, v) \mapsto 1 - \mathrm{frobExponent}(l, 0, o_2)(a, -v-1))$. Pairing again with $\varphi^l n$ via $P.\mathrm{thirdPairing}$ into `tateLattice O` (whose sole jump is $-1$) gives $P.\mathrm{thirdPairing}(\varphi^l n, w \otimes y) \in O(1).\mathrm{withExponents}(i, \mathrm{stdExponent}(0))$, because $(1 - f) + f = 1 = -(-1)$. By `tau_pow_smul_mem_ainfLattice_of_chi 1`, $\tau \cdot P.\mathrm{thirdPairing}(\varphi^l n, w \otimes y) \in A_{\mathrm{inf}} \otimes O(1)$. Multiplying by $z = [\varpi^\flat] \in W(\mathfrak{m}^\flat)$ and applying `toZp` modulo $p^m$ lands in $\mathrm{smallPart}(m)$; by `wittPairing_constantAt_and_thirdPairing`, this image equals $p^\kappa P.\mathrm{wittPairing}(z\tau w, y) = p^\kappa P.\mathrm{wittPairing}(w, z\tau y)$. For the second claim, apply the first to $(z\tau)^{-1}(gx - x) \in S.\mathrm{kerWithExponents}(i, o)$ and $gy \in S'.\mathrm{kerWithExponents}(i, o')$. $\square$

---

## D4. Points at Cuts and the Frobenius Walk (`SidePairing.scaledCupBounds_of_points_at_cuts`)

Let $\mathrm{cut}, Q : \mathrm{Letter} \to \mathrm{Prop}$ be predicates, and for each letter $i$ let $l(i) = \min\{a > 0 : \mathrm{cut}(\sigma^{-a} i)\}$ be the smallest positive backward distance to a cut. Recall `HasDeepPoint S S' c i e cut l o o' z (Q i)`: there exist a depth $d : \mathbb{N} \times \mathbb{Z} \to \mathbb{Z}$ and $r \in \mathbb{N}$ such that $S.\mathrm{pointsOver}(c, i, e, o(i), d)$ is nonempty, $\mathrm{cut}(\sigma^{-r} i)$ holds, and for all $a \ge 0$, $u \in S.U(\sigma^{-a}i)$, $v \in S'.U(\sigma^{-a}i)$:
$$-z(i, a, -u-v-1) - d(a, u) < \min(-v,\; o'(i, a, v)),$$
and if $Q(i)$ holds, then additionally $\mathrm{stdExponent}(l, a, u) \le o(i, a, u)$ and
$$-\mathrm{frobExponent}(r, 0, z(\sigma^{-r} i))(a, -u-v-1) - d(a, u) < \min\bigl(o'(i, a, v),\; \mathrm{frobExponent}(l, 0, o'(\sigma^{-l} i))(a, v)\bigr).$$

**Theorem D5 (The Frobenius Walk, `SidePairing.scaledCupBounds_of_points_at_cuts`, `LongGap.lean:273`).** *Assume that at every cut letter $i$:*
1. `S.HasDeepPoint S' c i e cut (l i) o o' z (Q i)` holds;
2. `S'.HasDeepPoint S c' i e' cut (l i) o' o z (¬Q i)` holds;
3. $P.\mathrm{thirdSide}.\mathrm{pointsOver}(1, i, \kappa, z(i), z'(i))$ is nonempty and $z(i, a, \cdot)$ is antitone for all $a \ge 0$.
*Then `P.ScaledCupBounds E c c'` holds for every $E \ge e + e' + \kappa$.*

*Proof.* At each cut $i$, choose points $x_i, x'_i, n_i$ witnessing (1)–(3) (with depths $d_i, d'_i$ and cut-distances $r_i, r'_i$). For any predicate $R : \mathrm{Letter} \to \mathrm{Prop}$, define the backward step-count function
$$d_R(i) := \begin{cases} 0 & \text{if } R(i) \wedge \mathrm{cut}(i), \\ l(i) & \text{otherwise.} \end{cases}$$
Clearly $\mathrm{cut}(\sigma^{-d_R(i)} i)$ always holds. Moreover, since $l(i)$ is the *least* positive backward distance to a cut, for every letter $i$ we have the exact identity
$$d_\bot(i) = l(i) = d_\top(\sigma^{-1} i) + 1$$
(indeed if $\mathrm{cut}(\sigma^{-1} i)$ holds then $l(i) = 1 = 0 + 1$, and otherwise $l(i) = l(\sigma^{-1} i) + 1$). Now for any letterwise family $y_\bullet$, assemble the global vector
$$u(y, R) := \sum_{i \in \mathrm{Letter}} \varphi^{d_R(i)}\bigl(y_{\sigma^{-d_R(i)} i}\bigr).$$
Because $\varphi$ permutes the index $i \mapsto \sigma i$ and $d_\bot(\sigma i) = d_\top(i) + 1$, we obtain the exact global Frobenius-compatibility identity:
$$\varphi \cdot u(y, \top) = \sum_i \varphi^{d_\top(i) + 1}(y_{\sigma^{-d_\top(i)} i}) = \sum_j \varphi^{d_\bot(j)}(y_{\sigma^{-d_\bot(j)} j}) = u(y, \bot).$$
Set $x := u(x_\bullet, \top)$, $w := u(x_\bullet, Q)$, and $x' := u(x'_\bullet, \top)$. By `phi_pow_smul_mem_pointsOver` and $\sum_i \pi_i = \mathrm{id}$, we have $\mathrm{projTriv}(x) = \mathrm{projTriv}(w) = p^e(1 \otimes c)$ and $\mathrm{projTriv}(x') = p^{e'}(1 \otimes c')$. We verify all four safety conditions of Theorem D1 at exponent $\kappa$ by splitting into letters via Lemma D2 (`isSafe_sum`):
1. **$(gx - x,\; g(hx' - x'))$:** At letter $i$, the components are $(g - 1)\varphi^{d_\top(i)} x_{\sigma^{-d_\top(i)}i}$ and $g(h - 1)\varphi^{d_\top(i)} x'_{\sigma^{-d_\top(i)}i}$, with depth $\mathrm{frobExponent}(d_\top(i), 1, d_{\sigma^{-d_\top(i)} i})$ and exponents $\mathrm{frobExponent}(d_\top(i), 0, o'(\sigma^{-d_\top(i)} i))$. Using the third-side point $n_{\sigma^{-d_\top(i)} i}$ at distance $d_\top(i)$: for $a < d_\top(i)$ the exponent sum is $1 + 0 + 0 > 0$; for $a \ge d_\top(i)$ it is $d(a - d_\top(i), u) + o'(a - d_\top(i), v) + z(a - d_\top(i), -u-v-1) > 0$ by the first inequality of `HasDeepPoint`. Proposition D4 (`isSafe_smul_sub`) applies.
2. **$(w - x,\; gx' - x')$:** At letter $i$, if $\neg\mathrm{cut}(i)$ or $Q(i)$ then $d_Q(i) = d_\top(i)$ so the $i$-component of $w - x$ is $0$. If $\mathrm{cut}(i) \wedge \neg Q(i)$, then $d_\top(i) = 0$ and $d_Q(i) = l(i)$, so $w_i - x_i$ lies in $\mathrm{kerWithExponents}(i, o(i) \sqcap \mathrm{frobExponent}(l(i), 0, o(\sigma^{-l(i)} i)))$ while $(gx' - x')_i$ has depth $d'_i$. Using the third-side point $n_{\sigma^{-r'(i)} i}$ from $S'$'s `HasDeepPoint` (where $\neg Q(i)$ is true!), the second inequality of `HasDeepPoint` gives positivity for all $a \ge 0$, so Proposition D4 applies.
3. **$(gw - w,\; g(\varphi x' - x'))$:** Since $\varphi x' = u(x'_\bullet, \bot)$, if $\neg\mathrm{cut}(i)$ then $d_\bot(i) = l(i) = d_\top(i)$ so $(\varphi x' - x')_i = 0$. If $\mathrm{cut}(i) \wedge Q(i)$, then $d_Q(i) = 0$ and $(\varphi x' - x')_i$ has exponents $o'(i) \sqcap \mathrm{frobExponent}(l(i), 0, o'(\sigma^{-l(i)} i))$, so `isSafe_smul_sub` with $n_{\sigma^{-r(i)} i}$ (from $S$'s `HasDeepPoint` with $Q(i)$ true) applies. If $\mathrm{cut}(i) \wedge \neg Q(i)$, then $d_Q(i) = l(i)$ so $(gw - w)_i$ has depth $\mathrm{frobExponent}(l(i), 1, d_{\sigma^{-l(i)} i})$ while $(\varphi x' - x')_i$ has exponents $\ge \mathrm{stdExponent}(l(i))$ (from $S'$'s `HasDeepPoint` with $\neg Q(i)$ true, which gives $o'(i) \ge \mathrm{stdExponent}(l(i))$!); `isSafe_smul_sub` with $n_{\sigma^{-l(i)} i}$ gives positivity for $a < l(i)$ ($1 + 0 + 0 > 0$) and for $a \ge l(i)$ (by the first inequality of `HasDeepPoint` at $\sigma^{-l(i)} i$).
4. **$(\varphi x - w,\; g\varphi x' - \varphi x')$:** Since $\varphi x = u(x_\bullet, \bot)$, if $\neg\mathrm{cut}(i)$ or $\neg Q(i)$ then $d_\bot(i) = l(i) = d_Q(i)$ so $(\varphi x - w)_i = 0$. If $\mathrm{cut}(i) \wedge Q(i)$, then $d_Q(i) = 0, d_\bot(i) = l(i)$, $S$'s `HasDeepPoint` gives $o(i) \ge \mathrm{stdExponent}(l(i))$, and Proposition D4 with $n_{\sigma^{-l(i)} i}$ gives positivity.

Theorem D1 therefore concludes `P.ScaledCupBounds E c c'` for $E \ge e + e' + \kappa$. $\square$

**Corollary D6 (`SidePairing.scaledCupBounds_of_killsCokernel`, `LongGap.lean:331`).** *Suppose $p^\kappa E^a$ kills the cokernel at every letter $i$ for $S, S', P.\mathrm{thirdSide}$, `NoMultipleNear p (6(a+η+W)) (b i)` holds, $S.U(i), S'.U(i)$ lie in opposite windows $[-\eta, \eta] \cup \mp \varepsilon(i)[b_i, b_i + W]$, and either (i) neither $S.U(i)$ nor $S'.U(i)$ meets $[-a, 0)$, or (ii) $k$ is unramified, $p \ge 5$, $\eta \ge 1$, and $S'.U(i) \subseteq [-\eta, 0]$. Then `P.ScaledCupBounds H c c'` holds for any $H \ge 3(\kappa + (48(a+\eta+W)+4)d)$.*

*Proof.* Set $\mathrm{cut} = \top$, $l \equiv 1$, and $D = \mathrm{raisedAtE}(2a + \eta)$. Deepen the points from Proposition C5 (`pointsOver_nonempty_of_killsCokernel`) to depth $D$ using Corollary B6(2) (`pointsOver_nonempty_of_noMultipleNear`), at cost $(48(a+\eta+W)+4)d$ per side. In branch (i), set $Q(i) \iff \varepsilon(i) = 1$; in branch (ii), $Q \equiv \bot$, and for $S'$ we first lift via `killsCokernel_of_isUnramified 0 0` (possible since $S'.U \subseteq [-\eta, 0] \le 0$), deepen to $D$, apply $\varphi$, and deepen to $D \circ \mathrm{pred}$. Applying Theorem D5 yields $E = 3(\kappa + (48(a+\eta+W)+4)d) \le H$. $\square$

---

## D5. Long Gaps and Multiplicity-Controlled Combinations (`LongGap.lean:358–496`)

1. **Multiplicity-controlled $\mathbb{Z}_p$-combination (`exists_comb_of_jumpMultiplicity_le`, `LongGap.lean:366`):** Assume $k$ is unramified, $L.\mathrm{jumpMultiplicity}(\sigma^{-b} l, u) \le n$, and $o(b, u) < o(b, v)$ for all jumps $v \in L.U(\sigma^{-b} l)$ with $v < u$. Then any $fn + 1$ elements $x_j \in \mathcal{N} \cap \mathrm{withExponents}(l, o)$ have a $\mathbb{Z}_p$-linear combination $\sum c_j x_j$ with some $c_{j_0} = 1$ lying in
   $$\mathrm{locKisinPart}\bigl(\mathrm{withExponents}(l, o + \delta_{0,a})\bigr) + \mathrm{locKisinPart}\bigl(\mathrm{withExponents}(l, \mathrm{raiseExponent}(o, b, u))\bigr).$$
   *Proof.* By `exists_span_formsOfType_mod_pred`, choose $r \le n$ forms $\nu_1, \dots, \nu_r \in \mathrm{formsOfType}(\sigma^{-b} l, u)$ spanning modulo type $u - 1$, and write $\nu_m(\varphi^{-b} x_j) = t^{o(b, u)} \tau_{j, m}$ with $\tau_{j, m} \in B_{\mathrm{dR}}^+$. By Auerbach's lemma (`exists_auerbach`) on the $\mathbb{C}_p$-subspace $U \subseteq \mathbb{C}_p^r$ spanned by the rows $(\theta(\tau_{j, m}))_m$, there is a subset $s_1, \dots, s_{\dim U}$ such that every row is an $\mathcal{O}_{\mathbb{C}_p}$-combination of the rows $s_k$. Lift these coefficients to $A_{j, k} \in A_{\mathrm{inf}}$, apply $\lambda_0 \circ \varphi^b$ to get elements of $S$, and reduce modulo $E$ (which has degree $e = 1$) to $w_{j, k} \in \Lambda$ with $\lambda_0(\varphi^b A_{j, k}) = w_{j, k} + E y_{j, k}$. Since $\mathrm{rk}_{\mathbb{Z}_p} \Lambda^{\dim U} = f \dim U \le fr \le fn < fn + 1$, the $fn + 1$ vectors $(w_{j, k})_k$ satisfy a nontrivial $\mathbb{Z}_p$-linear relation $\sum a_j w_{j, k} = 0$. Dividing by an entry $a_{j_0}$ of minimal $p$-adic valuation gives $c_j \in \mathbb{Z}_p$ with $c_{j_0} = 1$ and $\sum c_j w_{j, k} = 0$. Then
   $$\sum_j c_j x_j = E \sum_{j, k} c_j y_{j, k} x_{s_k} + \sum_j c_j \mathrm{coordRetract}\Bigl(x_j - \sum_k (\varphi^b A_{j, k}) x_{s_k}\Bigr),$$
   where the first sum lies in $E \cdot \mathrm{withExponents}(l, o) \subseteq \mathrm{withExponents}(l, o + \delta_{0, a})$ and each summand in the second has leading $\theta$-term $0$ at $(b, u)$, hence lies in $\mathrm{withExponents}(l, \mathrm{raiseExponent}(o, b, u))$. $\square$

2. **Coefficient extraction (`coeff_mem_constantsModE`, `LongGap.lean:430`):** For $l > 0$, define $\mathrm{shiftedStd}(l, o)(a, u) = \mathrm{stdExponent}(l, a, u) + o(u)\delta_{0, a}$ and $\mathrm{constantsModE}(l, A, i) = \mathrm{locLetterPart}(l, i) \cap \mathrm{invariantsMod}(\mathrm{withExponents}(i, \mathrm{shiftedStd}(l, A)))$. Writing $s = w(s) + E t(s)$ on $S$ ($w(s) \in \Lambda$, unramified), strong induction on $n \ge 0$ shows: if $v_a, c \in \mathrm{constantsModE}(l, A, i)$, $o \le A$, and $\sum s_a v_a - f(E) c \in \mathrm{withExponents}(i, \mathrm{shiftedStd}(l, o))$ ($f \in \mathbb{Z}[X]$), then
   $$d_n := \sum_a w(t^n(s_a)) v_a - f_n c \in \mathrm{constantsModE}(l, A, i) \cap \mathrm{withExponents}\bigl(i, \mathrm{shiftedStd}(l, u \mapsto \mathbf{1}_{o(u) > n} A)\bigr).$$
   (At $n = 0$, $d_0 \equiv \sum s_a v_a - f(E) c \pmod{E}$, so `mem_withExponents_of_deep` raises exponent $\min(1, o(u))$ to $A$ whenever $o(u) > 0$; for $n + 1$, subtract $d_0$, divide by $E$, and apply the induction hypothesis to $t(s_a)$ and $f.\mathrm{divX}$ with $o - 1$.)

3. **Long-Gap Point Existence (`PairingSide.pointsOver_nonempty_of_long_gap`, `LongGap.lean:463`):** *Assume $k$ is unramified, $l > 0$, $S.\mathrm{KillsCokernel}(\sigma^{-l} i, \kappa, 0)$, $S.\mathrm{KillsCokernel}(i, 0, s)$, all jumps at $\sigma^{-t} i$ ($t < l$) are $\le g$, $N = s + g\sum_{t < l} p^t < A$, $3e \le p^l$, and $eA \le p^l \delta$. Then for every $c \in C$,*
   $$S.\mathrm{pointsOver}\bigl(c, i, \kappa + 4\delta, \mathrm{shiftedStd}(l, u \mapsto \min(A, -u - N)), \mathrm{shiftedStd}(l, A)\bigr) \ne \emptyset.$$
   *Proof.* Proposition C5 gives $y \in S.\mathrm{pointsOver}(c, i, 0, \mathrm{raisedAtE}(-s), \mathrm{raisedAtE}(-s))$. Since $E = z + p$, we have $E_t = z^{p^t} + p = (E - p)^{p^t} + p$, so the polynomial $f(X) = X^s \prod_{t < l} ((X - p)^{p^t} + p)^g \in \mathbb{Z}[X]$ is monic of degree $N$ and satisfies $f(E) y \in \mathrm{withExponents}(i, (a, u) \mapsto g \mathbf{1}_{a < l} - u) \subseteq \mathrm{withExponents}(i, \mathrm{stdExponent}(l))$. By `frame_theorem.1.2.1` (near-invariance spanning) and projection to letter $i$, write $p^{4\delta} f(E) y = \sum r_a v_a$ with $r_a \in S$ and $v_a \in \widetilde{Y}.\mathrm{constantsModE}(l, A, i)$. Apply `coeff_mem_constantsModE` at degree $n = N$ twice:
   - on $\widetilde{Y}$ with $f = 0$ and $o(u) = \min(A, g - u)$: we get $b = \sum w(t^N r_a) v_a \in \widetilde{Y}.\mathrm{constantsModE}(l, A, i)$ with exponents $\mathrm{shiftedStd}(l, u \mapsto \mathbf{1}_{\min(A, g - u) > N} A)$, which is $\ge \mathrm{shiftedStd}(l, u \mapsto \min(A, -u - N))$ (if $g - u > N$ then $A \ge \min(A, -u - N)$, while if $g - u \le N$ then $-u - N \le -g \le 0$ so $0 \ge \min(A, -u - N)$);
   - on $C$ with $f_{\mathrm{scaled}} = p^{4\delta} f$ (whose $N$-th coefficient is $p^{4\delta}$ since $f$ is monic of degree $N$) and $o \equiv A$: we get $a = \mathrm{projTriv}(b) - p^{4\delta}\mathrm{constantAt}_i(c) \in C.\mathrm{constantsModE}(l, A, i)$ with exponent $A$ at $a = 0$ (since $A > N$).
   Thus $E^{-A} a \in C.\mathrm{locLetterPart}(l, i)$. Since $p^\kappa \in J_0(0, \sigma^{-l} i) \iff p^\kappa \in J_l(0, i)$, Lemma C1(4) lifts $p^\kappa E^{-A} a$ to $v \in \widetilde{Y}.\mathrm{locLetterPart}(l, i)$. Setting $x := p^\kappa b - E^A v \in \mathcal{N}_{\widetilde{Y}}$ gives $\mathrm{projTriv}(x) = p^{\kappa + 4\delta} \mathrm{constantAt}_i(c)$, exponents $\mathrm{shiftedStd}(l, \min(A, -u - N))$, and depth $\mathrm{shiftedStd}(l, A)$. $\square$
