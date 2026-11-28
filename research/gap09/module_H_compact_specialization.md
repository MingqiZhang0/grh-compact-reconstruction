# GAP-9 Module H — Specialization to the Compact Datum: Thick Spacing, Crystalline Defect, and One-Place Block Defect

**Authoritative Frozen Source:** `grh-lean/grh-compact/` at commit `72fead102f663d5c7a407964a13dc0cf9d977207`  
**Principal Source Files:** `New/Selmer/DeterminantBound.lean`, `New/Selmer/ThickSpacing.lean`, `New/Selmer/CrystallineRank.lean`, `New/Selmer/CrystallineBound.lean`, `New/Selmer/OnePlaceDefect.lean`.

---

## H1. Row Jump Types and Exact Loss Functions (`DeterminantBound.lean`)

1. **`IsRowType D r t J` (`DeterminantBound.lean:64`):** A family of multisets $J : \mathrm{Hom}(E, \mathbb{C}) \to \mathrm{Multiset}\,\mathbb{Z}$ satisfies `IsRowType D r t J` iff:
   - $1 \le r \le D.r$ and $t \le D.t$;
   - There exists $j \le D.m$ such that for every complex embedding $\sigma$ of $E$ and every $u \in J(\sigma)$, either
     $$D.h_2 \le 2|u| \quad \text{and} \quad |u| \le D.h_2^2 \qquad \text{(low jump)},$$
     or
     $$\bigl|\mathrm{cmSign}(\sigma)\, u + D.w(j, [\sigma])\bigr| \le D.t \qquad \text{(high jump)},$$
     where $D.w(j, [\sigma]) = D.b_1 + j D.h + D.h_2$ if $[\sigma] \in D.\mathrm{thick}$ and $D.b_2 + j D.h + D.h_2$ otherwise, and $\mathrm{cmSign}(\sigma) = +1$ if $\sigma \in \Phi$ (the CM type) and $-1$ otherwise;
   - Low-jump multiplicity bound: $\mathrm{countP}(|u| \le 2 D.h_2^2,\, J(\sigma)) \cdot D.k \le r \cdot D.m$ for every $\sigma$;
   - Conjugate negative-jump bound: $\mathrm{countP}(< 0,\, J(\sigma)) + \mathrm{countP}(< 0,\, J(\bar{\sigma})) \le r$ for every $\sigma$.
   For $u \in J(\sigma)$ or $u \in \{0, \dots, t - 1\}$, we obtain $u \in [-\eta, \eta] \cup (-\mathrm{cmSign}(\sigma))[\beta(\sigma) + \delta, \beta(\sigma) + \delta + W]$ with $\eta = D.h_2^2 + 1$, $\beta(\sigma) = D.b_1$ (if $[\sigma] \in D.\mathrm{thick}$) else $D.b_2$, $\delta = j D.h + D.h_2 - 2 D.t$, and $W = 4 D.t$. Under Tate duality $u \mapsto -u - 1$, the window sign flips to $+\mathrm{cmSign}(\sigma)$ with the same $\eta, \beta(\sigma) + \delta, W$.

2. **Exact Source Loss Functions (`DeterminantBound.lean:74–79`):**
   $$\lambda_\ell(h, b) := \mathrm{lambdaLoss}(h, b, \ell) = v_\ell\left((2b)! \left(\prod_{k \in (\max(b - 30h^3, 0),\, b + 30h^3]} k\right)^{h^3}\right) \in \mathbb{N},$$
   $$\mathrm{loss}(D, \ell) := 10^6 \cdot \frac{D.m}{D.k} \cdot \Bigl(D.b_1\, v_\ell(D.\mathrm{gProd}) + \lambda_\ell(D.h_2, D.b_1)\Bigr) \in \mathbb{R}_{\ge 0}.$$
   Note that $D.m / D.k$ is evaluated in $\mathbb{R}_{\ge 0}$ (no integer truncation), whereas $b - 30h^3$ in the `Ioc` lower bound is truncated subtraction in $\mathbb{N}$.

---

## H2. Spacing of Thick Embeddings (`ThickSpacing.lean`)

Let $e : E \hookrightarrow \overline{\mathbb{Q}}_\ell$, and for $g \in G_\ell$ let $\sigma_g = \mathrm{complexEmbOf}(e, g) = \iota_\ell^{-1} \circ g^{-1} \circ e$.

**Lemma H1 (`placeClass_ratio`, `ThickSpacing.lean:30`).** *Suppose $(g' g^{-1})(e(\zeta)^{\ell^a}) = (e(\zeta)^{\ell^a})^{\ell^n}$ and $[\sigma_{g'}] \cdot y = [\sigma_g]$. Then for every $m \mid N_1$ with $\gcd(\ell^a, m) = 1$,*
$$\mathrm{placeClass}_m(y) \equiv \bigl(\mathrm{cmSign}(\sigma_g)\,\mathrm{cmSign}(\sigma_{g'})\bigr) \ell^n \pmod{m}.$$

*Proof.* Apply $g' \circ \iota_\ell$ to the defining relation $\Phi([\sigma_g])(\zeta) = \Phi([\sigma_{g'}])(\zeta)^{\mathrm{placeClass}_{N_1}(y)}$, raise to the power $\mathrm{cmSign}(\sigma_{g'}) \ell^a$, and use `cmSign_spec` and the hypothesis on $g' g^{-1}$. Since $e(\zeta)$ is a primitive $N_1$-st root of unity, $N_1 \mid \ell^a(\mathrm{placeClass}(y) \cdot \mathrm{cmSign}(\sigma_g)\mathrm{cmSign}(\sigma_{g'}) - \ell^n)$. Because $m \mid N_1$ and $\gcd(\ell^a, m) = 1$, $m$ divides $\mathrm{placeClass}(y) - \mathrm{cmSign}(\sigma_g)\mathrm{cmSign}(\sigma_{g'})\ell^n$. $\square$

**Theorem H2 (`not_thick_of_short_arc`, `ThickSpacing.lean:45`).** *Assume $\ell \le D.k \cdot D.t$, $0 < i < n \le 27 D.s$, $[\sigma_g], [\sigma_{g'}] \in D.\mathrm{thick}$, $(g' g^{-1})(e(\zeta)^{\ell^a}) = (e(\zeta)^{\ell^a})^{\ell^n}$, and $(g' g_1^{-1})(e(\zeta)^{\ell^a}) = (e(\zeta)^{\ell^a})^{\ell^i}$. Then $[\sigma_{g_1}] \notin D.\mathrm{thick}$.*

*Proof.* Suppose for contradiction that $[\sigma_{g_1}] \in D.\mathrm{thick}$. Squaring Lemma H1 eliminates the CM signs: $\mathrm{placeClass}_m(y)^2 \equiv \ell^{2n} \pmod{m}$ and $\mathrm{placeClass}_m(y_1)^2 \equiv \ell^{2i} \pmod{m}$ whenever $m \mid N_1$ and $\gcd(\ell^a, m) = 1$.
- **Case $\ell = 2$:** Take $m = 3^{M_3} \mid N_1$ (the $3$-part of $N_1$, coprime to $2^a$). By `D.thick_eq_neg_one_mod`, every thick place has $\mathrm{placeClass}_{3^{M_3}} \equiv -1$, so $y_1^2 \equiv 1 \pmod{3^{M_3}}$, giving $4^i = (1 + 3)^i \equiv 1 \pmod{3^{M_3}}$. By `orderOf_one_add_prime`, the multiplicative order of $1 + 3$ modulo $3^{M_3}$ is $3^{M_3 - 1}$. Since $i < 27 D.s < 3^{M_3 - 1}$ (as $M_3 > \log_3(D.s) + 4$), this contradicts $i > 0$.
- **Case $\ell$ odd:** Take $m = 2^{M_2} \mid N_1$ (coprime to $\ell^a$). By the Behrend three-term avoidance property `D.three_term` applied to the three thick places $[\sigma_{g'}], [\sigma_{g_1}], [\sigma_g]$ with exponents $2i < 2n$, we must have $\ell^{2i} \equiv 1 \pmod{2^{M_2}}$. Since $\ell > 1$ and $2i > 0$, $2^{M_2} \le \ell^{2i} - 1 < (D.k \cdot D.t)^{54 D.s}$, contradicting the datum log-bound `D.nat_le_of_hasLogBound`. $\square$

**Lemma H3 (`cmSign_eq_of_thick`, `ThickSpacing.lean:64`).** *If $\ell \mid D.\mathrm{cycloConductor} = N_1 d$ and $[\sigma_g], [\sigma_{g'}] \in D.\mathrm{thick}$, then $\mathrm{cmSign}(\sigma_g) = \mathrm{cmSign}(\sigma_{g'})$.*

*Proof.* Suppose $\mathrm{cmSign}(\sigma_g) = -\mathrm{cmSign}(\sigma_{g'})$.
- If $\ell \mid N_1$: then $g(\iota_\ell(\sqrt{-d})) + g'(\iota_\ell(\sqrt{-d})) = 0$, so $x := e(c_0)$ satisfies $g g'^{-1}(x) = 1 - x$, hence $\|1 - x\|_\ell = \|x\|_\ell$. On the other hand, $\ell \mid N(c_0)$ implies $\|x(1 - x)\|_\ell < 1$, so $\|x\|_\ell < 1$ and $\|1 - x\|_\ell < 1$, contradicting $1 = \|x + (1 - x)\|_\ell \le \max(\|x\|_\ell, \|1 - x\|_\ell) < 1$.
- If $\ell \nmid N_1$: then $\ell = d$, and $g' g^{-1}$ raises $e(\zeta)$ to $e(\zeta)^{d^n}$ for some $n$. Lemma H1 mod $N_1$ gives $\mathrm{placeClass}_{N_1}(y) \equiv -d^n \pmod{N_1}$, contradicting `D.placeClass_of_thick` and `pow_d_ne_neg_one`. $\square$

---

## H3. General Crystalline Defect Theorem (`CrystallineRank.lean:47`, `CrystallineBound.lean:17`)

**Lemma H4 (`normLength_defect_le`, `CrystallineRank.lean:47`).** *If $L$ is potentially crystalline, $\ell^k Z_f(L) \subseteq S$, and $2k \cdot \mathrm{rk}_O(L) \le y$, then*
$$\mathrm{normLength}_O\bigl(\mathrm{relLength}_O(Z_f(L), S)\bigr) \le [G_\ell : j(\Gamma)] \cdot y.$$

*Proof.* Since $\ell^k Z_f(L) \subseteq S \cap Z_f(L)$, $Z_f(L)/(Z_f(L) \cap S)$ is a quotient of $Z_f(L)/\ell^k Z_f(L)$, so $\mathrm{relLength}_O(Z_f(L), S) \le \mathrm{rk}_O(Z_f(L)) \cdot k \cdot \mathrm{length}_O(O/\ell O)$, giving $\mathrm{normLength}_O \le k \cdot \mathrm{rk}_O(Z_f(L))$. By the Bloch–Kato rank formula (`crysCocycles.finrank_eq`), $\mathrm{rk}_{\mathbb{Z}_\ell}(Z_f(L)) = \mathrm{rk}_{\mathbb{Z}_\ell}(L) + [G_\ell : j(\Gamma)] \cdot \#\{\text{neg jumps}\} \le (1 + [G_\ell : j(\Gamma)]) \mathrm{rk}_{\mathbb{Z}_\ell}(L) \le 2[G_\ell : j(\Gamma)] \mathrm{rk}_{\mathbb{Z}_\ell}(L)$. Dividing by $[O : \mathbb{Z}_\ell]$ gives $\mathrm{rk}_O(Z_f(L)) \le 2[G_\ell : j(\Gamma)]\mathrm{rk}_O(L)$, hence $\mathrm{normLength}_O \le [G_\ell : j(\Gamma)] \cdot 2k \cdot \mathrm{rk}_O(L) \le [G_\ell : j(\Gamma)] y$. $\square$

**Theorem H5 (`crystalline_defect_le`, `CrystallineBound.lean:17`).** *Under the size hypotheses of `CrystallineBound.lean` ($Q > 0$, $99(Q^2 + (W+1)Q + Q + W + m) \le h$, $99 h^3 \le G$, $99(G h^3 + G) \le b$, $2\log(4b) < m$, $\delta < \eta$, $99((\eta+W)Q + \eta + h) \le h^3$), Kummer chart $k$ with $ef = [G_\ell : j(\Gamma)]$, $e \le h$, opposite jump windows $[-\eta, \eta] \cup \mp \varepsilon(g)[\beta(g) + \delta, \beta(g) + \delta + W]$ ($\beta(g) = b$ if $\mathrm{th}(g)$ else $G$), $L \in \mathrm{InClass}(\top, \bot, U')$, and either*
- *(c1) every negative jump in $U(g) \cup U'(g)$ satisfies $2u \le -h$ and $\sum_{|u| \le \eta} \mathrm{jump}_g(L, u) \le \mu$, or*
- *(c2) $U'(g) \subseteq [-\eta, 0]$ for all $g$,*
*Assume $j$ is an open embedding. Let $O$ contain a primitive letter root $\zeta$ of order $\ell^f-1$. The index $g$ runs through coefficient embeddings $O\hookrightarrow\overline{\mathbb Q}_\ell$ and $\mathrm{th},\varepsilon$ are their window flags and signs. Let $T$ and $s$ be a predicate and sign function on the possible root values. Require the following three conditions.*
- *(hs) If $\mathrm{th}(g)$ or $Q<\ell$, then $\mathrm{th}(g)=T(g\zeta)$ and $\varepsilon(g)=s(g\zeta)$.*
- *(hu) Either $k$ is unramified and $\ell\ge7$, or $\ell\le Q$ and $s$ is constant.*
- *(hT) If $\ell\le Q$, then $T(z)$ and $T(z^{\ell^a})$ imply $\neg T(z^{\ell^{a+b}})$ for every $a,b\in[1,\lfloor\log_\ell(h^3)\rfloor]$.*

*Then*
$$\mathrm{normLength}_O\bigl(\mathrm{relLength}_O(Z_f(L),\, \mathrm{cupOrthogonal}(\mathrm{InClass}(\top, \bot, U), L))\bigr) \le [G_\ell : j(\Gamma)] \cdot y$$
*for every $y \ge 10^5\bigl(\mathrm{rk}_O(L) \cdot \lfloor 2\lambda_\ell(h, b) / Q \rfloor \cdot m + \mu \lambda_\ell(h, b)\bigr)$.*

*Proof.* Set $v := \lambda_\ell(h, b)$ and $K := \lfloor 2v / Q \rfloor$, so $2v < Q(K + 1)$. First note:
- For any $H \le 4b$, $\lfloor \log_\ell H \rfloor < m$ (from $2\log(4b) < m$ and $\log \ell \ge \log 2 > 1/2$).
- **Factorial bound $2b < \ell(v + 1)$:** Since $(2b)!$ divides the argument of $v_\ell$ in $\lambda_\ell(h, b)$, $\lfloor 2b/\ell \rfloor \le v_\ell((2b)!) \le v$, so $2b < \ell(\lfloor 2b/\ell \rfloor + 1) \le \ell(v + 1)$.

For a letter $i$ let $z_i=\theta(k.\mathrm{letterTeich}(i))$. Its jump set is the union over $g$ with $g\zeta=z_i$. When $\ell>Q$, (hs) gives precisely the target window for every such $g$. At $\ell\le Q$, thick members of the fiber still give the claimed signed high interval. Thin members, including those in a fiber marked thick, have absolute jumps at most $\max(\eta,G+\delta+W)\le2G$. Thus their jumps are allowed regardless of their original signs. This proves the letter-window transfer with low radius $2G$ or $\eta$, respectively.

Now split into three regimes:
- **Case I ($\ell \le Q$):** Enlarge the low-jump window from $\eta$ to $2G$ (so thin letters are absorbed into the low window). From $2b < \ell(v+1) \le Q(v+1)$, $2v < Q(K+1)$, and $99 Q^2 \le h$, we obtain $2(b + \delta) < h^2 K$. Set $J := \lfloor \log_\ell(h^3) \rfloor$ (so $\ell^{J+1} > h^3$ and $J + 1 \le m$), $W' := 9G$, and $X := K$. Since $e \le h$, we have $e \cdot 2(b+\delta) < h^3 K < \ell^{J+1} K$ and $8e \le 8h < h^3 < \ell^{J+1}$, and $4(J+1+d+\lfloor\log_\ell(2(b+\delta))\rfloor)\cdot9G\le108hG\le K$. Indeed $J+1$ and the displayed logarithm are at most $m$, the different exponent is at most $1+\lfloor\log_\ell e\rfloor\le m$, and $m\le h$. For the last inequality, $2b< Q(v+1)$ and $b\ge99Gh^3$ first force $K\ge1$. Then $v+1\le QK$ and $K>2b/Q^2\ge198Gh^3/Q^2\ge108hG$. The sparse width condition is $11(\ell^J+1)9G\le b$, which follows from $\ell^J\le h^3$ and the bound on $b$. Applying Theorem F3 (`scaledCupBounds_sparse_thick`) gives `ScaledCupBounds` with exponent $10^4 K(J+1) \le 10^4 K m$, and Lemma H4 (`normLength_defect_le`) yields $\le [G_\ell : j(\Gamma)] \cdot 2 \cdot 10^4 \mathrm{rk}_O(L) K m \le [G_\ell : j(\Gamma)] y$.
- **Case II ($\ell > Q$ and $h^3 \le v$):** Here $k$ is unramified and $\ell \ge 7$. From $2b < \ell(v+1)$, $2v < Q(K+1)$, $Q \le h^3 \le v$, and $99(G h^3 + G) \le b$, we directly check:
  1. As $Q\le h^3\le v$, $K\ge1$. Thus $2v<Q(K+1)\le2QK$, and integrality gives $v+1\le QK$. Also $\delta\le b$, so $b+\delta\le2b<\ell(v+1)\le\ell QK<K\ell^2$.
  2. From $\delta\le G$ and $Q\le h^3$, $2(G+\delta)Q\le4GQ\le2b<\ell QK$. Divide by $Q>0$.
  3. The size hypotheses give $5W\le G+\delta\le b+\delta$. Also $(W+1)Q\le h/99<2v$, so $W\le K$. Condition (hu) gives an unramified chart at $\ell>Q$.
  Applying Theorem F4 (`scaledCupBounds_two_sizes`) gives exponent $10^4 K(\lfloor \log_\ell(2(b+\delta)) \rfloor + 1) \le 10^4 K m$, and Lemma H4 finishes.
- **Case III ($\ell > Q$ and $v < h^3$):** Here $k$ is unramified ($e = 1, f = [G_\ell : j(\Gamma)]$) and $\ell \ge 7$. Set $a := 2(v + 1)$.
  - Since $2b < \ell(v + 1) \le \ell h^3$ and $99 G h^3 \le b$, we have $\ell \ge 9G$.
  - `NoMultipleNear ℓ (6(a+η+W)) (b + δ)` and `NoMultipleNear ℓ (6(a+η+W)) (G + δ)`: suppose $\ell \mid y$ with $y \ne 0$ in one of these windows. Then $|y| \ge \ell \ge 9G$, so $y$ cannot lie near $0$ or $\pm(G+\delta)$. Hence $|y|$ lies within $6(a+\eta+W) + \delta < 30 h^3$ of $b$, so $|y| \in (b - 30h^3, b + 30h^3]$. Then $\ell^{h^3}$ divides $(\prod_{k \in (b - 30h^3, b + 30h^3]} k)^{h^3}$, giving $h^3 \le v$, contradiction!
  - Also $(b+\delta) + W + \eta \le (\ell - 3)a$ follows from $2b < \ell(v+1)$ and $\ell \ge 7$.
  The hierarchy gives $a\le2h^3$, $\eta+W\le h^3/99$, and $6(a+\eta+W)<G$. Hence the strict lower-window condition of Theorem G4 holds for both centers. Since $\delta+W+\eta\le b$, the upper condition follows from $b+\delta+W+\eta\le2b<\ell(v+1)\le(\ell-3)a$.
  Now apply Theorem G4 (`KummerChart.few_low_jumps`):
  - **Subcase IIIa ($v < \lfloor h/5\rfloor$ or (c2) holds):** If $v < \lfloor h/5\rfloor$, then $a = 2(v+1)\le 2\lfloor h/5\rfloor<h/2$, so by (c1) no jump in $U \cup U'$ lies in $[-a, 0)$. In either case, Theorem G4(1) gives $Z_f(L) \subseteq \mathrm{cupOrthogonal}$, so the defect is $0 \le [G_\ell : j(\Gamma)] y$.
  - **Subcase IIIb ($\lfloor h/5\rfloor \le v$ and (c1) holds):** Here $a + 1 = 2v + 3 \le 6v$ and $(W+1)Q \le h/99 < 2v \implies W + 1 \le K$. Theorem G4(2) gives
    $$\mathrm{normLength}_O \le 11 f\bigl(\mu(a + 1) + \mathrm{rk}_O(L)(W + 1)\bigr) \le [G_\ell : j(\Gamma)] \cdot 11(6\mu v + \mathrm{rk}_O(L) K m) \le [G_\ell : j(\Gamma)] y. \qquad \square$$

---

## H4. One-Place Block Defect (`OnePlaceDefect.lean:15`)

**Theorem H6 (`block_defect_le_at_place`, `OnePlaceDefect.lean:15`).** *Let $D : \mathrm{Data}\,P$, $\ell$ a prime, $e : E \hookrightarrow \overline{\mathbb{Q}}_\ell$, $j : \Gamma \hookrightarrow G_\ell$ an open completion group (`IsCompletionGroup e j`), and `IsRowType D r t J`. For all sufficiently large $O : \mathrm{CoeffRing}\,\ell$, given lattices $L_c$ ($c \in \mathrm{Option}(\mathrm{Fin}\,t)$, with $L_{\mathrm{none}}$ of rank $r$ and jumps $J$, and $L_{\mathrm{some}\,e_0}$ of rank $1$ and jump $\{e_0\}$) and a class `InClass F K U` with $U(g)$ contained in the union of the jumps of the $L_i$, where either*
1. *$\ell = D.g(n)$ for some $n \in \{0, 1\}$ and `IsTameType ℓ D.r ((D.r + D.t) * D.r) (K s)` holds for all inertial $s$, or*
2. *$F = \top$ and $K = \bot$,*
*then for every $c \in \mathrm{Option}(\mathrm{Fin}\,t)$ with $L_c \in \mathrm{InClass}\,F\,K\,U$ and $a_c := \mathbf{1}_{c = \mathrm{none}} \cdot 1 + \mathbf{1}_{c \ne \mathrm{none}} \cdot D.t$,*
$$\mathrm{normLength}_O\Bigl(\mathrm{relLength}_O\bigl(Z_f(L_c^\vee(1)),\; \mathrm{cupOrthogonal}(\mathrm{InClass}\,F\,K\,U,\, L_c^\vee(1))\bigr)\Bigr) \le [G_\ell : j(\Gamma)] \cdot \mathrm{rk}_O(L_c) \cdot \frac{\mathrm{loss}(D, \ell)}{a_c}.$$

*Proof.* Construct $k : \mathrm{KummerChart}\,\Gamma$ by `exists_kummer_chart Γ`, with $ef = [G_\ell : j(\Gamma)] \le 2 D.f \le D.h_2$, unramified whenever $I_\ell \le j(\Gamma)$, and with a $\ell^f$-Frobenius $\varphi_K \in j(\Gamma)$. Require $O$ to contain a primitive $(\ell^f - 1)$-st root of unity $\zeta$. Note $0 < a_c \le D.t$.
- **Case 1 (Tame place, $\ell = D.g(n)$):** Since $D.g(n) \equiv 1 \pmod{N_1 d}$, every $g \in G_\ell$ fixes all $(N_1 d)$-th roots of unity and hence fixes $e(E)$ (`fixes_emb_of_fixes_rootsOfUnity`), so $j : \Gamma \to G_\ell$ is surjective (a homeomorphism). Applying Theorem E5 (`tame_types_exponent`) to $L_c^\vee(1) \in \mathrm{InClass}(F, K(\cdot^{-1}), U^\vee)$ with $r = D.r$, $N = (D.r + D.t)D.r$ and then Lemma H4 (`normLength_defect_le`), we get defect $\le [G_\ell : j(\Gamma)] \cdot \mathrm{rk}_O(L_c) \cdot 2(3 D.r^2(N+1)^2 + 150(\eta + W + 1))$. Since $v_\ell(D.\mathrm{gProd}) \ge 1$ and $2(3 D.r^2(N+1)^2 + 150(\eta + W + 1)) \le 10^6 \frac{D.m}{D.k} \frac{D.b_1}{D.t}$ (`D.le_of_hasLogBound`), this is $\le [G_\ell : j(\Gamma)] \cdot \mathrm{rk}_O(L_c) \cdot \mathrm{loss}(D, \ell) / a_c$.
- **Case 2 (Ordinary crystalline place, $F = \top, K = \bot$):** Apply Theorem H5 (`crystalline_defect_le`) to $L_c^\vee(1)$ with $Q = D.k \cdot D.t$, $m = D.m$, $h = D.h_2$, $\mu = \lfloor \mathrm{rk}_O(L_c) D.m / (D.k \cdot a_c) \rfloor$, $y = \mathrm{rk}_O(L_c) \cdot \mathrm{loss}(D, \ell) / a_c$:
  - *Low-jump / negative-jump clause:* For $c = \mathrm{none}$ ($a_c = 1$), `hJ.card_low_le` gives $\le r D.m / D.k = \mu$ low jumps per embedding and `hJ.low_or_high` gives $2u \le -D.h_2$ for all negative jumps, verifying (c1). For $c = \mathrm{some}\,e_0$ ($a_c = D.t$), $L_c^\vee(1)$ has sole jump $-e_0 - 1 \in [-D.t, -1] \subseteq [-\eta, 0]$, verifying (c2).
  - *Root fibers and compatibility.* Write $F(g)=g(\zeta)$ for $g\in G_\ell$, using its restriction to $O$. Every coefficient embedding extends to such a $g$. Set $\sigma_g=\iota_\ell^{-1}g^{-1}e$ and $T(z)\iff\exists g\,(\mathrm{th}(g)\wedge F(g)=z)$, where $\mathrm{th}(g)$ means that the place of $\sigma_g$ is thick. If $\ell$ divides the conductor and there is a thick embedding, choose one such embedding for the sign at every root value. If there is none use any sign. The equality of the signs of thick embeddings follows from H3, and a thick $g$ itself witnesses $T(F(g))$. The conductor primes satisfy $\ell\le Q$, so this gives (hs) and the constant-sign branch of (hu).
  - *Unramified fibers.* If $\ell$ does not divide the conductor, inertia fixes $e(E)$ since it fixes the prime-to-$\ell$ roots that generate it. Hence inertia lies in $j(\Gamma)$, the chart is unramified, and $\ell\ge7$. For $F(g)=F(g')$, the element $gg'^{-1}$ fixes the letter roots, and hence the unramified coefficient ring $\Lambda$ of the chart. It also fixes the chart uniformizer value, which equals $-\ell$ by $k.\theta_E$ in the unramified case. The chart criterion uses the equalities of `fixes_roots_iff_fixesLambda` and `k.theta_E` to place this automorphism in the completion-group image. Then $\sigma_g=\sigma_{g'}$. Consequently both the thickness and CM sign are constant on each nonempty root fiber. Choose a witness in each such fiber to define $s$, with arbitrary values on empty fibers. This gives (hs) for all embeddings, and the unramified branch of (hu).
  - *Spacing for every $\ell\le Q$.* Suppose $z,z^{\ell^a},z^{\ell^{a+b}}$ have thick witnesses. An equality $F(g')=F(g)^u$ implies that $g'g^{-1}$ acts by the $u$-th power on all roots of order dividing $\ell^f-1$, because $\zeta$ is primitive of this order. Use the last witness as $g'$ and compare it with the first and middle witnesses, with powers $\ell^{a+b}$ and $\ell^b$. To pass to the prime-to-$\ell$ part of the global cyclotomic root, let $q$ be the prime-to-$\ell$ part of its order. A Frobenius of the completion of residue degree $f$ fixes $e(E)$ and acts by the $\ell^f$-th power on the prime-to-$\ell$ root, so $q\mid\ell^f-1$. H2 now applies to the root obtained by killing the $\ell$-power part. Its exponents satisfy $0<b<a+b\le24D.s\le27D.s$ by the bound on $D.h_2^3$. This contradiction gives (hT), including when $\ell=2$. The choice of coefficient ring precedes all the lattices.
  - *Absorption into $\mathrm{loss}(D, \ell)/a_c$:* Using $a_c \le D.t$,
    $$10^5\left(\mathrm{rk}_O(L_c) \left\lfloor \frac{2\lambda_\ell(D.h_2, D.b_1)}{D.k \cdot D.t} \right\rfloor D.m + \left\lfloor \frac{\mathrm{rk}_O(L_c) D.m}{D.k \cdot a_c} \right\rfloor \lambda_\ell(D.h_2, D.b_1)\right) \le \mathrm{rk}_O(L_c) \cdot 10^6 \frac{D.m}{D.k} \frac{\lambda_\ell(D.h_2, D.b_1)}{a_c} \le \mathrm{rk}_O(L_c) \frac{\mathrm{loss}(D, \ell)}{a_c}.$$
  Thus Theorem H5 yields the exact bound $[G_\ell : j(\Gamma)] \cdot \mathrm{rk}_O(L_c) \cdot \mathrm{loss}(D, \ell) / a_c$. $\square$
