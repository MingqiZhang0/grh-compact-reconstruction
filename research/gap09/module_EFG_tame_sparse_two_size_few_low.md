# GAP-9 Modules E, F, G — Tame Types, Sparse Thick Letters, Two-Size Weights, and Few Low Jumps

**Authoritative Frozen Source:** `grh-lean/grh-compact/` at commit `72fead102f663d5c7a407964a13dc0cf9d977207`  
**External Cross-Reference:** Bartosz Naskręcki, *grh-compact — a Lean artifact read back into mathematics* (`https://nasqret.github.io/riemann-rev/writeup/browse/note-few-low-weights.html`, Chapter VIII, Section 0.47, pp. 1251ff.; metadata verified via web index; full proofs reconstructed and independently verified directly from the frozen Lean source).  
**Principal Source Files:** `New/Lift/SparseThickLetters.lean`, `New/Lift/FewLowJumps.lean`, `New/Lift/ExponentTheorems.lean`, `Lib/PadicHodge/Crystalline/PairingDefs.lean`, `Lib/PadicHodge/Crystalline/GoodCriterion.lean`.

---

## 1. Module E — Tame Types (`SparseThickLetters.lean:25–160`, `ExponentTheorems.lean:36–139`)

### E1. Tame Annihilating Polynomials and Tame Charts

**Definition (`IsTameType p r N K`, `ExponentTheorems.lean:39`):** A predicate $K$ on $O[X]$ satisfies `IsTameType p r N K` iff:
1. $K(X^M - 1)$ holds, where $M = \mathrm{lcm}_{1 \le j \le r}(p^j - 1)$; and
2. There exists a monic polynomial $q \in \mathbb{Z}_p[X]$ with $\deg q \le N$ such that $K(q)$ holds.

**Definition (`TameChart Γ`, `SparseThickLetters.lean:27`):** A `KummerChart Γ` $d$ with normal subgroup $\Gamma' \trianglelefteq \Gamma$, $p \nmid e$, a root $\varpi \in \overline{\mathbb{Q}}_p$ with $\varpi^e = p$ fixed by $j(\Gamma')$, an element $\zeta_e \in \Lambda = W(\mathbb{F}_{p^f})$ whose reduction mod $p$ is a primitive $e$-th root of unity, and an inertial element $s \in \Gamma$ (`IsWeilPair (j(s)) 0`) fixing $\Lambda$ and satisfying $j(s^k) \cdot z = \zeta_e^k z$ for all $k \ge 0$.

**Proposition E1 (`exists_tameChart`, `SparseThickLetters.lean:124`).** *If $j : \Gamma \twoheadrightarrow G_p$ is surjective, $f \in \mathbb{N}_+$ satisfies $p \nmid f$, and $e \mid p^f - 1$, then there exists a `TameChart Γ` $d$ with $d.e = e$.*

*Proof.* Choose $\varpi \in \overline{\mathbb{Q}}_p$ with $\varpi^e = p$ and build a chart $c$ over $\Lambda = W(\mathbb{F}_{p^f})$ with $E = z^e(-1) + p$ and $\theta(z) = \varpi$ (`exists_chart_of_pow_mul_eq_neg`). Set $U = \ker(\chi_{\mathrm{cyc}} \bmod (p^f - 1)) \cap \mathrm{Stab}_{G_p}(\varpi) \le G_p$, an open normal subgroup of $G_p$ (normal because $(g\varpi/\varpi)^{p^f-1} = 1$). Then $g \in U \iff c.\mathrm{FixesThetaZ}(g)$, and $[G_p : U]$ divides $f \cdot (p^f - 1)^2$ which is prime to $p$ since $p \nmid f$. Lifting along $j : \Gamma \twoheadrightarrow G_p$ gives $\Gamma' = j^{-1}(U) \trianglelefteq \Gamma$ with $p \nmid [\Gamma : \Gamma']$. Choosing a primitive $e$-th root of unity $a \in \mathbb{F}_{p^f}^\times$ and applying `exists_smul_teichmuller_eq` to inertia gives $s \in \Gamma$ with $j(s) \in I_p$ and $j(s) \cdot z = [a] z$. $\square$

---

### E2. Tame Cokernel Killer (`killsCokernel_of_isKilledBy`, `SparseThickLetters.lean:43–117`)

**Lemma E2 (`exists_z_smul_eq_sum_tameGen`, `aeval_linearFrob_extLattice_eq_zero`).** *In a `TameChart`, if $q \in \mathbb{Z}_p[X]$ kills $(s, 0)$ on $Y$, then $Q(X) = q(X)(X - 1)$ satisfies $Q(\beta_{s,0}) = 0$ on $B_{\mathrm{cris}} \otimes \widetilde{Y}$, and for every $x \in \widetilde{Y}.\mathrm{kisinModule}$, there exists $y \in \widetilde{Y}.\mathrm{kisinAinf}$ such that $z \cdot y = \sum_{k=0}^{\deg Q} Q_k s^k \cdot x$.*

*Proof.* Since $C$ has trivial action, $\beta_{s,0} = 1$ on $B_{\mathrm{cris}} \otimes C$, so $(\beta_{s,0} - 1)$ maps $B_{\mathrm{cris}} \otimes \widetilde{Y}$ into $B_{\mathrm{cris}} \otimes Y$, where $q(\beta_{s,0}) = 0$; thus $Q(\beta_{s,0}) = 0$ on $B_{\mathrm{cris}} \otimes \widetilde{Y}$. For the second claim, $\Gamma' \trianglelefteq \Gamma$ implies $s^k$ stabilizes $\widetilde{Y}.\mathrm{kisinAinf}$, and $Q(\beta_{s,0}) = 0$ implies $\sum_k Q_k \mathrm{conjForm}(\mu, s^k) = 0$ on $\mathrm{fracSpan}$ for every $\mu \in \widetilde{Y}.\mathrm{crysForms}$. By `pow_smul_gal_sub_mem_span_of_dvd` (since $z \mid s^k(y) - y$ on $B_{\mathrm{bicomm}}$), $E^{2h}\mu(\sum_k Q_k s^k x) \in z B^+$, so the crystalline divisibility test (`frame_theorem.1.2.2.2`) yields $\sum_k Q_k s^k x \in z \widetilde{Y}.\mathrm{kisinAinf}$. $\square$

**Theorem E3 (`TameChart.killsCokernel_of_isKilledBy`, `SparseThickLetters.lean:81`).** *Let $d$ be a `TameChart`, $S$ a pairing side with all jumps $\le n$, and $q \in \mathbb{Z}_p[X]$ monic killing $(s, 0)$ on $Y$. If $e \le p^m$, $m(\deg q + 1) \le \kappa$, and $n + \kappa + 2 < p$, then $S.\mathrm{KillsCokernel}(i, \kappa, 0)$ holds at every letter $i$.*

*Proof.* By Proposition C3(3) (`exists_z_pow_mem_liftIdeal`), there exists $\nu \in \mathbb{N}$ with $z^\nu \in J_0(p^{\kappa+1}, i)$ for all $i$ and $(p-1)\nu \le e(n + \kappa + 1) < (p-1)e$, hence $\nu < e$. Set $Q(X) = q(X)(X - 1)$ (monic of degree $\deg q + 1$). Let $N(\nu) := \#\{k \in (\nu, e) : Q(\zeta_e^k) \equiv 0 \pmod p\}$. Starting from $p^{m N(\nu)} z^\nu \in J_0(p^{\kappa+1}, i)$, we prove by descending induction on $\nu \in [0, e)$ that $p^{m N(\nu)} z^\nu \in J_0(p^{\kappa+1}, i)$:
- **Step $\nu + 1 \to \nu$ (with $\nu + 1 < e$):** Note $N(\nu) = N(\nu + 1) + \mathbf{1}_{Q(\zeta_e^{\nu+1}) \equiv 0 \pmod p}$.
  - *Exceptional case $Q(\zeta_e^{\nu+1}) \equiv 0 \pmod p$:* Here $N(\nu) = N(\nu+1) + 1$, giving an extra factor $p^m$. Since $\nu + 1 < e \le p^m$, we have $v_p(\nu + 1) \le \lfloor \log_p(\nu + 1) \rfloor < m$. Thus Proposition C3(1) (`mem_liftIdeal_zero_of_mem_one`, via $p^{m N(\nu+1)} z^{p(\nu+1)} \in J_1(p^{\kappa+1}, \sigma i)$) lowers the $z$-power from $\nu + 1$ to $\nu$ at cost $v_p(\nu + 1) \le m$, yielding $p^{m N(\nu)} z^\nu \in J_0(p^{\kappa+1}, i)$.
  - *Generic case $Q(\zeta_e^{\nu+1}) \not\equiv 0 \pmod p$:* Then $Q(\zeta_e^{\nu+1}) \in \Lambda^\times$ is a unit! By Lemma C1(4), choose $u = w + zt \in S$ ($w \in \Lambda, t \in S$) such that $(p^{m N(\nu+1)} z^{\nu+1} - p^{\kappa+1}(w + zt))\mathrm{constantAt}_i(c)$ lifts to $x \in \widetilde{Y}.\mathrm{locLetterPart}(0, i) \subseteq \widetilde{Y}.\mathrm{kisinModule}$. By Lemma E2, $\sum_k Q_k s^k x = z X$ for some $X \in \widetilde{Y}.\mathrm{kisinAinf}$. Projecting to letter $i$ and applying $\mathrm{projTriv}$ (using $s^k(z^{\nu+1}) = \zeta_e^{k(\nu+1)} z^{\nu+1}$, $s^k(z) = \zeta_e^k z$, $s^k$ fixes $\Lambda$, and $Q(1) = 0$ which annihilates the constant $w$!):
    $$z \cdot \mathrm{projTriv}(\pi_i X) = z \cdot \Bigl(Q(\zeta_e^{\nu+1}) p^{m N(\nu+1)} z^\nu - p^{\kappa+1} \sum_k Q_k \zeta_e^k s^k(t)\Bigr)\mathrm{constantAt}_i(c).$$
    Cancelling $z$ (a unit in $W(C^\flat)$) and dividing by the unit $Q(\zeta_e^{\nu+1}) \in \Lambda^\times$ yields $p^{m N(\nu+1)} z^\nu \in J_0(p^{\kappa+1}, i)$ at **zero** cost in $p$.
- **Base $\nu = 0$:** Since $\zeta_e \bmod p$ has order $e$, the powers $\zeta_e^k$ ($1 \le k < e$) are distinct in $\mathbb{F}_{p^f}$, so at most $\deg(Q \bmod p) \le \deg q + 1$ of them are roots of $Q \bmod p$. Thus $m N(0) \le m(\deg q + 1) \le \kappa$, giving $p^\kappa \in J_0(p^{\kappa+1}, i)$. Nakayama (Lemma C1(1)) yields $p^\kappa \in J_0(0, i)$, i.e. `KillsCokernel S i κ 0`. $\square$

---

### E3. Tensor-Dual Compatibility and Final Tame Exponent (`PairingDefs.lean:64`, `ExponentTheorems.lean:107`)

**Lemma E4 (`exists_isKilledBy_tateDual_tensor`, `PairingDefs.lean:64`).** *If $j(s) \in I_p$ and monic $q, r \in \mathbb{Z}_p[X]$ kill $(s, 0)$ on potentially crystalline lattices $Y, L$, then there exists a monic $e \in \mathbb{Z}_p[X]$ of degree $\le \deg q \cdot \deg r$ killing $(s^{-1}, 0)$ on $(Y \otimes_O L)^\vee(1)$.*

*Proof.* Let $R_q = \mathbb{Z}_p[X]/(q)$ and $R_r = \mathbb{Z}_p[X]/(r)$ (finite free over $\mathbb{Z}_p$ of ranks $\deg q, \deg r$). Let $e \in \mathbb{Z}_p[X]$ be the characteristic polynomial of multiplication by $\bar{X} \otimes \bar{X}$ on $R_q \otimes_{\mathbb{Z}_p} R_r$: it is monic of degree $\deg q \cdot \deg r$. By Cayley–Hamilton, $e(\bar{X} \otimes \bar{X}) = 0$. Since $\beta_{s, 0}^{Y \otimes L} = \beta_{s, 0}^Y \otimes \beta_{s, 0}^L$ on $B_{\mathrm{cris}} \otimes (Y \otimes L)$ (`linearFrob_baseChangePairing`), evaluating the module homomorphism $R_q \otimes R_r \to \mathrm{End}(B_{\mathrm{cris}} \otimes (Y \otimes L))$ shows $e(\beta_{s, 0}^{Y \otimes L}) = 0$. Passing to the Tate dual $(Y \otimes L)^\vee(1)$ inverts inertia (`InClass.dual`), so $e$ kills $(s^{-1}, 0)$ on $(Y \otimes L)^\vee(1)$. $\square$

**Theorem E5 (`tame_types_exponent`, `ExponentTheorems.lean:107`).** *Let $j : \Gamma \to G_p$ be a homeomorphism, $K$ satisfy `IsTameType p r N (K s)` for all inertial $s$, $\kappa = r^2(N + 1)^2$, and $b + 6(W + \eta) + \kappa + 2 < p$. If $L \in \mathrm{InClass}(F, K(\cdot^{-1}), U')$ and $U(g), U'(g)$ lie in opposite windows $[-\eta, \eta] \cup \mp \varepsilon[b, b + W]$, then*
$$p^{3\kappa + 150(\eta + W + 1)} Z_f(L) \subseteq \mathrm{cupOrthogonal}(\mathrm{InClass}(F, K, U), L).$$

*Proof.* Set $f = r!$. Since $r^2 + 2 < p$, we have $r < p$ and $p \nmid r!$. Set $e = M = \mathrm{lcm}_{1 \le j \le r}(p^j - 1)$; since $j \mid r!$ for $1 \le j \le r$, $e \mid p^{r!} - 1$, and $e \le \prod_{j=1}^r (p^j - 1) \le p^{r^2}$. Proposition E1 gives a `TameChart Γ` $d$ with $d.e = e \le p^{r^2}$ and $d.\mathrm{differentExp} = v_p(e) + 1 = 1$ (since $p \nmid e$).
For any $Y \in \mathrm{InClass}(F, K, U)$, every inertial $g$ satisfies $(X^e - 1)(\beta_{g, 0}) = 0$; since $\Gamma'$ fixes $\varpi$ ($\varpi^e = p$), $I(\Gamma')$ acts trivially on $D_{\mathrm{pcris}}(Y)$, so $Y|_{\Gamma'}$ is crystalline (`isCrystalline_of_inertia_fixes`), and likewise $L|_{\Gamma'}$ is crystalline.
Let $q \in K(s)$ be monic of degree $\le N$ killing $(s, 0)$ on $Y$, and let $q' \in K(s^{-1})$ be monic of degree $\le N$ killing $(s, 0)$ on $L$ (since $L \in \mathrm{InClass}(F, K(\cdot^{-1}), U')$, so $K(s^{-1})$ kills $((s^{-1})^{-1}, 0) = (s, 0)$ on $L$). By Lemma E4 applied at $s^{-1}$, there is a monic $e_3 \in \mathbb{Z}_p[X]$ of degree $\le N^2$ killing $(s, 0)$ on $(Y \otimes L)^\vee(1) = P.\mathrm{thirdSide}$.
In Theorem E3 with $m = r^2$, all three sides satisfy $m(\deg + 1) \le r^2(N^2 + 1) \le r^2(N + 1)^2 = \kappa$, and their jumps are bounded above by $b + W$ (for $Y, L$) or $\max(\eta + b + W, 2\eta) - 1 \le b + W + \eta$ (for `thirdSide`), all strictly below $p - \kappa - 2$ since $b + 6(W+\eta) + \kappa + 2 < p$. Thus `KillsCokernel i κ 0` holds for all three sides at every letter $i$. Since $b + 6(W+\eta) < p$, `NoMultipleNear p (6(η+W)) b` holds automatically, and no jump lies in $[-0, 0) = \emptyset$. Corollary D6 (`scaledCupBounds_of_killsCokernel`) with $a = 0, d = 1$ gives `ScaledCupBounds` with exponent $3(\kappa + (48(\eta + W) + 4)\cdot 1) \le 3\kappa + 150(\eta + W + 1)$, uniformly in $Y$. $\square$

---

## 2. Module F — Sparse Thick Letters and Two-Size Weights (`SparseThickLetters.lean:161–286`)

### F1. General Cut-Window Theorem (`killsCokernel_at_cut`, `scaledCupBounds_of_cut_windows`)

Let $P : S.\mathrm{SidePairing}\,S'$ have jump sets in opposite windows $[-\eta, \eta] \cup \mp \varepsilon(i)[\beta(i), \beta(i) + V]$ with $V + 4\eta \le W$, $\eta \ge 1$, $W \le n, G$, $\beta(i) + s(i) + W \le 2b$, $G \le (p - 1)n$, $(J + 1 + d + \log_p(2b))n + d G \le X$, $12(J+1)X < \kappa$, $e(2b) \le p^{J+1} X$, and $8e \le p^{J+1}$. Suppose at every cut letter $i$, either:
- **(Cut-A)** $s(i) = 0$ and $\beta(\sigma^t i) + W \le G$ for all $1 \le t \le J$; or
- **(Cut-B)** $s(i) < \beta(i)$, $k$ is unramified, $p \ge 5$, $s_0 \le \kappa + s(i)$, and $\beta(j) + W \le (p-3)s_0$ for all $j$.

**Lemma F1 (`killsCokernel_at_cut`, `SparseThickLetters.lean:178`).** *Under the above hypotheses, $S.\mathrm{KillsCokernel}(i, \kappa, s(i))$ holds at every cut letter $i$ (and likewise for $S'$ and $P.\mathrm{thirdSide}$).*

*Proof.* Under (Cut-B), Theorem C4 (`killsCokernel_of_isUnramified`) applies directly. Under (Cut-A), Proposition C3(3) gives $a$ with $z^a \in J_0(p^{\kappa+1}, j)$ for all $j$ and $(p-1)a \le e(2b + \kappa + 1)$. Since $e(2b) \le p^{J+1}X$ and $8e \le p^{J+1}$, we have $pa \le p^{J+1}(2X + \lfloor \kappa/4 \rfloor + 1)$. Inducting $J$ times on $t = 0, \dots, J$: at each step, all jumps at $\sigma^{J-t} i$ are $\le G$, so `mul_E_pow_mem_liftIdeal_one` multiplies by $E^G$, `mem_liftIdeal_of_mul_E_pow` converts $E^G \mapsto z^G$ at cost $dG + v_p(G!) \le dG + G/(p-1) \le dG + n \le X$, and `p_pow_mul_z_pow_mem_liftIdeal_iff` divides the $z$-exponent by $p$ while shifting back one letter! After $J$ steps we obtain $p^{JX} z^{2X + \lfloor \kappa/4 \rfloor + 1 + n} \in J_0(p^{\kappa+1}, i)$. One application of `mem_liftIdeal_zero_of_mem_one` (to $a = 0$, cost $JX + (2X + \lfloor \kappa/4 \rfloor + 1 + n) + v_p(\dots) \le \kappa$ since $12(J+1)X < \kappa$) gives $p^\kappa \in J_0(p^{\kappa+1}, i)$, and Nakayama gives `KillsCokernel i κ 0`. $\square$

**Theorem F2 (`SidePairing.scaledCupBounds_of_cut_windows`, `SparseThickLetters.lean:199`).** *Assume in addition $s(i) + W \le pn$, $51\kappa \le e$, every letter $i$ has a cut $\sigma^{-l} i$ with $1 \le l \le 2J + 1$, and for every $i$ with minimal backward cut distance $l$, there exists $t$ such that either:*
- **(Path-1)** $\forall a < l$, $\varepsilon(\sigma^{-a} i) = \varepsilon(\sigma^{-t} i)$ or $\beta(\sigma^{-a} i) + V \le \eta$; or
- **(Path-2)** $k$ is unramified, $p \ge 5$, $s(\sigma^{-l} i) = 0$, $t + (J + 1) = l$, ($s(i) = 0$ or $t = 0$), $s_0 + G\sum_{a < J+1} p^a < \beta(\sigma^{-t} i)$, and for all $a < l, a \ne t$: ($\varepsilon(\sigma^{-a} i) \ne \varepsilon(\sigma^{-t} i)$ or $\beta(\sigma^{-a} i) + V \le \eta$) and ($t < a \implies \beta(\sigma^{-a} i) + W \le G$).
*Then `P.ScaledCupBounds e c c'` holds.*

*Proof.* Define $A(a) = \eta$ for $a \le 2J$ and $0$ otherwise, and $R(\rho, i, a, u) = \max(\mathrm{stdExponent}(l(i), a, u), -u - A(a))$ if $\varepsilon(\sigma^{-t(i)} i) = \rho$ else $-u - A(a)$. At each cut $i$, we verify `HasDeepPoint` with cost $25\kappa$ for both sides (leading predicate $Q(i) \iff \varepsilon(\sigma^{-t(i)} i) = 1$) and third-side exponents $\mathrm{raisedAtE}(-s(i))$ (cost $\kappa$):
- In the generic case (Path-1, or non-leading side in Path-2), start from `pointsOver_nonempty_of_killsCokernel` (Lemma F1) and deepen via `pointsOver_nonempty_of_costs` over $I = \bigcup_{a < 4J + 2} \{a\} \times \mathrm{twoWindows}(s(i)\delta_{a,0} + W, \pm\beta(\sigma^{-a} i))$. By `sum_twoWindows_le` (`CokernelKillers.lean:32`), each level $a < 4J + 2$ has total cost $\le (4n + 2)\log_p(2b) + (4(s(i)\delta_{a,0} + W) + 2)(d + 3a) \le 72X$, so $\sum_I \mathrm{cost} \le (4J + 2) \cdot 72X \le 24\kappa$, giving total cost $\kappa + 24\kappa = 25\kappa$.
- In the leading-side (Path-2) case, `pointsOver_nonempty_of_long_gap` (Module D5) across the long gap of length $J + 1$ from $\sigma^{-l} i$ to $\sigma^{-t} i$ (with $A_{\mathrm{gap}} = \beta(\sigma^{-t} i)$ and $\delta = X$, cost $\kappa + 4X$) followed by $\varphi^t$ and deepening over the same set $I$ gives a point of cost $\le 25\kappa$ whose exponent at $a = t$ reaches $2b$.
Applying the Frobenius walk (Theorem D5) with $25\kappa + 25\kappa + \kappa = 51\kappa \le e$ yields `P.ScaledCupBounds e c c'`. $\square$

---

### F2. Sparse Thick Letters (`SidePairing.scaledCupBounds_sparse_thick`, `SparseThickLetters.lean:253`)

**Theorem F3 (`scaledCupBounds_sparse_thick`).** *Let $\beta(i) = b$ if $T(i)$ else $G$, with $G + V \le \eta$, $11(p^J + 1)W \le b$, $e(2b) \le p^{J+1} X$, $8e \le p^{J+1}$, $4(J + 1 + d + \log_p(2b))W \le X$, and either ($k$ unramified and $p \ge 7$) or ($\varepsilon$ constant). Assume the **no-three-thick-letters** condition:*
$$\forall i,\; \forall s, t \in [1, J], \qquad T(i) \wedge T(\sigma^s i) \implies \neg T(\sigma^{s+t} i).$$
*Then `P.ScaledCupBounds (10⁴ · X · (J + 1)) c c'` holds.*

*Proof.* Define $\mathrm{cut}(i) \iff \forall t \in [1, J],\; \neg T(\sigma^t i)$ and $s \equiv 0$.
- *Key cut-existence implication:* If $T(\sigma^{-a} i)$ and $\neg\mathrm{cut}(\sigma^{-a} i)$, then there is $s \in [1, J]$ with $T(\sigma^{s-a} i)$; then for any $n \in [1, J]$, $T(\sigma^{n - (a+J+1)} i)$ together with $T(\sigma^{-a} i)$ and $T(\sigma^{s-a} i)$ would violate the no-three-thick-letters condition (with gaps $J+1-n \in [1, J]$ and $s \in [1, J]$). Hence $\mathrm{cut}(\sigma^{-(a+J+1)} i)$ holds!
- *Gap $\le 2J + 1$:* If $\sigma^{-(J+1)} i$ is not a cut, pick $n \in [1, J]$ with $T(\sigma^{n-(J+1)} i)$. If $\sigma^{n-(J+1)} i$ is a cut we are done (distance $J+1-n \le J$); otherwise the implication gives $\mathrm{cut}(\sigma^{-(2J+2-n)} i)$ at distance $2J + 2 - n \in [J+2, 2J+1]$.
- *Path condition:* Let $l \le 2J+1$ be the minimal backward cut distance from $i$. If all $a < l$ have $\neg T(\sigma^{-a} i)$ or $\varepsilon(\sigma^{-a} i) = \varepsilon(i)$, then (Path-1) holds (since $\neg T \implies \beta + V = G + V \le \eta$). Otherwise, some $t < l$ has $T(\sigma^{-t} i)$; by minimality of $l$ and the cut-existence implication, $t + J + 1 = l$ is forced, and no other $a < l$ can satisfy $T(\sigma^{-a} i)$ (for $a > t$, $\mathrm{cut}(\sigma^{-l} i)$ rules it out; for $0 < a < t$, $a + J + 1 < l$ would force a cut closer than $l$). Since $\varepsilon$ is not constant, we are in the unramified $p \ge 7$ branch, so (Path-2) holds with $s_0 = \lfloor 3b/5 \rfloor$, $n = 2W$, $G' = 2W$ (using $11(p^J+1)W \le b$ and $\sum_{a < J+1} p^a < 2 p^J$).
Applying Theorem F2 with $\kappa = 12(J+1)X + 1$ gives $51\kappa \le 10^4 X(J+1)$. $\square$

---

### F3. Two-Size Weights (`SidePairing.scaledCupBounds_two_sizes`, `SparseThickLetters.lean:273`)

**Theorem F4 (`scaledCupBounds_two_sizes`).** *Assume $k$ is unramified, $p \ge 7$, $\beta(i) = b$ if $T(i)$ else $G$, $5W \le G \le b$, $b < Kp^2$, $2G < Kp$, and $W \le K$. Then*
$$P.\mathrm{ScaledCupBounds}\bigl(10^4 K(\lfloor \log_p(2b) \rfloor + 1), c, c'\bigr)$$
*holds.*

*Proof.* Define $s(i) = \lfloor b/p \rfloor - 7K$ (truncated subtraction in $\mathbb{N}$) if $T(\sigma i)$ else $0$, and $\mathrm{cut}(i) \iff s(i) < \beta(i)$. Take $J = 1$, $n = K$, $s_0 = \lfloor b/p \rfloor + 12K$, $G' = G + W$, and $X = (2 + \lfloor \log_p(2b) \rfloor) K + 0$. Check the cut conditions:
- Every thick letter $i$ is a cut (since $\lfloor b/p \rfloor - 7K < b$); every thin letter with $\neg T(\sigma i)$ has $s(i) = 0 < G$ so is a cut. Thus the only non-cuts are thin letters $i$ with $T(\sigma i)$ and $G \le \lfloor b/p \rfloor - 7K$. In particular, two consecutive letters cannot both be non-cuts (if $\sigma^{-1} i$ is a non-cut, then $T(i)$ holds, so $i$ is thick and hence a cut!), so the minimal backward cut distance $l$ is always $1$ or $2$ ($\le 2J + 1 = 3$).
- If $l = 1$, (Path-1) holds with $t = 0$. If $l = 2$, then $\sigma^{-1} i$ is a non-cut (so thin, with $T(i)$ true and $G + 7K \le \lfloor b/p \rfloor$) and $\sigma^{-2} i$ is a cut with $s(\sigma^{-2} i) = 0$ (since $\sigma^{-1} i$ is thin). If $\varepsilon(\sigma^{-1} i) = \varepsilon(i)$ then (Path-1) holds; otherwise (Path-2) holds with $t = 0$ and $J + 1 = 2$ (as $s_0 + (G + W)(1 + p) < b$ follows from $G + 7K \le b/p$, $2G < Kp$, and $p \ge 7$).
Applying Theorem F2 with $\kappa = 24X + 1$ gives $51\kappa \le 10^4 K(\lfloor \log_p(2b) \rfloor + 1)$. $\square$

---

## 3. Module G — Few Low Jumps (`FewLowJumps.lean`, `ExponentTheorems.lean:69–99`)

Assume $k$ is unramified, $p \ge 5$, $b_i + W + \eta \le (p - 3)a$, $6(a + \eta + W) < b_i$, `NoMultipleNear p (6(a+η+W)) (b i)`, $S.U(i)$ lies in $[-\eta, \eta] \cup \varepsilon(i)[b_i, b_i + W]$, and $n_i, r_i$ satisfy
$$\sum_{u \in [-\eta, \eta]} f \cdot S.\mathrm{jumpMultiplicity}(i, u) \le n_i, \qquad \sum_{u \in S.U(i)} f \cdot S.\mathrm{jumpMultiplicity}(i, u) \le r_i.$$

### G1. Integral Deep Constants and Colength Bound (`relLength_deepConstants_le`, `exists_relLength_deepConstants_le`)

Define `deepConstants i t c` $= \mathrm{projTrivLoc}(\mathrm{locKisinPart}(\mathrm{withExponents}(i, \mathrm{raisedAtE}(t))) \cap S.\mathrm{deepElements}(i, c))$.

**Proposition G1 (`relLength_deepConstants_le`, `FewLowJumps.lean:35`).** *Let $i' = \sigma^{-a} i$, assume $p \nmid n$ for all $n \in (c(0, v), c(0, v) + p^a)$, $c(b, u) \ge -u$, $c'(b, u) \le c(b, u)$ for $b \ne a$, $c'(a, \cdot)$ antitone on $S.U(i')$, and $\sum_{n \in [c(a, u), c'(a, u))} \mathrm{cost}(a, n) \le A + B\mathbf{1}_{|u| \le \eta}$. Then*
$$\mathrm{relLength}_{\mathbb{Z}_p}\bigl(S.\mathrm{deepConstants}(i, 0, c),\; S.\mathrm{deepConstants}(i, 0, c')\bigr) \le A r_{i'} + B n_{i'}.$$

*Proof.* Induct on the finite set $\Sigma = \{(u, n) : u \in S.U(i'),\; c(a, u) \le n < c'(a, u)\}$. Pick minimal $u$ with $c(a, u) < c'(a, u)$ and set $c_1 = \mathrm{raiseExponent}(c, a, u)$ (removing $(u, c(a, u))$ from $\Sigma$). By antitonicity of $c'(a, \cdot)$, $c(a, u) < c(a, v)$ for all jumps $v < u$. To bound the single-step colength from $c$ to $c_1$ by $\mathrm{cost}(a, c(a, u)) \cdot f \cdot \mathrm{jumpMultiplicity}(i', u)$ via `relLength_le_of_relations`, we check:
1. *(Annihilation by $p^{\mathrm{cost}(a, c(a, u))}$)* Theorem B5 (`exists_reaches_deep {(a, c(a, u))}`) moves $p^{\mathrm{cost}(a, c(a, u))} x$ into `deepElements i c₁` modulo `kerWithExponents i c`.
2. *(Reduction of $f \cdot \mathrm{jumpMultiplicity}(i', u) + 1$ generators)* Given $m = f \cdot \mathrm{jumpMultiplicity}(i', u) + 1$ elements $x_j$ in `deepElements i c` whose $p$-multiples lie in `deepElements i c₁` modulo `kerWithExponents i c`, apply Lemma D5(1) (`exists_comb_of_jumpMultiplicity_le`) to their kernel parts $y_j$: we get $c_j \in \mathbb{Z}_p$ with some $c_{j_0} = 1$ such that $\sum c_j y_j = w + z$ with $w$ having exponent $c + 1$ at $E$ and $z$ having exponent $c_1$. Since $p \nmid n$ on $(c(0, v), c(0, v) + p^a)$, Theorem B5 provides a **zero-cost** operator $A_0$ moving $w$ to exponent $c + p^a$ at $E$ (so $E^{-p^a} A_0(w)$ has exponent $c$). Using the unramified congruence $p \mid E^{p^a} - E_a = (z+p)^{p^a} - (z^{p^a} + p)$, write $E^{p^a} = E_a + p r$. Subtracting $r E^{-p^a} A_0(w) - (A_0(\sum c_j x_j) - \sum c_j x_j) \in \mathrm{kerWithExponents}(i, c)$ from $\sum c_j x_j$ leaves an element whose $p$-multiple has depth $c_1$ (since $E_a \cdot E^{-p^a} A_0(w)$ raises the $a$-exponent by $1$!); by saturation (`mem_withExponents_of_smul not_frobE_dvd_p`), $\sum c_j x_j$ itself lies in `deepElements i c₁` modulo `kerWithExponents i c`. $\square$

**Proposition G2 (`exists_relLength_deepConstants_le`, `FewLowJumps.lean:101`).** *Let $c_i^{\mathrm{target}}$ be $\mathrm{raisedAtE}(2a + \eta)$ if $\varepsilon(i) = 1$, and $(l, u) \mapsto (W + 1 - u + 2a\mathbf{1}_{|u| \le \eta})$ if $l = 1$, $b_i + W + 2a$ if $l = 0$, $-u$ if $l \ge 2$ when $\varepsilon(i) = -1$. Then*
$$\mathrm{relLength}_{\mathbb{Z}_p}\bigl(\mathrm{im}(\mathrm{constantAt}_i),\; S.\mathrm{deepConstants}(i, 0, c_i^{\mathrm{target}})\bigr) \le (2a + 1)n_i + 3(W + 1)r_{\sigma^{-1} i} + 6a n_{\sigma^{-1} i}.$$

*Proof.* First induct $t$ from $-\eta$ to $0$ to show $\mathrm{relLength}(\mathrm{im}(\mathrm{constantAt}_i), S.\mathrm{deepConstants}(i, t, \mathrm{raisedAtE}(2a+\eta))) \le a \sum_{u \in [-\eta, t)} f \cdot \mathrm{jumpMultiplicity}(i, u)$: at $t = -\eta$, `killsCokernel_of_isUnramified 0 a` + `pointsOver_nonempty_of_noMultipleNear` gives colength $0$; at each step $t \to t + 1$, `killsCokernel_of_isUnramified a 0` kills the step by $p^a$, and `exists_comb_of_jumpMultiplicity_le` bounds the number of generators by $f \cdot \mathrm{jumpMultiplicity}(i, t)$. At $t = 0$, this gives colength $\le a n_i$, proving the $\varepsilon(i) = 1$ case.
When $\varepsilon(i) = -1$, choose $q \in \mathbb{Z}$ with $b_i + W + 2a \in [qp, (q+1)p)$ and apply Proposition G1 twice:
1. At $a_{\mathrm{step}} = 0$: raise from $\mathrm{raisedAtE}(2a+\eta)$ to $\mathrm{raisedAtE}(qp + u)$. For $|u| \le \eta$, $\sum_{m \in [0, qp]} \mathrm{cost}(0, m) = v_p((qp)!) \le \frac{qp}{p-1} \le a + 1$ (since $b_i + W + \eta \le (p-3)a$); for high weights $u \in [-b_i - W, -b_i]$, the interval $[2a + \eta - u, qp + u)$ contains no multiple of $p$ by `NoMultipleNear`, so the cost is $0$. This adds $\le (a + 1) n_i$.
2. At $a_{\mathrm{step}} = 1$: since $(qp, qp + p)$ contains no multiple of $p$, raise at $l = 1$ from $-u$ to $W + 1 - u + 2a\mathbf{1}_{|u| \le \eta}$. Every step has $\mathrm{cost}(1, y) = 3$ (by `NoMultipleNear` at $\sigma^{-1} i$), adding $\le 3(W + 1) r_{\sigma^{-1} i} + 6a n_{\sigma^{-1} i}$.
Summing gives $(2a + 1)n_i + 3(W + 1)r_{\sigma^{-1} i} + 6a n_{\sigma^{-1} i}$. $\square$

---

### G2–G4. Uniform Good Submodule, Zero-Loss Branch, and Colength Bound (`FewLowJumps.lean:148`, `ExponentTheorems.lean:69`)

**Theorem G3 (`exists_scaledCupBounds_few_low_jumps`, `FewLowJumps.lean:148`).** *Under the above hypotheses (with $\eta \ge 1$), there exists a $\mathbb{Z}_p$-submodule $V \subseteq C$ of colength $\le 11\sum_i (n_i(a+1) + r_i(W+1))$ such that for EVERY opposite-window pairing side $T$, every $P : T.\mathrm{SidePairing}\,S$, every $c \in T.C$, and every $d \in V$, `P.ScaledCupBounds 0 c d` holds.*

*Proof.* Set $V := \bigcap_i (\mathrm{constantAt}_i)^{-1}\bigl(S.\mathrm{deepConstants}(i, 0, c_i^{\mathrm{target}})\bigr)$. By `relLength_iInf_le`, Proposition G2, and reindexing $\sigma^{-1} i \mapsto i$,
$$\mathrm{relLength}_{\mathbb{Z}_p}(C, V) \le \sum_i \bigl((2a + 1)n_i + 3(W + 1)r_i + 6a n_i\bigr) \le 11\sum_i \bigl(n_i(a + 1) + r_i(W + 1)\bigr).$$
Crucially, $V$ depends *only* on $S$ and the window parameters, not on $T$ or $P$. Given any opposite-window $T, P, c$ and $d \in V$, apply the Frobenius walk (Theorem D5) with $\mathrm{cut} = \top$, $Q(i) \iff \varepsilon(i) = 1$, $l \equiv 1$, and $e = e' = \kappa = 0$: at each $i$, $T$ and $P.\mathrm{thirdSide}$ obtain zero-cost points via `killsCokernel_of_isUnramified 0 a` + `pointsOver_nonempty_of_noMultipleNear` (since $d = 0$), and $S$ obtains its zero-cost point directly from $d \in V$ (with `r = 1`). All inequalities of `HasDeepPoint` hold by $6(a+\eta+W) < b_i$, yielding `P.ScaledCupBounds 0 c d`. $\square$

**Theorem G4 (`KummerChart.few_low_jumps`, `ExponentTheorems.lean:69`).** *Let $k$ be unramified, $p \ge 5$, $\eta \ge 1$, $b_i + W + \eta \le (p - 3)a$, $6(a+\eta+W) < b_i$, `NoMultipleNear p (6(a+η+W)) (b i)`, $L \in \mathrm{InClass}(\top, \bot, U')$, and let $k.\mathrm{letterJumps}(\zeta, U, i)$, $k.\mathrm{letterJumps}(\zeta, U', i)$ lie in opposite windows $[-\eta, \eta] \cup \mp\varepsilon(i)[b_i, b_i + W]$. Then:*
1. *(Zero-loss branch)* If either ($\forall \gamma, u,\; u \in U(\gamma) \cup U'(\gamma) \implies u \notin [-a, 0)$) or ($\forall \gamma,\; U'(\gamma) \subseteq [-\eta, 0]$), then $Z_f(L) \subseteq \mathrm{cupOrthogonal}(\mathrm{InClass}(\top, \bot, U), L)$.
2. *(Few-low-jump colength bound)* For any $m \in \mathbb{N}$ such that $\sum_{u \in [-\eta, \eta]} \mathrm{jump}_\gamma(L, u) \le m$ for all embeddings $\gamma : O \to \mathbb{C}_p$,
   $$\mathrm{relLength}_O\bigl(Z_f(L),\; \mathrm{cupOrthogonal}(\mathrm{InClass}(\top, \bot, U), L)\bigr) \le 11 f\bigl(m(a + 1) + \mathrm{rk}_O(L)(W + 1)\bigr) \cdot \mathrm{length}_O(O/pO).$$

*Proof.*
1. Apply Corollary D6 (`scaledCupBounds_of_killsCokernel`) with $\kappa = 0$ and $d = 0$ (each side satisfies `KillsCokernel i 0 a` by Theorem C4), giving `ScaledCupBounds 0` for all $Y \in \mathrm{InClass}(\top, \bot, U)$, hence $Z_f(L) \subseteq \mathrm{cupOrthogonal}$.
2. Let $S = k.\mathrm{universalSide}(\zeta, L)$ (with $C = Z_f(L)$). For each letter $i$, let $c_i = \#\{\gamma : \gamma(\zeta) = \theta(\omega(i))\}$; then $\sum_i c_i \le |\mathrm{Hom}_{\mathbb{Z}_p}(O, \mathbb{C}_p)| = [O : \mathbb{Z}_p]$, and we may take $n_i = f m c_i$ and $r_i = f \mathrm{rk}_O(L) c_i$. By Theorem G3, $V \subseteq \mathrm{cupOrthogonal} \cap Z_f(L)$ has
   $$\mathrm{relLength}_{\mathbb{Z}_p}(Z_f(L), \mathrm{cupOrthogonal}) \le 11\sum_i (n_i(a+1) + r_i(W+1)) \le 11 f\bigl(m(a+1) + \mathrm{rk}_O(L)(W+1)\bigr)[O : \mathbb{Z}_p].$$
   Since $\mathrm{relLength}_{\mathbb{Z}_p} = [k_O : \mathbb{F}_p] \cdot \mathrm{relLength}_O$ and $[O : \mathbb{Z}_p] = [k_O : \mathbb{F}_p] \cdot \mathrm{length}_O(O/pO)$, cancelling $[k_O : \mathbb{F}_p] > 0$ yields the stated $O$-length bound. $\square$
