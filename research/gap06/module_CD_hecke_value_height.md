# GAP-6 Modules C & D — Rank-One L-Value Ratios, Sharp Katz Divisibility, and Hecke-Value Product Height

**Status:** **MATHEMATICALLY RECONSTRUCTED**  
**Authoritative Frozen Source:** `grh-lean/grh-compact/` at commit `72fead102f663d5c7a407964a13dc0cf9d977207` (Lean `v4.35.0`, Mathlib `56a00585`)  
**Principal Source Files:** `New/Rows/HeckeValueHeight.lean`, `New/Rows/Separation.lean`, `New/Rows/GluedFormTheta.lean`, `New/Curve/DepthPairs.lean`, `New/Curve/KatzDivisibility.lean`, `New/Exchange/AlgebraicPartDefs.lean`, `New/Exchange/AlgebraicPartConjugates.lean`, `New/Rows/MonomialCoefficientVector.lean`, `New/Selmer/RankOneDenominator.lean`  
**Principal Targets:** `exists_twisted_classSum_ge`, `exists_factorisation_le`, `Pair.xiSum`, `Pair.xiSum_mem`, `Pair.smul_apply_xiSum`, `exists_test_form_inner_kernelForm`, `heightLe_norm_trivialLift_sq`, `katz_divisibility_limit`, `exists_isFrobPacking`, `exists_hasLargeSplit_of_pairs`, `depth_indicator_jet`, `heightLe_inv_ratio`, `heightLe_inv_heckeValueProd_div`

---

## 0. Targeted External Proof Validation (Modules C & D)

In José Brox's `JoseBrox/GRH_distillation`:
- `lsernau-integral-critical-kernels.md` establishes the $z \ge 2$ point-kernel integrality clearing factor `Pair.denomBound` $= g^{4fz}(gd)^{\sum(c_\tau - z)}$ (already established upstream in our GAP-1/GAP-2/GAP-5 work and used directly in `Pair.xiSum_mem`).
- `lsernau-critical-value-systems.md`, `lsernau-rank-two-period-arithmetic.md`, and `lsernau-rank-two-period-norm.md` treat critical-value Stickelberger measures and the $z = 1$ endpoint (which belong to GAP-8 `ValueFamilies.lean` proving `IsFitFamily.height_le`).
- None of the external repositories reconstruct the three-factor rank-$(12, 4, 4, 2z-20)$ integral test form (`exists_test_form_inner_kernelForm`), the Behrend Frobenius packing (`exists_isFrobPacking`, `exists_hasLargeSplit_of_pairs`, `depth_indicator_jet`), the sharp inverse rank-one ratio height (`heightLe_inv_ratio`), or the full Hecke-value product assembly (`heightLe_inv_heckeValueProd_div`). All proofs below are reconstructed directly from the frozen `grh-compact` source.

---

## 1. Submodule C1 — Character Averaging and Multiplicative Pigeonhole (`HeckeValueHeight.lean:28–56`)

**Lemma C1.1 (Character-Averaged Class Sum; `exists_twisted_classSum_ge`, `HeckeValueHeight.lean:28–45`).**  
*Let $K \le U(1)(\mathbb{A}_f)$ contain $\mathrm{levelOf}(w, \bot)$ for places $w_i \in S$, with trivial class stabilizers (`classAut Γ K g = ⊥`), and let $n = \mathrm{classSum}(\Gamma, K, 1)$ be the finite class number. For any prime $\ell$, ring homomorphism $\iota : \mathbb{C} \to \mathbb{C}_\ell$, and $s : U(1)(\mathbb{A}_f) \to \mathbb{C}$, there exist $z \in U(1)(\mathbb{A}_f)$ and a weight-$0$ tame character $\chi \in \mathrm{tameChars}(S)$ such that*
$$|\iota(s(1))|_\ell \le \left|\iota\!\left(\frac{\mathrm{classSum}_{\Gamma, K}(g \mapsto \chi(\det(g z))\, s(g z))}{n}\right)\right|_\ell.$$

*Proof.* Because $U(1)(\mathbb{A}_f)$ is abelian, double cosets $\Gamma \backslash U(1)(\mathbb{A}_f) / K$ coincide with the finite abelian quotient group $G := U(1)(\mathbb{A}_f) / (\Gamma \cdot K)$ of order $n$. Take $z := (\overline{1}.\mathrm{out})^{-1}$ so that $\overline{1}.\mathrm{out} \cdot z = 1$. Every character $\psi \in \widehat{G}$ lifts via $\det$ to a weight-$0$ automorphic character $\chi_\psi \in \mathrm{tameChars}(S)$ (since $\Gamma \ge U(1)(E)$ and $K \ge \mathrm{levelOf}(w, \bot)$). By character orthogonality on $G$,
$$\frac{1}{n} \sum_{\psi \in \widehat{G}} \sum_{[g] \in G} \chi_\psi(\det([g].\mathrm{out} \cdot z))\, s([g].\mathrm{out} \cdot z) = s(\overline{1}.\mathrm{out} \cdot z) = s(1).$$
Note that $\frac{1}{n} \sum_{[g]} \chi_\psi(\det([g].\mathrm{out}\cdot z)) s([g].\mathrm{out}\cdot z) = \mathrm{classSum}_{\Gamma, K}(\chi_\psi s(\cdot z)) / n$ (since all stabilizers are trivial). By the ultrametric triangle inequality in $\mathbb{C}_\ell$ (`exists_norm_finsetSum_le`), at least one $\psi \in \widehat{G}$ achieves $|\iota(\text{term}_\psi)|_\ell \ge |\iota(s(1))|_\ell$. $\square$

**Lemma C1.2 (Prescribed-Target Multiplicative Pigeonhole; `exists_factorisation_le`, `HeckeValueHeight.lean:52–56`).**  
*Let $G$ be a finite group, $\iota : \mathbb{C} \to F$ a ring homomorphism into a normed field, $a, b : G \to \mathbb{C}$, and $V \in \mathbb{C}$ satisfy $V^{|G|} = \prod_{\chi \in G} a(\chi) b(\chi)$. Then for every target $\psi \in G$, there exist $\varphi, \chi \in G$ with $\varphi \chi = \psi$ and $|\iota(V)| \le |\iota(a(\varphi) b(\chi))|$.*

*Proof.* Since $\chi \mapsto \psi \chi^{-1}$ is a bijection of $G$,
$$|\iota(V)|^{|G|} = \prod_{\chi \in G} |\iota(a(\chi))| \cdot \prod_{\chi \in G} |\iota(b(\chi))| = \prod_{\chi \in G} |\iota(a(\psi \chi^{-1}) b(\chi))| \le \Bigl(\max_{\chi \in G} |\iota(a(\psi \chi^{-1}) b(\chi))|\Bigr)^{|G|}.$$
Taking $|G|$-th roots and setting $\varphi := \psi \chi_0^{-1}$ for a maximizer $\chi_0$ gives $\varphi \chi_0 = \psi$ and $|\iota(V)| \le |\iota(a(\varphi) b(\chi_0))|$. $\square$

---

## 2. Submodule C2 — Integral Auxiliary Class Sums (`HeckeValueHeight.lean:60–80`)

Let $q : D.\mathrm{Pair}$ be a flat pair (`q.IsFlat (Fin m)`, meaning $c_\tau = z = m/2$ for all $\tau$, $m$ even, $m \ge 4$), with `denomBound` $\mathrm{den}_q = g^{2fm}$ and `intAlgPart`:
$$q.\mathrm{intAlgPart}(\vartheta) := D.\mathrm{chosenGroupOrder} \cdot \mathrm{den}_q^2 \cdot \frac{\|q.\mathrm{trivialLift}(\vartheta)\|^2}{\vartheta.\mathrm{levelNorm}^{m-1}}.$$
For any $F : U(I_m)(\mathbb{A}_f) \to X.\mathrm{auxPair}.\mathrm{FormV}$, define (`Pair.xiSum`):
$$\mathrm{xiSum}(q, \vartheta, F) := D.\mathrm{chosenGroupOrder} \cdot \mathrm{stdClassSum}_{K_q}\!\left(h \mapsto \frac{\mathrm{den}_q}{\vartheta.\mathrm{levelNorm}^{m-1}}\, \mathrm{gramForm}\bigl(1,\; \mathrm{den}_q \cdot q.\mathrm{trivialLift}(\vartheta)(h)\bigr) \cdot F(h)\right).$$

**Lemma C2.1 (`Pair.xiSum_mem` and `Pair.smul_apply_xiSum`, `HeckeValueHeight.lean:64–80`).**  
1. *If $\ell \nmid \vartheta.\mathrm{levelNorm}$ and $F(h) \in N$ for an $\mathrm{embValRing}(\iota_\ell)$-submodule $N$ and all $h$, then $\mathrm{xiSum}(q, \vartheta, F) \in N$.*
2. *For any conjugate-linear functional $L$ and $g \in U(1)(\mathbb{A}_f)$, if $L(F(h)) = B \cdot A \cdot (q.\mathrm{lValueData}(\vartheta)).\mathrm{kernelForm}(g)(h)_1$ for all $h$, then*
   $$\bigl(\mathrm{stdClassSum}_{\mathrm{chosenLevel}}(1) \cdot \kappa_0^m\bigr) \cdot L(\mathrm{xiSum}(q, \vartheta, F)) = B \cdot q.\mathrm{intAlgPart}(\vartheta) \cdot A,$$
   *where $\kappa_0 = P.\mathrm{vacuumScale}(D.s)$.*

*Proof.*
1. Every class stabilizer order divides $D.\mathrm{chosenGroupOrder}$, $\mathrm{den}_q / \vartheta.\mathrm{levelNorm}^{m-1} \in \mathrm{embValRing}(\iota_\ell)$ since $\ell \nmid \vartheta.\mathrm{levelNorm}$, and $\mathrm{den}_q \cdot q.\mathrm{trivialLift}(\vartheta)(h)$ has `weylGauge ≤ 1` (`weylGauge_pointKernel_le_one`), so $\mathrm{gramForm}(1, \mathrm{den}_q \cdot q.\mathrm{trivialLift}(\vartheta)(h)) \in \mathrm{embValRing}(\iota_\ell)$.
2. By `inner_trivialLift` and `twistedCentralOp_trivialLift`, $\mathrm{stdClassSum}_{\mathrm{chosenLevel}}(1) \cdot \langle q.\mathrm{trivialLift}(\vartheta), \mathrm{kernelForm}(g) \rangle = \|q.\mathrm{trivialLift}(\vartheta)\|^2 / \kappa_0^m$ (using flatness $c_\tau = z$, so `trivialLift` $= \kappa_0^m \cdot \mathrm{lValueData}.\mathrm{trivialLift}$). Expanding the conjugate-linear functional $L$ on the class sum `xiSum` directly pulls out $D.\mathrm{chosenGroupOrder} \cdot (\mathrm{den}_q^2 / \vartheta.\mathrm{levelNorm}^{m-1}) \|q.\mathrm{trivialLift}(\vartheta)\|^2 = q.\mathrm{intAlgPart}(\vartheta)$, leaving $B \cdot q.\mathrm{intAlgPart}(\vartheta) \cdot A$. $\square$

---

## 3. Submodule C3 — Three-Factor Integral Test Form (`exists_test_form_inner_kernelForm`, `HeckeValueHeight.lean:87–146`)

Let $p : D.\mathrm{Pair}$ satisfy `p.IsRankOne j` ($m < p.z \le r$, $\psi_p = \omega^j$, $w_j + r - t \le p.c \le w_j$). Its index set `RankOneIndex p.z` splits into four blocks of ranks
$$12, \qquad 4, \qquad 4, \qquad 2 p.z - 20.$$
Let $q_2, q_3$ be flat pairs of rank $4$ (`IsFlat (Fin 4)`), $q$ be a flat pair of rank $2 p.z - 20$ (`IsFlat (Fin (2*p.z - 20))`), $\vartheta$ be a twist with $\ell \nmid \vartheta.\mathrm{levelNorm}$, $X := p.\mathrm{lValueData}(\vartheta)$, $\alpha$ be a multi-index on $\Phi \times \mathrm{Fin}\,12$ with $\sum_i \alpha(\tau, i) = X.\mathrm{jetDeg}(\tau)$ for all $\tau$, and $b$ satisfy $b \cdot b_{q_2}(\vartheta) \cdot b_{q_3}(1) \cdot b_q(1) = X.\mathrm{auxPair}.b$.

**Theorem C3.1 (`exists_test_form_inner_kernelForm`).**  
*For any $x_0 \in M_{12 \times 1}(\mathcal{O}_E / \varpi)$, there exists a form $\Xi \in X.\mathrm{auxPair}.\mathrm{FormV}$ such that:*
1. *For every $g \in U(1)(\mathbb{A}_f)$,*
   $$\langle \Xi,\; X.\mathrm{kernelForm}(g) \rangle \cdot N^3 \kappa_0^{2 p.z - 12} = \frac{\prod_\tau (X.\mathrm{jetDeg}\,\tau)!}{\alpha!} \cdot q.\mathrm{intAlgPart}(1) \cdot q_3.\mathrm{intAlgPart}(1) \cdot q_2.\mathrm{intAlgPart}(\vartheta) \cdot \theta^{I_1, I_{12}}_{1, b}\bigl[\mathbf{1}_{x_0},\; X^\alpha\bigr]((1, g), (1, 1)),$$
   *where $N = \mathrm{stdClassSum}_{\mathrm{chosenLevel}}(1)$.*
2. *$\Xi$ satisfies `X.auxPair.IsTestForm ℓ Ξ` (i.e., $\Xi \in \mathrm{integralForms}(\phi)$ for every $\ell$-adic place $\phi$, and $\Xi$ is tested against `tupleIdem (X - 1)` and $\ker \theta$).*

*Proof.*
1. **Harmonic polynomial realization (`exists_int_vector_harmonicPoly_eq`, `MonomialCoefficientVector.lean:80–94`):** Define the integer vector $v(k) := \mathrm{coeff}_\alpha(\mathrm{nablaBasis}_{\mathbb{Z}}(k)) \in \mathbb{Z}$. By Fock-pairing duality (`fockPairing_toPoly_nablaBasis`) and `hookNumber_eq_prod_factorial` ($\mathrm{hookNumber} = \prod_\tau (X.\mathrm{jetDeg}\,\tau)!$), its harmonic polynomial satisfies
   $$X.\mathrm{auxPair}.\mathrm{harmonicPoly}(\bar{v}) = \frac{\prod_\tau (X.\mathrm{jetDeg}\,\tau)!}{\alpha!} \cdot \mathrm{rename}(\mathrm{monomial}\,\alpha\,1),$$
   and $v$ is fixed by every matrix $g \in \mathrm{GL}_{2 p.z}$ whose first $12$ columns are those of the identity.
2. **Construction of $\Xi$ via three nested `xiSum`s:** For $(h_1, h_2, h_3) \in U(2p.z - 20) \times U(4) \times U(4)$, define the point form
   $$F(h_1, h_2, h_3) := \mathrm{pointForm}\!\bigl(\mathrm{block}(1, h_2, h_3, h_1),\; Y(x_0),\; e_2,\; v\bigr) \in X.\mathrm{auxPair}.\mathrm{FormV},$$
   where $Y(x_0)$ stacks $x_0$ (on $\mathrm{Fin}\,12$), $\mathrm{incl}$ (on the two $\mathrm{Fin}\,4$ blocks), and $\mathrm{incl}$ (on $\mathrm{Fin}(2p.z - 20)$), and $e_2$ picks out the first $\mathrm{Fin}\,4$ block at $Q(\vartheta)$. Set
   $$\Xi := \mathrm{xiSum}_{q_2, \vartheta}\!\Bigl(h_2 \mapsto \mathrm{xiSum}_{q_3, 1}\!\bigl(h_3 \mapsto \mathrm{xiSum}_{q, 1}(h_1 \mapsto F(h_1, h_2, h_3))\bigr)\Bigr).$$
3. **Pairing evaluation:** By `theta_pointForm`, $\langle F(h_1, h_2, h_3), X.\mathrm{kernelForm}(g) \rangle = \overline{(X.\mathrm{auxPair}.\theta\,F)(1, g)}$ factors as the product of the four block theta kernels on $I_{12}, I_4, I_4, I_{2p.z-20}$ (since $b \cdot b_{q_2}(\vartheta) b_{q_3}(1) b_q(1) = X.\mathrm{auxPair}.b$ and $X.\mathrm{auxPair}.\mathrm{harmonicPoly}(\bar{v})$ depends only on the $I_{12}$-variables, leaving polynomial $1$ on the three flat blocks). Applying Lemma C2.1(2) three times (for $q, q_3, q_2$, accumulating $N^3$ and $\kappa_0^{(2p.z-20) + 4 + 4} = \kappa_0^{2p.z - 12}$) produces the exact identity in (1)!
4. **Verification of `IsTestForm ℓ Ξ`:**
   - *Integrality at every $\ell$-adic place:* Since $\ell \nmid \vartheta.\mathrm{levelNorm}$ and $\ell \nmid 1$, each `pointForm` has `weylGauge ≤ 1` (because $v$ is an integer vector and $v$ is fixed by the $U(4) \times U(4) \times U(2p.z-20)$ block action). Applying Lemma C2.1(1) three times shows $\Xi \in \mathrm{integralForms}(\phi)$ for every $\phi : \mathbb{C} \hookrightarrow \mathbb{C}_\ell$.
   - *Tested orthogonality:* Let $y \in \operatorname{im}(\mathrm{tupleIdem}(X - 1)) \cap \ker(H_w(X.\mathrm{testValue}\,w)) \cap \ker(X.\mathrm{auxPair}.\theta)$. Because `isApt_rank_one` (`HeckeStableSubspaces.lean:34–38`, purely elementary since $X - 1$ is monic, squarefree, and $\omega^j \neq 1$ at chosen places) guarantees that `reflectionSum` annihilates `labelIdem(X - 1)`, the inner `xiSum` over $U(2p.z - 20)$ vanishes against $y$ by Proposition B5.1(2) (`stdClassSum_period_eq_zero`, since $2 \cdot 1 + 2 \cdot (12 + 4 + 4) + 3 = 45 < 2 p.z$ for $p.z > m$). Thus $\langle \Xi, y \rangle = 0$. $\square$

---

## 4. Submodule C4 — Untwisted Rank-One Norm Height (`heightLe_norm_trivialLift_sq`, `Separation.lean:83–96`)

**Proposition C4.1 (`Data.Pair.log_norm_map_norm_sq_trivialLift`, `AlgebraicPartConjugates.lean:52–81`).**  
*For $\sigma \in \operatorname{Gal}(\mathbb{C}/K)$ and fixed $n$ of even size $2z \ge 4$, there exists a constant $c = c(n, \sigma) \in \mathbb{R}$ such that for every pair $p$ with `p.HasLiftRank n`, there exists $r \in \mathbb{R}$ with $r \ge -4f$ (and $r \le 4f$ if $p$ is flat) such that*
$$\log\bigl|\sigma(\|p.\mathrm{trivialLift}(1)\|^2)\bigr| = c + r + \sum_{\tau \in \Phi} D.\mathrm{jetSize}(p.c(\tau) - p.z),$$
*where $D.\mathrm{jetSize}(k) := \log(k!) - k \log(\Omega / g)$.*

*Proof.* By `LValueData.map_trivialLift` (`AlgebraicPartConjugates.lean:13–47`), Galois conjugation $\sigma$ acts on the untwisted trivial lift of $p$ by permuting $\Phi$, scaling each jet degree by $|t| = \Omega^{-1/2}$ (`exists_semilinear_isJetConjugate`), multiplying by a $p$-independent factor $l \neq 0$ and a unit multiplier ratio, and landing on the trivial lift of the conjugate character $\nu^\sigma$. Taking the norm squared via `inner_trivialLift_self_eq_L` (GAP-5 Rallis inner product formula), `hookNumber_eq_prod_factorial` ($\prod_\tau (c_\tau - z)!$), and the convergent Euler product bound $|\log |L^M(z, (\nu^\sigma)^{-1})|| \le 4f$ (`abs_log_norm_eulerProd_le`, since $z \ge 2$), the term $r = \log|\mathrm{WeylIndex}| + \log|L^M|$ satisfies $r \ge -4f$, and when $p$ is flat ($c_\tau = z$), $|\mathrm{WeylIndex}| = 1$ so $r \le 4f$. $\square$

**Corollary C4.2 (`heightLe_norm_trivialLift_sq`, `Separation.lean:83–96`).**  
*For any $p$ with `p.IsRankOne j`,*
$$\operatorname{HeightLe}\!\left(B_0 - \sum_{\tau \in \Phi} D.\mathrm{jetSize}(w_0(\tau)),\;\; \iota \mapsto \|p.\mathrm{trivialLift}(1)\|^2\right).$$

*Proof.* Pick a flat pair $q$ on `RankOneIndex p.z` with trivial tame part (`exists_isFlat`), and use the global witness
$$H := \frac{q.\mathrm{intAlgPart}(1)}{\|p.\mathrm{trivialLift}(1)\|^2} \neq 0.$$
- *Finite places:* For every $\iota : \mathbb{C} \simeq \overline{\mathbb{Q}}_\ell$, $H \cdot \|p.\mathrm{trivialLift}(1)\|^2 = q.\mathrm{intAlgPart}(1)$, which is $\ell$-adically integral (`isIntegralMeasure_intAlgPart`), so $|\iota(H \cdot \|p.\mathrm{trivialLift}(1)\|^2)|_\ell \le 1 = e^0$ ($e_\ell \equiv 0$).
- *Archimedean places:* For every $\sigma \in \operatorname{Aut}(\mathbb{C})$, replace $\sigma$ by $\sigma' \in \operatorname{Gal}(\mathbb{C}/K)$ with $|\sigma(z)| = |\sigma'(z)|$. Subtracting Proposition C4.1 for $q$ (flat, $r_q \le 4f$, jet degree $0$) and $p$ ($r_p \ge -4f$, jet degree $p.c(\tau) - p.z \ge w_0(\tau)$) cancels the common constant $c(n, \sigma')$ identically! Thus
  $$\log|\sigma(H)| \le \log(D.\mathrm{chosenGroupOrder}) + 8 f z \log g + 8 f - \sum_{\tau \in \Phi} D.\mathrm{jetSize}(p.c(\tau) - p.z) \le B_0 - \sum_{\tau \in \Phi} D.\mathrm{jetSize}(w_0(\tau)),$$
  using `jetSize_le_add` and `D.le_of_hasLogBound`. $\square$

---

## 5. Submodule C5 — Sharp Katz Divisibility and Inverse Ratio Height (`DepthPairs.lean`, `KatzDivisibility.lean`, `GluedFormTheta.lean`, `HeckeValueHeight.lean`)

### 5.1. Sharpness of Katz Divisibility and Behrend Frobenius Packing

**Lemma C5.1 (Katz Divisibility Limit; `katz_divisibility_limit`, `KatzDivisibility.lean:15–42`).**  
*For $d \equiv 7 \pmod 8$ prime, every prime $p$, every $\iota_p : \mathbb{C} \hookrightarrow \mathbb{C}_p$, and every $n \in \mathbb{N}$, there exists $f \in C.\mathrm{phiSeriesRing}$ such that*
$$\bigl|n!\, \mathrm{coeff}_n(f)\bigr|_p \ge p^{(\rho_p - \frac{1}{p-1}) n}.$$

*Proof.* By contradiction: if $c_n := \max_j |n!\,\mathrm{coeff}_n(\wp'^j)|_p / p^{(\rho_p - 1/(p-1))n} < 1$ for some $n$, then submultiplicativity $c_{n+k} \le c_n c_k$ (proved by evaluating the bivariate addition series $\wp'(X + Y)^i$ at $(n, k)$) implies $\sum_k c_k < \infty$, hence $c_k \to 0$. In particular, for the formal-group parameter $S$ from GAP-1 (`exists_formal_parameter`), its Frobenius relation $S(X - X^{p^e}) \equiv X \pmod{\varpi}$ forces $|S_k|_p$ to remain $\ge |\varpi|_p$ for arbitrarily large $k$, contradicting $c_k < |\varpi|_p$ for $k \ge l$ (since $\mathrm{trunc}_l(\bar{S}) \circ (X - X^{p^e}) = X$ is impossible for polynomials of degree $> 1$). $\square$

**Proposition C5.2 (Behrend Frobenius Packing and Six-Copy Split; `exists_isFrobPacking`, `exists_hasLargeSplit_of_pairs`, `DepthPairs.lean:34–146`).**  
*Let $w(\sigma) \le n_\sigma \le w(\sigma) + x^{42}$ and $p$ be a prime with $\chi_{-d}(p) \neq 1$. Set $c := \lceil 60 b / k \rceil$, $\mathrm{depthLossInt}(n) := ((n - c + 1)^{\overline{c}})^2$, and $L := D.\mathrm{forcedPart}(p) + \sum_\sigma v_p(\mathrm{depthLossInt}(n_\sigma))$.*
1. *(`exists_isFrobPacking`) There exist $i, y : \Phi \to \mathbb{N}$ forming an admissible Frobenius packing (`IsFrobPacking p n i y`: $y_\sigma \neq 0 \Rightarrow i_\sigma$ odd and $\chi_{-d}(p) = -1$; no collision $-p^j t = -p^{i_\sigma} \sigma$ for odd $j < i_\sigma$ with $y_\sigma, y_t \neq 0$; and $p^{i_t} y_t + \sum_{\sigma^* = t} y_\sigma \le n_t$) such that either:*
   - *(Large $p > k$): $\chi_{-d}(p) = -1$, $i \equiv 1$, and $\sum_\sigma (v_p(n_\sigma!) - y_\sigma) \le L$; or*
   - *(Small $p \le k$): $\sum_\sigma \bigl((\frac{1}{p-1} - \rho_p) n_\sigma + 4 b_2 - y_\sigma\bigr) \le L$.*
2. *(`exists_hasLargeSplit_of_pairs`) Given an admissible Frobenius packing $(i, y)$ for $n$ and a theta product $\Theta$ carried by $1$ copy with $\Theta^{-1}$ carried by $5$ copies, there exist $b, \tau \le n$ with $|b| = \sum_\sigma y_\sigma(p^{i_\sigma} + 1)$ and $|\tau| = \sum_\sigma y_\sigma$ satisfying*
   $$\mathrm{HasLargeSplit}\!\left(N,\; 6,\; b,\; p^{(1 - \frac{1}{p-1})|\tau| + \rho_p |b|} / |\tau!|_p\right).$$

*Proof.*
1. For $p > k$, set $i \equiv 1$ and $y_\sigma := \min(n(-p \sigma), \lfloor (n_\sigma - c)/p \rfloor)$; since $p > k$, $(n_\sigma - c)/p \le c$, so $v_p(n_\sigma!) - v_p(\mathrm{depthLossInt}(n_\sigma)) \le v_p(\lfloor (n_\sigma - c)/p \rfloor!) + \lfloor (n_\sigma - c)/p \rfloor \le \mathrm{localAsk}(\sigma) + y_\sigma$. For $p \le k$, define $Q(\sigma, e)$ to hold when $e < s$, $e$ is odd, $p \neq d$, and both $\sigma, (-p)^e \sigma \in D.\mathrm{thick}$. By the **Behrend 3-term-free property** `D.three_term`, for each $\sigma$ there is **at most one** $e$ satisfying $Q(\sigma, e)$ (otherwise $\sigma, (-p)^e \sigma, (-p)^{e'} \sigma$ would violate 3-term avoidance in `thick`), and no secondary collision $y_t \neq 0$ at $t = (-p)^{i_\sigma} \sigma$ can occur! Setting $y_\sigma = \lfloor n_\sigma / p^{i_\sigma} \rfloor$ when $Q(\sigma, i_\sigma)$ holds and $0$ otherwise yields a valid `IsFrobPacking`, and comparing the live geometric series (`hasSum_live_inv_pow`) term-by-term against `localAsk` + $y_\sigma$ + the geometric tail from $c/p$ proves the numerical bound.
2. Using the GAP-1 three-term log-theta normal form (`thetaProducts_normal_form`, $\Theta(\varpi \cdot) = V \exp(\kappa \Psi)$ with $|\kappa|_p = p^{1 - 1/(p-1)} > 1$), differentiate $Q \cdot F$ sequentially $|\tau| = \sum_\sigma y_\sigma$ times in the partner variables $t(\sigma) = (-p^{i_\sigma} \sigma, ())$. Each differentiation multiplies the leading residue term by $\partial_{t(\sigma)} \Psi \pmod{\mathfrak{m}_p}$, whose lowest weighted term is the Frobenius power $X_{(\sigma, ())}^{p^{i_\sigma}}$ (with no interference from other pairs by the packing non-collision property!). Hence the final polynomial $Q$ has a unit coefficient at $\sum_\sigma y_\sigma p^{i_\sigma} e_\sigma$. Writing $Q = Q F \cdot F^{-1}$ and extracting the maximal term in the convolution splits the monomial across $5$ copies of $\Theta^{-1}$ and $1$ copy of $\Theta$ ($6$ copies total) with the exact lower bound. $\square$

**Theorem C5.3 (Depth-Indicator Jet Bound; `Data.depth_indicator_jet`, `GluedFormTheta.lean:33–143`).**  
*Let $w(\sigma) \le m_\sigma \le w(\sigma) + x^{42}$. There exists $t \in \mathbb{C}^\times$ with $|\sigma(t)| \le \exp((fm/k) b)$ for all $\sigma \in \operatorname{Aut}(\mathbb{C})$ such that for every modulus $\mathfrak{m}$ with $\mathfrak{m}.\mathrm{ideal} = (\varpi)$, every prime $p$, and every $p$-adic place $\iota_p$, there exist a multi-index $\alpha$ on $\Phi \times \mathrm{Fin}\,12$ with $\sum_i \alpha(\tau, i) = m_\tau$ and $x_0 \in M_{12 \times 1}(\mathcal{O}_E/\varpi)$ such that*
$$p^{-D.\mathrm{forcedPart}(p)} \le \left|\iota_p\!\left(\frac{\kappa_0^{12}}{t} \Bigl(\prod_\sigma m_\sigma!\Bigr)\, \mathrm{coeff}_\alpha\bigl(\mathrm{jetSeries}(\bar{\pi} \cdot \mathrm{jetScale},\; \mathrm{modDatum}(\mathbf{1}_{x_0}, \mathrm{vac}))\bigr)\right)\right|_p.$$

*Proof.* Set $t := g^{24f} \cdot \bigl(\prod_\sigma \mathrm{depthLossInt}(m_\sigma)\bigr) \cdot \mathrm{intVacuum}(y) \neq 0$, whose conjugates satisfy $|\sigma(t)| \le \exp((fm/k)b)$ by `norm_intVacuum_le` and `D.le_of_hasLogBound`. Fix $p$ and $\iota_p$. Choose a tight $\mathcal{O}_K$-frame (`exists_isTightFrame`, GAP-1) producing a theta product $\Theta$ carried by $1$ copy; using Lagrange's four-squares theorem in $\mathbb{Z}_p$ to write $-2 = \sum_{b=0}^3 j_b^2$, the rescaled product $\prod_{b=0}^3 \Theta(j_b \cdot)$ together with one factor of `multiPhiRing` shows $\Theta^{-1}$ is carried by $5$ copies (`IsCarriedBy N 5 Θ⁻¹`).
- If $\chi_{-d}(p) = 1$, then $D.\mathrm{forcedPart}(p) = 0$, and multiplying two copies of Lemma C5.1 (`katz_divisibility_limit`) gives a $12$-copy split (`HasLargeSplit N 12`).
- If $\chi_{-d}(p) \neq 1$, combine Proposition C5.2(1)–(2) (which uses $6$ copies for the packed part $b \le m$) with $6$ remaining copies for $m - b$ (using an explicit lowest-term polynomial in the $p > k$ branch and Lemma C5.1 in the $p \le k$ branch) to obtain a $12$-copy split of $m$ with lower bound $p^{-D.\mathrm{forcedPart}(p) - \sum v_p(\mathrm{depthLossInt}(m_\sigma)) + \sum v_p(m_\sigma!)}$.
Realizing the $12$-copy split on `Hom(I_1, I_12)` via `exists_finitePart_of_isTightFrame` and expanding the vacuum in `modDatum(1_{x_0})` by ultrametric pigeonhole (`exists_norm_finsetSum_le`) picks out $(\alpha, x_0)$ satisfying the exact inequality! $\square$

### 5.2. Proof of `heightLe_inv_ratio` (`HeckeValueHeight.lean:154–216`)

**Theorem C5.4 (`heightLe_inv_ratio`).**  
*Let $\theta$ satisfy `Data.IsFitFamily θ`, $1 \le j \le m$, and $p$ satisfy `p.IsRankOne j`. Then*
$$\operatorname{HeightLe}\!\left(6 B_0 - \mathcal{U},\;\; \iota \mapsto \rho_p((\theta_\iota)^j)^{-1}\right), \qquad \mathcal{U} := D.\mathrm{dirCost}.$$

*Proof.*
1. **Flat auxiliary families and common witness $V$:** Let $G := \mathrm{tameChars}(M)$ (finite abelian group). By `exists_isFlat`, pick flat rank-$(2p.z - 20)$ pairs $q_1(\chi)$ and flat rank-$4$ pairs $q_3(\chi)$ for each $\chi \in G$, and one flat rank-$4$ pair $q_2$ with character $(\chi, \omega)$ (which is ramified since $\omega \neq 1$). Apply Theorem C5.3 (`depth_indicator_jet`) to $m_\tau = p.c(\tau) - p.z \in [w(\tau), w(\tau) + x^{42}]$, obtaining $t \neq 0$ with $|\sigma(t)| \le \exp((fm/k)b)$. Choose $V \in \mathbb{C}^\times$ satisfying
   $$V^{|G|} = \prod_{\chi \in G} q_3(\chi).\mathrm{intAlgPart}(1) \cdot q_1(\chi).\mathrm{intAlgPart}(1) \cdot t \cdot q_2.\mathrm{intAlgPart}(1).$$
   By Lemma C1.2 (`exists_factorisation_le`) at $\psi = 1$ and `norm_conj_intAlgPart_le` ($\le \exp(x^{34})$), every $\sigma \in \operatorname{Aut}(\mathbb{C})$ satisfies $|\sigma(V)| \le \exp(B_0)$, so $|\sigma(V \bar{V})| \le \exp(2 B_0)$.
2. **Local lower bound via the three-factor test form:** Fix $\iota : \mathbb{C} \simeq \overline{\mathbb{Q}}_\ell$, let $\vartheta := (\theta_\iota)^j$ (so $\ell \nmid \vartheta.\mathrm{levelNorm}$ by `o.coprime ι`), and let $\phi$ be either $\iota$ or $\iota \circ \mathrm{conj}$.
   - Theorem C5.3 at $\phi$ gives $(\alpha, x_0)$ with $\ell^{-D.\mathrm{forcedPart}(\ell)} \le |\phi(\dots)|_\ell$.
   - Lemma C1.1 (`exists_twisted_classSum_ge`) gives $z \in U(1)(\mathbb{A}_f)$ and $\psi \in G$ whose twisted class sum of the rank-$12$ kernel has $\phi$-norm at least the value at $1$.
   - Lemma C1.2 (`exists_factorisation_le`) factors $\psi = \psi_3 \psi_1$ with $|\phi(V)|_\ell \le |\phi(q_3(\psi_3).\mathrm{intAlgPart}(1) \cdot q_1(\psi_1).\mathrm{intAlgPart}(1) \cdot t \cdot q_2.\mathrm{intAlgPart}(1))|_\ell$.
   - Theorem C3.1 (`exists_test_form_inner_kernelForm`) with $q = q_1(\psi_1)$, $q_2$, $q_3 = q_3(\psi_3)$ constructs $\Xi_\phi$ satisfying `IsTestForm ℓ Ξ_φ` such that combining the three bounds yields
     $$|\phi(V)|_\ell \cdot \ell^{-D.\mathrm{forcedPart}(\ell)} \le \left|\phi\!\left(\frac{N^2 \langle \Xi_\phi,\; p.\mathrm{trivialLift}(\vartheta) \rangle}{q_2.\mathrm{ratio}(\vartheta)}\right)\right|_\ell.$$
3. **Combining $\iota$ and $\iota \circ \mathrm{conj}$ with `DenominatorLe.rank_one_bound`:** Multiply the two inequalities for $\phi = \iota$ and $\phi = \iota \circ \mathrm{conj}$ (which produces $\langle \Xi_1, \mathrm{pr}_{\mathbb{C} \cdot \mathrm{trivialLift}} \Xi_2 \rangle \cdot \|p.\mathrm{trivialLift}(\vartheta)\|^2$). By `o.denominator_le j`, there is a local budget $\gamma_\ell$ with $\sum_{\ell \in T} \gamma_\ell \le B_0$ such that `DenominatorLe.rank_one_bound` (`RankOneDenominator.lean:43–66`, averaging over $U(1)$-classes via `twistedCentralOp`) gives $|\iota(N \langle \Xi_1, \mathrm{pr}_{\mathbb{C}\cdot\mathrm{trivialLift}} \Xi_2 \rangle)|_\ell \le \exp(\gamma_\ell)$. Therefore,
   $$\left|\iota\!\left(V \bar{V} \cdot \frac{(q_2.\mathrm{ratio}(\vartheta) / \|p.\mathrm{trivialLift}(\vartheta)\|)^2}{N^3}\right)\right|_\ell \le \exp\bigl(\gamma_\ell + 2 D.\mathrm{forcedPart}(\ell)\log\ell\bigr).$$
4. **Global prime sum and `HeightLe` assembly:** For all $M \ge \lceil x_1 \rceil$, by `primeSum_eq_sum_localAsk` (GAP-1),
   $$2 B_0 + \sum_{\ell < M\text{ prime}} \bigl(\gamma_\ell + 2 D.\mathrm{forcedPart}(\ell)\log\ell\bigr) \le 3 B_0 + \sum_{\tau \in \Phi} D.\mathrm{jetSize}(w_0(\tau)) - \mathcal{U}.$$
   Multiply the height bounds for the displayed family, the untwisted squared norm, and the square of the inverse auxiliary ratio. The sums of jet sizes cancel and the auxiliary ratios cancel pointwise. Here $N$ in the test-form formula denotes the number of rank-one chosen-level classes, and $d'$ denotes the index-set cardinality in $\mathrm{intAlgPart}$ for $p$. The remaining family is
   \[
   \frac{\|p.\mathrm{trivialLift}(1)\|^2}{N^3\|p.\mathrm{trivialLift}(\vartheta)\|^2}.
   \]
   By the definition of $\mathrm{intAlgPart}$ this becomes $\rho_p(\vartheta)^{-1}$ on multiplication by the positive integer $N^3\mathrm{levelNorm}(\vartheta)^{d'-1}$. Its absolute value is at most one at every finite embedding, so $\mathrm{HeightLe.mono}$ applies in that direction. The archimedean witness belongs to the height bound of the product before this finite-place comparison. The total cost is $3B_0+B_0+2B_0-\mathcal U$, yielding
   $$\operatorname{HeightLe}\!\left(6 B_0 - \mathcal{U},\;\; \iota \mapsto \rho_p((\theta_\iota)^j)^{-1}\right). \qquad \square$$

---

## 6. Module D — Hecke $L$-Value Product (`heightLe_inv_heckeValueProd_div`, `HeckeValueHeight.lean:223–237`)

**Theorem D.1 (`heightLe_inv_heckeValueProd_div`).**  
*Let $\theta$ satisfy `Data.IsFitFamily θ` and $1 \le j \le m$. Then*
$$\operatorname{HeightLe}\!\left(10 m x^{999} + k(6 B_0 - \mathcal{U}),\;\; \iota \mapsto \frac{\Gamma_j(1)}{\Gamma_j((\theta_\iota)^j)}\right).$$

*Proof.* Recall $\Gamma_j(\vartheta) = \prod_{i \in \{\mathrm{none}, +1, -1\}} \operatorname{lValueProd}(S_\vartheta, (\nu_i \vartheta^{\varepsilon_i})^{-1}, z_i)$, where $z_{\mathrm{none}} = 7(m/2) + k/2$, $z_{+1} = m$, and $z_{-1} = m/2$. Expanding `lValueProd` gives
$$\frac{\Gamma_j(1)}{\Gamma_j((\theta_\iota)^j)} = \bigl((\theta_\iota)^j.\mathrm{levelNorm}\bigr)^{-\sum_i z_i^2} \cdot \left(\prod_{z \in (7(m/2),\, 7(m/2) + k/2]} \rho_{(\mathrm{linePair}\,j\,\mathrm{none}).\mathrm{lowerPoint}(z)}((\theta_\iota)^j)^{-1} \cdot \prod_{(i, z) \in \mathcal{R}} \rho_{(\mathrm{linePair}\,j\,i).\mathrm{lowerPoint}(z)}((\theta_\iota)^j, \varepsilon_i)^{-1}\right)^2,$$
where:
1. **Large-index range ($7(m/2) < z \le 7(m/2) + k/2$):** This half-open interval contains exactly $k/2$ integers $z$. For each such $z$, the lowered pair $(\mathrm{linePair}\,j\,\mathrm{none}).\mathrm{lowerPoint}(z)$ satisfies `IsRankOne j` (since $m < 7(m/2) < z \le r$, its tame part is $\omega^j$, and $c_\tau = w_j(\tau) - n_j - (z_{\mathrm{none}} - z)$ lies in $[w_j + r - t, w_j]$). Applying Theorem C5.4 (`heightLe_inv_ratio`) to each of these $k/2$ indices gives total height $(k/2)(6 B_0 - \mathcal{U})$.
2. **Remaining indices $\mathcal{R}$:** Consists of $1 \le z \le 7(m/2)$ for $i = \mathrm{none}$, $1 \le z \le m$ for $i = \mathrm{some}(+1)$, and $1 \le z \le m/2$ for $i = \mathrm{some}(-1)$. Their combined count is
   $$7(m/2) + m + m/2 = 5m.$$
   Every pair in $\mathcal{R}$ is ramified (`IsRamified`, since $\omega^{\pm j} \neq 1$ at chosen places), so `o.height_le` bounds each inverse ratio's height by $x^{999}$, giving total height $5m x^{999}$.
3. **Squaring and conductor-power removal:** Multiplying the two products and squaring (`HeightLe.mul`, `HeightLe.pow 2`) yields height
   $$2\bigl(5m x^{999} + (k/2)(6 B_0 - \mathcal{U})\bigr) = 10 m x^{999} + k(6 B_0 - \mathcal{U}).$$
   Finally, the conductor factor $((\theta_\iota)^j.\mathrm{levelNorm})^{-\sum_i z_i^2}$ has exact exponent $-\sum_i (\mathrm{linePair}(j, i).z)^2 \in \mathbb{Z}$; because $\ell \nmid (\theta_\iota)^j.\mathrm{levelNorm}$ (`o.coprime ι`), every $\ell$-adic valuation of this integer power is $1$, so `IsFitFamily.heightLe_of_eq_zpow_mul` absorbs it at zero height cost! $\square$
