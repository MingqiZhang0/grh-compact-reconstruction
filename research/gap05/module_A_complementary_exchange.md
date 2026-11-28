# GAP-5 Module A — Complementary-Rank Theta Exchange (`exchange_theorem`)

**Status:** Reconstructed from Frozen Compact Source (`72fead102f663d5c7a407964a13dc0cf9d977207`)  
**Principal Sources:** `New/Exchange/ExchangeTheorem.lean`, `New/Exchange/EqualRankValue.lean`, `New/Exchange/RealPair.lean`, `New/Exchange/LowRankIdentity.lean`, `New/Exchange/DeterminantVectors.lean`, `New/Exchange/ExchangeDifference.lean`, `New/Exchange/NonnegativeVanishing.lean`, `New/Exchange/StandardCoefficients.lean`, `New/Exchange/StableSpaces.lean`, `New/Exchange/PartnersMatch.lean`, `New/Exchange/BlockPartners.lean`, `Lib/SiegelWeil/Tower/LargeSideConstantTerm.lean`.

---

## A0. External Proof Reuse Assessment

None of the four external reconstruction projects (José Brox `GRH_distillation`, Jimmie Adriazola `RH-Alpoge-Reconstruction`, Michael Rubinstein, `rh-lean-roadmap`) supply a general complementary-rank ramified twisted theta-exchange theorem matching `exchange_theorem`. Classical Siegel–Weil (Kudla–Rallis, Gan–Qiu–Takeda 2014) and low-rank character matchings (Snitz 2003; Erez 2024) cover trivial characters or special low-rank orthogonal pairs, whereas the present theorem requires arbitrary even-rank complementary unitary dual pairs $(W, V)$ and $(W, V')$ with ramified tame characters $\nu$ of weight $\mu$, explicit matching Schwartz–Bruhat partners $(\Phi, \Psi)$, and exact $L$-value modulus scaling $|c|^2 = C\,\mathrm{lValueProd}(\mathfrak{m}.\mathrm{places}, \nu, e)$. We therefore reconstruct the complete proof directly from the frozen `grh-compact/src/` source.

---

## A1. Exact Exchange Setting (`ExchangeTheorem.lean:16–21`)

Let $E/E^+$ be a CM field equipped with a CM type and Weil datum `[WeilData E]` (providing the fixed unitary Hecke character $\upsilon = \mathrm{upsilonU1}$, the scaling idele `scaleIdele E`, and the additive character `stdAddChar E`). Let $W, V, V'$ be Hermitian spaces over $E$ with index sets $n, a, b$ and real sign vectors $s, t, t'$, satisfying:
1. **Complementary rank bijection:** $\sigma : b \oplus a \simeq n$, so $\operatorname{rk} W = \operatorname{rk} V + \operatorname{rk} V'$;
2. **Rank difference:** $\operatorname{rk} V = \operatorname{rk} V' + 2e$ for some $e \in \mathbb{N}$ (hence $\operatorname{rk} W = 2\operatorname{rk} V' + 2e$ is even);
3. **Negative-sign additivity:** $q_W = q_V + q_{V'}$, where $q_W := \mathrm{negCount}(s)$, $q_V := \mathrm{negCount}(t)$, $q_{V'} := \mathrm{negCount}(t')$;
4. **Range and weight inequalities:**
   $$2 q_W + 2 \le \operatorname{rk} W \le 2\mu_v + 2 q_W \qquad \forall v \mid \infty,$$
   where $\mu : \mathrm{InfinitePlace}\,E \to \mathbb{Z}$. (Setting $k := \operatorname{rk} W / 2 - q_W$, we have $k \ge 1$, $\operatorname{rk} W = 2k + 2q_W$, and $\mu_v \ge k$ for all $v$.)

For a finite-place modulus $\mathfrak{m}$ (disjoint from its conjugate $\mathfrak{m}^*$), a unitary automorphic character $\nu$ of $U(1)(\mathbb{A}_{E^+})$, and a multiplicative character $\chi : (\mathcal{O}_E/\mathfrak{m})^\times \to \mathbb{C}^\times$, the predicate `IsTameFor 𝔪 ν μ χ` asserts that $\nu$ has weight $\mu$, is unramified away from $\mathfrak{m}.\mathrm{places} \cup (\mathfrak{m}.\mathrm{places})^*$, and its tame restriction at $\mathfrak{m}$ is given by $\chi$. The **rank twist** is
$$\gamma := \mathrm{rankTwist}(\nu^{-1}, n) = \nu^{-1} \upsilon^{\lfloor \operatorname{rk} W / 2 \rfloor}.$$
For finite functions $\Phi : M_{a \times n}(R_\mathfrak{m}) \to \mathbb{C}$ and $\Psi : M_{n \times b}(R_\mathfrak{m}) \to \mathbb{C}$ (where $R_\mathfrak{m} = \mathfrak{m}.\mathrm{ResRing}$), the **partner relation** `IsPartner ⊤ σ χ Φ Ψ` means that $\Phi$ (resp. $\Psi$) is supported on matrices with right (resp. left) inverses over $R_\mathfrak{m}$ and, for every $g \in \mathrm{GL}_n(R_\mathfrak{m})$,
$$\Phi\bigl(\mathrm{invLastRows}_\sigma(g)\bigr) = \chi(\det g)\,\Psi\bigl(\mathrm{firstCols}_\sigma(g)\bigr).$$
For a rapid real Fock datum $v$ (`IsRapidDatum v`, i.e., all weighted norms finite) on $(V', W)$, `modDatum W V 𝔪 Φ x` combines the real datum $x$ with the Schwartz–Bruhat lift of $\Phi$ modulo $\mathfrak{m}$. The two theta integrals are:
- **Large side:** $\mathrm{thetaIntegral}\,W\,V\,\gamma\,1\,(\mathrm{modDatum}\,W\,V\,\mathfrak{m}\,\Phi\,x)(g) = \int_{[U(V)]} \mathrm{pairTheta}\,W\,V\,\gamma\,1\,(\dots)(g, h)\,dh$,
- **Small side:** $\int_{[U(V')]} \mathrm{pairTheta}\,V'\,W\,\gamma\,\gamma\,(\mathrm{modDatum}\,V'\,W\,\mathfrak{m}\,\Psi\,v)(h, g)\,dh$.

Define the Hecke $L$-value product (`LargeSideConstantTerm.lean:24–29`):
$$\mathrm{lValueProd}(S, \nu, e) := \left(\prod_{w \in S} N w\right)^{e^2} \prod_{z=1}^{e} |L^S(z, \nu)|^2, \qquad \mathrm{lValueProdInt}(\mathfrak{c}, e) := \frac{\mathrm{lValueProd}(\mathfrak{c}.S, \mathfrak{c}.\nu, e_+)}{\mathrm{lValueProd}(\mathfrak{c}.S, \mathfrak{c}.\nu, (-e)_+)}.$$
Since $\mu_v \ge k \ge 1$, the weight of $\nu$ is strictly positive, so $L^S(z, \nu) \neq 0$ for all $z \ge 1$ (`lValueProdInt_pos`).

**Theorem A.1 (`exchange_theorem`, `ExchangeTheorem.lean:16–46`).**  
*Under the hypotheses above, for every rapid real datum $v$ on $(V', W)$, there exist a constant $C \in \mathbb{R}$ and a rapid real datum $x$ on $(W, V)$ (both independent of $\mathfrak{m}, \nu, \chi$) such that for every $(\mathfrak{m}, \nu, \chi)$ satisfying `IsTameFor 𝔪 ν μ χ`, there exists $c \in \mathbb{C}^\times$ with*
$$|c|^2 = C \cdot \mathrm{lValueProd}(\mathfrak{m}.\mathrm{places}, \nu, e)$$
*such that for all partner pairs $(\Phi, \Psi)$ satisfying `IsPartner ⊤ σ χ Φ Ψ` and all $g \in U(W)(\mathbb{A}_{E^+})$,*
$$\mathrm{thetaIntegral}\,W\,V\,\gamma\,1\,(\mathrm{modDatum}\,W\,V\,\mathfrak{m}\,\Phi\,x)(g) = c \int_{[U(V')]} \mathrm{pairTheta}\,V'\,W\,\gamma\,\gamma\,(\mathrm{modDatum}\,V'\,W\,\mathfrak{m}\,\Psi\,v)(h, g)\,dh.$$

---

## A2. Initial Exchange Identity at the Top of the Tower (`LowRankIdentity.lean`, `RealPair.lean`)

We work over the semilocal field $F = \mathrm{LocProd}(\mathfrak{c}.S)$ attached to a `SplitTameChar E μ` object $\mathfrak{c}$, with ring of integers $O$, tame character $\mathfrak{c}.\chi$, and standard row/column data `stdRowDatum σ 𝔠.χ z`, `stdColDatum 𝔠.χ z` (supported on integral matrices $y$ with $\det(y z)$ a unit, weighted by $\chi^{-1}(\det(y z))$).

### A2.1. Equivariant Difference and Unimodular Vanishing (`ExchangeDifference.lean`, `StandardCoefficients.lean`, `NonnegativeVanishing.lean`, `StableSpaces.lean`)
1. **Linear factorization over matched pairs (`BlockPartners.lean:70–89`, `PartnersMatch.lean:14–26`, `ExchangeDifference.lean:26–60`):**
   For any locally constant partner pair $(\Phi, \Psi)$ over $O$, `IsPartner.mem_matchingPairs` places $(\Phi, \Psi)$ in the $\mathrm{GL}_n(F)$-stable space `matchingPairs χ σ`, where $\Phi^\vee(\mathrm{invLastRows}_\sigma k) = \chi(\det k)\Psi^\vee(\mathrm{firstCols}_\sigma k)$ for the $\chi(\det)$-averaged `localSection`. Any $\mathrm{GL}_a(F)$-equivariant functional $\Lambda(\Phi)$ (in particular, `thetaLarge W V 𝔠 v Φ`) factors uniquely through $\Psi$ via `matchingPairs.exists_linear_factor`. Subtracting $c \cdot \mathrm{thetaSmall}\,W\,V'\,\mathfrak{c}\,v'\,\Psi$ produces a linear map $\mathcal{D}$ on a $\mathrm{GL}_n(F)$-stable subspace $M \subseteq \mathrm{schwartzBruhat}$ satisfying `IsEquivariantLift` (`exists_isEquivariantLift`), with $\mathcal{D}(\Psi) = \mathrm{thetaLarge}(\Phi) - c\,\mathrm{thetaSmall}(\Psi)$.
2. **Unimodular Fourier-coefficient criterion (`StableSpaces.lean:29–88`, `StandardCoefficients.lean:18–78`):**
   Let $D : X \to W_1$ be an adapted splitting along $b$ hyperbolic planes and $D_1 : W_1 \to W$ along one line. Using the integral frame `adaptedFrame 𝔠.readsAt D` with blocks $(L, K, I; L', K', I')$, `partner_mem_of_unimodular_vanishing` proves (via matrix Gauss sums `matrix_gauss_sum` over the residue ring of $O$) that to show $\mathcal{D}(\mathrm{stdColDatum}\,\mathfrak{c}.\chi\,z) = 0$ for all integral $z$, it suffices to show that for the frame datum $\Psi_0 = \mathrm{stdColDatum}\,\mathfrak{c}.\chi\,L'$, the parabolic center Fourier coefficients $D.\mathrm{centreCoeff}(j T, \mathcal{D}(\Psi_0))(n(c, z) m(q, g))$ vanish for all unimodular $T$.
   - `IsEquivariantLift.apply_stdColDatum_eq_zero` (`StandardCoefficients.lean:18–78`) reduces this via weak approximation, Freitag's shear invariance (`freitag`, `shear_invariant`), and $\widehat{\mathcal{O}}$-orthonormalization (`exists_orthonormal_Ô`) to just two cases:
     (i) $T = J_{V'}$ at unimodular lattices $q = \mathrm{scaleIdele}\,E \cdot V'.x \cdot Y$ with $Y_f k \in U(1)$;
     (ii) invertible $T$ not represented by the real signature $t'$ of $V'$.
3. **Vanishing of non-negative-definite coefficients (`NonnegativeVanishing.lean:21–103`):**
   In case (ii), when $t' = -1$, $s_i = 1$, and $\mu_\tau < \mathrm{negCount}(-t)$, `centreCoeff_eq_zero_of_not_negative` shows that the $j T$-Fourier coefficient vanishes identically: the stabilizer $H = \mathrm{Stab}_{U(Y)}(x')$ contains a compact conjugate $C$ of $U(1)$ rotating a negative-definite line at an archimedean place $\tau$ where $T$ is not negative definite; integrating a circle weight $\eta^{M+1}$ against the holomorphic Fock coordinates forces every $C$-invariant functional on `PairFock` to vanish identically.
4. **Parabolic orbit terms and equal-rank constancy (`LowRankIdentity.lean:27–99`):**
   - `thetaTerm_stdDatum_spec` computes the orbit terms of `thetaIntegral` for a standard datum at $p = n(c, z)m(q, g)$: each term is an explicit additive-character and Levi factor times `vacuumFactor` times `thetaOnRealData` evaluated at the real slice `realSlice D V (k⁻¹ Y) v`.
   - `thetaOnRealData_boxProd_eq_mul` factors `thetaOnRealData` on a direct sum $V' \oplus W_1$ into `thetaOnRealData` on $V'$ times `pairTheta` on $(W_1, W_1)$.
   - `thetaLarge_eq_apply_one_of_even_rank` (`LowRankIdentity.lean:75–86`): for even-rank $X$ with an adapted isotropic line splitting $D_1$, `thetaLarge X X 𝔠 v (stdColDatum 𝔠.χ 1) g` is **independent of $g$** (constant in $g$), by applying `exists_constant_term_thetaLarge` and the uniqueness of constant automorphic functions with vanishing non-constant Fourier coefficients (`apply_eq_apply_one`). This justifies defining
     $$\mathrm{equalRankThetaRatio}(V, \mathfrak{c}, v) := \frac{|\mathrm{thetaLarge}\,V\,V\,\mathfrak{c}\,v\,(\mathrm{stdColDatum}\,\mathfrak{c}.\chi\,1)(1)|^2}{\mathrm{lValueProdInt}(\mathfrak{c}, \operatorname{rk} V / 2)}.$$

### A2.2. Period Criterion and Top-of-Tower Exchange (`LowRankIdentity.lean:111–205`, `RealPair.lean:19–132`)
- **Period criterion (`stdExchange_of_periods`, `LowRankIdentity.lean:111–205`):** Given adapted splittings $D : X \to W_1$ ($b$ planes) and $D_1 : W_1 \to W$ ($1$ plane) with $2 \mid \operatorname{rk} W_1$, rapid data $(v, v')$, and a function $l(\mathfrak{c})$ such that the $[U(W_1)]$-period of `thetaOnRealData` on $V' \oplus W_1$ at real slices of $v$ equals $\rho(h) l(\mathfrak{c})$ times the Levi factor times `thetaOnRealData` on $V'$ at real slices of $v'$ (with $\rho \ge 0$, $\rho \neq 0$ near $1$), together with either a real-support condition (slices of $v$ supported on forms represented by $t'$) or the sign condition of `centreCoeff_eq_zero_of_not_negative`, we obtain `StdExchange X (V' ⊕ W_1) V' μ σ' v v' (fun 𝔠 ↦ |l 𝔠|^2 / lValueProdInt 𝔠 (rk W_1 / 2))`. The proof matches the $T = J_{V'}$ center Fourier coefficients by unfolding along the stabilizer $U(W_1)(\Gamma)$ (`centreCoeff_eq_integral_stabilizer`, `exists_integral_stages_eq_mul`) and applying `apply_stdColDatum_eq_zero`.
- **Top-of-tower construction (`exists_stdExchange_top`, `RealPair.lean:59–132`):**
  1. `exists_contDiff_witt` (`RealPair.lean:40–54`): smooth local Witt theorem via the implicit function theorem on $\exp(\mathfrak{u}(J))$, producing $k(y) \in U(J)$ smoothly in $y$ near $x_0 = \binom{I_b}{0}$ with $k(y) x_0 c = y$.
  2. `exists_rapid_with_realSlice` (`RealPair.lean:19–35`): given a nonnegative smooth bump $\tau \not\equiv 0$ and rapid $v$, constructs $\kappa \in \mathbb{C}^\times$ and rapid $\Lambda$ whose $D$-slices are $\tau(x)\kappa \cdot \mathrm{realWeil}(1, v)$ and whose opposite $D^{\mathrm{symm}}$-slice at $0$ is $v$ (via `exists_section` and Fourier inversion of `symm_homSource_zeroTerm_eq_integral`).
  3. Applying these two lemmas constructs rapid data $(x, x')$ with `realSlice D.symm V' 0 x' = v` whose slices satisfy the period hypothesis of `stdExchange_of_periods` with $l(\mathfrak{c}) = \mathrm{thetaLarge}\,W_1\,W_1\,\mathfrak{c}\,v_1\,(\mathrm{stdColDatum}\,\mathfrak{c}.\chi\,1)(1)$ (using `thetaOnRealData_boxProd_eq_mul` and constancy `thetaLarge_eq_apply_one_of_even_rank`). Hence `StdExchange X (V' ⊕ W_1) V' μ σ' x x' (equalRankThetaRatio W_1 · v_1)`.

---

## A3. Descent by Removing Hyperbolic Planes (`EqualRankValue.lean:24–88`, `DeterminantVectors.lean`, `LargeSideConstantTerm.lean`)

### A3.1. Constant-Term Identity on the Large Side (`exists_constant_term_thetaLarge`, `LargeSideConstantTerm.lean:63–165`)
Let $A : W' \to W$ and $X : V' \to V$ be adapted 1-plane splittings with $2 \mid \operatorname{rk} W$. Following the Rallis (1984, Thm. I.1.1) / Wu (2013, Prop. 3.1) tower method adapted to ramified characters:
1. Unfold the line-radical constant term $\int \mathrm{thetaLarge}\,W'\,V'\,\mathfrak{c}\,v'\,(\mathrm{stdRowDatum}\,\sigma'\,\mathfrak{c}.\chi\,(s I'))(\mathrm{lineRadical}_A(q) \cdot A.\mathrm{levi}(u, g))\,dq$ (`exists_unfold_constant_term`). The trivial orbit vanishes because the standard row datum is supported on matrices whose $K$-block is primitive (forcing $K' (\cdot) K$ non-degenerate).
2. On the surviving isotropic orbit, the character $\nu$ and ramified finite data factor into a **global Tate integral** over $\mathbb{A}_E^\times$ with exponent $\tau(\beta, s) = d - \operatorname{rk} V + (\text{if }\beta\text{ then }s-1\text{ else }-s)$, where $e = \operatorname{rk} V - \operatorname{rk} W / 2$ determines the sign $\beta \in \{\mathrm{true}, \mathrm{false}\}$ and $z \ge 1$ so that $\tau(\beta, z+1) = 0$.
3. By Mellin analytic continuation on the strip (`mellin_analytic_on_strip`, `isHeckeOfType.tate_integral`) and the local Gauss-sum identity (`exists_lineTerm_localDatum`), evaluating at $s = z + 1$ yields the constant term as $\gamma \cdot \mathrm{thetaLarge}\,W\,V\,\mathfrak{c}\,(\int \mathrm{coneIntegrand}\,A\,X\,\mu\,\beta\,z\,v')\,(\mathrm{stdRowDatum}\,\sigma\,\mathfrak{c}.\chi\,s)\,g$ with $\gamma \neq 0$ and
   $$|\gamma|^2 \cdot \mathrm{lValueProdInt}(\mathfrak{c}, e) = C \cdot \mathrm{lValueProdInt}(\mathfrak{c}, e + 1),$$
   where $C = |c_1 \eta(\beta) l(\beta) |\mathrm{scaleIdele}\,E|^{z+1}|^2$ is completely independent of $\mathfrak{c}$.

### A3.2. Vanishing of Nonzero Rational Terms on the Small Side (`EqualRankValue.lean:58–82`)
Integrating `thetaSmall W' V' 𝔠 y (stdColDatum 𝔠.χ (s I'))` over the line radical of $A$:
- By `integral_thetaIntegral_lineRadical`, the integral expands as $\sum_{x \in E^b} \mathrm{constTermAt}(x)$.
- For every $x \neq 0$, `exists_splitting U (.of_ne_zero o)` embeds $x$ into a splitting $X$ of $U$; then `name_eq_zero_of_invariant` shows that the invariance of the finite datum under the unipotent shear along $x$ conflicts with the non-triviality/primitivity of `stdColDatum 𝔠.χ` on the $K$-block (`U.coordMatrix_mul_ne_zero`), forcing every $x \neq 0$ term to **vanish identically**.
- Only the $x = 0$ term (`constTermAt_zero`) survives, producing precisely `vacuumFactor (isAdapted_homSource A U)` times `thetaSmall W V 𝔠 (realSlice A U 0 y) (stdColDatum 𝔠.χ s)`.

### A3.3. Determinant-Vector Cone Integral Surjectivity (`DeterminantVectors.lean:59–144`)
Define `detVectors k m` as the set of rapid Fock vectors of the form
$$v(u) = c\,\mathrm{realVac}(u)\,\overline{\prod_w \det_+ (M_w)^{m_w} \det_- (M_w)^{m_w + 2k}}, \qquad M_w = \mathrm{posCoordMatrix}(s, t, F, u)_w.$$
- `PositivePart.exists_slice_eq` (`DeterminantVectors.lean:59–83`) proves that in the mixed model of an adapted splitting, for any polynomial vector $v$ in the positive coordinates, $(\mathrm{slice}_a\,v)(u) = v(U)$ where $U_+ = -L a + I u_+ - K a$.
- `surjOn_cone_integral_detVectors` (`DeterminantVectors.lean:88–144`): given $v \in \mathrm{detVectors}\,k\,m$ with matrix $F$, define the lifted matrix $G = -(\mathrm{scaleIdele}\,E)_\infty^{-1}(A.k A^*_{X.k} + A.l A^*_{X.l}) + A.i F X.i^*$ and the polynomial vector $R(x) \in \mathrm{detVectors}\,k\,m$ on $(W', V')$. Under `coneIntegrand A X (k + m) β z`, the principal minors factor cleanly as $\det_\pm(M'_w) = q_{2,w} \det_\pm(M_w)$, so $\mathrm{coneIntegrand}(R(d c), q) = e^{\varphi(q)} d \cdot v$ with $\int e^{\varphi(q)}\,dq \in (0, \infty)$. Normalizing by $(\int e^{\varphi(q)}\,dq)^{-1}$ gives a preimage of $v$ in `detVectors k m`.

The scalar here can be read explicitly from the cone model. In the adapted unitary frame at each real place the sliced positive-coordinate matrix is the conjugate by the frame matrix of $\operatorname{diag}(q_{2,w}I_2,M_w)$. Each sign block contains exactly one of the two added coordinates. The unitary frame determinants cancel in each principal minor, giving the stated factor $q_{2,w}$ in both sign blocks. Their exponents sum to $2(k+m_w)$, yielding $\operatorname{normSq}(q_{2,w})^{k+m_w}$. The sliced vacuum contributes the Gaussian $\exp(-\sum_w |q_{2,w}|^2)$. Thus the scalar is this Gaussian times the positive idele-absolute-value factor to exponent $z$ and the product of those norm powers. For a nonzero target vector, evaluate at one point where it is nonzero. Absolute integrability of the cone integrand for this polynomial Fock vector, with $z\ge1$, gives integrability of the scalar after dividing by that fixed value. The scalar is strictly positive on the cone domain, so its integral is positive. For a zero target use the zero vector. This identifies the actual preimage once the cone integrability input is supplied.

### A3.4. Multi-Plane Induction and Slice Compatibility (`EqualRankValue.lean:31–88`)
- **Slice composition (`slice_zero_comp`, `EqualRankValue.lean:35–39`):** For composable adapted splittings $A : W' \to W$ and $B : W \to V'$,
  $$\mathrm{realSlice}(A.\mathrm{comp}\,B, U, 0, y) = \mathrm{realSlice}(B, U, 0, \mathrm{realSlice}(A, U, 0, y)),$$
  proved by comparing `zeroTerm_integrated` on both sides using `zeroTerm_homSource_comp` and `slice_vac`.
- **Strong induction (`exists_stdExchange_removing_planes`, `EqualRankValue.lean:44–88`):**
  - Base case $|p| = 1$: combine A3.1 (`exists_constant_term_thetaLarge`), A3.2 (small-side radical integration leaving `vacuumFactor`), `thetaLarge_move` (matching $V_1$ to $V'$ up to a unit scalar $a$ of modulus $1$), and A3.3 (`surjOn_cone_integral_detVectors`). The scalar updates by $c \mapsto c \cdot \mathrm{vacuumFactor} \cdot a / \gamma$, and the constant $D$ updates by $D \mapsto D \cdot C / |\mathrm{vacuumFactor}|^2$, preserving `StdExchange` with the exact shifted `lValueProdInt`.
  - Inductive step $|p| = d + 2$: split off one plane via `exists_isBaseAdapted_stage`, apply the induction hypothesis twice with intermediate space $Y = \mathbb{H} \oplus V$, compose the two maps $g \circ f$, and apply `slice_zero_comp` and `slice_zero_congr`.

---

## A4. Equal-Rank Nonzero Constant (`exists_equalRankThetaRatio_value`, `EqualRankValue.lean:160–209`)

**Theorem A.2 (`exists_equalRankThetaRatio_value`).**  
*Let $W$ have rank $n = 2k + 2q_W$ and $\mu_v \ge k$ for all $v$. Then there exist a rapid datum $v$ and a nonzero real constant $C \neq 0$ such that for every `SplitTameChar E μ` $\mathfrak{c}$,*
$$\mathrm{equalRankThetaRatio}(\mathbb{H} \oplus W, \mathfrak{c}, v) = C.$$

*Proof.* Set $J := \mathrm{stdSpace}\,E\,(\mathrm{Fin}\,2k)$ (positive definite of rank $2k$) and $Z := \mathrm{stdSpace}\,E\,\mathrm{Empty}$ (rank $0$). By `exists_isBaseAdapted`, choose $X$ of signature $s$ with an adapted splitting $A : X \to J$ along $q_W$ planes, and let $Y := \mathbb{H} \oplus X$, with $P = \mathrm{removePlanes}(1, X) : Y \to X$ and $Q = P \circ A : Y \to J$. By the law of excluded middle, either:

1. **Contradiction branch (assume $\mathrm{equalRankThetaRatio}(Y, \mathfrak{c}, v) = 0$ for all $\mathfrak{c}$ and all rapid $v$):**
   Since $\mathrm{lValueProdInt}(\mathfrak{c}, \operatorname{rk} Y / 2) > 0$, this means $\mathrm{thetaLarge}\,Y\,Y\,\mathfrak{c}\,v\,(\mathrm{stdColDatum}\,\mathfrak{c}.\chi\,1)(1) = 0$ for all $\mathfrak{c}$ and rapid $v$.
   - Apply `exists_stdExchange_removing_planes` to the splitting $D_{\mathrm{tot}} : \mathbb{H} \oplus Y \to J$ (of $q_W + 2$ planes, with target $J^-$) to obtain a map $f$ that preserves `StdExchange` and is surjective on `detVectors k (μ - k)`.
   - Since `vacVector` lies in `detVectors k (μ - k)` (with $c = 1, F = 0$), choose $v \in \mathrm{detVectors}\,k\,(\mu - k)$ with $f(v) = \mathrm{vacVector}$.
   - On the top space, apply `stdExchange_of_periods` with $l = 0$ and $(v, 0)$: the period integral vanishes identically because `thetaLarge Y Y` vanishes identically on rapid data (via `thetaLarge_eq_apply_one_of_even_rank` and the assumption). Thus `StdExchange` holds at the top with $\ell = 0$.
   - Descending via $f$ yields `StdExchange J Z J.neg μ (sumEmpty) vacVector 0 0` (with $W = J$, large-side group $V = Z$ of rank $0$, and small-side group $U = J^-$). Evaluating at $z = 1$ forces $\mathrm{thetaLarge}\,J\,Z\,\mathfrak{c}\,\mathrm{vacVector}\,(\mathrm{stdRowDatum}\,\mathrm{sumEmpty}\,\mathfrak{c}.\chi\,1) = 0$ (since the small-side integral over $[U(J^-)]$ has datum $0$). However, for the $0$-dimensional space $Z$ and vacuum vector on definite $J$, $[U(Z)] = \{1\}$, and `vacElem_apply_eq_prod_lineTheta` together with `measureReal_univ_ne_zero` show that the theta integral at $1$ equals $\mathrm{vacElem}(0) \neq 0$ — contradiction!

2. **Positive branch (there exist $\mathfrak{c}_0$ and rapid $v_1$ with $\mathrm{equalRankThetaRatio}(Y, \mathfrak{c}_0, v_1) \neq 0$):**
   Apply `exchange_of_partners` (proved in A5 below using only A2–A3!) twice with the splitting $Q : Y \to J$ and fixed rapid datum $v_1$:
   - First for $(U = Z, V = J)$ with small-side datum `vacVector`, giving $(B, y, b(\mathfrak{c}))$ with
     $$B |b(\mathfrak{c})|^2 = \mathrm{lValueProdInt}(\mathfrak{c}, k) \cdot \mathrm{equalRankThetaRatio}(Y, \mathfrak{c}, v_1),$$
     and $\mathrm{thetaLarge}\,J\,J\,\mathfrak{c}\,y\,(\mathrm{stdColDatum}\,\mathfrak{c}.\chi\,1)(g) = b(\mathfrak{c}) \cdot \text{(vac on }Z\text{)} = b(\mathfrak{c})$.
   - Second for $(U = J, V = Z)$ with small-side datum $y$, giving $(C, x, c(\mathfrak{c}))$ with
     $$C |c(\mathfrak{c})|^2 = \mathrm{lValueProdInt}(\mathfrak{c}, -k) \cdot \mathrm{equalRankThetaRatio}(Y, \mathfrak{c}, v_1),$$
     and $\int_{[U(J)]} \mathrm{thetaIntegral}\,J\,Z\,\dots\,x(g)\,dg = c(\mathfrak{c}) \int_{[U(J)]} \int_{[U(J)]} \mathrm{pairTheta}\,J\,J\,\dots\,y(h, g)\,dh\,dg$.
   - Swapping the double integral by `integral_lift_eq_integral_descent` (since the constant function $1$ is automorphic and rapid on definite $J$), the right-hand side equals $c(\mathfrak{c}) b(\mathfrak{c}) \cdot (\text{vol } J)^2$, while the left-hand side equals $|\mathrm{integrated}(x, \mathrm{vacElem})(0)| \cdot (\text{vol } J)^2$ (independent of $\mathfrak{c}$!).
   - Multiplying the two modulus identities and using $\mathrm{lValueProdInt}(\mathfrak{c}, k) \cdot \mathrm{lValueProdInt}(\mathfrak{c}, -k) = 1$ yields
     $$\mathrm{equalRankThetaRatio}(Y, \mathfrak{c}, v_1)^2 = B \cdot C \cdot \bigl|\mathrm{integrated}(x, (J.\mathrm{hom}\,Z).\mathrm{vacElem})(0)\bigr|^2,$$
     whose right-hand side is **independent of $\mathfrak{c}$**! Since $\mathrm{equalRankThetaRatio} \ge 0$ and is nonzero at $\mathfrak{c}_0$, taking positive square roots shows $\mathrm{equalRankThetaRatio}(Y, \mathfrak{c}, v_1) = C_{\mathrm{const}} \neq 0$ for all $\mathfrak{c}$. Finally, `thetaLarge_move` identifies $Y = \mathbb{H} \oplus X$ with $\mathbb{H} \oplus W$ up to a unit of modulus $1$, preserving `equalRankThetaRatio`. $\square$

---

## A5. General Partner Exchange and Completion of `exchange_theorem` (`EqualRankValue.lean:97–142`, `ExchangeTheorem.lean:16–46`)

### A5.1. `exchange_of_partners` (`EqualRankValue.lean:97–142`)
Let $W$ have even rank $\operatorname{rk} W = \operatorname{rk} U + \operatorname{rk} V$, $A : \mathbb{H} \oplus X \to W$ be an adapted splitting with $|p| \ge 1$ planes, and $z, y$ be rapid data.
1. **Hermitian flip:** Let `flipSpace U` be the opposite Hermitian space of $U$ (with real coordinate map `flipCoords` preserving rapid decay `IsRapidDatum (f.realMap y)`).
2. **Lift and descend:** By `exists_rapid_with_realSlice`, lift `f.realMap y` across $A^{\mathrm{symm}}$ to a rapid datum $w$; apply `exists_stdExchange_top` at $\mathbb{H} \oplus X$ with $z$ and $w$, then descend by `exists_stdExchange_removing_planes` along $A$ (using `slice_zero_comp`) to get `StdExchange W V (flipSpace U) μ σ v (f.realMap y) (equalRankThetaRatio (ℍ ⊕ X) · z)` with constant $C$ and scalars $c(\mathfrak{c})$.
3. **Passage from standard data to arbitrary partners:** For each $\mathfrak{c}$, `exists_isEquivariantLift` forms the $\mathrm{GL}_n(F)$-equivariant difference $\mathcal{D}(\Psi) = \mathrm{thetaLarge}(\Phi) - c(\mathfrak{c})\,\mathrm{thetaSmall}(\Psi)$. Because `StdExchange` already forces $\mathcal{D}(\mathrm{stdColDatum}\,\mathfrak{c}.\chi\,s) = 0$ for all integral $s$, choosing a primitive first-column matrix $s$ with right inverse and applying `partner_mem_of_stdColDatum` (`StableSpaces.lean:29–51`) shows that $\ker \mathcal{D}$ contains **every** locally constant $\Psi$ having a partner $\Phi$.
4. **Unflipping:** By `exists_pairTheta_flip`, transforming back from `flipSpace U` to $U$ multiplies the scalar $c(\mathfrak{c})$ by $\mathfrak{c}.\chi(t)^{\operatorname{rk} U} \cdot d$, where $t = \mathrm{normNegOne}$ is a unit and $|d| = 1$, leaving $|c(\mathfrak{c})|^2$ unchanged.

### A5.2. Proof of `exchange_theorem` (`ExchangeTheorem.lean:16–46`)
1. Set $k = \operatorname{rk} W / 2 - q_W \ge 1$. Apply Theorem A.2 (`exists_equalRankThetaRatio_value W μ k`) to obtain a rapid datum $r_0$ and $C_0 \neq 0$ such that $\mathrm{equalRankThetaRatio}(\mathbb{H} \oplus W, \mathfrak{c}, r_0) = C_0$ for all $\mathfrak{c}$.
2. Apply `exchange_of_partners` to $U = V'$, $X = W$, $A = \mathrm{removePlanes}(1, W)$, $V = V$, $z = r_0$, $y = v$ to obtain $(C, x)$ with $x$ rapid.
3. For any $(\mathfrak{m}, \nu, \chi)$ with `IsTameFor 𝔪 ν μ χ`, package $(\nu, \psi, \mathfrak{m}.\mathrm{places})$ into a `SplitTameChar E μ` object $\mathfrak{c}$. By `exchange_of_partners`, there exists $c \in \mathbb{C}$ with
   $$C |c|^2 = \mathrm{lValueProdInt}(\mathfrak{c}, \operatorname{rk} V - \operatorname{rk} W / 2) \cdot C_0 = C_0 \cdot \mathrm{lValueProd}(\mathfrak{m}.\mathrm{places}, \nu, e)$$
   (since $\operatorname{rk} V - \operatorname{rk} W / 2 = e \ge 0$). Since $C_0 \neq 0$ and $\mathrm{lValueProd} > 0$, we have $C \neq 0$ and $c \neq 0$, giving $|c|^2 = (C_0 / C)\,\mathrm{lValueProd}(\mathfrak{m}.\mathrm{places}, \nu, e)$.
4. **Finite reduction lift (`ExchangeTheorem.lean:31–45`):** Using the semilocal evaluation map $\mathrm{evalPlaces}(\mathfrak{c}.S)$ and its right inverse $\rho$, lift the quotient map $\mathfrak{m}.\mathrm{reduction} : \widehat{\mathcal{O}}_E \twoheadrightarrow R_\mathfrak{m}$ to a surjective ring homomorphism $\pi : O \twoheadrightarrow R_\mathfrak{m}$ satisfying $\mathrm{modulusResidue}(\pi u) = \mathrm{residueAt}(u)$. This identifies $\mathfrak{m}.\mathrm{liftFn}(\Phi \circ \mathrm{vecToMat})$ with the pullback of $\Phi$ along $\pi$, maps `IsPartner ⊤ σ χ Φ Ψ` to `IsPartner O σ 𝔠.χ`, and preserves local constancy of $\Psi$. Applying the identity from Step 2 yields `exchange_theorem` verbatim. $\square$
