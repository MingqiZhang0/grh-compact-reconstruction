# GAP-5 Modules D, E, and F — Auxiliary Lifts, Common Hecke Operators, Chain Gram Determinant, and Global Volume Factorization

**Status:** Reconstructed from Frozen Compact Source (`72fead102f663d5c7a407964a13dc0cf9d977207`)  
**Principal Sources:** `New/Exchange/CharacterLiftNorm.lean`, `New/Trace/GoodFormTransfer.lean`, `New/Exchange/TriangleNorms.lean`, `New/Exchange/ChainNorms.lean`, `New/Rows/RowVolume.lean`.

---

## Module D — Auxiliary Lifts and Common Hecke Operators

### D1. Auxiliary-Lift Inner Product (`auxLift_injective_and_hasSum_inner`, `CharacterLiftNorm.lean:36–133`)

Fix $j \in D.\mathrm{LiftIndex}$ ($1 \le j \le m$) and a tame twist $\vartheta : D.\mathrm{TameChar}$. Let $O := D.\mathrm{auxPair}\,\vartheta\,j$ be the auxiliary dual pair between $W_j = D.\mathrm{spaceW}\,j$ (rank $r$) and the definite space $V_j = \mathrm{stdSpace}(D.Y\,1)$ (rank $r + t = 6r > 2r$, strictly inside Weil's convergent range).
1. **Identification with `formLift` (`AuxPair.adjoint_theta_eq_formLift`, `CharacterLiftNorm.lean:36–44`):** Using `Data.inner_auxLift` ($\langle \mathrm{auxLift}\,\vartheta\,j\,y, \Xi\rangle = \langle y, O.\theta(\Xi)\rangle_{W_j}$), `LevelForm.inner_eq_petersson`, and `IsArrow.inner_formLift_adjoint`, the algebraic modular form `D.auxLift ϑ j y` equals `(stdSpace ..).toAlgForm` of `formLift` with datum `O.fockDatum (highestVector)`.
2. **Reduction to finite level indicator (`AuxPair.lift_auxDatum_eq_lift_modDatum`, `CharacterLiftNorm.lean:49–56`):** Because $y \in D.\mathrm{principalForms}(W_j)$ is right-invariant under `D.chosenLevel`, the theta lift with `O.auxDatum` equals the theta lift with `modDatum` of finite function $F := \gamma \cdot O.\mathrm{levelIndicator}$, where $\gamma := \prod_{w \in Q(\vartheta)} |\mathrm{GL}_r(k_w)| = |\mathrm{TwistGL}\,r|$.
3. **Support and $L^2$-norm of $F$ (`AuxPair.levelIndicator_support_and_normSq`, `CharacterLiftNorm.lean:62–75`):** By CRT across $M$ and $Q(\vartheta)$, every $y \in \operatorname{supp}(F)$ satisfies $(\mathrm{inclMatrix}\,O.\mathrm{incl})^T y = I_r$, and
   $$\|F\|_2^2 = \gamma^2 \left(\prod_{w \in Q(\vartheta)} N w\right)^{t r}.$$
4. **Rallis inner product and injectivity (`Data.auxLift_injective_and_hasSum_inner`, `CharacterLiftNorm.lean:113–133`):**
   Apply `rallis_inner_product_euler` (Module C2.1) with `isSharp_modDatum` for $F$. Converting from Petersson inner product on $V_j$ to the `LevelForm` inner product via `LevelForm.inner_eq_petersson` introduces the factor $[K_0 : O.\mathrm{levelGroup}] \cdot |\mathrm{WeylIndex}(D.Y\,1, O.\kappa)|$. Setting
   $$A_j := C_{\mathrm{Rallis}, j} \cdot |\mathrm{WeylIndex}(D.Y\,1, (D.\mathrm{auxPair}\,1\,j).\kappa)| \neq 0,$$
   $$\delta_j(\vartheta) := (D.\mathrm{auxPair}\,\vartheta\,j).\mathrm{gramFactor} = \frac{[K_0 : O.\mathrm{levelGroup}] \cdot \gamma^2 \cdot \left(\prod_{w \in Q(\vartheta)} N w\right)^{tr}}{|\mathrm{GL}_r(R_{\mathfrak{m}(\vartheta, 1)})|},$$
   and `D.rallisTerm ϑ j W_j x y γ` $:= \mathrm{cosetTerm}(r+t, O.b, \mathfrak{m}(\vartheta, 1).\mathrm{places}.\mathrm{conjClosure}^c, x, y, \gamma) / |M_{(r+t) \times r}(R_{\mathfrak{m}(\vartheta, 1)})|$, we obtain:
   - `D.auxLift ϑ j` is **injective** on `D.principalForms (D.spaceW j)` (hence its restriction `D.goodLift ϑ j` to `D.goodForms (D.spaceW j)` is injective), and
   - for all $x, y \in D.\mathrm{principalForms}(W_j)$,
     $$\sum_\gamma A_j \cdot \delta_j(\vartheta) \cdot D.\mathrm{rallisTerm}(\vartheta, j, W_j, x, y, \gamma) = \langle D.\mathrm{auxLift}\,\vartheta\,j\,x,\; D.\mathrm{auxLift}\,\vartheta\,j\,y\rangle.$$

### D2. Common Hecke Operator (`Data.exists_common_hecke_rallis`, `GoodFormTransfer.lean:27–48`)

**Proposition D.1 (`Data.exists_common_hecke_rallis`).**  
*Let $V, V'$ be Hermitian spaces of rank $r$ with `[HasGap D.h]` (so `principalForms V` and `principalForms V'` are finite-dimensional; **no `HasRigidLabels` hypothesis is needed**). Suppose for constants $a, a' \in \mathbb{C}$ and sesquilinear forms $B, B'$,*
$$\sum_\gamma a \cdot D.\mathrm{rallisTerm}(\vartheta, j, V, z, y, \gamma) = B(z, y), \qquad \sum_\gamma a' \cdot D.\mathrm{rallisTerm}(\vartheta, j, V', z', y', \gamma) = B'(z', y')$$
*for all $z, y \in D.\mathrm{principalForms}(V)$ and $z', y' \in D.\mathrm{principalForms}(V')$. Then there exists a **single** $p \in D.\mathrm{heckeAlgebra}$ such that*
$$B(z, y) = a \langle z, p_V y\rangle \quad \text{and} \quad B'(z', y') = a' \langle z', p_{V'} y'\rangle$$
*simultaneously on both $V$ and $V'$.*

*Proof.*
1. **Closed finite-dimensional image:** Let $\Phi_{V, V'} : D.\mathrm{heckeAlgebra} \to \mathrm{Sesq}(D.\mathrm{principalForms}\,V) \times \mathrm{Sesq}(D.\mathrm{principalForms}\,V')$ be the $\mathbb{C}$-linear map $p \mapsto \bigl((z, y) \mapsto a \langle z, p_V y\rangle,\; (z', y') \mapsto a' \langle z', p_{V'} y'\rangle\bigr)$. Because both form spaces are finite-dimensional, $\operatorname{im}(\Phi_{V, V'})$ is a finite-dimensional subspace, hence **closed** (`closed_of_finiteDimensional`).
2. **Termwise finite Hecke operators:** Fix a coset index $i$ with representative $r := \mathrm{cosetRep}\,i \in G_f$, supported off $\mathfrak{m}(\vartheta, 1).\mathrm{places}.\mathrm{conjClosure}$ (in particular, trivial at all chosen places above $g_0 g_1$). Set $H := (K_{\mathrm{chosen}} \cap r K_{\mathrm{chosen}} r^{-1}) \le K_{\mathrm{chosen}}$. Since $K_{\mathrm{chosen}}$ is compact and open, $[K_{\mathrm{chosen}} : H] < \infty$. Define the finite Hecke element
   $$p_i := \frac{\mathrm{vacuumCoeff}(r+t, O.b, r)}{|M_{(r+t) \times r}(R_{\mathfrak{m}(\vartheta, 1)})| \cdot [K_{\mathrm{chosen}} : H]} \sum_{q \in K_{\mathrm{chosen}}/H} [q r q^{-1}] \in D.\mathrm{heckeAlgebra}.$$
   - Each $q r q^{-1}$ is trivial at all chosen places above $g_0 g_1$ (since $q \in K_{\mathrm{chosen}}$ and $r$ is trivial at all places above $g_0 g_1$), and averaging over $q \in K_{\mathrm{chosen}}/H$ preserves `D.principalForms` on **every** space $V$ (`sum_out_mul`).
   - For any $z, y \in D.\mathrm{principalForms}(V)$, right $K_{\mathrm{chosen}}$-invariance of $z$ and $y$ and unitarity of `formRep` give $\langle z, R(q r q^{-1}) y\rangle = \langle R(q^{-1}) z, R(r) R(q^{-1}) y\rangle = \langle z, R(r) y\rangle$ for every $q$. Hence $\Phi_{V, V'}(p_i)$ equals the exact pair of $i$-th Rallis terms $\bigl(a \cdot \mathrm{rallisTerm}_V(i),\; a' \cdot \mathrm{rallisTerm}_{V'}(i)\bigr)$.
3. **Passage to the limit:** Since $\sum_i \Phi_{V, V'}(p_i) = (B, B')$ converges in the product topology and $\operatorname{im}(\Phi_{V, V'})$ is closed, $(B, B') \in \operatorname{im}(\Phi_{V, V'})$ (`tsum_mem`), yielding a single $p \in D.\mathrm{heckeAlgebra}$ representing both $B$ and $B'$. $\square$

*Scope check against validated trace transfer (`research/trace_transfer/good_form_trace_transfer.md`, §3.2):* Every $p \in D.\mathrm{heckeAlgebra}$ constructed here is represented by a finite linear combination of elements $h_t \in G(\mathbb{A}_{E^+, f})$ trivial at all chosen places above $g_0 g_1$ and preserving `principalForms` on every $V$. This matches the exact hypothesis of `Data.trace_heckeOnGood_eq` and `Data.det_heckeOnGood_eq` established in `good_form_trace_transfer.md` via Brox (`cb86f1ca`) + Harris–Labesse (2004).

---

## Module E — Weighted Chain Gram Determinant (`IsTriangle.inner_weightedChain_eq`, `TriangleNorms.lean:54–66`)

**Theorem E.1 (`IsTriangle.inner_weightedChain_eq`).**  
*In a triangle `IsTriangle m w M a d j G` with $G$ true, let $s : U \to V$ be a map from a $\mathbb{C}$-vector space $U$, and suppose for each $i < m$ we have $S(t, i) \in \mathrm{End}_\mathbb{C}(U)$ satisfying*
$$w(t, 0)\,\langle a_{i, 0}(j_i x),\; a_{i, 0}(j_i(s y))\rangle = \langle x,\; s(S(t, i) y)\rangle \qquad \forall x \in V,\; y \in U.$$
*Then for every $i + n = m$, there exists $\kappa : I \to \mathbb{C}$ satisfying $M(n^2, \kappa)$ such that for every $t \in I$ there exists $T_t \in \mathrm{End}_\mathbb{C}(U)$ with*
$$\det(T_t) = \prod_{k = i}^{m-1} \det\bigl(S(t, k)\bigr)$$
*and, for all $x \in V$ and $y \in U$,*
$$\bigl\langle \mathrm{weightedChain}(w, a, t, i, n)(j_i x),\; \mathrm{weightedChain}(w, a, t, i, n)(j_i(s y))\bigr\rangle = \kappa(t) \frac{w(t, 0)\,w(t, 1)^n}{w(t, n)} \langle x,\; s(T_t y)\rangle.$$

*Proof.* Induction on $n$ (with $i + n = m$).
- **Base case $n = 0$ ($i = m$):** Take $\kappa = 1$ (satisfying $M(0, 1)$ by `cost_one`) and $T_t = \mathrm{id}_U$ ($\det T_t = 1$); since $j_m$ is an isometry, the identity is tautological.
- **Inductive step $n \to n + 1$ ($i + n + 1 = m$):**
  1. By the induction hypothesis at $(i+1, n)$, we obtain $\kappa_n$ with $M(n^2, \kappa_n)$ and $T_{n, t} \in \mathrm{End}_\mathbb{C}(U)$ with $\det(T_{n, t}) = \prod_{k=i+1}^{m-1} \det(S(t, k))$.
  2. By Lemma C.1 (`weightedChain_descent i n`, using $G$), we obtain $\beta, \kappa_{\mathrm{adj}}$ with $M(n, \kappa_{\mathrm{adj}} \beta)$. Set $\kappa_{n+1} := (\kappa_{\mathrm{adj}} \beta) \cdot \kappa_n$; by `cost_mul` and $n + n^2 \le (n+1)^2$, $M((n+1)^2, \kappa_{n+1})$.
  3. Set $T_{n+1, t} := S(t, i) \circ T_{n, t}$ (no commutativity required!). By multiplicativity of determinant, $\det(T_{n+1, t}) = \det(S(t, i)) \prod_{k=i+1}^{m-1} \det(S(t, k)) = \prod_{k=i}^{m-1} \det(S(t, k))$.
  4. For $x \in V, y \in U$, let $z_t(x) \in V$ be the element from `length_one` with $j_{i+1}(z_t(x)) = d_{i, 0}(a_{i, 0}(j_i x))$. Using `weightedChain_descent` (noting that the inner product is conjugate-linear in the first slot, so pulling out $w_0 w_1 \overline{\beta} / w_{n+1}$ from the first slot conjugates $\overline{\beta}$ to $\beta$):
     $$\begin{aligned}
     \langle u_{i, n+1}(j_i x),\; u_{i, n+1}(j_i(s y))\rangle
     &= w_n \langle u_{i, n+1}(j_i x),\; a_{i, n}(u_{i, n}(j_i(s y)))\rangle \\
     &= w_n\,\kappa_{\mathrm{adj}}(t)\,\langle d_{i, n}(u_{i, n+1}(j_i x)),\; u_{i+1, n}(j_{i+1}(s y))\rangle \\
     &= w_n\,\kappa_{\mathrm{adj}}(t)\,\frac{w_0 w_1 \beta(t)}{w_{n+1}} \langle u_{i+1, n}(j_{i+1}(z_t(x))),\; u_{i+1, n}(j_{i+1}(s y))\rangle \\
     &= w_n\,\kappa_{\mathrm{adj}}(t)\,\frac{w_0 w_1 \beta(t)}{w_{n+1}} \cdot \kappa_n(t)\,\frac{w_0 w_1^n}{w_n} \langle z_t(x),\; s(T_{n, t} y)\rangle \\
     &= \kappa_{n+1}(t)\,\frac{w_0 w_1^{n+1}}{w_{n+1}} \cdot w_0 \langle j_{i+1}(z_t(x)),\; j_{i+1}(s(T_{n, t} y))\rangle \\
     &= \kappa_{n+1}(t)\,\frac{w_0 w_1^{n+1}}{w_{n+1}} \cdot w_0 \langle a_{i, 0}(j_i x),\; a_{i, 0}(j_i(s(T_{n, t} y)))\rangle \\
     &= \kappa_{n+1}(t)\,\frac{w_0 w_1^{n+1}}{w_{n+1}} \langle x,\; s(S(t, i)(T_{n, t} y))\rangle.
     \end{aligned}$$
     (Note: in the rare case $\beta(t) = 0$, both sides vanish automatically because `eq_zero_of_weightedChain` or `weightedChain_descent` gives $u_{i+1, n}(j_{i+1}(z_t(x))) = 0 \implies z_t(x) = 0 \implies x = 0$.) $\square$

---

## Module F — Global Volume Factorization (`Data.volume_iota_eq_prod_liftVolume`, `RowVolume.lean:15–58`, `ChainNorms.lean:19–48`)

### F1. Exact Volume Definitions and Level-Index Factorization
1. **Exact definitions (`RowVolume.lean:23–30`):**
   - Single-step lift volume (twist power $\vartheta^j$ already incorporated!):
     $$\mathrm{liftVolume}(\vartheta, j) := \bigl(\mathrm{normDet}(D.\mathrm{goodLift}(\vartheta^j, j))\bigr)^2 = \det\bigl(D.\mathrm{goodLift}(\vartheta^j, j)^* D.\mathrm{goodLift}(\vartheta^j, j)\bigr).$$
   - Chain volume on `rows` ($d_R = \dim_\mathbb{C}(D.\mathrm{rows})$):
     $$\mathfrak{z}(\vartheta) := \bigl(\mathrm{normDet}(D.\Theta\,\vartheta)\bigr)^2 = \det\bigl((D.\Theta\,\vartheta)^* (D.\Theta\,\vartheta)\bigr), \qquad D.\Theta\,\vartheta = D.\mathrm{iotaAtLevel}\,\vartheta \circ D.\mathrm{rows}.\mathrm{subtype}.$$
   - Note: `normDet(u)` is the positive square root of the Gram determinant $\det(u^* u)$ in any orthonormal basis, so `normDet(u)^2` is the exact Gram determinant / squared covolume; no additional square is introduced.
2. **Level-index formula (`stdLevelIndex_lastResLevel_eq`, `ChainNorms.lean:19–37`):**
   Using the parabolic subgroup cardinality formula `card_parabolic_blockNumber` at every twist place $w \in Q(\vartheta)$ and separating the untwisted chosen-place factor at $\vartheta = 1$, there exist a constant $C_{\mathrm{lvl}} \neq 0$ and an integer $l = (k_1 - tr)m - k_m \in \mathbb{Z}$ (both independent of $\vartheta$) such that for every $m$-fold twist $\vartheta$,
   $$[K_0 : J_m(\vartheta)] = C_{\mathrm{lvl}} \cdot |R_{\mathfrak{m}(\vartheta, 0)}|^l \cdot \delta_1(\vartheta)^m \cdot \frac{w_m(\vartheta)}{w_0(\vartheta)\,w_1(\vartheta)^m},$$
   where $w_n(\vartheta) = \mathrm{triangleOrder}(\mathrm{false}, \vartheta, n)$ and $\delta_1(\vartheta) = (D.\mathrm{auxPair}\,\vartheta\,1).\mathrm{gramFactor}$ (which equals $\delta_j(\vartheta)$ for every $1 \le j \le m$).

### F2. Gram Operator Determinant Identity (`normDet_sq_eq_pow_mul_det`, `RowVolume.lean:15–19`)
For any linear map $u : U \to V$ of finite-dimensional complex Hilbert spaces, $S \in \mathrm{End}_\mathbb{C}(U)$, and $a \in \mathbb{C}$ satisfying $\langle u x, u y\rangle = a \langle x, S y\rangle$ for all $x, y \in U$, we have $u^* u = a S$, whence
$$\mathrm{normDet}(u)^2 = \det(u^* u) = a^{\dim_\mathbb{C} U} \det(S).$$

### F3. Proof of `Data.volume_iota_eq_prod_liftVolume` (`RowVolume.lean:37–58`)
**Theorem F.1 (`Data.volume_iota_eq_prod_liftVolume`).**  
*There exists a scalar family $c : D.\mathrm{MFoldTwist} \to \mathbb{C}$ satisfying $D.\mathrm{CostsSquares}(m^2, c)$ (hence for every fit twist family $\theta$, $\mathrm{HeightLe}(2 m^2 t x^{999}, \iota \mapsto |c(\theta_\iota)/c(1)|^{-2})$) such that for every admissible $m$-fold twist $\vartheta$,*
$$0 \neq \mathfrak{z}(\vartheta) = |c(\vartheta)|^{d_R} \prod_{j=1}^{m} \mathrm{liftVolume}(\vartheta, j).$$

*Proof.*
1. **Common Hecke operators:** For each $0 \le i < m$ (setting $j = i + 1$) and each $\vartheta : D.\mathrm{MFoldTwist}$, apply Proposition D.1 (`exists_common_hecke_rallis`) to the convergent Rallis pairings from `hasSum_inner_triLift false i` (on $Y_0$, scalar $C_i$) and `auxLift_injective_and_hasSum_inner` (on $W_{i+1}$, twist $\vartheta^{i+1}$, scalar $A_{i+1} \delta_1(\vartheta)$). This produces a single $p_{\vartheta, i} \in D.\mathrm{heckeAlgebra}$ such that:
   - $w_0(\vartheta)\langle a_{i, 0}(j_i x), a_{i, 0}(j_i y)\rangle = C_i \langle x, p_{\vartheta, i} y\rangle$ for $x, y \in D.\mathrm{principalForms}(Y_0)$ (hence on $D.\mathrm{rows}$ with $S(\vartheta, i) := C_i \cdot D.\mathrm{heckeOnGood}(Y_0, p_{\vartheta, i})$);
   - $\langle D.\mathrm{goodLift}(\vartheta^{i+1}, i+1)(x), D.\mathrm{goodLift}(\vartheta^{i+1}, i+1)(y)\rangle = A_{i+1}\delta_1(\vartheta)\langle x, D.\mathrm{heckeOnGood}(W_{i+1}, p_{\vartheta, i}) y\rangle$ for $x, y \in D.\mathrm{goodForms}(W_{i+1})$.
2. **Chain Gram operator:** Apply Theorem E.1 (`IsTriangle.inner_weightedChain_eq`) to `exists_isTriangle false` (where $G = \mathrm{True}$) with $U = D.\mathrm{rows}$ and $S(\vartheta, i)$ to obtain $\kappa$ satisfying $D.\mathrm{CostsSquares}(m^2, \kappa)$ and $T_\vartheta \in \mathrm{End}_\mathbb{C}(D.\mathrm{rows})$ with $\det T_\vartheta = \prod_{i=0}^{m-1} C_i^{d_R} \det(D.\mathrm{heckeOnGood}(Y_0, p_{\vartheta, i}))$.
3. **Cancellation of triangle orders and determinant assembly:** Substituting F1 (`stdLevelIndex_lastResLevel_eq` and `inner_iotaAtLevel`), the factor $w_0 w_1^m / w_m$ from Theorem E.1 cancels identically with $w_m / (w_0 w_1^m)$ from $[K_0 : J_m(\vartheta)]$, giving
   $$\langle D.\Theta\,\vartheta\,x,\; D.\Theta\,\vartheta\,y\rangle = \kappa(\vartheta)\,C_{\mathrm{lvl}}\,|R_{\mathfrak{m}(\vartheta, 0)}|^l\,\delta_1(\vartheta)^m\,|\mathrm{WeylIndex}(Y_m, \mathrm{columnsY})|\,\langle x,\; T_\vartheta y\rangle.$$
   Applying `normDet_sq_eq_pow_mul_det` (F2) and taking absolute values (since $\mathfrak{z}(\vartheta)$ and $\mathrm{liftVolume}(\vartheta, j)$ are non-negative reals):
   - $\mathfrak{z}(\vartheta) = \bigl|\kappa(\vartheta) C_{\mathrm{lvl}} |R_{\mathfrak{m}(\vartheta, 0)}|^l \delta_1(\vartheta)^m |\mathrm{WeylIndex}|\bigr|^{d_R} \prod_{i=0}^{m-1} |C_i|^{d_R} |\det(D.\mathrm{heckeOnGood}(Y_0, p_{\vartheta, i}))|$,
   - $\mathrm{liftVolume}(\vartheta, i+1) = |A_{i+1} \delta_1(\vartheta)|^{d_R} |\det(D.\mathrm{heckeOnGood}(W_{i+1}, p_{\vartheta, i}))|$,
   where $\dim_\mathbb{C}(D.\mathrm{goodForms}(W_{i+1})) = d_R$ and $\det(D.\mathrm{heckeOnGood}(Y_0, p_{\vartheta, i})) = \det(D.\mathrm{heckeOnGood}(W_{i+1}, p_{\vartheta, i}))$ by the **validated inner-form trace and determinant transfer** (`research/trace_transfer/good_form_trace_transfer.md`, bypassing `LabelRigidity.lean`).
4. **Exact scalar $c(\vartheta)$, cost bound, and nonvanishing:** Define
   $$c(\vartheta) := \kappa(\vartheta) \cdot \left(\prod_{i=0}^{m-1} \frac{C_i}{A_{i+1}}\right) \cdot |\mathrm{WeylIndex}(Y_m, \mathrm{columnsY})| \cdot C_{\mathrm{lvl}} \cdot |R_{\mathfrak{m}(\vartheta, 0)}|^l.$$
   The factor $\delta_1(\vartheta)^{m d_R}$ cancels identically, yielding $\mathfrak{z}(\vartheta) = |c(\vartheta)|^{d_R} \prod_{j=1}^m \mathrm{liftVolume}(\vartheta, j)$. Since the second factor of $c(\vartheta)$ has squared modulus equal to a $\vartheta$-independent constant times $|R_{\mathfrak{m}(\vartheta, 0)}|^{2l}$, it satisfies `CostsSquares 0` (`CostsSquares.of_norm_sq_eq_mul_card_zpow`), so `CostsSquares.mul` gives $D.\mathrm{CostsSquares}(m^2, c)$. Finally, $\Theta_\vartheta = \mathrm{iotaAtLevel}\,\vartheta|_{D.\mathrm{rows}}$ is injective by Corollary C.3 (`iotaAtLevel_injective`), so $\ker \Theta_\vartheta = 0$ and $\mathfrak{z}(\vartheta) = \mathrm{normDet}(\Theta_\vartheta)^2 \neq 0$. $\square$

*(Note: This establishes the exact factorization interface for Theorem C; the subsequent height comparison of individual lift-volume ratios $\mathrm{liftVolume}(1, j)/\mathrm{liftVolume}(\theta_\iota, j)$ belongs to GAP-6 and is not claimed here.)*
