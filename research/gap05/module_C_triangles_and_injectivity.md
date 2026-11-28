# GAP-5 Module C — Triangle Construction, Chain Injectivity, and GAP-4 Transitive Closure

**Status:** Reconstructed from Frozen Compact Source (`72fead102f663d5c7a407964a13dc0cf9d977207`)  
**Principal Sources:** `New/Exchange/TriangleArrows.lean`, `New/Exchange/TriangleNorms.lean`, `New/Exchange/ChainNorms.lean`, `Lib/Weil/CompactLift/RallisFormula.lean`, `Lib/SiegelWeil/RallisInner/SharpData.lean`.

---

## C1. First-Arrow Adjoint (`IsEdgeFamily.exists_adjoint_first_arrow`, `TriangleArrows.lean:27–44`)

1. **Opposite-space isometry (`formNegEquiv`, `TriangleArrows.lean:27–30`):**
   By `isForm_neg_iff_and_integral_neg` (`SquareLawFourier.lean:29–40`), pullback along `G.neg` identifies $S.\mathrm{Form}(\mathrm{typeKernel}\,l\,s)$ isometrically with $S^{\mathrm{neg}}.\mathrm{Form}(\mathrm{typeKernel}\,l\,(-s))$ (preserving Haar measure and Petersson inner products). We denote this linear isometry by `formNegEquiv S l`.
2. **Adjoint first arrow (`IsEdgeFamily.exists_adjoint_first_arrow`, `TriangleArrows.lean:35–44`):**
   Let $h$ be an edge family from $S$ to $T$ with character $a_i$, and let $h'$ be an edge family from $S^{\mathrm{neg}}$ to $T$ with complementary character $b_i(n) = a_i(n)^{-1}\upsilon^{|n|}$. By `exists_modKernel_neg_left` (relating the kernel on $S$ to its conjugate on $S^{\mathrm{neg}}$ up to a unit scalar $c$) and `h'.petersson_descent_eq` (relating the Petersson pairing against the conjugate lift to `modDescent` up to a scalar $\kappa$), setting $\Psi' := c\bar{\kappa}\Psi$ yields
   $$\langle x,\; \mathrm{modLift}_{S \to T}(a_i, \Phi, \Psi)(y)\rangle_T = \langle \mathrm{modDescent}_{S^{\mathrm{neg}} \to T}(b_i, \Phi', \Psi')(x),\; \mathrm{formNegEquiv}_S(l)(y)\rangle_{S^{\mathrm{neg}}}$$
   for all $x, y$.

---

## C2. First-Arrow Rallis Identity (`hasSum_inner_triLift`, `TriangleArrows.lean:77–106`)

### C2.1. Convergent Rallis Inner-Product Formula for Sharp Data (`rallis_inner_product_euler`, `RallisFormula.lean:250–266`)
Let $S, T$ be Hermitian spaces of ranks $n, m$ in **Weil's convergent range** $2n < m$, and let $v$ be an edge datum (`IsEdge (realPairWeil γ γ') e e' v`).
1. **Doubling inner-product formula (`inner_product_formula`, `SharpData.lean:150–195`):** For any clean datum $f$ (`IsClean`: $S$ definite, or named by a Schwartz–Bruhat function supported on matrices injective at some place $w$) and rapid forms $y, y'$, the Siegel–Weil formula on the doubled space $S \oplus S^-$ (`siegel_weil T (graphSplitting S 1) h`) unfolds the inner product:
   $$\langle \theta_{f'} y',\; \theta_f y\rangle_T = \operatorname{vol}[U(T)] \int_{U(S)(\mathbb{A})} \langle f', \omega(g, 1) f\rangle \, \langle y', R(g) y\rangle \, dg.$$
   All non-graph Lagrangians of $S \oplus S^-$ contribute $0$ by `exists_graph_eq_of_zeroTerm_ne_zero` (`SharpData.lean:115–139`), because cleanliness forces any Lagrangian with nonzero zero-term to have trivial intersection with $S \oplus 0$.
2. **Sharp finite data (`isSharp_modDatum`, `SharpData.lean:451–471`):** If $S$ is definite or $\mathfrak{m} \neq (1)$, $b$ is unramified off $\mathfrak{m}$, and $F \neq 0$ on $M_{m \times n}(R_\mathfrak{m})$ satisfies $L y = I_n$ on $\operatorname{supp}(F)$ for a fixed $L$, then $F \otimes \mathrm{vac}$ is `IsSharp b 𝔪.places.conjClosure` for principal level $J = \mathfrak{m}.\mathrm{levelOfSubgroup}\,\bot$, with mass
   $$c = \frac{\|F\|_2^2}{[K_0 : J]} \cdot |M_{m \times n}(R_\mathfrak{m})|^{-1} = \frac{\|F\|_2^2}{|M_{m \times n}(R_\mathfrak{m})| \cdot |\mathrm{GL}_n(R_\mathfrak{m})|} \neq 0.$$
   For $g$ integral off $S_0 = \mathfrak{m}.\mathrm{places}.\mathrm{conjClosure}$, the matrix coefficient $\langle F, \omega(g, 1)F\rangle$ equals $\langle F, F\rangle$ on $J \cap K_f$ and $0$ elsewhere.
3. **Injectivity via dual data (`exists_dual_datum`, `integral_eq_zero_of_lift_eq_zero`, `RallisFormula.lean:196–244`):** Suppose $L y = 0$ for a $J$-invariant form $y \in S.\mathrm{Form}(e)$. For every finite set $R$ of places disjoint from $S_0$, `exists_dual_datum` (`SharpData.lean:245–278`) constructs $f'$ (using an integral isotropic frame of $T$, available since $2n \le m$) whose matrix coefficient with $f$ truncates to `localLevel n R`. Letting $R$ exhaust all places off $S_0$ (`tendsto_partialIntegral`) forces the partial integral over $S_0^c$ to vanish. By `IsSharp.partialIntegral_eq`, this equals $c \int_{U(S)_\infty} \langle v, \Omega(x)v\rangle \langle y', R(x) y\rangle\,dx = 0$. Since $c \neq 0$ and $v$ is a nonzero edge (`K.inner_ne_zero`), testing against $y' = y$ forces $\langle y, y\rangle = 0$, hence $y = 0$.
4. **Euler / coset-sum expansion (`hasSum_partialIntegral_coset`, `SharpData.lean:208–224`, `RallisFormula.lean:261–266`):** Partitioning $U(S)(\mathbb{A}_f) / \mathrm{localLevel}(S_0^c)$ by coset representatives $\gamma \mapsto \mathrm{cosetRep}(\gamma)$ supported off $S_0$ pulls out `vacuumCoeff m b (cosetRep γ)` on the vacuum places, giving a nonzero constant $A = \operatorname{vol}[U(T)] \cdot (\text{arch. edge constant}) \neq 0$ such that
   $$\sum_\gamma A \cdot c \cdot \mathrm{cosetTerm}(m, b, S_0^c, y', y, \gamma) = \langle L y', L y\rangle_T.$$

### C2.2. Application to `triLift` (`hasSum_inner_triLift`, `TriangleArrows.lean:77–106`)
For $z \in \{\mathrm{false}, \mathrm{true}\}$ and $i < m$, the first arrow $a_i := \mathrm{triLift}\,z\,\vartheta\,i\,0 \circ \mathrm{triNegEquiv}\,z\,i$ maps from rank $r_0 = r + z.\mathrm{toNat}$ to rank $r_1 = r + t$. Since $t = 5r$, we have $2 r_0 < r_1$ in **both** cases $z = \mathrm{true}$ and $z = \mathrm{false}$.
- Applying `rallis_inner_product_euler` with `isSharp_modDatum` for `inclusionDatum` ($L = \mathrm{inclMatrix}^T$, $\|F\|_2^2 = 1$, $c = |M_{r_1 \times r_0}(R_{\mathfrak{m}_z})|^{-1} \cdot \mathrm{triangleOrder}(z, \vartheta, 0)^{-1}$) yields a constant $C$ (independent of $\vartheta$) such that for all $x, y \in D.\mathrm{triBase}\,z$:
  $$\sum_\gamma C \cdot \frac{\mathrm{cosetTerm}(r_1, \mathrm{gridChar}_\vartheta(!z, i), \mathfrak{m}_z.\mathrm{places}.\mathrm{conjClosure}^c, x, y, \gamma)}{|M_{r_1 \times r_0}(R_{\mathfrak{m}_z})|} = \mathrm{triangleOrder}(z, \vartheta, 0) \cdot \langle a_i x, a_i y\rangle.$$
- **Level invariance and injectivity:** If $v \in \mathrm{TriForm}\,z\,0\,0$ satisfies $\langle v, x\rangle = \langle a_i y, a_i x\rangle$ for all $x$, then for any $u$ in the base level ($D.\mathrm{chosenLevel}$ if $z = \mathrm{false}$, `principalLevel gridLevelGen` if $z = \mathrm{true}$), lifting $\mathrm{diag}(\bar{u}, I_{t - z.\mathrm{toNat}})$ to $k \in K_f$ via `reductionK₀_surjective` and applying `pairWeil_modDatum_single` shows $R(u)v = v$, so $v \in D.\mathrm{triBase}\,z$. Moreover, $v = 0 \implies \langle a_i y, a_i y\rangle = 0 \implies a_i y = 0 \implies y = 0$ by `rallis_inner_product_euler`.

---

## C3. The Two Triangle Laws (`exists_isTriangle`, `TriangleArrows.lean:113–188`)

Let $z \in \{\mathrm{false}, \mathrm{true}\}$. Define the triangle of spaces $F(i, n) := D.\mathrm{TriForm}\,z\,i\,n$ ($i + n \le m$), lifts $a(\vartheta, i, n) := D.\mathrm{triLift}\,z\,\vartheta\,i\,n$, orders $w(\vartheta, n) := \mathrm{triangleOrder}(z, \vartheta, n) = |\mathrm{GL}_{\mathrm{GridIndex}\,z\,0\,n}(R_{\mathfrak{m}_z})|$, and base embeddings $j_i := \mathrm{triNegEquiv}\,z\,i \circ (D.\mathrm{triBase}\,z).\mathrm{subtype}_{\ell_i}$.

1. **Recursive descent data:** For each $i < m$, let $p_i(\vartheta)$ be the finite datum of the adjoint first arrow from C1 (`exists_adjoint_first_arrow`), and define recursively
   $$e(\vartheta, i, 0) := p_i(\vartheta), \qquad e(\vartheta, i, n+1) := \mathrm{nextDatum}(e(\vartheta, i, n)),$$
   with $d(\vartheta, i, n) := \mathrm{modDescent}(b_i(\vartheta), \Phi_{i, n}, e(\vartheta, i, n))$.
2. **Length-one axiom (`IsTriangle.length_one`):** Holds for all $i < m$ directly from C1 (adjointness) and C2 (`hasSum_inner_triLift`: existence of $v \in D.\mathrm{triBase}\,z$ with $j_{i+1}(v) = d_{i,0}(a_{i,0}(j_i y))$ and $v = 0 \implies y = 0$).
3. **First square law (both $z = \mathrm{true}$ and $z = \mathrm{false}$):** For $i + n + 1 < m$, apply `one_square` (Theorem B.1) with rank difference $e_{\mathrm{rk}} = t - z.\mathrm{toNat}$, $\sigma = \mathrm{swapFirstTwo}$, and `exists_isTameFor_costsSquares_one` (modulus exponent $\mathrm{cond}\,z\,b_1\,1$). Applying `SquareLaw.sum_eq_nextDatum` (Module B2) to `innerₛₗ ℂ z` produces $\beta(\vartheta) := \overline{c(\vartheta)/\kappa}$ such that
   $$w(\vartheta, n)\,\langle z,\; a_{i+1, n}(d_{i, n} y)\rangle = \overline{\beta(\vartheta)}^{-1}\,w(\vartheta, n+2)\,\langle z,\; d_{i, n+1}(a_{i, n+1} y)\rangle.$$
4. **Second square law and scalar cost ($z = \mathrm{false}$ only):**
   - Since $|\beta(\vartheta)|^2 = (C/|\kappa|^2)\,\mathrm{lValueProd}(\mathfrak{m}(\vartheta, 1).\mathrm{places}, \dots, t)$, `exists_isTameFor_costsSquares_one` gives $D.\mathrm{CostsSquares}(1, \beta)$.
   - Apply `one_square` a second time at **equal rank** ($e_{\mathrm{rk}} = 0$, where $\mathrm{lValueProd}(\dots, 0) = 1$, hence `CostsSquares 0`) to the reversed square $(h_2, h_0, h_1, h_2')$.
   - Because $z = \mathrm{false}$, the modulus $\mathfrak{m}(\vartheta, 1)$ is squarefree, so $\chi$ is primitive (`isPrimitiveMulChar_of_isTameFor`). Applying `SquareLaw.sum_fourier_eq_nextDatum` (Module B2, scalar $\gamma_F$ with $|\gamma_F|^2 |R|^{t(t+2n)} = 1$, hence `CostsSquares 0`), `exists_conj_modKernel_eq_swap` (`SharpData.lean:330–337`, scalar $c_1$ with $|c_1|^2 |R|^{n_a n_b} = 1$, hence `CostsSquares 0`), the `flipScalar` action $u_n$, and Petersson adjointness (`petersson_descent_eq`, `inner_formLift_adjoint`) yields $\kappa_{\mathrm{adj}}(\vartheta)$ satisfying $D.\mathrm{CostsSquares}(0, \kappa_{\mathrm{adj}})$ and, for every $z$, an adjoint $x$ with $\langle a_{i, n+1} y, z\rangle = \langle y, x\rangle$ and
     $$\langle d_{i, n} x,\; y\rangle = \kappa_{\mathrm{adj}}(\vartheta)\,\langle d_{i, n+1} z,\; a_{i+1, n} y\rangle.$$

---

## C4. Abstract Chain Injectivity and `iotaAtLevel_injective` (`TriangleNorms.lean:36–49`, `ChainNorms.lean:39–55`)

**Lemma C.1 (`IsTriangle.weightedChain_descent`, `TriangleNorms.lean:36–43`).**  
*In any `IsTriangle m w M a d j G` with $w(t, n) \neq 0$, for every $i + n < m$ there exist $\beta, \kappa$ such that for all $t, y$,*
$$\mathrm{weightedChain}(w, a, t, i+1, n)(d_{i, 0}(a_{i, 0} y)) = \frac{w(t, n+1)}{w(t, 1)\,w(t, 0)\,\overline{\beta(t)}} \cdot d_{i, n}\bigl(\mathrm{weightedChain}(w, a, t, i, n+1)(y)\bigr),$$
*and if $G$ holds, then $M(n, \kappa \cdot \beta)$ and $\langle z, a_{i, n}(\mathrm{weightedChain}(w, a, t, i, n)(j_i y))\rangle = \kappa(t)\langle d_{i, n} z, \mathrm{weightedChain}(w, a, t, i+1, n)(j_{i+1} y)\rangle$.*

*Proof.* Induction on $n$. For $n = 0$, $\beta = \kappa = 1$ by `cost_one` and `length_one`. For $n \to n+1$, compose the inductive identity with `square_law i n`; for the $G$-branch, `cost_mul` combines $M(n, \kappa_n \beta_n)$ with $M(0, \kappa_{\mathrm{adj}})$ and $M(1, \beta_{\mathrm{sq}})$ to give $M(n+1, \kappa_{n+1}\beta_{n+1})$. $\square$

**Proposition C.2 (`IsTriangle.eq_zero_of_weightedChain`, `TriangleNorms.lean:47–49`).**  
*For every $i + n \le m$ and $y \in V$, $\mathrm{weightedChain}(w, a, t, i, n)(j_i y) = 0 \implies y = 0$.*

*Proof.* Induction on $n$. For $n = 0$, $j_i$ is an isometry, so $j_i y = 0 \implies y = 0$. For $n \to n+1$, suppose $\mathrm{weightedChain}(w, a, t, i, n+1)(j_i y) = 0$. By Lemma C.1 (which requires **no** division by an unproved nonzero scalar because the right-hand side is $0$), $\mathrm{weightedChain}(w, a, t, i+1, n)(d_{i, 0}(a_{i, 0}(j_i y))) = 0$. By `length_one`, $d_{i, 0}(a_{i, 0}(j_i y)) = j_{i+1}(v)$ with $v = 0 \implies y = 0$. Applying the induction hypothesis to $v$ gives $v = 0$, hence $y = 0$. $\square$

**Corollary C.3 (`Data.iotaAtLevel_injective`, `ChainNorms.lean:42–55`, and `Data.gridLevelForms_eq_map_iotaPlus`).**  
1. For $z = \mathrm{true}$, Proposition C.2 applied to `exists_isTriangle true` discharges `Data.gridLevelForms_eq_map_iotaPlus` (`RowsReached.lean:52`).
2. For $z = \mathrm{false}$, `inner_iotaAtLevel` (`ChainNorms.lean:42–47`, from `LevelForm.inner_eq_petersson` and `ofAlgForm_toAlgForm`) gives
   $$\langle D.\mathrm{iotaAtLevel}\,\vartheta\,x,\; D.\mathrm{iotaAtLevel}\,\vartheta\,y\rangle = [K_0 : J_m(\vartheta)] \cdot |\mathrm{WeylIndex}(Y_m, \mathrm{columnsY})| \cdot \langle u_\vartheta x, u_\vartheta y\rangle,$$
   where $u_\vartheta = \mathrm{weightedChain}(w, \mathrm{triLift}\,\mathrm{false}, \vartheta, 0, m)$. If $\mathrm{iotaAtLevel}\,\vartheta\,y = 0$, then $u_\vartheta y = 0$, so Proposition C.2 forces $y = 0$. Hence `Data.iotaAtLevel ϑ` is injective for every $m$-fold twist $\vartheta$. $\square$

---

## C5. Immediate Transitive Closure of GAP-4

With Modules A, B, and C complete, **both** remaining cross-GAP dependencies of GAP-4 recorded in `verification/GAP04_MATHEMATICAL_AUDIT.md` (§4) are discharged:
1. `exchange_theorem` (Module A) $\longrightarrow$ `one_square` (Module B1) $\longrightarrow$ `Data.exists_squareLaw_grid` (Module B3) $\longrightarrow$ `Data.hasRoute_succ` $\longrightarrow$ `Data.gridPeriod_climb` $\longrightarrow$ `Data.crude_rows`.
2. `exists_isTriangle` (`G = False`, Module C3–C4):
   - at $z = \mathrm{true}$: discharges `Data.gridLevelForms_eq_map_iotaPlus` $\longrightarrow$ `Data.exists_isTidy_integral_eq_gridPeriod` $\longrightarrow$ `Data.crude_rows`;
   - at $z = \mathrm{false}$: discharges `Data.iotaAtLevel_injective` $\longrightarrow$ `Data.heightLe_volume_rows`.

Consequently, all three GAP-4 targets (`Data.crude_rows`, `Data.exists_family_covolumeSq_le`, `Data.heightLe_volume_rows`) now have **zero remaining essential unresolved dependencies** (keeping `Data.IsFitFamily` strictly as a hypothesis of `Data.heightLe_volume_rows`). **GAP-4 is hereby upgraded to: GAP-4 RESOLVED — reconstructed (see verification/SOURCE_FIDELITY_COMPLETION_REPORT.md).**
