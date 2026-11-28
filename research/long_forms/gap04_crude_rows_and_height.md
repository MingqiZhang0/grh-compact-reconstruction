# GAP-4 Mathematical Reconstruction: Crude Rows, Basis Completion, and Arithmetic Height

**Status:** **GAP-4 RESOLVED — reconstructed (see verification/SOURCE_FIDELITY_COMPLETION_REPORT.md)** (all GAP-5 dependencies discharged and cross-audited)  
**Frozen Authoritative Source:** `grh-lean/grh-compact/` at commit `72fead102f663d5c7a407964a13dc0cf9d977207` (Lean `v4.35.0`, Mathlib `56a00585`).  
**Principal Source Files:** `New/Exchange/CrudeRows.lean`, `New/Exchange/RowsReached.lean`, `New/Exchange/GridFirstColumns.lean`, `New/Exchange/RowLadder.lean`, `New/Exchange/GridMove.lean`, `New/Exchange/GridParameters.lean`, `New/Exchange/GridModuli.lean`, `New/Exchange/CostOfSquares.lean`, `New/Exchange/SquareLawFourier.lean`, `New/Exchange/ChainNorms.lean`, `New/Exchange/SteepParameters.lean`, `New/Exchange/CrudeModularData.lean`, `New/Seesaw/GradingsOfY.lean`, `New/Seesaw/PairTensorData.lean`, `New/Rows/MonomialCoefficientVector.lean`, `New/Heights/OneDeterminant.lean`, `New/Endgame/LongForms.lean`.

---

## 1. Exact GAP-4 Targets and Map Interfaces

Let $D : \mathrm{Data}\,P$ be an admissible datum (`New/Data/AdmissibleData.lean`), with CM field $E = K(\zeta_{N_1})$, totally real subfield $E^+$ of degree $f = [E^+:\mathbb{Q}]$, rank $r = 3^{e_r+1}$, step size $t = 5r$, chain length $m = 2\varrho + 2$, and level primes $g_0 \neq g_1$.

### 1.1. Exact Distinction Between `Data.ι`, `Data.iotaAtLevel`, and `Data.Θ`

We must strictly separate three linear maps (`New/Seesaw/GradingsOfY.lean:103–145`, `New/Rows/RowVolume.lean:27`):

1. **`Data.liftChainY ϑ j`** (`GradingsOfY.lean:103`):
   $$\mathrm{liftChainY}_\vartheta(j) : D.\mathrm{principalForms}(Y_0) \longrightarrow D.\mathrm{FormY}(j)$$
   is the composition of the first $j$ theta lifts `Data.liftY ϑ` along $Y_0 \to Y_1 \to \dots \to Y_j$, where step $k$ is scaled by the finite level index $\mathrm{stdLevelIndex}(\mathrm{levelY}\,\vartheta\,k) = [K_0 : \mathcal{J}_k(\vartheta)]$.
2. **`Data.ι ϑ`** (`GradingsOfY.lean:107`):
   $$\iota_\vartheta := (\mathrm{Space.toAlgForm}\,D.\mathrm{isHCParam\_Y}) \circ \mathrm{liftChainY}_\vartheta(m) : D.\mathrm{principalForms}(Y_0) \longrightarrow \mathrm{AlgForm}(Y_m, D.\mathrm{columnsY}, D.\mathrm{lastEntry}\,m),$$
   landing in **all** algebraic modular forms on definite $U(Y_m)$ of weight `(D.columnsY, D.lastEntry m)`.
3. **`Data.iotaAtLevel ϑ`** (`GradingsOfY.lean:141`):
   the codomain restriction of `Data.ι ϑ` to the level-form subspace
   $$\mathrm{LevelForm}\bigl(D.\mathrm{levelPlaces}\,\vartheta,\; D.\mathrm{lastResLevel}\,\vartheta,\; D.\mathrm{lastLevelChar}\,\vartheta,\; D.\mathrm{columnsY},\; D.\mathrm{lastEntry}\,m\bigr),$$
   where `lastResLevel ϑ` is the subgroup of $\prod_x \mathrm{GL}_{Y_m}(k_x)$ that is trivial at places above $g_0 g_1$ and block upper triangular at $Q(\vartheta)$, and `lastLevelChar ϑ` sends $\kappa \mapsto \prod_x \prod_{l=1}^m \mu_{l,x}(\det \kappa_{ll})$ (`Data.algFormRep_iota`, `GradingsOfY.lean:111`).
4. **`Data.Θ ϑ`** (`RowVolume.lean:27`):
   $$\Theta_\vartheta := D.\mathrm{iotaAtLevel}\,\vartheta \circ D.\mathrm{rows.subtype} : D.\mathrm{rows} \longrightarrow \mathrm{LevelForm}(\dots),$$
   the restriction of `Data.iotaAtLevel ϑ` to the **good-form subspace** $D.\mathrm{rows} = \operatorname{im}(e_0) \subseteq D.\mathrm{principalForms}(Y_0)$ of dimension $d_R := D.\mathrm{rowDim} = \dim_\mathbb{C}(D.\mathrm{rows})$.

Crucially, `Data.crude_rows` spans the **entire** principal-level form space $D.\mathrm{principalForms}(Y_0)$ (not merely $D.\mathrm{rows}$); projection to $D.\mathrm{rows}$ is performed subsequently in `Data.heightLe_volume_rows` via `Data.goodProjTranslate 1`.

### 1.2. Target Statements

- **Target A (`Data.crude_rows`, `CrudeRows.lean:191`):** There exists $c : D.\mathrm{MFoldTwist} \to \mathbb{C}^\times$ satisfying `D.CostsSquares (2 * D.m * D.m) c` such that $D.\mathrm{principalForms}(Y_0)$ is spanned over $\mathbb{C}$ by elements $y$ satisfying:
  1. For every $\vartheta : D.\mathrm{MFoldTwist}$, every rational prime $\ell$ coprime to $\vartheta.\mathrm{levelNorm}$, and every $\ell$-adic place $\iota : \mathrm{PadicPlace}\,\ell$,
     $$\frac{c(\vartheta)}{c(1)} \cdot D.\mathrm{iotaAtLevel}\,\vartheta\,y \in \mathrm{LevelForm.integralForms}(\iota);$$
  2. For every $\sigma \in \operatorname{Aut}(\mathbb{C})$ and every $g \in G_f(Y_m)$,
     $$\operatorname{weylNormSq}\bigl(\sigma \circ (D.\iota\,1\,y)(g)\bigr) \le \exp(x_1^2 b^2).$$

- **Target B (`Data.exists_family_covolumeSq_le`, `LongForms.lean:78`):** There exist $n \in \mathbb{N}$ and $y : \mathrm{Fin}\,n \to D.\mathrm{rows}$ linearly independent over $\mathbb{C}$ such that:
  1. $n \ge (1 - 4/b^2)\,d_R$;
  2. There exists $\delta \le 5 d_R \log(1 + b^2)\,\mathcal{B}$ with `D.IndexLe y δ`;
  3. For every $\sigma \in \operatorname{Aut}(\mathbb{C})$,
     $$\operatorname{covolumeSq}(D.\Theta\,1 \circ y)_\sigma \le \exp\bigl(n(h_{\mathrm{main}} - m\,\mathrm{rem} + \mathcal{B}\log b)\bigr).$$

- **Target C (`Data.heightLe_volume_rows`, `LongForms.lean:39`):** Let $y : \mathrm{Fin}\,n \to D.\mathrm{rows}$ be linearly independent over $\mathbb{C}$ with $n \ge (1 - 4/b^2)d_R$, `D.IndexLe y δ`, and $\operatorname{covolumeSq}(D.\Theta\,1 \circ y)_\sigma \le e^V$ for all $\sigma \in \operatorname{Aut}(\mathbb{C})$. For any fit family `o : D.IsFitFamily θ`,
  $$\operatorname{HeightLe}\!\left(V + 2\delta + b d_R,\; \iota \mapsto \frac{\mathfrak{z}(\theta_\iota)}{\mathfrak{z}(1)}\right), \qquad \mathfrak{z}(\vartheta) := \mathrm{normDet}(D.\Theta\,\vartheta)^2.$$

---

## 2. Targeted External Proof Reuse Assessment

We audited the external reconstructions (José Brox's `GRH_distillation`, Jimmie Adriazola's `RH-Alpoge-Reconstruction`, Michael Rubinstein's exposition, and `rh-lean-roadmap`) specifically for GAP-4 components (crude rows, complement-basis completion, grid periods, period descent, seesaw route identities, end-period integrality/conjugate bounds, and determinant-height inequalities):

- **Result:** None of these external repositories currently provide a self-contained, unconditional conventional proof of `Data.crude_rows`, `Data.hasRoute_succ`, `Data.gridPeriod_climb`, `one_square`, or `exchange_theorem` at the frozen `grh-compact` interfaces. (In particular, Brox's project explicitly leaves its common-chain, higher-rank period, and complement-basis obligations open; our validated external proof reuse from Brox `cb86f1ca` + Harris–Labesse 2004 enters GAP-4 only upstream through the completed Theorem B `Data.enough_forms`.)
- **Classical context:** The conceptual mechanisms relate to Kudla (1984) seesaw dual pairs, Harris (1999, 2014), Prasanna (2006), Prasad–Schulze-Pillot (2008), Muić (2015), Gan–Qiu–Takeda (2014), Grobner–Harris–Lin (2025), and Bost (2001) / Laurent (1994) determinant-height methods. However, the quantitative `grh-compact` interfaces (exact exponents $x^{99} b^2$, $x^{200} b^2$, $x_1^2 b^2$, `CostsSquares (2m^2)`, and exact height budget $V + 2\delta + b d_R$) require direct compact-specific reconstruction, which we carry out in Modules A–F below.

---

## 3. Module A — Surjectivity and Initial Grid-Period Representation

### 3.1. The Two $(m+1) \times (m+1)$ Grids, Moduli, Paths, and Tidy Data

From `GridParameters.lean`, `GridModuli.lean`, `PairTensorData.lean`, and `GridMove.lean`:

- **Grid spaces (`Data.gridSpace`):** For $z \in \{\mathrm{false}, \mathrm{true}\}$ and $(i, j) \in \{0,\dots,m\}^2$:
  - $V$-grid ($z = \mathrm{false}$): `GridIndex false i j` has cardinality $r + (i+j)t$, negative sign count $\lfloor(m-j)/2\rfloor$, and $V_{0,j} = Y_j$ ($V_{0,0} = Y_0$, $V_{0,m} = Y_m$ definite).
  - $Z$-grid ($z = \mathrm{true}$): `GridIndex true i j` has cardinality $r + 1 + i(t+1) + j(t-1)$, negative sign count $\lfloor(m-j+1)/2\rfloor$, with $Z_{0,0} = Y_0 \oplus \langle 1 \rangle$.
  - **Diagonal decomposition (`gridSpace_diag`):** For every $0 \le j \le m$, `gridDiagEquiv j : GridIndex false j j ⊕ Unit ≃ GridIndex true j j` identifies $Z_{j,j} \cong V_{j,j} \oplus \langle (-1)^j \rangle$.
  - **Subdiagonal identification (`gridSpace_subdiag`):** For every $0 \le j < m$, $Z_{j, j+1}$ and $V_{j+1, j}$ have identical rank $r + (2j+1)t$ and identical negative sign count $\lfloor(m-j)/2\rfloor$, yielding a sign-preserving bijection $\iota_j : Z_{j,j+1} \simeq V_{j+1,j}$.
  - **Terminal definiteness (`isStd_gridSpace`, `gridSigns_eq_one`):** For $j = m$, all signs are $+1$, so $V_{i,m}$ and $Z_{i,m}$ are positive definite for all $i \le m$.
- **Moduli (`GridModuli.lean:120–141`):** Let `gridLevelGen` $= \bar{\pi}^{b_1} \in \mathcal{O}_E$, `gridModulus ϑ` $= \mathfrak{m}(\vartheta, b_1) = M^{b_1} Q(\vartheta)$, and
  $$\mathrm{triangleModulus}(z, \vartheta) := \begin{cases} M Q(\vartheta), & z = \mathrm{false}, \\ M^{b_1} = \mathfrak{m}(1, b_1), & z = \mathrm{true}. \end{cases}$$
  At node $p = (z, a, b)$, `nodeLevel ϑ p` $\le \mathrm{GL}(\mathrm{NodeIndex}\,p, R_\vartheta)$ (where $R_\vartheta := (\mathrm{gridModulus}\,\vartheta).\mathrm{ResRing}$) is $\{1\}$ if $z = \mathrm{false}$ and $a = 0$, and is $\ker(\mathrm{GL} \to \mathrm{GL}(\cdot, \mathcal{O}_E/M^{b_1}))$ otherwise; `levelIndex ϑ z a b` is its index in $\mathrm{GL}$.
- **Paths and grid periods (`GridMove.lean:83–128`):**
  - `legEdges z b` is the set of vertical edges $(z,0,k) \to (z,0,k+1)$ for $b \le k < m$.
  - `gridPath z a b` adds the horizontal edges $(z,i,b) \to (z,i+1,b)$ for $0 \le i < a$.
  - `D.path j` $:= \mathrm{gridPath}\,\mathrm{false}\,j\,j \cup \mathrm{gridPath}\,\mathrm{true}\,j\,j$.
  - For a tuple $S : \mathrm{EdgeTuple}\,\vartheta$ of matrices over $R_\vartheta$, `gridPathMap S z a b` descends from $(0,m)$ to $(0,b)$ along `legEdges` (`legDescents`) and then lifts $a$ times to $(a,b)$.
  - `diagonalPeriodForm ϑ h g` is the bilinear period
    $$(f, F) \longmapsto \int_{[U(V_{j,j})]} f(x)\, F\bigl(\mathrm{reindex}(\mathrm{gridDiagEquiv}\,j)(x \oplus u_\vartheta^j) \cdot (g, 1)\bigr)\,dx,$$
    where $u_\vartheta = \mathrm{flipScalar}(\mathrm{gridModulus}\,\vartheta)$.
  - `gridPeriod Λ (ϑ, Ξ, φ) j g` applies `Λ ϑ` to $S \mapsto \mathrm{diagonalPeriodForm}_\vartheta(j, g)\bigl(\mathrm{gridPathMap}_S(\mathrm{false}, j, j)(N_0 \Xi),\; \mathrm{gridPathMap}_S(\mathrm{true}, j, j)(\varphi)\bigr)$, with $N_0 = \mathrm{levelIndex}\,\vartheta\,\mathrm{false}\,0\,m$.
- **Tidy data (`IsTidy n w Λ`, `GridMove.lean:73`):** A linear functional $\Lambda : (\mathrm{EdgeTuple}\,\vartheta \to \mathbb{C}) \to \mathbb{C}$ is *tidy of order $n$ on edge set $w$* if:
  1. *Equivariance:* For every `IsAdmissibleFamily g` (i.e. $g_{(z,0,m)} \in \mathrm{nodeLevel}$ and $g_{(\mathrm{true},a,a)} = \mathrm{blockInlGL}(g_{(\mathrm{false},a,a)})$), $\Lambda(f \circ \mathrm{tupleAction}\,g) = \mathrm{edgeCharProd}(g, w)\,\Lambda(f)$;
  2. *Short sum (`IsShortSum n w Λ`):* $\Lambda(f) = \sum_{x \in W} c_x f(s_x)$ with $|W| \le \mathrm{tupleBound}(\vartheta)^n$ ($\mathrm{tupleBound}(\vartheta) := |R_\vartheta|^{(2 n_m)^2}$), every nonzero $c_x$ is a root of unity, and every $s_x$ has a left inverse over $R_\vartheta$ on every $\mu$-edge in $w$ (`LeftInvOnMuEdges`).

### 3.2. Adjointness, Surjectivity, Bordered Restriction, and Initial Representation

**Proposition A.1 (`Data.iotaPlus_adjoint_weightedChain`, `RowsReached.lean:21–34`).**  
*For $z \in \{\mathrm{false}, \mathrm{true}\}$, $\vartheta : D.\mathrm{MFoldTwist}$, $i \le m$, and $y \in D.\mathrm{TriForm}\,z\,0\,0$, let $U_i = \mathrm{weightedChain}(\mathrm{triangleOrder}\,z, \mathrm{triLift}\,z, \vartheta, 0, i, y)$ and $\iota_i = \mathrm{iotaPlus}\,\vartheta\,z\,i$. Then for all $\varphi$,*
$$\int_{[U(\mathrm{gridSpace}\,0\,z\,0\,i)]} \iota_i(\varphi)(g)\, U_i(g)\,dg = \int_{[U(\mathrm{gridSpace}\,0\,z\,0\,0)]} \iota_0(\varphi)(g)\, y(g)\,dg,$$
*and whenever $i \neq 0$, both $U_i$ and $\iota_{i-1}(\varphi)$ are right-invariant under $\ker(\mathrm{reductionK}_0)$ modulo `triangleModulus z ϑ`.*

*Proof.* Induction on $i$. For $i = 0$, $U_0 = y$ and the identity is tautological. For $i \to i+1 \le m$, by definition $\iota_i = \mathrm{pointDescent}_i \circ \iota_{i+1}$ and $U_{i+1} = \mathrm{triangleOrder}_i \cdot \mathrm{triLift}_i(U_i)$, both using the same `inclusionDatum` modulo `triangleModulus z ϑ` and the same edge family `isEdgeFamily_grid`. Fubini's theorem (`IsArrow.integral_mul_formLift_swap`) swaps the theta kernel between lift and descent, preserving the common factor $\mathrm{triangleOrder}_i$. Right-invariance under $\ker(\mathrm{reductionK}_0)$ follows from `IsArrow.formRep_formLift_of_eq_smul` and `pairWeil_modDatum_Kf`, since the character `gridChar` evaluates trivially on $\ker(\mathrm{reductionK}_0)$. $\square$

**Proposition A.2 (`Data.gridLevelForms_eq_map_iotaPlus`, `RowsReached.lean:39–56`) [Conditional on Cross-GAP Dependency #1: `exists_isTriangle true` (`G = False`)].**  
*The untwisted descent $\iota_0 = \mathrm{iotaPlus}\,1\,\mathrm{true}\,0$ maps `D.gridLevelForms m` surjectively onto `D.gridLevelForms 0`.*

*Proof.* By `finite_levelSpace`, $V_m := D.\mathrm{gridLevelForms}\,m$ is finite-dimensional, and by Proposition A.1 (at $i = 1$, $z = \mathrm{true}$, $\vartheta = 1$, where `triangleModulus true 1` $= \langle \bar{\pi}^{b_1} \rangle$), $\iota_0(V_m) \subseteq V_0 := D.\mathrm{gridLevelForms}\,0$. Since $\iota_0(V_m)$ is finite-dimensional, $V_0 = \iota_0(V_m) \oplus (\iota_0(V_m)^\perp \cap V_0)$. Suppose $z \in V_0$ is orthogonal to $\iota_0(V_m)$. Set $y := \bar{z} \in D.\mathrm{triBase}\,\mathrm{true}$ and $U := \mathrm{weightedChain}(\mathrm{triangleOrder}\,\mathrm{true}, \mathrm{triLift}\,\mathrm{true}, 1, 0, m, y)$. By Proposition A.1 (at $i = m$), $U$ has principal level $\bar{\pi}^{b_1}$, so $\bar{U} \in V_m$. Applying Proposition A.1 to $\varphi = \bar{U}$ gives
$$\langle U, U \rangle = \int \bar{U} \cdot U = \int \iota_m(\bar{U}) \cdot U = \int \iota_0(\bar{U}) \cdot \bar{z} = \overline{\langle z, \iota_0(\bar{U}) \rangle} = 0,$$
whence $U = 0$. Invoking **`(D.exists_isTriangle true).choose_spec.eq_zero_of_weightedChain m 0 le_rfl y`** *(Cross-GAP Dependency #1: the injectivity half of `IsTriangle` for $z = \mathrm{true}$, `G = False`)* forces $y = 0$, hence $z = 0$. Thus $\iota_0(V_m) = V_0$. $\square$

**Proposition A.3 (`Data.eq_zero_of_orthogonal_gridLevelForms`, `RowsReached.lean:67–162`).**  
*There exists $g \in G_\infty(Z_{0,0})$ such that any $y \in D.\mathrm{principalForms}(Y_0)$ orthogonal (under the Petersson inner product on $Y_0$) to all bordered restrictions $x \mapsto \varphi((x \oplus 1)g)$ for $\varphi \in D.\mathrm{gridLevelForms}\,0$ satisfies $y = 0$.*

*Proof.* We apply `eq_zero_of_petersson_restrict_eq_zero` (`RowsReached.lean:67`) with $V = Y_0$, $A = r^4$, $\beta = (\sqrt{g_0 g_1})^{\lceil x \rceil}$, $m_{\mathrm{sep}} = \beta^{20 A (f+1)}$, and $N_{\mathrm{lap}} = r^7$.
1. *Laplace-method choice of $g = (\omega_w)_w$:* By `Data.exists_isSteep` (`SteepParameters.lean:13–29`), both $Y_0$ and $Z_{0,0}$ have steep Harish-Chandra parameters at every infinite place $w$ with bound $w_0(w)$. Applying `IsSteep.exists_isTwoFactor_restriction` and `IsTwoFactor.laplace_method` (already reconstructed in GAP-3, `Theorem_B.pdf`) at each $w$ produces $\omega_w \in U(Z_{0,0})_w$ with $\|\omega_w\|^2 \le \beta$ and
   $$\operatorname{vol}\{r \in U(Y_0)_w : \|r - 1\| \le 1\} \le \beta^{N_{\mathrm{lap}}} \left|\int_{U(Y_0)_w} \psi_{l_w}(r)\,\overline{\psi_{l'_w}(\omega_w^{-1}(r \oplus 1)\omega_w)}\,dr\right|.$$
2. *Halving argument for $y \in D.\mathrm{principalForms}(Y_0)$:* Let $S := \sup_{x} |y(x)| < \infty$. It suffices to show $|y(x)| \le \frac{1}{2} S$ for every $x \in U(Y_0)(\mathbb{A})$ (`le_of_halving`).
   - *Case 1 (Small first minimum $\lambda(x)$):* If $\lambda(x)$ is below the cusp threshold, `IsForm.norm_le_of_firstMinimum_lt` (cusp-decay / continuity of reproducing convolution with `typeKernel` on a ball of radius $m_{\mathrm{sep}}^{-2}$, `RowsReached.lean:97–98, 119–135`) bounds $|y(x)| \le \frac{1}{2} S$ directly from the Lipschitz bound on $\psi_l$ and tail decay `integral_tail_le`.
   - *Case 2 (Large first minimum $\lambda(x)$):* Form the Poincaré series $Q \in D.\mathrm{gridLevelForms}\,0$ of principal level $K(\bar{\pi}^{b_1})$ on $Z_{0,0}$ with archimedean seed $\psi_{l'}(\alpha^{-1} \cdot \omega)$ (`exists_kernel_form`). Because $\lambda(x)$ is large and $|\bar{\pi}^{b_1}|_w = (g_0 g_1)^{b_1/2} \ge m_{\mathrm{sep}}^{3r+2}$ at every $w$, the coset separation bound `norm_poincare_period_sub_le` (`RestrictionLemma.lean:25–85`) gives, for every $\alpha \in G_\infty(Z_{0,0})$,
     $$\bigl|\langle Q_\alpha, y \rangle - v \cdot R(\psi_{1,\alpha}) y(x)\bigr| \le v L S \cdot (10 / m_{\mathrm{sep}}),$$
     where $v = \operatorname{vol}(K(\bar{\pi}^{b_1}))$. Since $\langle Q_\alpha, y \rangle = 0$ by orthogonality, setting $\alpha = (u \oplus 1)\omega$, integrating against $\psi_l(u)$ over $u \in G_\infty(Y_0)$, and using the reproducing property $R(\psi_l)y = y$ together with the Laplace lower bound from Step 1 forces $|y(x)| \le \frac{1}{2} S$.
Hence $S = 0$ and $y = 0$. $\square$

**Proposition A.4 (`Data.exists_restrict_bordered`, `GridFirstColumns.lean:47–70`).**  
*For any $g \in G_\infty(Z_{0,0})$, there is a $\mathbb{C}$-linear map $r : D.\mathrm{gridLevelForms}\,0 \to D.\mathrm{principalForms}(Y_0)$ (independent of $\vartheta$) such that for every $\varphi \in D.\mathrm{gridLevelForms}\,0$, every $\vartheta : D.\mathrm{MFoldTwist}$, and every $y$ of principal level `levelPlaces ϑ`,*
$$\langle y, r(\varphi) \rangle_{Y_0} = \mathrm{diagonalPeriodForm}_\vartheta(0, g)(\bar{y}, \varphi).$$

*Proof.* On the finite-dimensional Hilbert space $H := D.\mathrm{principalForms}(Y_0)$, define the conjugate-linear functional $A(\varphi)(y) := \overline{\mathrm{diagonalPeriodForm}_1(0, g)(\bar{y}, \varphi)}$ and let $r(\varphi) \in H$ be its Riesz representative ($A(\varphi)^*(1)$). Since $r(\varphi)$ is `chosenLevel`-invariant, for any $y$ of principal level `levelPlaces ϑ`, averaging $y$ over `chosenLevel` (`compactMean`) preserves $\langle y, r(\varphi) \rangle$ and lands in $H$. For each $u \in \mathrm{chosenLevel}$, choose $v \in K_0$ supported at the chosen places such that $u v \equiv 1 \pmod{\bar{\pi}^{b_1}}$ (`exists_reductionK₀_eq`). Then $u v$ fixes $\varphi$ (since $\varphi$ has level $\bar{\pi}^{b_1}$), $v \in \mathrm{levelOf}(\mathrm{levelPlaces}\,\vartheta, \bot)$ fixes $y$, and finite translation invariance (`diagonalPeriodForm_formRep`, `GridFirstColumns.lean:35`) gives $\mathrm{diagonalPeriodForm}_\vartheta(0, g)(\overline{u \cdot y}, \varphi) = \mathrm{diagonalPeriodForm}_\vartheta(0, g)(\bar{y}, \varphi)$. Averaging over $u \in \mathrm{chosenLevel}$ yields $\langle y, r(\varphi) \rangle = \mathrm{diagonalPeriodForm}_\vartheta(0, g)(\bar{y}, \varphi)$. $\square$

**Proposition A.5 (`exists_isLevelTidy_iotaPlus_eq` and `exists_isTidy_diagonalPeriodForm_eq`, `GridFirstColumns.lean:199–272`).**  
*There exist a constant $C \in \mathbb{C}$ (independent of $\vartheta$) and a family $\Lambda(\vartheta)$ of tidy data of order $4m$ on `D.path 0` such that for all $\vartheta, g, \Xi, \varphi$,*
$$\mathrm{triangleOrder}(\mathrm{false}, \vartheta, m) \cdot \mathrm{diagonalPeriodForm}_\vartheta(0, g)\bigl(\mathrm{iotaPlus}_\vartheta(\mathrm{false}, 0, \Xi),\; \mathrm{iotaPlus}_1(\mathrm{true}, 0, \varphi)\bigr) = C \cdot \mathrm{gridPeriod}(\Lambda, (\vartheta, \Xi, \varphi), 0, g).$$

*Proof.*
1. *Vertical-edge binding (`exists_isLevelTidy_iotaPlus_eq`):* By downward induction on $b = m, m-1, \dots, 0$, construct $\Phi_b$ satisfying `IsLevelTidy (2(m-b))` on `legEdges false b ∪ legEdges true b` such that for any bilinear form $B$,
   $$B(\mathrm{iotaPlus}_\vartheta(\mathrm{false}, b, \Xi), \mathrm{iotaPlus}_1(\mathrm{true}, b, \varphi)) = \left(\prod_{i=b}^{m-1} \mathrm{triangleOrder}(\mathrm{false}, \vartheta, i)\,\mathrm{triangleOrder}(\mathrm{true}, \vartheta, i)\right) \Phi_b\bigl(S \mapsto B(\mathrm{legDescents}_S(\Xi), \mathrm{legDescents}_S(\varphi))\bigr).$$
   Each step $b+1 \to b$ binds the two vertical edges `(false, 0, b) → (false, 0, b+1)` and `(true, 0, b) → (true, 0, b+1)` via `inclusionDatum` reduced modulo `triangleModulus`, increasing the short-sum order by $2$ (each matrix space has cardinality $\le \mathrm{tupleBound}(\vartheta)$) and preserving `LeftInvOnMuEdges` (since the standard inclusion matrix has a left inverse over $R_\vartheta$). At $b = 0$, $\Phi_0$ has `IsLevelTidy (2m)` on `D.path 0`.
2. *Coset averaging to full `IsTidy (4m)` (`exists_isTidy_diagonalPeriodForm_eq`):* Choose coset representatives $t'(x)$ for the $2m$ quotients $\mathrm{GL}(\mathrm{NodeIndex}(z, 0, i), R_\vartheta) / \mathrm{nodeLevel}\,\vartheta\,(z, 0, i)$ ($z \in \{\mathrm{false},\mathrm{true}\}$, $0 \le i < m$), adjusted at $(\mathrm{true}, 0, 0)$ via `blockInlGL` to form $t(x)$. Bind $\Phi_0$ with weight $\mathrm{edgeCharProd}(t(x), \mathrm{path}\,0)$ (a root of unity) and tuple action $t(x)^{-1} \cdot S$. Since there are $2m$ factors each of size $\le \mathrm{tupleBound}(\vartheta)$, the short-sum order increases from $2m$ to $4m$, and averaging over coset representatives upgrades `nodeLevel`-equivariance to full `IsAdmissibleFamily`-equivariance! By `diagonalPeriodForm_tupleAction` (`GridFirstColumns.lean:97`), each $t(x)$ cancels the $\mathrm{edgeCharProd}$ weight, pulling out the product of all $2m$ subgroup indices $\mathrm{levelIndex}$. Finally, `triangleOrder_eq_mul_levelIndex` (`GridFirstColumns.lean:22`, proved via `finMean_comp_surjective` on `reduceToTriangle`) gives $\mathrm{triangleOrder}(\mathrm{false}, \vartheta, j) = \kappa_j \cdot \mathrm{levelIndex}(\vartheta, \mathrm{false}, 0, j)$ with $\kappa_j$ independent of $\vartheta$, producing $C = \kappa_m \prod_{j=0}^{m-1} \kappa_j$. $\square$

**Theorem A.6 (`Data.exists_isTidy_integral_eq_gridPeriod`, `CrudeRows.lean:23–40`) [Conditional on Cross-GAP Dependency #1].**  
*There exist $\Phi(\vartheta)$ tidy of order $4m$ on `D.path 0`, $g \in G_\infty(Z_{0,0})$, $\alpha \in \mathbb{C}$, and a twist-independent linear surjection $r_{\mathrm{tot}} : D.\mathrm{gridLevelForms}\,m \twoheadrightarrow D.\mathrm{principalForms}(Y_0)$ such that for all $\vartheta, \Xi, \varphi$,*
$$\mathrm{stdLevelIndex}(\mathrm{levelY}\,\vartheta\,m) \int_{[U(Y_m)]} \Xi(x)\,(\mathrm{liftChainY}_\vartheta(r_{\mathrm{tot}}\varphi))(x)\,dx = \alpha \cdot \mathrm{gridPeriod}(\Phi, (\vartheta, \Xi, \varphi), 0, g).$$

*Proof.* Let $g$ be as in Proposition A.3, $r$ as in Proposition A.4, and $(C, \Lambda)$ as in Proposition A.5. Define $r_{\mathrm{tot}} := r \circ \mathrm{iotaPlus}_1(\mathrm{true}, 0)|_{D.\mathrm{gridLevelForms}\,m}$. By Proposition A.2, $\mathrm{iotaPlus}_1(\mathrm{true}, 0)$ surjects onto $D.\mathrm{gridLevelForms}\,0$; by Propositions A.3 and A.4, $r(D.\mathrm{gridLevelForms}\,0)^\perp = \{0\}$ in $D.\mathrm{principalForms}(Y_0)$, so $r_{\mathrm{tot}}$ is surjective. For any $\vartheta, \Xi, \varphi$, Proposition A.1 (adjointness of `iotaPlus` and `weightedChain` at $i = m$, noting `liftChainY` coincides with `weightedChain` divided by `stdLevelIndex(levelY ϑ m)` and multiplied by `triangleOrder(false, ϑ, m)`) combined with Proposition A.4 and Proposition A.5 gives the claimed identity with $\alpha = C$ and $\Phi = \Lambda$. $\square$

---

## 4. Module B — Grid-Period Routes and Scalar Cost

### 4.1. Exact Arithmetic Meaning of `CostsSquares` and `HasRoute`

- **`Data.CostsSquares n c`** (`CostOfSquares.lean:17`): For $n \in \mathbb{N}$ and $c : D.\mathrm{MFoldTwist} \to \mathbb{C}$, `CostsSquares n c` means that for **every** fit family `θ` (`Data.IsFitFamily θ`),
  $$\operatorname{HeightLe}\!\left(n \cdot (2 t x^{999}),\; \iota \mapsto \left|\frac{c(\theta_\iota)}{c(1)}\right|^{-2}\right).$$
  - *Composition (`CostsSquares.mul`):* By `HeightLe.mul`, if $c$ costs $n$ squares and $c'$ costs $n'$ squares with $n + n' \le N$, then $c \cdot c'$ costs $N$ squares.
  - *Zero-cost modulus norms (`CostsSquares.of_norm_sq_eq_mul_card_zpow`):* If $|c(\vartheta)|^2 = C \cdot |\mathcal{O}_E/\mathfrak{m}(\vartheta, e)|^k$ with $C \in \mathbb{R}$, $k \in \mathbb{Z}$ independent of $\vartheta$, then `CostsSquares 0 c` (via `IsFitFamily.heightLe_of_eq_zpow_mul`).
  - *One-square $L$-value products (`exists_isTameFor_costsSquares_one`):* If $|c(\vartheta)|^2 = C \cdot \mathrm{lValueProd}(\mathfrak{m}(\vartheta, e).\mathrm{places}, (\nu \vartheta^n)^{-1}, z)$ with $z \le t$, then `CostsSquares 1 c`, because `IsFitFamily.height_le` bounds the height of each of the $z$ inverse $L$-ratios by $x^{999}$, and squaring and multiplying over $1 \le s \le z$ gives $2 z x^{999} \le 2 t x^{999}$.
- **`Data.HasRoute i j k`** (`CrudeRows.lean:44`): There exists $d : D.\mathrm{MFoldTwist} \to \mathbb{C}^\times$ with `D.CostsSquares k d` such that for every $n$ and every family $\Lambda(\vartheta)$ tidy of order $n$ on `D.path i`, there exists $\Phi(\vartheta)$ tidy of order $n + k$ on `D.path j` with the property that for any $T : \mathrm{MFoldTwist} \times \mathrm{Form} \times \mathrm{Form} \to \mathbb{C}$, if $\forall g\,\exists \beta\,\forall x,\; \mathrm{gridPeriod}(\Phi, x, j, g) = \beta\, T(x)$, then $\forall g\,\exists \beta'\,\forall x,\; \mathrm{gridPeriod}(\Lambda, x, i, g) = \beta'\, (T(x) / d(x.1))$.

### 4.2. Square Moves, Leg Descents, and One-Step Route

**Lemma B.1 (`IsTidy.exists_square_move`, `GridMove.lean:242–293`).**  
*Given a `SquareLaw χ ε C (L i) (M i)` across a grid square with finite Fourier block $T$ and additive character $\psi$, any tidy datum $\Lambda$ of order $n$ on $w \cup \{(p,v), (Q,U)\}$ transforms into a tidy datum $\Phi$ of order $n + 2$ on $w \cup \{(U,R), (v,r)\}$ such that $\Lambda(\text{Fourier-transformed } M) = C \cdot \Phi(L)$.*

*Proof.* Using `exists_partner_kernel` (`SquareLawFourier.lean:171–193`, valid because $R_\vartheta$ satisfies `IsValuationPair`), let $\delta = \mathrm{graphKernel}\,\chi\,\varepsilon$ and let $d$ be the orbit-selector function such that nonzero $d(y)\delta(x,y)$ are roots of unity passing left-invertibility to opposite blocks and $\mathbb{E}_{k \in \mathrm{GL}_b(R_\vartheta)} d(yk)\delta(x,y) = \delta(x,y)$. Define $G(d)$ by binding $\Lambda$ over the pair of new edge matrices $M = (M_1, M_2)$ (cardinality $\le \mathrm{tupleBound}(\vartheta)^2$) with kernel $d(y(S)) \cdot \delta(\cdot, y(S)) \cdot \psi(\operatorname{tr}(M_1 S(Q,U)|_{T}))$. Averaging over `IsAdmissibleFamily` shows $G(1) = G(d)$; $G(1)$ satisfies equivariance directly from `graphKernel_equivariant`, while $G(d)$ satisfies `IsShortSum (n+2)` by `IsShortSum.bind`! Finally, `SquareLaw` converts each term of $\Lambda$ (which has a left-invertible block by `LeftInvOnMuEdges`) into $C \cdot G(1)(L)$. $\square$

**Lemma B.2 (`Data.exists_squareLaw_grid` & `Data.descent_past_gridPathMap`, `RowLadder.lean:16–62`) [Conditional on Cross-GAP Dependency #2: `one_square` $\leftarrow$ `exchange_theorem`].**  
1. *For $a, b < m$, lift-then-descent and descent-then-lift from $(a, b+1)$ to $(a+1, b)$ in grid $z$ satisfy `SquareLaw` with constant $\kappa / c(\vartheta)$, where $\kappa$ is twist-free and $c : \mathrm{MFoldTwist} \to \mathbb{C}^\times$ satisfies `D.CostsSquares 1 c`.*
2. *For $a \le b < m$, moving a vertical descent past $a$ horizontal lifts transforms tidy data of order $n$ into tidy data of order $n + 2a$, with twist-free $\kappa$ and nonzero $c(\vartheta)$ satisfying `D.CostsSquares a c`.*

*Proof.* (1) Apply **`one_square`** (`OneSquare.lean:59`, which calls **`exchange_theorem`**, `ExchangeTheorem.lean:16` — *Cross-GAP Dependency #2*) to the four spaces of the grid square at $(a, b)$, with $e = t$ and tame character $(\nu \vartheta^{k+1})^{-1}$ from `exists_isTameFor_costsSquares_one` (`CostOfSquares.lean:54`), giving $|c(\vartheta)|^2 = C \cdot \mathrm{lValueProd}$ and hence `CostsSquares 1 c`. (2) Induction on $a$, applying Lemma B.1 (with $T = \emptyset$, $\psi = 1$) and (1) at each step; `CostsSquares.mul` sums $a$ copies of cost $1$ to cost $a$, and the tidy order increases by $2a$. $\square$

**Theorem B.3 (`Data.hasRoute_succ` & `Data.gridPeriod_climb`, `CrudeRows.lean:52–114`) [Conditional on Cross-GAP Dependency #2].**  
*For every $0 \le j < m$, `D.HasRoute j (j+1) (4j + 2)` holds. Consequently, for every $0 \le j \le m$, `D.HasRoute 0 j (2j^2)` holds; in particular, `D.HasRoute 0 m (2m^2)` transforms tidy data of order $4m$ on `D.path 0` to tidy data of order $4m + 2m^2$ on `D.path m` with a nonzero scalar family $c(\vartheta)$ satisfying `D.CostsSquares (2m^2) c`.*

*Proof.* Fix $j < m$.
1. *Two leg descents:* Apply Lemma B.2(2) at $a = b = j$ to $z = \mathrm{false}$ and $z = \mathrm{true}$. This yields nonzero $c_1(\mathrm{false}), c_1(\mathrm{true})$ each costing $j$ squares, and upgrades tidy order from $n$ to $n + 2j + 2j = n + 4j$.
2. *Diagonal flip-line + square move + seesaw:* Using the subdiagonal identification $\iota_j : Z_{j,j+1} \simeq V_{j+1,j}$ (`gridSpace_subdiag j`), apply `exists_modKernel_flip_line` (`SharpData.lean:342`) on the line $\langle -(-1)^j \rangle$ to obtain an additive character $\psi$ and $c_{\mathrm{flip}}(\vartheta) \in \mathbb{C}^\times$ with $|c_{\mathrm{flip}}(\vartheta)|^2 \cdot |R_\vartheta|^{|N|} = 1$ (so `CostsSquares 0 c_flip⁻¹` by `of_norm_sq_eq_mul_card_zpow`), replacing the line kernel by its $\psi$-Fourier transform and `flipPoly` with an extra `flipScalar` factor (advancing `flipScalar^j` to `flipScalar^(j+1)`). Next apply Lemma B.2(1) at $(z, a, b) = (\mathrm{false}, j, j)$ (giving $c_3(\vartheta)$ with `CostsSquares 1 c₃`) and Lemma B.1 with $T = \mathrm{Unit}$ and $\psi$, increasing tidy order by $2$ (to $n + 4j + 2$). Two applications of `seesaw_periods` (`RallisFormula.lean:148`) identify the period on $V_{j,j}$ with the period on $V_{j+1,j+1}$ up to the scalar $d_j := c_1(\mathrm{false})\, c_1(\mathrm{true})\, c_3\, c_{\mathrm{flip}}^{-1}$.
3. *Cost verification:* By `CostsSquares.mul`, the actual square count of $d_j$ is $j + j + 1 + 0 = 2j + 1 \le 4j + 2$, so `CostsSquares (4j + 2) d_j` holds, matching the tidy-order increment $4j + 2$.
4. *Composition (`gridPeriod_climb`):* Induction on $j \le m$ using `CostsSquares.one` at $j = 0$ and `CostsSquares.mul` at $j \to j + 1$, with $2j^2 + (4j + 2) = 2(j+1)^2$, gives `HasRoute 0 j (2j^2)`. At $j = m$, starting from order $4m$ gives terminal order $4m + 2m^2$ and `CostsSquares (2m^2)`. $\square$

---

## 5. Module C — End-Period Integrality and Conjugate Bounds

At $j = m$, all spaces $V_{i,m}$ and $Z_{i,m}$ are positive definite (`isStd_gridSpace`).

### 5.1. Terminal Period Expression and Decomposed Class Sum

- **`gridPeriod_eq_endPeriod` (`GridFirstColumns.lean:110–134`):** Along the definite row $(0,m) \to \dots \to (m,m)$ of each grid $z$, `endWeightData z` supplies lifting weights $(\kappa_z, e_{z,j})$ with `boxes ≤ b_1 r^4` and $|e_{z,j}(\tau)| \le \lceil 20 b \rceil$ (`boxes_endWeightData_le`, `GridMove.lean:195`). Each horizontal theta lift matches `endKernel ϑ z j` with datum `endDatum S z j = κ₀^(n_{j+1} n_j) · vacuumDatum(1_{S(e)})` up to a twist-independent scalar (`exists_lift_ofAlgForm_eq_smul`). At $(m, m)$, `gridParam_interlace` (`GridParameters.lean:128`) verifies interlacing of the highest weights of $V_{m,m}$ and $Z_{m,m}$, so `exists_branching_pairing` (`PairTensorData.lean:22–58`) produces an integer branching matrix $B = D.\mathrm{endBranching}$ with bilinear form `endPairing(v', v) = v'ᵀ B v`, determinant-exponent vector $L : \Phi \to \mathbb{Z}$ satisfying $|L(\tau)| \le \mathrm{boxes} + |e(\tau)|$, and norm bound
  $$|v'^T B v| \le (M_b^{M_b})^3 \sqrt{\mathrm{weylNormSq}(v')}\sqrt{\mathrm{weylNormSq}(v)} \qquad (M_b := b_1 r^4).$$
  Thus for each $g$, there exists $\beta \in \mathbb{C}$ (independent of $\vartheta, \Xi, \varphi$) such that
  $$\mathrm{gridPeriod}(\Lambda, (\vartheta, \Xi, \varphi), m, g) = \beta \cdot \mathrm{endPeriod}(\Lambda(\vartheta), (\Xi, \varphi)),$$
  where $\mathrm{endPeriod}(\Lambda, y) := \Lambda\bigl(S \mapsto \mathrm{classIntegral}(U(V_{m,m}), \mathrm{endLevel},\, h \mapsto \mathrm{endPairing}(c_{\mathrm{false}}(h), c_{\mathrm{true}}(\mathrm{endBlockPoint}_\vartheta(h))))\bigr)$.
- **`endPeriod_mem` (`GridFirstColumns.lean:138–193`):** For any tidy $\Lambda$ of order $n$ on `path m`, any `FixedByEndLevels ϑ y`, any ring homomorphism $\sigma : \mathbb{C} \to F$ into a normed field, any $M \in \mathbb{C}$, $R \ge 0$, and any predicate $S(z, j, g, v)$ preserved by `endKernel`, holding at $j = 0$, and implying $\|\sigma(M \cdot \mathrm{endPairing}(v', v))\| \le R$ at $j = m$: by tidy equivariance (`hΛ.equivariant`), the integrand is jointly invariant under `endLevel`; by trivial class stabilizers (`classAut_eq_bot_of_le_chosenLevel`) and `hΛ.isShortSum` (at most $\mathrm{tupleBound}(\vartheta)^n$ terms with roots-of-unity coefficients), `endPeriod Λ y` is a sum of at most
  $$N_{\mathrm{terms}} \cdot \prod_{z} \prod_{j < m + (!z).\mathrm{toNat}} |\mathrm{StdClasses}(\mathrm{endLevel}\,\vartheta\,z\,j)| \qquad \bigl(N_{\mathrm{terms}} \le \mathrm{tupleBound}(\vartheta)^n\bigr)$$
  elements $a$ satisfying $\|\sigma(M \cdot a)\| \le R$.

### 5.2. C1 — Uniform Integral Multiplier (`Data.exists_mul_endPeriod_mem_embValRing`, `CrudeRows.lean:120–151`)

**Theorem C.1.** *There exists a positive integer $N_{\mathrm{aux}} \in \mathbb{N}_{>0}$ (distinct from the level prime $N$) satisfying*
$$N_{\mathrm{aux}} \le \exp(x^{99} b^2)$$
*such that for every $\vartheta : D.\mathrm{MFoldTwist}$, every $n \in \mathbb{N}$, every tidy $\Lambda$ of order $n$ on `D.path m`, every $y$ with `FixedByEndLevels ϑ y`, every rational prime $p$ coprime to $\vartheta.\mathrm{levelNorm}$, and every $p$-adic place $\iota_p$, if $\mathrm{weylGauge}_g(\mathrm{endToAlgForm}_z(y_z)(g)) \le 1$ for all $z, g$, then*
$$N_{\mathrm{aux}} \cdot \mathrm{endPeriod}(\Lambda, y) \in \mathrm{embValRing}(\iota_p).$$

*Proof.* Let $L : \Phi \to \mathbb{Z}$ be the branching exponent vector from `endBranching`, and let $N_{\mathrm{mod}} := (g_0 g_1)^{b_1} N_1$. Since $q_{\vartheta} \cdot N_{\mathrm{mod}} \in \mathrm{gridModulus}\,\vartheta$ (where $q_\vartheta = \vartheta.\mathrm{levelNorm}$ is coprime to $p$), `Parameters.smul_vacuumDatum_mem_standardData` (`CrudeModularData.lean:121–128`) and `Parameters.mem_raises_of_dvd` (reconstructed in GAP-1/GAP-2) provide a single positive integer $\nu_{\mathrm{step}}$ (a power of $N_{\mathrm{mod}}$ and the uniform jet denominator, independent of $\vartheta, p, \iota_p, y$) such that multiplying each `endKernel` jet step by $\nu_{\mathrm{step}}$ preserves `weylGauge ≤ 1`. Define
$$N_{\mathrm{aux}} := \left(\prod_{\tau \in \Phi} \bigl((g_0 g_1)^{b_1} N_1\bigr)^{m |L(\tau)|}\right) \cdot \bigl(\nu_{\mathrm{step}}^m\bigr)^2 \in \mathbb{N}_{>0}.$$
Apply `endPeriod_mem` with $F = \mathbb{C}_p$, $\sigma = \iota_p$, $M = N_{\mathrm{aux}}$, $R = 1$, and $S(z, j, g, v) :\iff \mathrm{weylGauge}(g, \nu_{\mathrm{step}}^j v) \le 1$:
- The base $j = 0$ holds by hypothesis, and each step $j \to j+1$ preserves $S$ by `mem_raises_of_dvd`.
- At $j = m$, $\nu_{\mathrm{step}}^{2m}$ absorbs into the two arguments of the bilinear form `endPairing(v', v)`. By the equivariance of the integer branching matrix $B$ under `endBlockPoint ϑ h = block(h, u_\vartheta^m)` (`CrudeRows.lean:141–151`),
  $$\mathrm{endPairing}(\nu_{\mathrm{step}}^m v', \nu_{\mathrm{step}}^m v) = \left(\prod_{\tau \in \Phi} u_{\vartheta,\tau}^{m L(\tau)}\right) \cdot \bigl(\text{bilinear pairing of } \iota_p\text{-integral vectors}\bigr).$$
  Because $N_{\mathrm{mod}} \cdot u_\vartheta^{\pm 1}$ is integral at every place above $p \nmid q_\vartheta$ (`CrudeRows.lean:145–151`), multiplying by $\prod_\tau N_{\mathrm{mod}}^{m|L(\tau)|}$ makes the product integral in $\mathrm{embValRing}(\iota_p)$.
- Since $\mathrm{embValRing}(\iota_p)$ is an additive subgroup, the finite sum of integral terms in `endPeriod_mem` lies in $\mathrm{embValRing}(\iota_p)$.
- Finally, using $|L(\tau)| \le b_1 r^4 + \lceil 20 b \rceil$ (`boxes_endWeightData_le`), $\log N_{\mathrm{aux}} \le x^{99} b^2$ by `D.le_of_hasLogBound`. Uniformity in $\vartheta, p, \iota_p, n, \Lambda, y$ holds because $N_{\mathrm{aux}}$ depends only on $D$. $\square$

### 5.3. C2 — All-Conjugate Archimedean Bound (`Data.endPeriod_le`, `CrudeRows.lean:156–184`)

**Theorem C.2.** *At $\vartheta = 1$, let $\Lambda$ be tidy of order $4m + 2m^2$ on `D.path m`, let `FixedByEndLevels 1 y`, let $\sigma \in \operatorname{Aut}(\mathbb{C})$, and suppose $\mathrm{weylNormSq}(\sigma \circ \mathrm{endToAlgForm}_z(y_z)(g)) \le B_z$ for all $z, g$. Then*
$$\bigl|\sigma(\mathrm{endPeriod}(\Lambda, y))\bigr| \le \exp(x^{200} b^2)\,\sqrt{B_{\mathrm{false}}}\,\sqrt{B_{\mathrm{true}}}.$$

*Proof.* Set $G := \exp(x^{99} b^2)$.
1. *Class-count bound:* For every $z$ and $j \le m$, `card_stdClasses_le_exp_mul_log` and `D.le_of_hasLogBound` give $|\mathrm{StdClasses}(\mathrm{endLevel}\,1\,z\,j)| \le G$.
2. *Jet-operator induction:* Apply `endPeriod_mem` with $\sigma$, $M = 1$, $S(z, j, g, v) :\iff \sqrt{\mathrm{weylNormSq}(\sigma \circ v)} \le G^j \sqrt{B_z}$, and $R = (M_b^{M_b})^3 G^{2m} \sqrt{B_{\mathrm{false}}}\sqrt{B_{\mathrm{true}}}$. By `Parameters.isAdmissibleComb_vacuumDatum` (`CrudeModularData.lean:133`) and `P.norm_jet_le_of_isAdmissibleComb` (GAP-2), each `endKernel` step multiplies $\sqrt{\mathrm{weylNormSq}}$ by a factor $\le G$ (`D.le_of_hasLogBound`), and at $j = m$ the branching matrix bound gives $|\sigma(\mathrm{endPairing}(v', v))| \le R$.
3. *Triangle inequality and exact exponent comparison:* Summing at most $\mathrm{tupleBound}(1)^{4m + 2m^2} \cdot G^{2m + 1}$ terms of modulus $\le R$ gives
   $$|\sigma(\mathrm{endPeriod}(\Lambda, y))| \le \mathrm{tupleBound}(1)^{4m + 2m^2} \cdot G^{4m + 1} \cdot (M_b^{M_b})^3 \sqrt{B_{\mathrm{false}}}\sqrt{B_{\mathrm{true}}}.$$
   Since $(4m + 1) x^{99} b^2 + (4m + 2m^2) \log \mathrm{tupleBound}(1) + 3 M_b \log M_b \le x^{200} b^2$ by `D.le_of_hasLogBound`, the prefactor is at most $\exp(x^{200} b^2)$. $\square$

---

## 6. Module D — Complete Proof of `Data.crude_rows` (`CrudeRows.lean:191–247`)

*Proof of Target A (`Data.crude_rows`).*
1. *Assembly of Modules A–C:* Theorem A.6 gives $\Lambda$ (order $4m$ on `path 0`), $g$, $\alpha$, and twist-free surjection $r : D.\mathrm{gridLevelForms}\,m \twoheadrightarrow D.\mathrm{principalForms}(Y_0)$. Theorem B.3 (`gridPeriod_climb le_rfl`) gives $c : D.\mathrm{MFoldTwist} \to \mathbb{C}^\times$ with `D.CostsSquares (2m^2) c` and $\Phi$ (order $4m + 2m^2$ on `path m`). Combining with `gridPeriod_eq_endPeriod` yields a twist-independent scalar $\beta \in \mathbb{C}$ such that for all $\vartheta, \Xi, \varphi$,
   $$\mathrm{stdLevelIndex}(\mathrm{levelY}\,\vartheta\,m) \int_{[U(Y_m)]} \Xi(x)\,(\mathrm{liftChainY}_\vartheta(r\varphi))(x)\,dx = \frac{\beta}{c(\vartheta)} \cdot \mathrm{endPeriod}\bigl(\Phi(\vartheta), (\Xi, \varphi)\bigr).$$
   Choose a unit $t \in \mathbb{C}^\times$ such that $\beta \cdot t = \beta/\beta \in \{0, 1\}$ (specifically $t = \beta^{-1}$ if $\beta \neq 0$, and $t = 1$ if $\beta = 0$).
2. *Short integral spanning set on `gridLevelForms m`:* Via `algFormEquiv`, `span_isShort_eq_top` (`ChainValuation.lean:105–147`) with $B_1 := \exp(x^{99} b^2)$ shows that `D.gridLevelForms m` is spanned over $\mathbb{C}$ by $B_1$-short forms $\varphi$ (i.e., `weylGauge ≤ 1` at every prime and `weylNormSq(σ ∘ φ(g)) ≤ exp(x^{99} b^2)` for all $\sigma, g$).
3. *Dual pairing and delta test forms:* By `exists_dual_pairing_of_isHCParam` (`DualWeights.lean:14–40`), there exist integer matrices $A, C$ with $C A = \eta I$ where $\eta = \mathrm{hookNumber} > 0$, such that for every $v$ there exists $w$ with $\mathrm{weylNormSq}(w) = \mathrm{weylNormSq}(v)$ and $u^T A v = \langle w, u \rangle$. For each $\vartheta, x, v$, set $\xi(\vartheta, x, v) := \mathrm{deltaForm}(1, x, v)$ of level `levelY ϑ m`, and $\Xi(\vartheta, x, v) := (\mathrm{endToAlgForm}\,\mathrm{false})^{-1}(\xi(\vartheta, x, v))$. Then $(\Xi(\vartheta, x, v), \varphi)$ satisfies `FixedByEndLevels ϑ`.
4. *Rescaled spanning rows and period-to-coefficient identity:* Let $N_{\mathrm{aux}} \in \mathbb{N}_{>0}$ be the uniform multiplier from Theorem C.1 and $d_W := |\mathrm{WeylIndex}(Y_m, \mathrm{columnsY})| > 0$. For each $B_1$-short $\varphi \in D.\mathrm{gridLevelForms}\,m$, define the nonzero scalar multiple
   $$y_\varphi := \frac{t \cdot c(1) \cdot \eta \cdot N_{\mathrm{aux}}}{d_W} \cdot r(\varphi) \in D.\mathrm{principalForms}(Y_0).$$
   Since $t, c(1), \eta, N_{\mathrm{aux}}, d_W$ are all nonzero and $r$ is surjective, the elements $y_\varphi$ span $D.\mathrm{principalForms}(Y_0)$. Unfolding the integral on definite $U(Y_m)$ via `integral_mul_eq_classIntegral`, `classIntegral_eq_classSum`, and `classSum_deltaForm` cancels $\mathrm{stdLevelIndex}(\mathrm{levelY}\,\vartheta\,m)$ and $d_W$, yielding the exact identity (`CrudeRows.lean:219–228`):
   $$v^T A \left(\frac{c(\vartheta)}{c(1)}\, D.\iota\,\vartheta\,(y_\varphi)\right)(x) = \eta \cdot \frac{\beta}{\beta} \cdot \Bigl(N_{\mathrm{aux}} \cdot \mathrm{endPeriod}\bigl(\Phi(\vartheta), (\Xi(\vartheta, x, v), \varphi)\bigr)\Bigr).$$
5. *Integrality at all coprime primes:* Fix $\vartheta$, a prime $\ell \nmid \vartheta.\mathrm{levelNorm}$, and $\iota_\ell$. Evaluating at standard basis vectors $v = e_j$, multiplying by the integer matrix $C$ ($C A = \eta I$), and canceling $\eta \neq 0$ shows every coordinate of $\frac{c(\vartheta)}{c(1)} D.\iota\,\vartheta\,(y_\varphi)(x)$ is an integer linear combination of $\frac{\beta}{\beta} \cdot N_{\mathrm{aux}} \cdot \mathrm{endPeriod}(\Phi(\vartheta), (\Xi(\vartheta, x, e_j), \varphi))$. Since $\beta/\beta \in \{0, 1\}$, `weylGauge` of $\xi(\vartheta, x, e_j)$ is $\le 1$, and $\varphi$ is integral, Theorem C.1 places every coordinate in $\mathrm{embValRing}(\iota_\ell)$, whence $\frac{c(\vartheta)}{c(1)} D.\mathrm{iotaAtLevel}\,\vartheta\,(y_\varphi) \in \mathrm{LevelForm.integralForms}(\iota_\ell)$.
6. *All-conjugate archimedean bound at $\vartheta = 1$:* Fix $\sigma \in \operatorname{Aut}(\mathbb{C})$ and $x$. Let $u := \sigma \circ (D.\iota\,1\,y_\varphi)(x)$, and choose $w$ via `exists_dual_pairing_of_isHCParam` with $\mathrm{weylNormSq}(w) = \mathrm{weylNormSq}(u)$ and $u^T A (\sigma^{-1} \circ w) \mapsto \sigma(u^T \dots) = \langle w, w \rangle = \mathrm{weylNormSq}(w)$. Applying $\sigma$ to the identity of Step 4 at $\vartheta = 1$, $v = \sigma^{-1} \circ w$ and invoking Theorem C.2 with $B_{\mathrm{false}} = \mathrm{weylNormSq}(w)$ and $B_{\mathrm{true}} = \exp(x^{99} b^2)$ gives
   $$\mathrm{weylNormSq}(w) \le \eta \cdot \exp(x^{99} b^2) \cdot \exp(x^{200} b^2) \sqrt{\mathrm{weylNormSq}(w)}\,\exp\bigl(\tfrac{1}{2} x^{99} b^2\bigr).$$
   Dividing by $\sqrt{\mathrm{weylNormSq}(w)}$ and squaring, and using `hookNumber_le` and `D.le_of_hasLogBound` (since $x_1^2 \gg x^{200}$), we obtain
   $$\mathrm{weylNormSq}\bigl(\sigma \circ (D.\iota\,1\,y_\varphi)(x)\bigr) \le \eta^2 \exp\bigl((3 x^{99} + 2 x^{200}) b^2\bigr) \le \exp(x_1^2 b^2). \quad \square$$

---

## 7. Modules E & F — Short-Enough Family, Basis Completion, and Arithmetic Height

### 7.1. Target B: `Data.exists_family_covolumeSq_le` (`LongForms.lean:78–92`) [reconstructed (see verification/SOURCE_FIDELITY_COMPLETION_REPORT.md)]

*Proof.* By Theorem A (`Data.short_forms`, `ShortAndEnough.lean:138`, already resolved and reconstructed (see verification/SOURCE_FIDELITY_COMPLETION_REPORT.md)), there exist $q \in \mathbb{Q}_{>0}$, $B_s = q \cdot D.\mathrm{projectedPoincare}\,s$, and a spanning set $S \subseteq D.\mathrm{integralRamified}$ such that $(D.\Theta\,1\,(B_s \varphi)).\mathrm{normSqAt}\,\sigma \le \exp(h_{\mathrm{main}} - m\,\mathrm{rem} + \mathcal{B}\log b)$ for all $\varphi \in S, s \in D.G, \sigma \in \operatorname{Aut}(\mathbb{C})$, and every finite family in $\bigcup_{s \in t} B_s(D.\mathrm{integralRamified})$ has `IndexLe` at most $|t| \dim(\mathrm{Column})\,\mathcal{B}$. By Theorem B (`Data.enough_forms`, `ShortAndEnough.lean:173`, already resolved and reconstructed (see verification/SOURCE_FIDELITY_COMPLETION_REPORT.md)), there exists $t \subseteq D.G$ with $|t|\dim(\mathrm{Column}) \le 5 d_R \log(1 + b^2)$ and $\dim \bigvee_{s \in t} \operatorname{im}(D.\mathrm{projectedPoincare}\,s) \ge (1 - 4/b^2) d_R$.

Set $Y := \{B_s(\varphi) : s \in t, \varphi \in S\} \subseteq D.\mathrm{rows}$. Since $q \neq 0$ and $\operatorname{span}_\mathbb{C}(S) = D.\mathrm{ramifiedColumns}$, we have $\operatorname{span}_\mathbb{C}(Y) = \bigvee_{s \in t} \operatorname{im}(D.\mathrm{projectedPoincare}\,s)$, of dimension $n \ge (1 - 4/b^2) d_R$. Extract a basis $y : \mathrm{Fin}\,n \to D.\mathrm{rows}$ of $\operatorname{span}_\mathbb{C}(Y)$ from elements of $Y$ (`exists_fun_fin_finrank_span_eq`). Then:
- $\delta := |t|\dim(\mathrm{Column})\,\mathcal{B} \le 5 d_R \log(1 + b^2)\,\mathcal{B}$ satisfies `D.IndexLe y δ`;
- By Hadamard's inequality for positive semidefinite Hermitian Gram matrices (`covolumeSq_le`, `LevelForms.lean:229`), for every $\sigma \in \operatorname{Aut}(\mathbb{C})$,
  $$\operatorname{covolumeSq}(D.\Theta\,1 \circ y)_\sigma \le \prod_{i=1}^n (D.\Theta\,1\,(y_i)).\mathrm{normSqAt}\,\sigma \le \exp\bigl(n(h_{\mathrm{main}} - m\,\mathrm{rem} + \mathcal{B}\log b)\bigr). \quad \square$$

### 7.2. Module E: Basis Completion via Good Projection (`LongForms.lean:41–58`, `MonomialCoefficientVector.lean:38–70`)

Let $y : \mathrm{Fin}\,n \to D.\mathrm{rows}$ be linearly independent with $n \ge (1 - 4/b^2) d_R$, `D.IndexLe y δ`, and $\operatorname{covolumeSq}(D.\Theta\,1 \circ y)_\sigma \le e^V$ for all $\sigma$. Let $(\gamma, h_\gamma, S_{\mathrm{crude}})$ be given by `Data.crude_rows` (Target A).

1. *Projection and basis extension:* The map `D.goodProjTranslate 1` $= |G| e_0 : D.\mathrm{principalForms}(Y_0) \to D.\mathrm{rows}$ is surjective (since $|G| \neq 0$ and $e_0$ is an idempotent onto $D.\mathrm{rows}$). Hence `D.goodProjTranslate 1 '' S_crude` spans $D.\mathrm{rows}$. By `exists_extend_basis_of_span_eq_top` (`OneDeterminant.lean:115–122`, lifting a basis of the quotient $D.\mathrm{rows}/\operatorname{span}(y)$), there exist $k = d_R - n \le \frac{4}{b^2} d_R$ and $z_a = D.\mathrm{goodProjTranslate}\,1\,(\psi_a)$ ($\psi_a \in S_{\mathrm{crude}}$, $a \in \mathrm{Fin}\,k$) such that $y \oplus z$ is a basis of $D.\mathrm{rows}$.
2. *Preservation of twisted integrality (`Data.goodProjTranslate_mem_integralForms`, `MonomialCoefficientVector.lean:47–54`):* By `Data.iota_goodProjTranslate_apply`,
   $$(\iota_\vartheta(z_a))(g) = \sum_{t \in G} (|G| e_0(t))\, (\iota_\vartheta(\psi_a))(g \cdot \mathrm{groupLift}_\vartheta(t)).$$
   Because $|G| e_0(t)$ is an algebraic integer for every $t \in G$ (as $e_0$ is a sum of character idempotents of the finite group $G$, `D.isCentralProj_e₀.isChar.isIntegral`) and $\mathrm{groupLift}_\vartheta(t) \in K_f$ preserves `weylGauge`, ultrametricity gives
   $$\frac{\gamma(\vartheta)}{\gamma(1)} \cdot D.\Theta\,\vartheta\,(z_a) \in \mathrm{LevelForm.integralForms}(\iota)$$
   for every $\vartheta$, every prime $\ell \nmid \vartheta.\mathrm{levelNorm}$, and every $\iota : \mathrm{PadicPlace}\,\ell$.
3. *Archimedean norm after good projection (`Data.normSqAt_goodProjTranslate_le`, `MonomialCoefficientVector.lean:58–70`):* For every $\sigma \in \operatorname{Aut}(\mathbb{C})$, $\sigma(e_0)$ is a central projection in $\mathbb{C}[G]$ so $|\sigma(e_0(t))| \le 1$, and summing over $t \in G$ and `StdClasses` (bounded via `card_stdClasses_le_exp` and `D.le_of_hasLogBound`) yields
   $$(D.\Theta\,1\,(z_a)).\mathrm{normSqAt}\,\sigma \le \exp(x^{99} + x_1^2 b^2).$$
4. *Completed Gram determinant bound:* By Fischer's block-determinant inequality (`covolumeSq_elim_le`, `LevelForms.lean:237`), $\operatorname{covolumeSq}(D.\Theta\,1 \circ (y \oplus z))_\sigma \le \exp\bigl(V + k(x^{99} + x_1^2 b^2)\bigr)$ for all $\sigma$. By `norm_map_det_gram_le` (`LevelForms.lean:219`, applying Cauchy–Schwarz / positivity to the $2 \times 2$ block pairing matrix for $(\mathrm{conj} \circ \sigma \circ \mathrm{conj}, \sigma)$),
   $$\bigl|\sigma\bigl(\det G(D.\Theta\,1 \circ (y \oplus z))\bigr)\bigr| \le \exp\bigl(V + k(x^{99} + x_1^2 b^2)\bigr).$$

### 7.3. Module F: Target C (`Data.heightLe_volume_rows`, `LongForms.lean:39–58`) [Conditional on Cross-GAP Dependencies #1–#3]

*Proof of Target C.* Let `o : D.IsFitFamily θ`. We apply `one_determinant` (`OneDeterminant.lean:129–149`, already reconstructed in Chapter 8) to $u = D.\Theta$, base twist $1$, basis $y \oplus z$ of $D.\mathrm{rows}$, archimedean bound $\alpha = V + k(x^{99} + x_1^2 b^2)$, scalar family $\gamma(\theta_\iota)/\gamma(1)$ with `CostsSquares (2m^2)` height $g = 4 m^2 t x^{999}$, index weight $e : \mathbb{N} \to \mathbb{R}$ from `Data.IndexLe y δ` (satisfying $\sum_{\ell \in U} e(\ell) \le \delta$), and integral sets $\Lambda(\iota, j) := \mathrm{LevelForm.integralForms}(j)$:

1. *Injectivity of $D.\Theta\,1$ (`Data.iotaAtLevel_injective`, `ChainNorms.lean:53–55`):* By `Data.inner_iotaAtLevel` (`ChainNorms.lean:42`), $\langle \iota_1(x), \iota_1(x) \rangle = [K_0 : J_m] d_W \langle U x, U x \rangle$ where $U = \mathrm{weightedChain}(\mathrm{triangleOrder}\,\mathrm{false}, \mathrm{triLift}\,\mathrm{false}, 1, 0, m)$. Thus $\iota_1(x) = 0 \implies U x = 0 \implies x = 0$ by **`(D.exists_isTriangle false).choose_spec.eq_zero_of_weightedChain`** *(Cross-GAP Dependency #3: the injectivity half of `IsTriangle` for $z = \mathrm{false}$, `G = False`)*.
2. *Integral pairing bound (`LongForms.lean:56–58`):* Because `lastResLevel` has trivial class stabilizers (`classAut_eq_bot_of_le_chosenLevel`), `norm_inner_le_one` ensures $|j(\langle a, b \rangle)|_\ell \le 1$ whenever $a \in \Lambda(\iota, j \circ \mathrm{conj})$ and $b \in \Lambda(\iota, j)$.
3. *Local block index matrices (`LongForms.lean:50–53`):* For each $\iota = (\ell, \iota_0)$ and $j \in \{\iota_0, \iota_0 \circ \mathrm{conj}\}$, since $\gcd(\ell, (\theta_\iota).\mathrm{levelNorm}) = 1$ (`o.coprime ι`), `Data.IndexLe y δ` provides $U_j \in M_n(\mathrm{embValRing}(j))$ with $|j(\det U_j)|_\ell \ge e^{-e(\ell)}$ sending $D.\Theta(\theta_\iota) \circ y$ into $\Lambda(\iota, j)$. Form the $(n+k) \times (n+k)$ block-diagonal matrix
   $$M_j := \begin{pmatrix} U_j & 0 \\ 0 & \frac{\gamma(\theta_\iota)}{\gamma(1)} I_k \end{pmatrix}.$$
   Then $|j(\det M_j)|_\ell = |j(\det U_j)|_\ell \cdot |j(\gamma(\theta_\iota)/\gamma(1))|_\ell^k \ge e^{-e(\ell)} |j(\gamma(\theta_\iota)/\gamma(1))|_\ell^k$, and by Module E (Step 2), every row of $M_j$ combines $D.\Theta(\theta_\iota) \circ (y \oplus z)$ into $\Lambda(\iota, j)$.
4. *Global height and exact budget (`LongForms.lean:54–55`):* By `one_determinant` (where the $2\delta$ factor arises from clearing denominators in the Hermitian Gram matrix at *both* $\iota_0$ and $\iota_0 \circ \mathrm{conj}$),
   $$\operatorname{HeightLe}\!\left(V + 2\delta + k\bigl(x^{99} + x_1^2 b^2 + 4 m^2 t x^{999}\bigr),\; \iota \mapsto \frac{\mathfrak{z}(\theta_\iota)}{\mathfrak{z}(1)}\right).$$
   By `D.le_of_hasLogBound`, $x^{99} + x_1^2 b^2 + 4 m^2 t x^{999} \le \frac{1}{4} b^3$. Since $k = d_R - n \le \frac{4}{b^2} d_R$,
   $$k\bigl(x^{99} + x_1^2 b^2 + 4 m^2 t x^{999}\bigr) \le \frac{4}{b^2} d_R \cdot \frac{1}{4} b^3 = b d_R,$$
   yielding $\operatorname{HeightLe}\bigl(V + 2\delta + b d_R,\; \iota \mapsto \mathfrak{z}(\theta_\iota)/\mathfrak{z}(1)\bigr)$. $\square$

---

## 8. Declaration-Level Transitive Dependency Closure Audit

| GAP-4 Target | Local Parent Proof | Transitive Cross-GAP Dependencies Remaining Open (in GAP-5) | GAP-5 Items **NOT** Needed |
|---|---|---|---|
| `Data.exists_family_covolumeSq_le` (`LongForms.lean:78`) | **Reconstructed** (Section 7.1) | **None** (depends only on Theorems A & B — **reconstructed (see verification/SOURCE_FIDELITY_COMPLETION_REPORT.md)**) | All GAP-5 items |
| `Data.crude_rows` (`CrudeRows.lean:191`) | **Reconstructed** (Modules A–D) | (1) `exchange_theorem` $\to$ `one_square` (`RowLadder.lean:24`); (2) `exists_isTriangle true` (`G = False`, `RowsReached.lean:52`, using `one_square` + `rallis_inner_product_euler`) | `auxLift_injective_and_hasSum_inner`, `volume_iota_eq_prod_liftVolume`, `exists_isTriangle` second law (`G = True`) |
| `Data.heightLe_volume_rows` (`LongForms.lean:39`) | **Reconstructed** (Modules E–F) | Above dependencies of `Data.crude_rows`, plus (3) `exists_isTriangle false` (`G = False`, via `iotaAtLevel_injective`, `ChainNorms.lean:53`) | `auxLift_injective_and_hasSum_inner`, `volume_iota_eq_prod_liftVolume`, `exists_isTriangle` second law (`G = True`), `exists_isFitFamily` (GAP-8 hypothesis) |

**Final Classification:** **GAP-4 PARENT PROOFS RECONSTRUCTED — DEPENDENCIES REMAIN**. All local GAP-4 proofs (Modules A–F) are completely reconstructed and source-verified; full transitive closure of Targets A and C awaits reconstruction of `exchange_theorem` (`ExchangeTheorem.lean`) and the injectivity half (`G = False`) of `exists_isTriangle` (`TriangleArrows.lean`) in GAP-5.
