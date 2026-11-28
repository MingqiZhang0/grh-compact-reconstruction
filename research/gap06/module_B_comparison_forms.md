# GAP-6 Module B — Integral Comparison Forms and Tested Orthogonality

**Status:** **MATHEMATICALLY RECONSTRUCTED**  
**Authoritative Frozen Source:** `grh-lean/grh-compact/` at commit `72fead102f663d5c7a407964a13dc0cf9d977207` (Lean `v4.35.0`, Mathlib `56a00585`)  
**Principal Source Files:** `New/Rows/ComparisonForms.lean`, `New/Rows/CartanIntegrality.lean`, `New/Rows/GluedFormTheta.lean`, `New/Rows/LineArithmetic.lean`, `New/Rows/MemberOrthogonality.lean`, `New/SiegelWeil/DescentsVanishPlanes.lean`, `Lib/Shimura/ComplexTheta/PeriodVanishing.lean`  
**Principal Targets:** `splittingV`, `glueLattice`, `lineScale`, `comparisonForm`, `weylGauge_cartanProduct_le`, `comparisonForm_mem_integralForms`, `normSqAt_comparisonForm_le`, `inner_adjoint_comparisonForm`, `stdClassSum_period_eq_zero`, `DividedSplitting.stdClassSum_inner_productForm_eq_zero`, `tableTheta_adjoint_eq_zero`, `exists_comparison_forms`

---

## 1. Submodule B1 — Divided Splitting and Glued Lattices (`ComparisonForms.lean:17–75`, `GluedFormTheta.lean:147–295`)

Fix $j \in D.\mathrm{LiftIndex}$ ($1 \le j \le m$) and a twist $\vartheta : D.\mathrm{Twist}$.

1. **Definite auxiliary space decomposition $V_j = V'' \oplus V^\circ$ (`splittingV j ϑ`):**
   Recall $V_j$ has index set `D.RowIndex ⊕ Fin D.t` of total rank $r + t$. We split it as
   $$V_j = V'' \oplus V^\circ, \qquad V'' := \mathrm{BigIndex}(j) = (R \oplus \mathrm{Pad}_j) \oplus I_\flat, \qquad V^\circ := \mathrm{SmallIndex} = R \oplus \mathrm{Fin}(t - 9m - 1 - r),$$
   with $|V''| = r + 9m + 1$, $|V^\circ| = t - 9m - 1$, and $|V''| + |V^\circ| = r + t$. The `DividedSplitting` datum $\varepsilon : V'' \oplus V^\circ \simeq V_j$ comes with:
   - the embedding $z : R \hookrightarrow V^\circ$ (`inl`), matching `O.incl`;
   - the fixed embedding `V.fixedEmb` $= \mathrm{inl} \circ \mathrm{inl} : R \hookrightarrow V''$;
   - the divided embedding `V.dividedEmb` $: I_{\mathrm{car}} \hookrightarrow V''$ (picking out $3m$ coordinates of $V''$).
   The Weyl value space on $V^\circ$ is `SmallFormValues j` $= \mathrm{WeylIndex}(V^\circ, k^-) \to \mathbb{C}$, equipped with the positive-definite Hermitian inner product from `weylGram_posDef`. The **table space** is the finite-dimensional Hilbert space
   $$\mathrm{Tables}_j := \ell^2\!\bigl(\mathrm{MemberIndex}\,j \times D.\mathrm{SmallClasses};\; \mathrm{SmallFormValues}\,j\bigr),$$
   where `SmallClasses` $= \mathrm{StdClasses}(\mathrm{principalLevel}(V^\circ, \varpi^2))$. The small hook number is $\mathfrak{h} := \mathrm{smallHookNumber}(j) = \mathrm{hookNumber}(k^-, \operatorname{rk} V^\circ) > 0$.

2. **Row-fixing level and trivial stabilizers (`classAut_rowFixingLevel_eq_bot`):**
   For $s \in M_{3m \times |V''|}(\mathcal{O}_E/\varpi^2)$, let $\mathrm{stackOverGenScalar}(s) := \binom{s}{\varpi I_{V''}}$. Its `rowFixingLevel` $J_s \le K_0(V'')$ consists of elements whose reduction mod $\varpi^2 Q$ fixes columns off `fixedEmb` and whose reduction $A$ mod $\varpi^2$ satisfies $\binom{s}{\varpi I} A = \binom{s}{\varpi I}$. In particular, $\varpi A = \varpi I$ mod $\varpi^2$, so $A \equiv I \pmod{\varpi}$ (`rowFixingLevel_le_levelOf`), whence $J_s \le \mathrm{chosenLevel}$. By `classAut_eq_bot_of_le_chosenLevel`, every rational class stabilizer $\mathrm{classAut}(J_s, g)$ is trivial!

3. **Glued lattices uniform in $\vartheta$ (`DividedSplitting.exists_isGlued`, `glueLattice j ϑ i`):**
   A `DividedLattice` $L$ is a finite adelic point $\gamma \in U(V_j)(\mathbb{A}_f)$ supported on the chosen places $M$ (and conjugates) such that $\varpi \gamma^{-1}$ is integral over $\widehat{\mathcal{O}}_E$, with reduction $G = L.\mathrm{reducedInverse} \equiv \varpi \gamma^{-1} \pmod{\varpi^2}$ and Weil scalar $\beta_L = L.\mathrm{weilScalar} = \chi(\delta)|\delta|^{-r/2} \neq 0$ (where $\delta = \det_M \gamma$).
   - **Existence (`exists_isGlued`, `GluedFormTheta.lean:259–294`):** Lift $s$ to $t$ over $\widehat{\mathcal{O}}_E$. By Hermite normal form over the valuation-pair ring $\widehat{\mathcal{O}}_E$ (`hermite`), factor $\binom{t}{\varpi I} = U \binom{0}{D}$ with $U \in \mathrm{GL}(\widehat{\mathcal{O}}_E)$ and $U_{22} D = \varpi I$. Set $C := \mathrm{block}(U_{22}, \mathrm{incl}_{\mathrm{fixed}} \mathrm{incl}_z^T, 0, \mathrm{diag}(1_z, \varpi))$ and $G := \mathrm{block}(D, -D_{\mathrm{fixed}} \mathrm{incl}_z^T, 0, \mathrm{diag}(\varpi_z, 1))$, reindexed by $\varepsilon$. Then $C G = \varpi I$, so `exists_reducedInverse_eq` produces $\gamma = \bar{c}^{-1} c \in U(V_j)(\mathbb{A}_f)$ (supported on $M \cup \bar{M}$) with $\varpi \gamma^{-1} \equiv G \pmod{\varpi^2}$. This $L$ satisfies both `IsGlued` properties:
     1. *Indicator decomposition:* For $x \in M_{|V_j| \times r}(\mathcal{O}_E/\varpi^2)$, $\mathbf{1}_{G x = \varpi\,\mathrm{incl}} = \sum_{Y \in \Gamma} \mathbf{1}_{(x Y)_\circ = \mathrm{incl}_z \;\wedge\; \binom{s}{\varpi I}(x Y)'' = \binom{s}{\varpi I}\mathrm{incl}_{\mathrm{fixed}}}$, where $\Gamma = \mathrm{congruenceGroup} = \{Y \in \mathrm{GL}_r(\mathcal{O}_E/\varpi^2) : Y \equiv I \pmod{\varpi}\}$ (`exists_congruenceGroup_inv_eq_one_sub` handles the unique nilpotent lift $Y = (1 - (1 - x_{\mathrm{incl}}))^{-1}$).
     2. *Column clearing:* Over the valuation-pair ring $\mathcal{O}_E/\varpi^2$, there exists $K \in \mathrm{GL}_{|V''|}(\mathcal{O}_E/\varpi^2)$ clearing the columns of $s$ off `dividedEmb`; since $\varpi D = \varpi U_{22}^{-1} \binom{t}{\varpi I}$ vanishes mod $\varpi^2$ on the bottom block, $\varpi G'' K$ vanishes off the $3m$ columns of `dividedEmb`.
   - **Twist uniformity (`glueLattice j ϑ i`):** Because `IsGlued` depends only on the chosen places $M$ (modulo $\varpi^2$) and not on $Q(\vartheta)$, we pick $L_i$ once at $\vartheta = 1$ and reuse the exact same $\gamma_{L_i}$ (and hence the same $\beta_{L_i}$) for every twist $\vartheta$!

4. **Line scaling (`lineScale j`, `LineArithmetic.lean:30–105`) and comparison-form map (`comparisonForm j ϑ`):**
   - By `lineMultiplier_integral_and_small j`, there exists a twist-independent scalar $\beta_1 = \mathrm{lineScale}(j) \in \mathbb{C}^\times$ (explicitly $D.\mathrm{chosenGroupOrder}^2 \cdot c_2 H c_0 \overline{c_1} c$, combining the uniform clearing constants of `exists_modKernel_integral_bound` for $(I_m, I_{\mathrm{car}})$, $(I_j, V'')$, $(L^+, V'')$ and `exists_denom_linePolyCoords`) such that $y := \overline{\beta_1 \cdot \mathrm{lineMultiplier}(\vartheta, j, i, h)}$ satisfies:
     (i) $\mathrm{weylGauge}(h, y) \le 1$ at every prime $p \nmid \vartheta.\mathrm{levelNorm}$ and every $p$-adic place;
     (ii) if $\vartheta.Q = \emptyset$, then $\mathrm{weylNormSq}(\sigma \circ y) \le \exp(r B_0)$ for every $\sigma \in \operatorname{Aut}(\mathbb{C})$.
   - Define the $\mathbb{C}$-linear map $g_\vartheta = \mathrm{comparisonForm}(j, \vartheta) : \mathrm{Tables}_j \to (D.\mathrm{auxPair}\,\vartheta\,j).\mathrm{FormV}$ by
     $$g_\vartheta(\zeta) := g^{\mathrm{loss}} \sum_{b = (i, c)} \mathrm{stdClassSum}_{J_{i.1}}\!\Bigl(h \mapsto \mathrm{productForm}_{L_i}\bigl((h, c),\; \overline{\beta_1 y_{Q,i}(h)},\; \zeta(i, c)\bigr)\Bigr),$$
     where $g = D.\mathrm{gProd} = g_0 g_1$, $\mathrm{loss} = \sum_\tau (3m \sum_{h < |V''|} k^+(\tau, h) + |V^\circ| \sum_{h < |V^\circ|} k^-(\tau, h))$, and $\mathrm{productForm}_{L_i}((h, c), y, \eta) = \mathrm{pointForm}((h \oplus c)\gamma_{L_i}, \mathrm{cartanProduct}(y, \eta))$.

---

## 2. Submodule B2 — Cartan Integrality (`CartanIntegrality.lean`, `ComparisonForms.lean:116–126`)

**Proposition B2.1 (Inverse-Minor Gauge Bound and Cartan Product Integrality; `norm_schur_inv_cols_le_weylGauge`, `weylGauge_cartanProduct_le`, `CartanIntegrality.lean:29–69`).**  
*Let $0 \neq M \in \mathfrak{M}$ (for us $M = g = g_0 g_1$), $L$ be glued for $s$, $p$ be a rational prime, and $\phi : \mathbb{C} \hookrightarrow \mathbb{C}_p$ be a $p$-adic place. Then for all $h = (h_1, h_2)$, $y$, $\eta$,*
$$\mathrm{weylGauge}_\phi\!\bigl((h_1 \oplus h_2)\gamma_L,\; \mathrm{cartanProduct}(y, \eta)\bigr) \le |M|_p^{-\mathrm{loss}} \cdot \mathrm{weylGauge}_\phi(h_1, y) \cdot \mathrm{weylGauge}_{\phi \circ \mathrm{conj}}(h_2, \bar{\eta}).$$

*Proof.*
1. *Single-block Schur inverse estimate (`norm_schur_inv_cols_le_weylGauge`):* For a block $f : l \hookrightarrow V_j$ with `HasColumnsBelow` $\kappa$ and $K \in \mathrm{GL}_l(\mathcal{O}_E/\varpi^2)$ such that $\varpi (G_f K)$ vanishes off a column subset $S$ ($|S| = 3m$ for $V''$, $|S| = |V^\circ|$ for $V^\circ$), lift $K$ to $k \in K_0(l)$ and replace $h$ by $h k^{-1}$ (which preserves `weylGauge`). Because $M \in \mathfrak{M}$, multiplying the $S$-columns of $G_f k$ by $M$ makes every entry lie in $\varpi \widehat{\mathcal{O}}_E$, hence dividing by $\varpi$ shows that $\gamma_L^{-1}|_f \cdot k \cdot \mathrm{diag}(S\text{-piecewise } M, 1)$ is $\widehat{\mathcal{O}}_E$-integral! Therefore, in the Schur representation $\mathrm{schur}_\kappa$, factoring out $\mathrm{diag}(S\text{-piecewise } M^{-1}, 1)$ loses at most $|M|_p^{-\nu}$ where $\nu = \sum_\tau |S| \sum_{i < |l|} \kappa(\tau, i)$ (since the weight of each $S$-column in a tableau of shape $\kappa$ is at most $\sum_{i < |l|} \kappa(\tau, i)$).
2. *Cartan product:* By `weylRep_cartanProduct`, the $p$-adic gauge of $\mathrm{cartanProduct}(y, \eta)$ at $(h_1 \oplus h_2)\gamma_L$ factors into the product of the $V''$-block Schur action on $\phi \circ y$ (with $|S| = 3m$, exponent $\sum_\tau 3m \sum k^+$) and the $V^\circ$-block dual Schur action on $\phi \circ \eta = (\phi \circ \mathrm{conj}) \circ \bar{\eta}$ (with $|S| = |V^\circ|$, exponent $\sum_\tau |V^\circ| \sum k^-$). Importantly, the dual representation on $V^\circ$ involves $g^{-1} = g^*$ (unitary adjoint), which conjugates the CM embeddings and therefore requires the **complex-conjugated embedding** $\phi \circ \mathrm{conj}$ applied to $\bar{\eta}$! Multiplying the two bounds gives $|M|_p^{-\mathrm{loss}} \cdot \mathrm{weylGauge}_\phi(h_1, y) \cdot \mathrm{weylGauge}_{\phi \circ \mathrm{conj}}(h_2, \bar{\eta})$. $\square$

**Corollary B2.2 (`comparisonForm_mem_integralForms`, `ComparisonForms.lean:116–126`).**  
*Let $p$ be a rational prime coprime to $\vartheta.\mathrm{levelNorm}$ and $\phi$ a $p$-adic place. If $\mathrm{weylGauge}_{\phi \circ \mathrm{conj}}(c, \overline{\zeta(i, c)}) \le 1$ for every $(i, c)$, then $g_\vartheta(\zeta) \in \mathrm{LevelForm.integralForms}(\phi)$.*

*Proof.* Each summand of $g_\vartheta(\zeta)$ is $g^{\mathrm{loss}}$ times a `pointForm` (a `deltaForm` with finite-order level character, trivial class stabilizer by `classAut_rowFixingLevel_eq_bot`) of $\mathrm{cartanProduct}(\overline{\beta_1 y_{Q,i}(h)}, \zeta(i, c))$ at $(h \oplus c)\gamma_{L_i}$. By Proposition B2.1 with $M = g = g_0 g_1$, the prefactor $|g|_p^{\mathrm{loss}}$ cancels $|g|_p^{-\mathrm{loss}}$ identically; $\mathrm{weylGauge}_\phi(h, \overline{\beta_1 y_{Q,i}(h)}) \le 1$ by `lineScale` (since $p \nmid \vartheta.\mathrm{levelNorm}$); and $\mathrm{weylGauge}_{\phi \circ \mathrm{conj}}(c, \overline{\zeta(i,c)}) \le 1$ by hypothesis. By ultrametric triangle inequality, the finite sum lies in $\mathrm{LevelForm.integralForms}(\phi)$. $\square$

---

## 3. Submodule B3 — Archimedean Norm at $\vartheta = 1$ (`normSqAt_comparisonForm_le`, `ComparisonForms.lean:131–163`)

**Proposition B3.1 (`normSqAt_comparisonForm_le`).**  
*For every table $\zeta \in \mathrm{Tables}_j$ and every $\sigma \in \operatorname{Aut}(\mathbb{C})$,*
$$\mathfrak{h} \cdot \|g_1(\zeta)\|_\sigma^2 \le \exp(2 r B_0) \sum_{a} \|\sigma \circ \zeta_a\|_{\mathrm{Weyl}}^2.$$

*Proof.* Set $S := \exp(r B_0) \sum_a \|\sigma \circ \zeta_a\|_{\mathrm{Weyl}}^2$.
1. *Pointwise bound on each `productForm`:* For a single term $(i, c)$ and class $h$, `weylNormSq_deltaForm_le` (finite-order character + class stabilizer divisor $\le D.\mathrm{chosenGroupOrder}$) and `weylNormSq_cartanProduct` give
   $$\mathrm{weylNormSq}\bigl(\sigma \circ \mathrm{productForm}_{L_i}((h, c), \overline{\beta_1 y_{1,i}(h)}, \zeta(i, c))\bigr) \le D.\mathrm{chosenGroupOrder}^2 \cdot \mathrm{weylNormSq}(\sigma \circ \overline{\beta_1 y_{1,i}(h)}) \cdot \mathrm{weylNormSq}(\sigma \circ \zeta(i, c)) \le D.\mathrm{chosenGroupOrder}^2 \cdot S,$$
   using `lineScale`'s untwisted bound $\mathrm{weylNormSq}(\sigma \circ \overline{\beta_1 y_{1,i}(h)}) \le \exp(r B_0)$.
2. *Triangle inequality over `stdClassSum` and $\mathrm{MemberIndex}\,j \times \mathrm{SmallClasses}$:* Applying `classSum_le_card_mul_sq` and Cauchy–Schwarz (`sqrt_weylNormSq_sum_le`, `sqrt_weylNormSq_classSum_le`) yields
   $$\mathfrak{h} \cdot \|g_1(\zeta)\|_\sigma^2 \le \mathfrak{h} \cdot g^{2\,\mathrm{loss}} \cdot |\mathrm{StdClasses}(V_j)| \cdot |\mathrm{MemberIndex}\,j \times \mathrm{SmallClasses}|^2 \cdot |\mathrm{StdClasses}(J_{i.1})|^2 \cdot D.\mathrm{chosenGroupOrder}^2 \cdot S.$$
3. *Explicit exponent absorption into $\exp(r B_0)$:* Every class count at level $\ge \mathrm{principalLevel}(\varpi^2)$ is bounded by $\exp(b)$ (`card_stdClasses_le_exp_mul_log` + `D.le_of_hasLogBound`), $|\mathcal{O}_E/\varpi^2| \le g^{4f}$, $\mathrm{loss} \le f (3m (b_1 + b_2 + h + m h) + t^2 h)$, and $\mathfrak{h} = \mathrm{hookNumber}(k^-, \operatorname{rk} V^\circ)$ satisfies $\log \mathfrak{h} \le 3 (\sum_\tau \sum_i i k^-(\tau, i)) \log(\dots)$ (`hookNumber_le`). Taking logs, the entire prefactor before $S = \exp(r B_0) \sum_a \|\sigma \circ \zeta_a\|_{\mathrm{Weyl}}^2$ has logarithm bounded by $r B_0$ via `D.le_of_hasLogBound` (since $r B_0 = r \mathcal{B}/(mk) \gg b + f m^2 h \log g$). Multiplying by $\exp(r B_0)$ yields $\exp(2 r B_0) \sum_a \|\sigma \circ \zeta_a\|_{\mathrm{Weyl}}^2$. $\square$

---

## 4. Submodule B4 — Pairing Identity and Common Surjection (`inner_adjoint_comparisonForm`, `exists_comparison_forms`)

**Proposition B4.1 (Glued-Form Theta Descent and Pairing Identity; `theta_stdClassSum_productForm`, `inner_adjoint_comparisonForm`, `GluedFormTheta.lean:308–378`, `ComparisonForms.lean:81–111`).**  
*Let $u_\vartheta := D.\mathrm{goodLift}(\vartheta, j)$. Under Theorem A2.4 ($F_i^\natural = \kappa_\vartheta \cdot \mathrm{cosetKernelSum}_{\vartheta, \binom{i.1}{\varpi I}}(y_{Q,i})$), for every $F \in D.\mathrm{goodForms}(W_j)$ and every $\zeta \in \mathrm{Tables}_j$,*
$$\overline{\kappa_\vartheta} \cdot \langle F,\; u_\vartheta^* g_\vartheta(\zeta) \rangle = |\Gamma| \cdot g^{\mathrm{loss}} \cdot \overline{\beta_1} \sum_{i \in \mathrm{MemberIndex}\,j} \overline{\beta_{L_i}} \int_{[U(W_j)]} \overline{F(g) F_i^\natural(g)}\, \mathrm{tableTheta}_j(\zeta(i, \cdot))(g)\,dg,$$
*where $\Gamma = \mathrm{congruenceGroup}$ and $\beta_{L_i} = (L_i).\mathrm{weilScalar}$ are both independent of $\vartheta$.*

*Proof.*
1. *Point-form theta descent (`theta_pointForm`, `GluedFormTheta.lean:308–336`):* Moving $\gamma_{L_i}$ from $U(V_j)$ onto the finite Weil datum (`pairWeil_name_on`) extracts $\beta_{L_i} = L_i.\mathrm{weilScalar}$ and imposes the condition $G S \equiv \varpi\,\mathrm{incl} \pmod{\varpi^2}$ on the finite matrix $S$.
2. *Glued-lattice factorization (`theta_productForm`, `theta_stdClassSum_productForm`):* Applying the `IsGlued` indicator identity splits $\mathbf{1}_{G S = \varpi\,\mathrm{incl}}$ into a sum over $Y \in \Gamma$ of block-factorized conditions on $S Y$. Because $\mathrm{harmonicPoly}(\overline{\mathrm{cartanProduct}(y, \eta)}) = \mathrm{letterPoly}^+(\bar{y}) \cdot \mathrm{letterPoly}^-(\bar{\eta})$ and `O.b` $= \mathrm{bigChar}_{\vartheta,j} \cdot \upsilon^{m/2 - j}$, the kernel factors into the product of the $(W_j, V'')$-kernel and the $(W_j, V^\circ)$-kernel evaluated at $g \tilde{Y}$ (where $\tilde{Y} = \mathrm{liftMod}(Y) \in K_0(W_j)$ reduces to $1$ at every chosen place $w \in M$). Summing over $h$ at level $J_{i.1}$ replaces the $(W_j, V'')$-factor by $\mathrm{cosetKernelSum}_{\vartheta}(y_{Q,i})(g \tilde{Y})$.
3. *Integration against $F$:* Since $u_\vartheta^* = \theta_j$ (`inner_auxLift`), multiplying by $\overline{\kappa_\vartheta}$ replaces $\overline{\kappa_\vartheta \cdot \mathrm{cosetKernelSum}_{\vartheta}(y_{Q,i})(g\tilde{Y})}$ by $\overline{F_i^\natural(g \tilde{Y})}$. Because $F$ is right-invariant under $\mathrm{chosenLevel}$ and $\tilde{Y} \in \mathrm{chosenLevel}$, $F(g) = F(g \tilde{Y})$. By right-invariance of Haar measure on $[U(W_j)]$ (`integral_comp_mul_right`), each of the $|\Gamma|$ translates by $\tilde{Y}$ gives the exact same integral! Summing over $Y \in \Gamma$ produces the factor $|\Gamma|$ and leaves the twist-independent right-hand side. $\square$

**Corollary B4.2 (Nonvanishing of $\kappa_\vartheta$ and Common Surjection $A$; `ComparisonForms.lean:210–225`).**  
1. *For every $\vartheta$, $\kappa_\vartheta \neq 0$ (and hence $C \neq 0$ in Theorem A2.4).*
2. *Define the twist-independent map $A := u_1^* \circ g_1 : \mathrm{Tables}_j \to D.\mathrm{goodForms}(W_j)$ and $\gamma_\vartheta := \overline{\kappa_1 / \kappa_\vartheta} \in \mathbb{C}^\times$. Then $u_\vartheta^* g_\vartheta = \gamma_\vartheta A$, $A$ is surjective, and $|\gamma_\vartheta / \gamma_1|^2 = \Gamma_j(\vartheta) / \Gamma_j(1)$.*

*Proof.*
1. If $\kappa_\vartheta = 0$ for some $\vartheta$, then $F_i^\natural \equiv 0$ for all $i$ by Theorem A2.4. By Theorem A3.6 (`eq_zero_of_integral_fNatural_tableTheta`), every $F \in D.\mathrm{goodForms}(W_j)$ vanishes, contradicting $d_R = \dim(D.\mathrm{goodForms}(W_j)) > 0$ (`finrank_rows_ne_zero` + `finrank_rows_eq_finrank_goodForms`). Thus $\kappa_\vartheta \neq 0$ for all $\vartheta$.
2. Comparing Proposition B4.1 at $\vartheta$ and at $\vartheta = 1$ gives $\overline{\kappa_\vartheta} \langle F, u_\vartheta^* g_\vartheta(\zeta) \rangle = \overline{\kappa_1} \langle F, A(\zeta) \rangle$ for all $F, \zeta$, whence $u_\vartheta^* g_\vartheta = \overline{\kappa_1 / \kappa_\vartheta} A = \gamma_\vartheta A$. Since $|\kappa_\vartheta|^2 = C / \Gamma_j(\vartheta)$ with $C \neq 0$, we have $|\gamma_\vartheta / \gamma_1|^2 = |\kappa_1 / \kappa_\vartheta|^2 = \Gamma_j(\vartheta) / \Gamma_j(1)$. Finally, if $F \perp \operatorname{im}(A)$, testing Proposition B4.1 at $\vartheta = 1$ on tables supported at a single $i$ (since $|\Gamma|, g^{\mathrm{loss}}, \beta_1, \beta_{L_i}, \kappa_1$ are all nonzero) forces $\int_{[U(W_j)]} \overline{F F_i^\natural} \mathrm{tableTheta}_j(\zeta) = 0$ for all $i, \zeta$, so $F = 0$ by Theorem A3.6. Hence $A$ is surjective. $\square$

---

## 5. Submodule B5 — Tested Comparison Forms (`MemberOrthogonality.lean`, `ComparisonForms.lean:170–227`)

Recall (`New/Selmer/FitTwists.lean:39–40`) that a form $y \in O.\mathrm{FormV}$ satisfies `O.IsTested e₀ Z y` if for every split place $w \neq \bar{w}$ outside $O.\mathrm{places}.\mathrm{conjClosure}$,
$$y \perp \bigl(\operatorname{im}(O.\mathrm{groupAlgAction}\,e_0) \;\cap\; \ker(O.\mathrm{heckePolyOnForms}_w(O.\mathrm{testValue}\,w)) \;\cap\; Z\bigr).$$

**Proposition B5.1 (Vanishing of Descents and Periods for Non-Lifts Sharing One Hecke Root; `descentsVanish_hypSum`, `stdClassSum_period_eq_zero`, `MemberOrthogonality.lean:35–138`).**  
*Let $O = (W, V)$ satisfy `FitsParams`, $\psi_w \neq 1$ for $w \in Q$, $2|r| + 2|N| + 3 < |n|$, and $\Xi \in O.\mathrm{FormV}$ be killed by $\theta$ ($O.\theta\,\Xi = 0$), by every reflection sum $\mathrm{reflectionSum}(\psi, v_i)$ ($v_i \neq 0$) at the chosen places, and by $H_w(O.\mathrm{testValue}\,w)$ at some split place $w$ off the level. Then:*
1. *(`descentsVanish_hypSum`) Every conjugate matrix coefficient $Y = \overline{\mathrm{algFormCoeff}(\mathrm{gramForm}\,u, \Xi)}$ has vanishing theta lifts to $W \oplus \mathbb{H}^N$ (character $a \upsilon^N$) for all data equal to the vacuum off $O.\mathrm{places}.\mathrm{conjClosure}$.*
2. *(`stdClassSum_period_eq_zero`) For any splitting $\varepsilon : N \oplus l \simeq n$, $U(l)(\mathbb{R})$-equivariant $C$, $x$ supported on $M$, $e' = \varepsilon \circ \mathrm{inl} \circ u$, and open $K \le K_0(l)$ fixing $\Psi$ and $x^{-1}(1 \oplus K)x$ fixing $Y$,*
   $$\mathrm{stdClassSum}_K\bigl(h \mapsto \langle \mathrm{pointForm}((h_1 \oplus h)x, C(\mathrm{kernelVector}(g, h))),\; \Xi \rangle\bigr) = 0.$$
3. *(`DividedSplitting.stdClassSum_inner_productForm_eq_zero`) In particular, for $L$ a `DividedLattice`,*
   $$\mathrm{stdClassSum}_{\mathrm{principalLevel}(l, \varpi)}\bigl(h \mapsto \langle V.\mathrm{productForm}_L((x, h), y, \overline{\mathrm{kernelVector}(g, h)}),\; \Xi \rangle\bigr) = 0.$$

*Proof.*
1. *Base vanishing (`descentsVanish_of_reflectionSum`):* Since $O.\theta\,\Xi = 0$ and the highest vector generates the Weyl representation (`highestVector_cyclic`), the theta lift of $Y$ to $W$ vanishes on the standard finite datum; vanishing under all reflection sums at $M$ and $\psi_w \neq 1$ on $Q$ upgrades this to all finite data vacuum off $O.\mathrm{places}.\mathrm{conjClosure}$ (`DescentsVanish W V a S Y`).
2. *Climbing the theta tower (`descentsVanish_add_planes`, `New/SiegelWeil/DescentsVanishPlanes.lean:49–109`):* By induction on $|N|$, adding one hyperbolic plane $\mathbb{H}$ to $W'$ preserves `DescentsVanish` whenever $2|r| + 2|N| + 3 < |n|$:
   - By the induction hypothesis, the constant term of the theta lift along $\mathbb{H}$ vanishes (`integral_sourceTerm_eq_zero`), so the theta lift $F$ on $U(W' \oplus \mathbb{H})$ is **bounded** (by Witt's theorem + short isotropic vectors `exists_short_isotropic` + `exists_norm_name_le`).
   - By split Hecke transfer (`hecke_transfer_of_equivariant`), $H_w(X) Y = 0$ transfers to $H_w(X) F = 0$ up to a nonzero scalar $\prod_{i=0}^{|n|-|m|-1}(1 - q_w^i X_{\mathrm{shift}}) \neq 0$ (since $|X| = q_w^{(|r|+2-2|n|)/2}$ is strictly smaller than $q_w^{-(m+1)}$ by $2|r| + 2|N| + 3 < |n|$).
   - By the maximum principle on $U(W' \oplus \mathbb{H})$ (`eq_zero_of_heckePolyOp_eq_zero`, using the $q$-binomial identity $\sum_{U \neq 0} |c_U(X)| < 1$ when $q_w^{|m|+1}|X| \le 1$), $F = 0$.
3. *Period vanishing (`period_eq_zero`, `Lib/Shimura/ComplexTheta/PeriodVanishing.lean:26–106`):* Form the automorphic function $F(h) = \sum_j \theta^{W, V}(\varphi_j)(g, h) \overline{\mathrm{algFormCoeff}(L_j, \Xi)(h x A)}$ on $U(V)$. Its theta lift to $\mathbb{H}^N$ vanishes by (1) (splitting $W \oplus \mathbb{H}^N$ via `theta_boxProd_source`). Unfolding the central Fourier coefficient of the $\mathbb{H}^N$-theta lift by Witt's theorem (`A.centreCoeff_eq_integral_stabilizer` + Stone–Weierstrass on the compact $K_0$-orbit) forces the period $\int_{[U(l)]} F(h_1 \oplus u)\,du = 0$. Rewriting this integral as a $K$-class sum (`integral_quotMeasure_eq_classSum`) pulls out a nonzero theta factor $\theta(v)(g, h_1) \neq 0$, leaving $\overline{\mathrm{stdClassSum}_K(f)} = 0$. Specializing to $C(\zeta) = \mathrm{cartanProduct}(y, \bar{\zeta})$ and $K = \mathrm{principalLevel}(l, \varpi)$ (using `L.reduceAt_conj_eq_one`) gives (3). $\square$

**Theorem B5.2 (`tableTheta_adjoint_eq_zero` and `exists_comparison_forms`, `ComparisonForms.lean:170–227`).**  
*For every $\vartheta : D.\mathrm{Twist}$ and every $y \in D.\mathrm{goodForms}(W_j)$, the form $g_\vartheta(A^* y)$ satisfies `AuxPair.IsTested D.e₀ (D.goodLift ϑ j).rangeᗮ`. Consequently, $(\gamma_\vartheta, A, g_\vartheta)$ satisfies all six conclusions of `exists_comparison_forms`.*

*Proof.* Let $\Xi \in \operatorname{im}(e_0) \cap \ker(H_w(O.\mathrm{testValue}\,w)) \cap (\operatorname{im} u_\vartheta)^\perp$.
- Because $\Xi \in \operatorname{im}(e_0)$, $\Xi$ is killed by every reflection sum at $M$ (`reflectionSum_mul_e₀`).
- Because $\Xi \in (\operatorname{im} u_\vartheta)^\perp$ and $e_0$ is a self-adjoint central idempotent commuting with $u_\vartheta$, $\theta_j(\Xi) = 0$.
- The rank condition $2r + 2|V''| + 3 < r + t$ holds since $t = 5r \gg m$.
Applying Proposition B5.1(3) shows that for every $i, g$,
$$\mathrm{tableTheta}_j(g_\vartheta^* \Xi(i, \cdot))(g) = \langle g_\vartheta(\text{kernel-vector table at } (i, g)),\; \Xi \rangle = 0$$
(`tableTheta_adjoint_eq_zero`). Now by Proposition B4.1 at $\vartheta = 1$, for every $y \in D.\mathrm{goodForms}(W_j)$,
$$\overline{\kappa_1} \langle \Xi,\; g_\vartheta(A^* y) \rangle = \overline{\kappa_1} \langle g_\vartheta^* \Xi,\; A^* y \rangle = \overline{\kappa_1} \overline{\langle y,\; A(g_\vartheta^* \Xi) \rangle} = 0,$$
because the integral in Proposition B4.1 contains $\mathrm{tableTheta}_j(g_\vartheta^* \Xi(i, \cdot)) \equiv 0$. Since $\kappa_1 \neq 0$, $\langle \Xi, g_\vartheta(A^* y) \rangle = 0$, proving `IsTested`. Combining Corollaries B2.2, B4.2, and Proposition B3.1 completes every conclusion of `exists_comparison_forms`. $\square$
