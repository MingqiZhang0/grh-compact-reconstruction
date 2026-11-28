# GAP-6 Modules E, F, & G — Compressed Gram Determinants, Single-Lift Volume Height, and Conditional Theorem C

**Status:** **MATHEMATICALLY RECONSTRUCTED (CONDITIONAL ON `Data.IsFitFamily`)**  
**Authoritative Frozen Source:** `grh-lean/grh-compact/` at commit `72fead102f663d5c7a407964a13dc0cf9d977207` (Lean `v4.35.0`, Mathlib `56a00585`)  
**Principal Source Files:** `New/Rows/LiftVolumeHeight.lean`, `New/Endgame/LongForms.lean`, `New/Heights/Heights.lean`, `New/Selmer/FitTwists.lean`, `Lib/General/LinearAlgebra/CommonEigenvectors.lean`  
**Principal Targets:** `adjoint_comp_eq_conj_smul`, `det_compressedGramOp`, `norm_det_compressedGramOp_padic_le`, `norm_det_compressedGramOp_arch_le`, `heightLe_liftVolume_ratio`, `Data.heightLe_volume_ratio_sq`, conditional Theorem C height comparison

---

## 1. Exact Source Definition of `HeightLe` (`New/Heights/Heights.lean:15–77`)

We record the exact source predicate (which is **not** the ordinary nonnegative Weil height and explicitly permits negative height bounds):

Let $\mathrm{PrimePadicIso} := \sum_{\ell \text{ prime}} (\mathbb{C} \simeq_{\mathrm{ring}} \overline{\mathbb{Q}}_\ell)$. For $c \in \mathbb{R}$ and $y : \mathrm{PrimePadicIso} \to \mathbb{C}$, `HeightLe c y` asserts the existence of:
- a single nonzero complex number $H \in \mathbb{C}^\times$ (independent of $\ell, \iota$),
- a real number $\alpha \in \mathbb{R}$ (possibly negative), and
- a function $e : \mathbb{N} \to \mathbb{R}$ (values $e_\ell$ possibly negative),

such that:
1. $|\sigma(H)| \le \exp(\alpha)$ for every $\sigma \in \operatorname{Aut}(\mathbb{C})$;
2. $|\iota(H \cdot y_\iota)|_\ell \le \exp(e_\ell)$ for every $(\ell, \iota) \in \mathrm{PrimePadicIso}$;
3. Eventually for all sufficiently large $M \in \mathbb{N}$, $\alpha + \sum_{\ell < M\text{ prime}} e_\ell \le c$.

Its key laws (`Heights.lean:36–77`) are:
- **Monotonicity (`HeightLe.mono`):** $c \le c'$ and $|\iota(y'_\iota)|_\ell \le |\iota(y_\iota)|_\ell$ for all $\iota$ imply `HeightLe c y → HeightLe c' y'`.
- **Multiplicativity (`HeightLe.mul`, `HeightLe.prod`, `HeightLe.pow`):** `HeightLe c y` and `HeightLe c' y'` imply `HeightLe (c + c') (y * y')` (witness $H H'$, $\alpha + \alpha'$, $e + e'$).
- **Product-formula nonnegativity (`HeightLe.nonneg`):** `HeightLe c 1` implies $c \ge 0$ (via `isAlgebraic_of_padic`, $\operatorname{Norm}_{\mathbb{Q}(H)/\mathbb{Q}}(H) \in \mathbb{Q}^\times$, and `log_product_formula`).

---

## 2. Module E — Compressed Gram Determinants (`New/Rows/LiftVolumeHeight.lean:24–95`)

### 2.1. E1 — Determinant Identity (`adjoint_comp_eq_conj_smul`, `det_compressedGramOp`)

For finite-dimensional complex inner product spaces $T, U, V$, linear maps $u : U \to V$, $\mathrm{gl} : T \to V$, a scalar $\mathfrak{h} \in \mathbb{C}$, and $L \subseteq V$, define
$$C_{\mathfrak{h}}(L, \mathrm{gl}) := \mathfrak{h} \cdot (\mathrm{pr}_L \circ \mathrm{gl}) \circ (\mathrm{gl}^*|_L) \in \operatorname{End}_\mathbb{C}(L).$$

**Lemma E1.1 (`adjoint_comp_eq_conj_smul` and `det_compressedGramOp`, `LiftVolumeHeight.lean:31–37`).**  
1. *If $u^* \circ \mathrm{gl} = \gamma A$, then $\mathrm{gl}^* \circ u = \bar{\gamma} A^*$.*
2. *If $L = \operatorname{im}(u)$, then*
   $$\mathrm{normDet}(u)^2 \cdot \det C_{\mathfrak{h}}(L, \mathrm{gl}) = \mathfrak{h}^{\dim_\mathbb{C} L} \cdot \mathrm{normDet}(\mathrm{gl}^* \circ u)^2.$$

*Proof.* (1) Taking adjoints of $u^* \circ \mathrm{gl} = \gamma A$ reverses order and conjugates $\gamma$.  
(2) Let $P := \mathrm{pr}_L \circ \mathrm{gl} : T \to L$; then $P^* = \mathrm{gl}^*|_L : L \to T$ (since $\langle \mathrm{pr}_L \mathrm{gl}(t), z \rangle = \langle t, \mathrm{gl}^*(z) \rangle$ for $z \in L$). Thus $C_{\mathfrak{h}}(L, \mathrm{gl}) = \mathfrak{h} P P^*$, so $\det C_{\mathfrak{h}}(L, \mathrm{gl}) = \mathfrak{h}^{\dim L} \det(P P^*) = \mathfrak{h}^{\dim L} \mathrm{normDet}(P^*)^2$. Writing $u = \iota_L \circ \tilde{u}$ with $\tilde{u} : U \to L$ and $\mathrm{normDet}(\tilde{u}) = \mathrm{normDet}(u)$ gives $\mathrm{gl}^* \circ u = P^* \circ \tilde{u}$, so $\mathrm{normDet}(\mathrm{gl}^* \circ u)^2 = \mathrm{normDet}(P^*)^2 \mathrm{normDet}(u)^2$. Multiplying by $\mathfrak{h}^{\dim L}$ yields the identity. $\square$

**Corollary E1.2 (Single-Lift Volume Ratio Identity; `LiftVolumeHeight.lean:109–125`).**  
*For $1 \le j \le m$, let $u_\vartheta := D.\mathrm{goodLift}(\vartheta, j) : D.\mathrm{goodForms}(W_j) \to (D.\mathrm{auxPair}\,\vartheta\,j).\mathrm{FormV}$, $L_\vartheta := \operatorname{im}(u_\vartheta)$, and $(\gamma_\vartheta, A, g_\vartheta)$ be from Theorem B5.2 (`exists_comparison_forms`), with $\mathfrak{h} = \mathrm{smallHookNumber}(j)$. Then:*
1. *Since $u_\vartheta$ is injective (GAP-5 `auxLift_injective`), $\dim_\mathbb{C} L_\vartheta = \dim_\mathbb{C}(D.\mathrm{goodForms}(W_j)) = d_R$ (by GAP-3/5 trace transfer `finrank_rows_eq_finrank_goodForms`).*
2. *Since $A$ is surjective, $A^*$ is injective, so $\mathrm{normDet}(A^*) \neq 0$; combined with $\gamma_\vartheta \neq 0$ and $\mathfrak{h} > 0$, both $\mathrm{normDet}(u_\vartheta)^2 \neq 0$ and $\det C_\vartheta \neq 0$ (and hence $g_\vartheta^*|_{L_\vartheta}$ is injective).*
3. *For every single-lift twist $\vartheta$ (and in particular for $\vartheta = (\theta_\iota)^j$, where $D.\mathrm{liftVolume}(\theta_\iota, j) = \mathrm{normDet}(u_{(\theta_\iota)^j})^2$ already incorporates the $j$-th power),*
   $$\frac{\det(u_1^* u_1)}{\det(u_\vartheta^* u_\vartheta)} = \frac{\det C_\vartheta}{\det C_1} \cdot \left(\frac{\Gamma_j(1)}{\Gamma_j(\vartheta)}\right)^{d_R}.$$

*Proof.* By Lemma E1.1, $\mathrm{normDet}(u_\vartheta)^2 \det C_\vartheta = \mathfrak{h}^{d_R} |\gamma_\vartheta|^{2 d_R} \mathrm{normDet}(A^*)^2 \neq 0$. Dividing the identity at $\vartheta$ by the identity at $1$ cancels $\mathfrak{h}^{d_R}$ and $\mathrm{normDet}(A^*)^2$ identically, and $|\gamma_\vartheta / \gamma_1|^2 = \Gamma_j(\vartheta) / \Gamma_j(1)$ gives the exact ratio. $\square$

### 2.2. E2 — Nonarchimedean Determinant Bound (`norm_det_compressedGramOp_padic_le`, `LiftVolumeHeight.lean:47–70`)

**Theorem E2.1 (`norm_det_compressedGramOp_padic_le`).**  
*Let $\iota = (\ell, \iota_\ell) \in \mathrm{PrimePadicIso}$, $g_\vartheta^*|_{L}$ be injective, $g_\vartheta(g_\vartheta^* z)$ be tested (`IsTested e₀ Lᗮ`) for all $z \in L$, $g_\vartheta(\zeta) \in \mathrm{integralForms}(\phi)$ whenever $\mathrm{weylGauge}_{\phi \circ \mathrm{conj}}(a.2, \overline{\zeta_a}) \le 1$ for all $a$, and `DenominatorLe ι.2 _ D.e₀ L β` hold. Then*
$$\bigl|\iota_\ell\bigl(\det C_{\mathfrak{h}}(L, g_\vartheta)\bigr)\bigr|_\ell \le \exp\bigl(\dim_\mathbb{C} L \cdot r \beta\bigr).$$

*Proof.*
1. **Fock-pairing dual vectors $f_a \in \mathrm{Tables}_j$:** For each class $c \in D.\mathrm{SmallClasses}$, pick a rational scalar $\delta_c \in U(V^\circ)(E)$ such that $\delta_c \cdot c.\mathrm{out}$ is $\ell$-integral (`exists_mul_mem_integralAbove`). For each pair $a = (a_1, a_2) \in (\mathrm{MemberIndex}\,j \times D.\mathrm{SmallClasses}) \times \mathrm{WeylIndex}(V^\circ, k^-)$, define $f_a \in \mathrm{Tables}_j$ supported at $a_1$ by
   $$f_a(a_1) := \overline{\mathrm{weightRep}(\delta_{a_1.2}^{-1}) \cdot \overline{\mathrm{col}_{a_2}(F_{\mathrm{Fock}})}},$$
   where $F_{\mathrm{Fock}}$ is the integer Fock-pairing matrix $\bigl(\mathrm{fockPairing}_\mathbb{Z}(\mathrm{nablaBasis}_i, \mathrm{nablaBasis}_k)\bigr)$. Because `weylGram * F_Fock = h * I` (`weylGram_mul_fockPairing`), a direct computation of the Hermitian inner product on $\mathrm{Tables}_j$ yields
   $$\langle f_a,\; \zeta \rangle = \mathfrak{h} \cdot \overline{\bigl(\mathrm{weightRep}(\delta_{a_1.2})\,\bar{\zeta}_{a_1}\bigr)_{a_2}} \qquad \forall \zeta \in \mathrm{Tables}_j.$$
   Moreover, $\overline{f_a}$ has $\mathrm{weylGauge}_{\phi \circ \mathrm{conj}} \le 1$ at every $\ell$-adic place $\phi$ (because $F_{\mathrm{Fock}}$ is integer-valued and $\delta_{a_1.2} \cdot a_1.2.\mathrm{out}$ is $\ell$-integral), so $g_\vartheta(f_a) \in \mathrm{integralForms}(\phi)$ for **every** $\ell$-adic place $\phi$!
2. **Ultrametric Auerbach basis (`exists_auerbach`, `CommonEigenvectors.lean:19–33`):** Consider the finite family of linear functionals $\ell_a(v) := \langle f_a, g_\vartheta^*(v) \rangle$ on $L$. Since $g_\vartheta^*|_L$ is injective, the $\ell_a$ have trivial common kernel. Maximizing $|\iota_\ell(\det(\ell_{S(k)}(b_j)))|_\ell$ over $d$-tuples $S : \mathrm{Fin}\,d \to A$ ($d = \dim L$) via `exists_auerbach` produces indices $c_1, \dots, c_d$ and a basis $z_1, \dots, z_d$ of $L$ dual to $(\ell_{c_1}, \dots, \ell_{c_d})$ (i.e. $\ell_{c_k}(z_b) = \delta_{kb}$) satisfying
   $$\bigl|\iota_\ell(\ell_a(z_b))\bigr|_\ell \le 1 \qquad \forall a, b.$$
3. **Applying `DenominatorLe`:** Set $y_a := g_\vartheta(f_{c_a})$ and $y'_b := g_\vartheta(g_\vartheta^*(\mathfrak{h} z_b))$.
   - Every $y_a \in \mathrm{integralForms}(\phi)$ for **all** $\ell$-adic places $\phi$.
   - For each $b$, $y'_b$ is tested by hypothesis; and since $\langle f_a, g_\vartheta^*(\mathfrak{h} z_b) \rangle = \mathfrak{h} \ell_a(z_b)$, the identity in Step 1 shows that $\overline{g_\vartheta^*(\mathfrak{h} z_b)}$ has $\mathrm{weylGauge}_{\iota_\ell \circ \mathrm{conj}} \le 1$ (since $|\iota_\ell(\ell_a(z_b))|_\ell \le 1$ after canceling $\mathfrak{h}$!), whence $y'_b \in \mathrm{integralForms}(\iota_\ell)$!
   - Finally, the $(a, b)$-entry of the Gram matrix $\langle y_a, \mathrm{pr}_L(y'_b) \rangle$ is
     $$\langle g_\vartheta(f_{c_a}),\; \mathrm{pr}_L(g_\vartheta g_\vartheta^*(\mathfrak{h} z_b)) \rangle = \langle f_{c_a},\; g_\vartheta^*(C_{\mathfrak{h}}(L, g_\vartheta) z_b) \rangle = \ell_{c_a}\bigl(C_{\mathfrak{h}}(L, g_\vartheta) z_b\bigr),$$
     which is literally the $(a, b)$-entry of the matrix of $C_{\mathfrak{h}}(L, g_\vartheta)$ in the basis $(z_1, \dots, z_d)$!
   Applying `DenominatorLe` to $(y_a, y'_b)$ immediately yields $|\iota_\ell(\det C_{\mathfrak{h}}(L, g_\vartheta))|_\ell \le \exp(d \cdot r \beta)$. $\square$

### 2.3. E3 — Archimedean Determinant Bound (`norm_det_compressedGramOp_arch_le`, `LiftVolumeHeight.lean:76–95`)

**Theorem E3.1 (`norm_det_compressedGramOp_arch_le`).**  
*Assume $L = \operatorname{im}(D.\mathrm{goodLift}(\vartheta, j))$, $g_\vartheta^*|_L$ is injective, $g_\vartheta(g_\vartheta^* z)$ is tested for all $z \in L$, and $\mathfrak{h} \|g_\vartheta(\zeta)\|_\sigma^2 \le e^\beta \sum_a \|\sigma \circ \zeta_a\|_{\mathrm{Weyl}}^2$ for all $\zeta, \sigma$. Then for every $\sigma \in \operatorname{Aut}(\mathbb{C})$,*
$$\bigl|\sigma\bigl(\det C_{\mathfrak{h}}(L, g_\vartheta)\bigr)\bigr| \le \exp\bigl(\dim_\mathbb{C} L \cdot \beta\bigr).$$

*Proof.* Factor $\det C_{\mathfrak{h}}(L, g_\vartheta)$ as the product of its $\dim_\mathbb{C} L$ eigenvalues $\alpha \in \mathbb{C}$. It suffices to show $|\sigma(\alpha)| \le e^\beta$ for every eigenvalue $\alpha$ with eigenvector $z \in L \setminus \{0\}$.
- Set $\zeta := g_\vartheta^*(z) \in \mathrm{Tables}_j$. Since $g_\vartheta^*|_L$ is injective, $\zeta \neq 0$, so $N_\sigma := \sum_a \|\sigma \circ \zeta_a\|_{\mathrm{Weyl}}^2 > 0$.
- Write $c$ for coordinatewise complex conjugation and $\tau=c\sigma c$. Set $\tilde\zeta=c\sigma^{-1}c\sigma\zeta$. Then $\sigma c\tilde\zeta=c\sigma\zeta$ and $\tau\tilde\zeta=\sigma\zeta$. The Hermitian pairing is conjugate-linear in its first entry and the Weyl Gram matrices have rational coefficients. Thus
  \[
  \sigma\langle\tilde\zeta,\zeta\rangle
     =\sum_a(\sigma\zeta_a)^*G_a(\sigma\zeta_a)=N_\sigma,
  \qquad N_\tau(\tilde\zeta)=N_\sigma(\zeta).
  \]
- Write $u=g_\vartheta$, and let $p_L$ be the orthogonal projection. Since $\langle u\tilde\zeta,z\rangle=\langle\tilde\zeta,\zeta\rangle$, the eigenvector equation gives
  \[
  |\sigma(\alpha)| N_\sigma
    =\mathfrak h\,|\sigma\langle u\tilde\zeta,p_Lu\zeta\rangle|
    \le\mathfrak h\,\|u\tilde\zeta\|_\tau\,\|p_Lu\zeta\|_\sigma.
  \]
  The last inequality is §`LevelForms.lean:168`: apply $\sigma$ to the rationally weighted class sum of Gram pairings. For each pair of vectors $a,b$, $\sigma(a^*Gb)=(\tau a)^*G(\sigma b)$. Apply Cauchy–Schwarz first for $G$ and then in the weighted class sum.
- The range lies in the good summand of the kernel of the prescribed off-level Hecke test polynomial. The vector $u\zeta$ is tested by hypothesis. The tested-vector projection estimate `normSqAt_starProjection_le` therefore gives $\|p_Lu\zeta\|_\sigma\le\|u\zeta\|_\sigma$. Use the size assumption at $\tau$ on $\tilde\zeta$ and at $\sigma$ on $\zeta$. The result is $|\sigma(\alpha)|N_\sigma\le e^\beta N_\sigma$.
Dividing by $N_\sigma > 0$ gives $|\sigma(\alpha)| \le e^\beta$. Multiplying over all $\dim_\mathbb{C} L$ eigenvalues yields $|\sigma(\det C_{\mathfrak{h}}(L, g_\vartheta))| \le \exp(\dim_\mathbb{C} L \cdot \beta)$. $\square$

---

## 3. Module F — Single-Lift Volume Height (`heightLe_liftVolume_ratio`, `LiftVolumeHeight.lean:103–127`)

**Theorem F.1 (`heightLe_liftVolume_ratio`).**  
*Let $\theta$ satisfy `Data.IsFitFamily θ` and $1 \le j \le m$. Then*
$$\operatorname{HeightLe}\!\left(d_R k (B_0 \log b - \mathcal{U}),\;\; \iota \mapsto \frac{D.\mathrm{liftVolume}(1, j)}{D.\mathrm{liftVolume}(\theta_\iota, j)}\right), \qquad B_0 := \frac{\mathcal{B}}{mk}, \qquad \mathcal{U} := D.\mathrm{dirCost}.$$

*Proof.* Let $(\gamma_\vartheta, A, g_\vartheta)$ be from Theorem B5.2 (`exists_comparison_forms`), and let $\beta : \mathbb{N} \to \mathbb{R}$ be the local denominator budget from `O.denominator_le j` (with $\sum_{\ell \in T} \beta_\ell \le B_0$ for every finite set $T$ of primes). Set $u(\vartheta) := \det C_{\mathfrak{h}}(L_\vartheta, g_\vartheta) \neq 0$.
1. **Determinant ratio height:** Consider the family $\iota \mapsto u((\theta_\iota)^j) / u(1)$ with global witness $H := u(1) \neq 0$.
   - At every $\sigma \in \operatorname{Aut}(\mathbb{C})$, Theorem E3.1 combined with Proposition B3.1 ($\beta_{\mathrm{arch}} = 2 r B_0$) gives $|\sigma(u(1))| \le \exp(d_R \cdot 2 r B_0)$.
   - At every $(\ell, \iota) \in \mathrm{PrimePadicIso}$, $H \cdot (u((\theta_\iota)^j)/u(1)) = u((\theta_\iota)^j)$, so Theorem E2.1 gives $|\iota(u((\theta_\iota)^j))|_\ell \le \exp(d_R \cdot r \beta_\ell)$.
   - Summing over all primes $\ell < M$ gives $2 d_R r B_0 + d_R r \sum_{\ell < M} \beta_\ell \le 3 d_R r B_0$.
   Thus $\operatorname{HeightLe}(3 d_R r B_0,\; \iota \mapsto u((\theta_\iota)^j)/u(1))$.
2. **Combining with Module D:** Raising Theorem D.1 (`heightLe_inv_heckeValueProd_div`) to the $d_R$-th power (`HeightLe.pow`) gives
   $$\operatorname{HeightLe}\!\left(d_R \bigl(10 m x^{999} + k(6 B_0 - \mathcal{U})\bigr),\;\; \iota \mapsto \left(\frac{\Gamma_j(1)}{\Gamma_j((\theta_\iota)^j)}\right)^{d_R}\right).$$
   Multiplying the two `HeightLe` bounds via Corollary E1.2 (`det C_ϑ / det C_1 · (Γ_j(1)/Γ_j(ϑ))^{d_R} = liftVolume(1, j)/liftVolume(θ_ι, j)`) yields total height bound
   $$d_R \bigl(3 r B_0 + 10 m x^{999} + 6 k B_0 - k \mathcal{U}\bigr).$$
3. **Explicit parameter absorption (`D.le_of_hasLogBound`):** Recall $r \le k + m - 1 < 2k$, $B_0 = \mathcal{B}/(mk) = fa (\log b)^3 / (mk) \gg m x^{999}$, and $\log b \gg 12$. Hence
   $$3 r B_0 + 10 m x^{999} + 6 k B_0 \le (6k + 6k + k) B_0 = 13 k B_0 \le k B_0 \log b.$$
   Subtracting $k \mathcal{U}$ and multiplying by $d_R$ gives the exact target bound $d_R k (B_0 \log b - \mathcal{U})$. $\square$

---

## 4. Module G — Conditional Theorem C Height Comparison (`New/Endgame/LongForms.lean:19–71`)

**Theorem G.1 (`Data.heightLe_volume_ratio_sq`, `LongForms.lean:19–32`).**  
*For any fit family $\theta$ (`Data.IsFitFamily θ`),*
$$\operatorname{HeightLe}\!\left(2 d_R (2 \mathcal{B} \log b - h_{\mathrm{main}}),\;\; \iota \mapsto \frac{\mathfrak{z}(1)^2}{\mathfrak{z}(\theta_\iota)^2}\right), \qquad \mathcal{B} = m k B_0, \qquad h_{\mathrm{main}} = m k \mathcal{U}.$$

*Proof.* By GAP-5 Theorem `Data.volume_iota_eq_prod_liftVolume` (`module_DEF_aux_hecke_volume.md`), there exists $c : D.\mathrm{MFoldTwist} \to \mathbb{C}^\times$ with `D.CostsSquares (m^2) c` such that for every $\vartheta$,
$$0 \neq \mathfrak{z}(\vartheta) = |c(\vartheta)|^{d_R} \prod_{j=1}^m D.\mathrm{liftVolume}(\vartheta, j).$$
1. Multiplying Theorem F.1 over $j = 1, \dots, m$ (`HeightLe.prod`) gives
   $$\operatorname{HeightLe}\!\left(d_R (\mathcal{B} \log b - h_{\mathrm{main}}),\;\; \iota \mapsto \prod_{j=1}^m \frac{D.\mathrm{liftVolume}(1, j)}{D.\mathrm{liftVolume}(\theta_\iota, j)}\right),$$
   since $\sum_{j=1}^m d_R k (B_0 \log b - \mathcal{U}) = d_R m k (B_0 \log b - \mathcal{U}) = d_R (\mathcal{B} \log b - h_{\mathrm{main}})$. Squaring (`HeightLe.pow 2`) doubles the bound to $2 d_R (\mathcal{B} \log b - h_{\mathrm{main}})$.
2. By `D.CostsSquares (m^2) c`, $\operatorname{HeightLe}(2 m^2 t x^{999},\; \iota \mapsto |c(\theta_\iota)/c(1)|^{-2})$. By `D.le_of_hasLogBound`, $2 m^2 t x^{999} \le 2 \mathcal{B} \log b$, so raising to the $d_R$-th power gives $\operatorname{HeightLe}(2 d_R \mathcal{B} \log b,\; \iota \mapsto |c(1)/c(\theta_\iota)|^{2 d_R})$.
3. Multiplying (1) and (2) (`HeightLe.mul`) reproduces $\mathfrak{z}(1)^2 / \mathfrak{z}(\theta_\iota)^2$ identically and gives total bound
   $$2 d_R (\mathcal{B} \log b - h_{\mathrm{main}}) + 2 d_R \mathcal{B} \log b = 2 d_R (2 \mathcal{B} \log b - h_{\mathrm{main}}). \qquad \square$$

**Corollary G.2 (Conditional Theorem C Height Comparison; `LongForms.lean:63–71`).**  
*Assume there exists a fit twist family $\theta$ (`Data.IsFitFamily θ`, whose unconditional existence `exists_isFitFamily` belongs to GAP-8). Let $y : \mathrm{Fin}\,n \to D.\mathrm{rows}$ be linearly independent with $n \ge (1 - 4/b^2) d_R$, `D.IndexLe y δ`, and $\mathrm{covolumeSq}(D.\Theta\,1 \circ y)_\sigma \le e^V$ for all $\sigma \in \operatorname{Aut}(\mathbb{C})$. Then*
$$d_R (h_{\mathrm{main}} - 3 \mathcal{B} \log b) \le V + 2\delta.$$

*Proof.* By the completed GAP-4 theorem `Data.heightLe_volume_rows` (`gap04_crude_rows_and_height.md`),
$$\operatorname{HeightLe}\!\left(V + 2\delta + b d_R,\;\; \iota \mapsto \frac{\mathfrak{z}(\theta_\iota)}{\mathfrak{z}(1)}\right).$$
Squaring this bound (`HeightLe.pow 2`) and multiplying by Theorem G.1 (`HeightLe.mul`) yields, since $\mathfrak{z}(\vartheta) \neq 0$ for all $\vartheta$ (`volume_iota_eq_prod_liftVolume`),
$$\operatorname{HeightLe}\!\left(2(V + 2\delta + b d_R) + 2 d_R (2 \mathcal{B} \log b - h_{\mathrm{main}}),\;\; \iota \mapsto 1\right).$$
By `HeightLe.nonneg` (product formula),
$$0 \le 2(V + 2\delta + b d_R) + 2 d_R (2 \mathcal{B} \log b - h_{\mathrm{main}}).$$
Dividing by $2$ and applying $b \le \mathcal{B} \log b$ (`D.le_of_hasLogBound`, since $\mathcal{B} = fa (\log b)^3 \gg b$) gives
$$d_R (h_{\mathrm{main}} - 3 \mathcal{B} \log b) \le V + 2\delta. \qquad \square$$
