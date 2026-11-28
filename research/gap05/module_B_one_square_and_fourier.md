# GAP-5 Module B — One-Square Exchange, Finite Fourier Identities, and Arithmetic Scalar Cost

**Status:** Reconstructed from Frozen Compact Source (`72fead102f663d5c7a407964a13dc0cf9d977207`)  
**Principal Sources:** `New/Exchange/OneSquare.lean`, `New/Exchange/SquareLawFourier.lean`, `New/Exchange/BlockPartners.lean`, `New/Exchange/RowLadder.lean`, `New/Exchange/CostOfSquares.lean`.

---

## B1. Analytic One-Square Identity (`one_square`, `OneSquare.lean:59–134`)

### B1.1. Setup and Edge Compatibility
Let $U_1, U_2, A, A'$ be Hermitian spaces over $E$ with index sets $n_1, n_2, n', n$ and sign vectors $s_1, s_2, s', s$, satisfying:
- $\sigma : n \oplus n' \simeq n_1 \oplus n_2$ (so $\operatorname{rk}(U_1 \oplus U_2) = \operatorname{rk} A + \operatorname{rk} A'$);
- $\operatorname{rk} A = \operatorname{rk} A' + 2e$;
- $q(U_1 \oplus U_2) = q(A) + q(A')$;
- $2 q(U_1 \oplus U_2) + 2 \le \operatorname{rk}(U_1 \oplus U_2) \le 2\mu_v + 2 q(U_1 \oplus U_2)$ for all $v \mid \infty$.

Let $I$ index a family of moduli and tame characters $(\mathfrak{m}_i, \nu_i, \chi_i)$ satisfying `IsTameFor (𝔪 i) (ν i) μ (χ i)`, together with four edge families (`IsEdgeFamily`):
- $h_1$ (`modLift` $U_1 \to A$, character $a_i$, real datum $\Phi_1$),
- $h_2$ (`modDescent` $A \to U_2$, character $b_i$, real datum $\Phi_2$),
- $h_4$ (`modDescent` $U_1 \to A'$, character $b_i$, real datum $\Phi_1'$),
- $h_3$ (`modLift` $A' \to U_2$, character $a_i$, real datum $\Phi_2'$),

whose characters satisfy the rank-twist compatibility $a_i(p) \cdot b_i(q) = \mathrm{rankTwist}(\nu_i^{-1}, n_1 \oplus n_2)$ whenever $|p| + |q| = |n_1| + |n_2|$. For $x \in M_{n' \times (n_1 \oplus n_2)}(R_{\mathfrak{m}_i})$ and $y \in M_{(n_1 \oplus n_2) \times n}(R_{\mathfrak{m}_i})$, form the two compositions:
$$u_i(x) := \mathrm{modDescent}_{A \to U_2}(\delta_{x_2}) \circ \mathrm{modLift}_{U_1 \to A}(\delta_{x_1}), \qquad v_i(y) := \mathrm{modLift}_{A' \to U_2}(\delta_{y_2}) \circ \mathrm{modDescent}_{U_1 \to A'}(\delta_{y_1}),$$
where $x = (x_1 \mid x_2)$ and $y = \binom{y_1}{y_2}$.

### B1.2. Analytic Proof (`OneSquare.lean:71–134`)
**Theorem B.1 (`one_square`).**  
*There exist $C \in \mathbb{R}$ and $\kappa \in \mathbb{C}$ (independent of $i \in I$; $\kappa$ is allowed to vanish) such that for every $i \in I$ there exists $c_i \in \mathbb{C}^\times$ with $|c_i|^2 = C \cdot \mathrm{lValueProd}(\mathfrak{m}_i.\mathrm{places}, \nu_i, e)$ such that for every $f \in U_1.\mathrm{Form}$ and every linear functional $l : U_2.\mathrm{Form} \to_\mathbb{C} \mathbb{C}$,*
$$\mathrm{SquareLaw}\bigl(\chi_i,\; \sigma,\; \kappa / c_i,\; x \mapsto l(u_i(x)f),\; y \mapsto l(v_i(y)f)\bigr).$$

*Proof.*
1. **Complementary-rank exchange input:** Apply Theorem A.1 (`exchange_theorem`) to $(W, V, V') = (U_1 \oplus U_2, A, A')$ with the polynomial real datum `polyVector` formed from $\Phi_1'$ and $\Phi_2'$ (which is rapid by `weightedNorm_polyVector_ne_top`). This produces $C \in \mathbb{R}$ and a rapid real datum $x_0$ on $(U_1 \oplus U_2, A)$, together with nonzero scalars $c_i$ satisfying $|c_i|^2 = C \cdot \mathrm{lValueProd}(\mathfrak{m}_i.\mathrm{places}, \nu_i, e)$.
2. **Integrable theta-kernel majorants (`exists_integrable_kernel_bound`, `OneSquare.lean:33–45`):** Because forms in `IsEdgeFamily` are rapid cusp forms (`form_mem_rapidFunctions`), combining the polynomial height growth of the theta kernel (`pairTheta_decay_of_onto`, for any $x$ with $x^T$ left-invertible) with rapid decay of $f_1, f_2$ yields a uniform integrable bound
   $$\|F(q)\| \le D_j \cdot \mathrm{weightedNorm}_{N_j}(v)$$
   on $([U_1] \times [U_2]) \times [A]$ for every index $j = ((f_1, f_2), (i, x))$.
3. **Polynomial approximation and 1D closure (`OneSquare.lean:79–100`):** Approximate $x_0$ in all weighted norms by a sequence of polynomial vectors $P_n \to x_0$ (`exists_tendsto_weightedNorm`). Decomposing each $P_n$ as a finite sum of pure tensors $P \otimes Q$ (`mem_rename_range_mul`):
   - By `IsEdgeFamily.exists_lift_eq_realConv`, the lifts with real data $P$ and $Q$ are real convolutions $R(\alpha) \circ \mathrm{modLift}$ and $R(\beta) \circ \mathrm{modLift}$.
   - Using `modKernel_sum_left` (tensor-factor compatibility of the Weil representation on $U_1 \oplus U_2$), Fubini's theorem (`integral_prod_symm`), Petersson convolution invariance (`petersson_realConv_realConv`), and the theta-kernel adjoint swap (`integral_mul_formLift_swap`), the triple integral of $f_1(g_1) f_2(g_2) \theta(P \otimes Q \otimes \delta_x)((g_1, g_2), h)$ equals a **scalar multiple** (independent of $j$) of $\int_{[U_2]} f_2(g) (u_i(x) f_1)(g)\,dg$.
   - Summing over pure tensors shows that for every $n$, the function $j \mapsto \int f_1 f_2 \theta(P_n \otimes \delta_x)$ lies in the 1-dimensional subspace $\mathbb{C} \cdot (j \mapsto \int f_2 \cdot u_i(x) f_1)$.
   - Since every 1-dimensional subspace of a topological vector space is sequentially closed (`closed_of_finiteDimensional.isSeqClosed`), passing to the limit $P_n \to x_0$ (dominated by Step 2) produces a **single** scalar $\kappa \in \mathbb{C}$ (independent of $i, f_1, f_2, x$, possibly $0$) such that
     $$\int_{[U_1] \times [U_2]} f_1(g_1) f_2(g_2)\,\mathrm{thetaIntegral}(x_0 \otimes \delta_x)(g_1, g_2)\,dg_1\,dg_2 = \kappa \int_{[U_2]} f_2(g)\,(u_i(x)f_1)(g)\,dg.$$
4. **Equivariance and partner law (`OneSquare.lean:104–134`):**
   - The left/right $\mathrm{GL}$-equivariance conditions of `SquareLaw` (`left_mul`, `right_mul`) follow directly from `formRep_formLift_of_eq_smul` and `pairWeil_modDatum_single` using the character product $a_i b_i = \mathrm{rankTwist}(\nu_i^{-1}, n_1 \oplus n_2)$.
   - For any partner pair $(\Phi, \Psi)$, test $\sum_y \Psi(y) v_i(y) f - (\kappa / c_i) \sum_x \Phi(x) u_i(x) f$ against an arbitrary $z \in U_2.\mathrm{Form}$ via the Petersson inner product (`ext_inner_left`). Expanding `modDatum` as a finite sum over matrices, applying `exchange_theorem` (Step 1), using the $\kappa$-identity (Step 3) on the large side, and applying `modKernel_sum_right` + `ThetaKernel.integral_lift_eq_integral_descent` on the small side yields exact equality. $\square$

---

## B2. Finite Partner and Fourier Identities (`BlockPartners.lean`, `SquareLawFourier.lean`)

Let $R$ be a finite commutative ring, $\chi : R^\times \to \mathbb{C}^\times$ a multiplicative character, and $\sigma : b \oplus a \simeq n$. Recall `SquareLaw χ σ c L L'` (`SquareLawFourier.lean:69–72`):
$$L(k x) = \chi(\det k) L(x), \qquad L'(y k') = \chi(\det k') L'(y), \qquad \sum_y \Psi(y) L'(y) = c \sum_x \Phi(x) L(x)$$
for all partners $(\Phi, \Psi)$ over $R$.

1. **Block partners (`partner_block`, `BlockPartners.lean:94–108`):** For any $f : M_{a \times b}(R) \to \mathbb{C}$, the functions
   $$\Phi(x_1 \mid x_2) = \chi^{-1}(\det x_2) f(x_2^{-1} x_1), \qquad \Psi\binom{y_1}{y_2} = \chi^{-1}(\det y_1) f(-y_2 y_1^{-1})$$
   (zero when the square block is non-invertible) satisfy `IsPartner ⊤ σ χ Φ Ψ`, by Jacobi's complementary-minor identity `det_fromRows_invLastRows` and `invLastRows_mul_firstCols`.
2. **Next-datum identity (`SquareLaw.sum_eq_nextDatum`, `SquareLawFourier.lean:111–127`):**
   Define `nextDatum p` on $(n \oplus b) \times (a \oplus b)$ matrices by
   $$\mathrm{nextDatum}(p)\begin{pmatrix} y_{11} & y_{12} \\ y_{21} & y_{22} \end{pmatrix} := \begin{cases} p(-y_{11}) / |M_{n \times b}(R)|, & y_{22} = 1 \text{ and } y_{21} = 0, \\ 0, & \text{otherwise.} \end{cases}$$
   For $\sigma = \mathrm{swapFirstTwo} : a \oplus (n \oplus b) \simeq n \oplus (a \oplus b)$ and any $p : M_{n \times a}(R) \to \mathbb{C}$:
   $$|\mathrm{GL}_a(R)| \sum_y p(y)\,L'\binom{y}{1_0} = c \cdot |\mathrm{GL}_{n \oplus b}(R)| \sum_x \mathrm{nextDatum}(p)(x)\,L(1_0 \mid x),$$
   where $1_0 = \binom{I}{0}$ is `inclMatrix R .inl`.
   *Proof:* Apply `h.partners` to `partner_block σ χ (Pi.single (fromRows x 0) 1)` for each $x$. Summing over $u \in \mathrm{GL}_a(R)$ on the left (using `h.right_mul`) produces $|\mathrm{GL}_a(R)| L'\binom{x}{1_0}$; summing over $g \in \mathrm{GL}_{n \oplus b}(R)$ on the right (using `h.left_mul` with upper-triangular shear $\begin{pmatrix} I & s \\ 0 & I \end{pmatrix}$ and averaging over $s \in M_{n \times b}(R)$) produces $|\mathrm{GL}_{n \oplus b}(R)| \cdot |M_{n \times b}(R)|^{-1} \sum_s L\bigl(1_0 \mid \begin{pmatrix} -x & s \\ 0 & I \end{pmatrix}\bigr)$. Multiplying by $p(-x)$ and summing over $x$ gives the identity. $\square$
3. **Finite partner-kernel identity (`exists_partner_kernel`, `SquareLawFourier.lean:171–193`):**
   Define `graphKernel χ e x y` as $\chi(\det k)/|\mathrm{GL}_b(R)|$ if $(x, y) = (\mathrm{invLastRows}_e k, \mathrm{firstCols}_e k)$ and $0$ otherwise. It satisfies `graphKernel_equivariant` and `sum_graphKernel_mul`. Choosing one orbit representative per $\mathrm{GL}_b(R)$-orbit defines $d(y) \in \{0, |\mathrm{GL}_b(R)|\}$ such that nonzero $d(y)\delta(x,y)$ are roots of unity transferring left-invertibility between blocks, $\mathbb{E}_k [d(yk)\delta(x,y)] = \delta(x,y)$, and whenever $y$ has a left-invertible block, `SquareLaw` gives $L'(y) = c \sum_x \delta(x,y) L(x)$.
4. **Finite Fourier identity (`SquareLaw.sum_fourier_eq_nextDatum`, `SquareLawFourier.lean:202–220`):**
   Let $\psi$ be a primitive additive character and $\chi$ a primitive multiplicative character of $R$, and let $|N| = n$, $|T| = t$. Then there exists $\gamma \in \mathbb{C}$ with
   $$|\gamma|^2 \cdot |R|^{t(t + 2n)} = 1$$
   such that for every `SquareLaw χ (swapFirstTwo (N ⊕ T) T N) c L L'` and every $p : M_{N \times (N \oplus T)}(R) \to \mathbb{C}$,
   $$\sum_y \mathcal{F}_\psi(\bar{p})(y)\,L'\binom{y}{1_0} = \gamma c \sum_x \mathcal{F}_\psi(\overline{\mathrm{nextDatum}(p)})(x)\,L(1_0 \mid x).$$
   *Proof:* Apply `sum_eq_nextDatum` to $\mathcal{F}_\psi(\bar{p})$ on the left. On the right, expand $\mathcal{F}_\psi(\overline{\mathrm{nextDatum}(p)})(x)$ into blocks $x = \begin{pmatrix} x_{11} & x_{12} \\ x_{21} & x_{22} \end{pmatrix}$: summing over the unconstrained $(1,2)$-block of `nextDatum p` enforces $x_{21} = 0$ by orthogonality of the primitive additive character $\psi$ (`sum_addChar_trace_mul`), leaving a factor $|R|^{nt}$ (which cancels $|M_{N \times T}(R)|^{-1}$); summing over $x_{22} \in M_{T \times T}(R)$ against the $\chi(\det)$-equivariant function $g \mapsto L(1_0 \mid \begin{pmatrix} x_{11} & x_{12} \\ 0 & g \end{pmatrix})$ evaluates via the **matrix Gauss sum** (`matrix_gauss_sum hψ hχ`), producing the exact factor $\overline{G(\psi, \chi, T)} / |M_{(T \oplus N) \times T}(R)|$ whose squared modulus is $|R|^{t^2} / |R|^{2t(t+n)} = |R|^{-t(t+2n)}$. $\square$

---

## B3. Arithmetic Scalar Cost and Discharge of Grid Routes (`CostOfSquares.lean`, `RowLadder.lean`)

Recall the exact definition (`CostOfSquares.lean:17–18`):
$$D.\mathrm{CostsSquares}(n, c) \;\Longleftrightarrow\; \forall \theta,\; D.\mathrm{IsFitFamily}(\theta) \implies \mathrm{HeightLe}\!\left(2 n t x^{999},\; \iota \mapsto \left|\frac{c(\theta_\iota)}{c(1)}\right|^{-2}\right).$$
(`Data.IsFitFamily` is strictly preserved as a hypothesis; fit-family existence belongs to GAP-8.)

1. **Zero-cost conductor powers (`CostsSquares.of_norm_sq_eq_mul_card_zpow`, `CostOfSquares.lean:33–36`):** If $|c(\vartheta)|^2 = C \cdot |R_{\mathfrak{m}(\vartheta, e)}|^k$ for $k \in \mathbb{Z}$, then $|c(\theta_\iota)/c(1)|^{-2} = (\theta_\iota.\mathrm{levelNorm})^{-k}$, which has `HeightLe 0` by `IsFitFamily.heightLe_of_eq_zpow_mul` (empty product). Hence `CostsSquares 0 c`.
2. **Product rule (`CostsSquares.mul`, `CostOfSquares.lean:22–24`):** By `HeightLe.mul`, `CostsSquares n c` and `CostsSquares n' c'` imply `CostsSquares N (c * c')` for $n + n' \le N$.
3. **Primitivity (`isPrimitiveMulChar_of_isTameFor`, `CostOfSquares.lean:42–49`):** For squarefree modulus $\mathfrak{m}(\vartheta, 1)$ ($e = 1$), `IsTameFor` implies `IsPrimitiveMulChar χ` (by CRT idempotents at a place $w$ where $a_w \neq 0$, using nontriviality of $\psi_w$).
4. **One-square cost (`exists_isTameFor_costsSquares_one`, `CostOfSquares.lean:54–63`):** For any ramified pair $p : D.\mathrm{Pair}$, $e \ge 1$, and $1 \le n \le m$, every $(\nu_p \vartheta^n)^{-1}$ is tame for $\mathfrak{m}(\vartheta, e)$, and any $c$ with $|c(\vartheta)|^2 = C \cdot \mathrm{lValueProd}(\mathfrak{m}(\vartheta, e).\mathrm{places}, (\nu_p \vartheta^n)^{-1}, p.z)$ satisfies `D.CostsSquares 1 c`:
   - In the ratio $|c(\theta_\iota)/c(1)|^{-2}$, the conductor factor contributes $(\theta_\iota.\mathrm{levelNorm})^{-p.z^2}$ (zero height cost), and the $L$-value factor is $\prod_{j=1}^{p.z} (p_j.\mathrm{ratio}(\theta_\iota^n, 1))^{-2}$, where each factor has height at most $2 x^{999}$ by `IsFitFamily.height_le` (since $p.z \le t$).
   - Multiplying across $1 \le j \le p.z \le t$ gives total height at most $2 t x^{999}$, i.e., `D.CostsSquares 1 c`.
5. **Discharge of `Data.exists_squareLaw_grid` (`RowLadder.lean:16–35`) and `Data.descent_past_gridPathMap` (`RowLadder.lean:40–62`):**
   Applying `exists_isTameFor_costsSquares_one` (with $e = b_1$, pair weight $w_{a+1} + w_{b+1}$, $z_{\mathrm{pair}} = t$) and `one_square` (Theorem B.1) to the four grid spaces around $(a, b)$ discharges `Data.exists_squareLaw_grid` unconditionally (with $\kappa$ independent of $\vartheta$ and $c(\vartheta) \neq 0$ satisfying `CostsSquares 1 c`). Induction on $a$ then discharges `Data.descent_past_gridPathMap` (costing $a$ squares and adding $2a$ tidy order), which in turn discharges `Data.hasRoute_succ` and `Data.gridPeriod_climb` in GAP-4. $\square$
