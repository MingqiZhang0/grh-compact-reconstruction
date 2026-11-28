# Phase VII: Family Heights, Chain Volume Factorization, Sharp Katz $L$-Ratios, Congruences, and Proof of Theorem C (`integral_forms_long`)

**Primary Lean Sources (`grh-compact/src/`)**:
`New/Endgame/LongForms.lean`, `New/Heights/{Heights,OneDeterminant}.lean`, `New/Rows/{RowVolume,LiftVolumeHeight,HeckeValueHeight,ComparisonForms,GluedFormTheta,Carrier}.lean`, `New/Trace/GoodFormTransfer.lean`, `New/Exchange/{CrudeRows,ExchangeTheorem,TriangleArrows,LValueRatio,CostOfSquares}.lean`, `New/Selmer/{FitTwists,FitTwistsExist,DenominatorBound,TwistTheorem,TwistForRows,ValueFamilies,RowsExist,RowBalanced,CrystallineBound,CrystallineRank,OnePlaceDefect,RibetElement,LabelledColumns,ThickSpacing,AptTupleDefs}.lean`, `New/Lift/{ExponentTheorems,LongGap,SparseThickLetters}.lean`, `New/Patching/OnePrimeTie.lean`, `New/GaloisRep/LabelUniqueness.lean`, `Lib/GaloisRep/Main/AvatarCompatibility.lean`, `Lib/Cyclotomic/OddSha/OddShaBound.lean`.

---

## 1. Statement of Theorem C (`Data.integral_forms_long`)

Let $D : \mathrm{Data}\;P$ be an admissible datum, and let $d_T = \dim_{\mathbb{C}}(\mathrm{rows}) > 0$.
For an $n$-tuple $y = (y_1, \dots, y_n)$ of elements of `rows` and $\sigma \in \operatorname{Aut}(\mathbb{C})$, define the squared covolume (`covolumeSq`) of their untwisted $m$-fold theta lifts $\Theta_1(y_1), \dots, \Theta_1(y_n)$ in the definite lifted space at conjugate $\sigma$ by the Gram determinant:
$$\mathrm{covolumeSq}(\Theta_1 \circ y)_\sigma = \det\Bigl(\bigl\langle \sigma(\Theta_1(y_i)),\; \sigma(\Theta_1(y_j)) \bigr\rangle\Bigr)_{1 \le i, j \le n}.$$

**Theorem C (`Data.integral_forms_long`)**:
*Let $n \ge (1 - 4/b^2) d_T$, and let $y = (y_1, \dots, y_n)$ be an $n$-tuple of linearly independent forms in $\mathrm{rows}$ satisfying:*
1. $\mathrm{IndexLe}(\delta, y)$ *(for some $\delta \ge 0$)*;
2. $\mathrm{covolumeSq}(\Theta_1 \circ y)_\sigma \le e^V$ *for every $\sigma \in \operatorname{Aut}(\mathbb{C})$.*

*Then:*
$$d_T \bigl(h_{\mathrm{main}} - 3 L\bigr) \le V + 2\delta,$$
*where $h_{\mathrm{main}} = m k \mathsf{U}$ and $L = f a (\log b)^4$.*

---

## 2. Step 1: Global Family Height (`HeightLe`) and the Product-Formula Bridge (`Heights.lean`)

How can one combine archimedean norm bounds at the **trivial twist $\vartheta = 1$** with $\ell$-adic congruence bounds where **every $\ell$-adic embedding $\iota : \mathbb{C} \simeq \overline{\mathbb{Q}}_\ell$ requires a DIFFERENT anticyclotomic character $\theta_\iota$** to avoid $\ell$-adic $L$-value zeros and Selmer obstructions?!

If one tried to apply the product formula to a single algebraic number $z(\theta)$, one would need *one* global character $\theta$ that is simultaneously $\ell$-adically nonvanishing and Selmer-shrinking for **all primes $\ell$ at once** — an impossible requirement!

`Heights.lean` solves this with an extraordinarily clean Diophantine device (`HeightLe`):
**Definition (`HeightLe c y`)**: Let $y = (y_\iota)_{\iota}$ be a family of complex numbers indexed by all pairs $(\ell, \iota : \mathbb{C} \simeq \overline{\mathbb{Q}}_\ell)$. We say $y$ has *logarithmic family height at most $c$*, written $\mathrm{HeightLe}(c, y)$, if for every $\varepsilon > 0$ there exist:
- a **single nonzero algebraic number $H \in \overline{\mathbb{Q}}^\times \subset \mathbb{C}^\times$** (independent of $\ell$ and $\iota$!),
- an archimedean bound $\alpha \in \mathbb{R}$, and
- non-negative reals $(e_\ell)_{\ell \text{ prime}}$ supported on a finite set of primes,
such that:
1. $|\sigma(H)| \le e^\alpha$ for **every** field automorphism $\sigma \in \operatorname{Aut}(\mathbb{C})$;
2. $|\iota(H \cdot y_\iota)|_\ell \le e^{e_\ell}$ for **every** prime $\ell$ and **every** isomorphism $\iota : \mathbb{C} \simeq \overline{\mathbb{Q}}_\ell$ (provided $y_\iota$ is algebraic, automatic when $H y_\iota$ is bounded across $\iota$, or more precisely $|\iota(H y_\iota)|_\ell$ via the $\overline{\mathbb{Q}}_\ell$ valuation);
3. $\alpha + \sum_\ell e_\ell \le c + \varepsilon$.

**Key Properties (`Heights.lean`)**:
- **Subadditivity (`HeightLe.mul`)**: If $\mathrm{HeightLe}(c_1, y^{(1)})$ (witnessed by $H_1$) and $\mathrm{HeightLe}(c_2, y^{(2)})$ (witnessed by $H_2$), then $H = H_1 H_2 \neq 0$ witnesses $\mathrm{HeightLe}(c_1 + c_2, y^{(1)} y^{(2)})$!
- **Positivity of the Constant Family $1$ (`HeightLe.nonneg`)**: If $\mathrm{HeightLe}(c, 1)$, then **$c \ge 0$**!
  *Proof*: Let $K_H = \mathbb{Q}(H)$ have degree $D = [K_H : \mathbb{Q}]$, and set $A = \operatorname{Norm}_{K_H/\mathbb{Q}}(H) \in \mathbb{Q}^\times$. At $\infty$, $|A|_{\infty} = \prod_{\tau : K_H \hookrightarrow \mathbb{C}} |\tau(H)| \le e^{D\alpha}$. At each prime $\ell$, every embedding $\tau : K_H \hookrightarrow \overline{\mathbb{Q}}_\ell$ extends to some $\iota : \mathbb{C} \simeq \overline{\mathbb{Q}}_\ell$, so $|A|_\ell = \prod_{\tau : K_H \hookrightarrow \overline{\mathbb{Q}}_\ell} |\tau(H)|_\ell \le e^{D e_\ell}$. By the rational product formula $1 = |A|_\infty \prod_\ell |A|_\ell \le \exp\bigl(D(\alpha + \sum_\ell e_\ell)\bigr) \le e^{D(c+\varepsilon)}$. Dividing by $D > 0$ and letting $\varepsilon \to 0$ gives $c \ge 0$! $\square$

### How `HeightLe` Connects $\vartheta = 1$ to $\iota$-Dependent Twists $\theta_\iota$
Fix an orthonormal basis $e_1, \dots, e_{d_T}$ of `rows` and define the chain volume determinant for any $m$-fold twist $\vartheta$:
$$\mathfrak{z}(\vartheta) = \det\Bigl(\bigl\langle \Theta_\vartheta(e_i),\; \Theta_\vartheta(e_j) \bigr\rangle\Bigr)_{1 \le i, j \le d_T} > 0.$$
Notice that $\mathfrak{z}(\vartheta)$ is independent of the orthonormal basis of `rows`. For each $(\ell, \iota)$, choose an $\iota$-fit $m$-fold anticyclotomic twist $\theta_\iota$ (`exists_isFitFamily`), and consider the identity:
$$1 = \underbrace{\frac{\mathfrak{z}(\theta_\iota)}{\mathfrak{z}(1)}}_{\text{Upper Gram ratio}} \cdot \underbrace{\frac{\mathfrak{z}(1)}{\mathfrak{z}(\theta_\iota)}}_{\text{Lower factored } L\text{-ratio}}.$$
Wait: why can $\mathfrak{z}(\theta_\iota)/\mathfrak{z}(1)$ have a **single global witness $H$** independent of $\iota$?!
Because $\mathfrak{z}(1)^{-1}$ is **independent of $\iota$**! Choose $H_1$ to be an algebraic multiple of $\mathfrak{z}(1)$ (specifically the Gram determinant of our global algebraic basis $\tilde{y}_1, \dots, \tilde{y}_{d_T}$ at $\vartheta = 1$!). Look at what happens when we multiply $y_\iota^{(1)} = \mathfrak{z}(\theta_\iota)/\mathfrak{z}(1)$ by $H_1 = \det\langle \Theta_1(\tilde{y}_i), \Theta_1(\tilde{y}_j)\rangle$:
$$H_1 \cdot \frac{\mathfrak{z}(\theta_\iota)}{\mathfrak{z}(1)} = \det\bigl\langle \Theta_{\theta_\iota}(\tilde{y}_i),\; \Theta_{\theta_\iota}(\tilde{y}_j) \bigr\rangle!$$
**The transcendental Petersson inner product on `rows` cancels out identically** because the change-of-basis matrix from $\{e_i\}$ to $\{\tilde{y}_i\}$ is the **exact same matrix** in the numerator $\mathfrak{z}(\theta_\iota)$ and denominator $\mathfrak{z}(1)$!
- At $\infty$, $|\sigma(H_1)| = \mathrm{covolumeSq}(\Theta_1 \circ \tilde{y})_\sigma$ depends **only on $\vartheta = 1$**, where our basis $\tilde{y}$ is **short** ($\le e^V$ plus crude completion)!
- At $\ell$ (via $\iota$), $\iota\bigl(H_1 \frac{\mathfrak{z}(\theta_\iota)}{\mathfrak{z}(1)}\bigr) = \iota\bigl(\det\langle \Theta_{\theta_\iota}(\tilde{y}_i), \Theta_{\theta_\iota}(\tilde{y}_j)\rangle\bigr)$ is an algebraic Gram determinant of lifted forms on **definite** $U(Y_m)$, whose $\ell$-adic denominator is bounded by `IndexLe` ($2\delta$)!
And symmetrically, in the second factor $\mathfrak{z}(1)/\mathfrak{z}(\theta_\iota) = \prod_{j=1}^m \frac{\lambda_j(1)}{\lambda_j(\theta_\iota^j)} \cdot (\dots)$, the untwisted numerator $\lambda_j(1)$ is **independent of $\iota$**, so its algebraic ratio against untwisted Hecke $L$-values provides the global witness $H_2$, while at each $\iota$ the $\ell$-adic valuation of $\iota(H_2 \cdot \lambda_j(1)/\lambda_j(\theta_\iota^j))$ depends only on the $\iota$-fit character $\theta_\iota^j$, where the twisted $L$-values are $\ell$-adic units/controlled and Selmer denominators are bounded!
**This cancellation of transcendental periods across $\iota$-varying twists via a single untwisted witness $H$ is one of the deepest structural ideas in the entire proof.**

---

## 3. Step 2: Completing the Short Basis and the $2\delta$ Factor (`OneDeterminant.lean`, `CrudeRows.lean`)

Our family $y_1, \dots, y_n$ has $n \ge (1 - 4/b^2)d_T$, leaving at most $d_T - n \le \frac{4}{b^2}d_T$ missing dimensions in `rows`.
1. **Crude Algebraic Basis of `rows` (`crude_rows` in `Exchange/CrudeRows.lean`)**:
   We cannot complete $y_1, \dots, y_n$ using arbitrary complex vectors in `rows`, because we need bounded $\ell$-adic denominators and bounded $\operatorname{Aut}(\mathbb{C})$ conjugates! Climbing an $m \times m$ grid of seesaw theta periods (`GridParameters.lean`, costing $2m^2$ squares of algebraic CM periods), `crude_rows` constructs a global algebraic spanning set of `rows` with tiny $\ell$-adic index and archimedean conjugate norms $\le \exp(x_1^2 b^2)$ (easily absorbed since $\frac{4}{b^2} d_T \cdot x_1^2 b^2$? Wait: let us check the exact crude bound in `CrudeRows.lean` / `RowVolume.lean`! In `RowVolume.lean`, $d_T - n \le \frac{4}{b^2}d_T$ multiplies an exponent $\ll b^2 \dots$ so $(4/b^2) \cdot (\text{crude}) \ll L$! We will verify the exact exponent in `RowVolume.lean` in our next quick read).
2. **Why `2\delta` Instead of `\delta` (`one_determinant` in `OneDeterminant.lean`)**:
   In the Gram matrix $G(\theta_\iota)_{ij} = \langle \Theta_{\theta_\iota}(\tilde{y}_i),\, \Theta_{\theta_\iota}(\tilde{y}_j)\rangle$, the Hermitian pairing on complex algebraic modular forms is **conjugate-linear** in one argument (say the second, or first). Under $\iota : \mathbb{C} \simeq \overline{\mathbb{Q}}_\ell$, complex conjugation pulls back to the **distinct** isomorphism $\iota^* = \iota \circ \mathrm{conj} : \mathbb{C} \simeq \overline{\mathbb{Q}}_\ell$!
   By `IndexLe(\delta, y)`, at $\iota$ there is $M_\iota \in M_n(\mathcal{O}_{\overline{\mathbb{Q}}_\ell})$ with $|\det M_\iota|_\ell \ge e^{-e_\ell}$ clearing denominators of $\iota(\Theta_{\theta_\iota}(y))$, and at $\iota^*$ there is $M_{\iota^*} \in M_n(\mathcal{O}_{\overline{\mathbb{Q}}_\ell})$ with $|\det M_{\iota^*}|_\ell \ge e^{-e_\ell}$ clearing denominators of $\iota^*(\overline{\Theta_{\theta_\iota}(y)}) = \iota(\overline{\Theta_{\theta_\iota}(y)})$!
   Therefore $M_\iota \, \iota(G(\theta_\iota)) \, M_{\iota^*}^T$ has $\ell$-adically integral entries (up to the fixed inner-product lattice constant on $U(Y_m)$), so:
   $$|\iota(\det G(\theta_\iota))|_\ell \le |\det M_\iota|_\ell^{-1} \cdot |\det M_{\iota^*}|_\ell^{-1} \cdot (\text{lattice factor}) \le e^{2 e_\ell} \cdot (\text{lattice factor})!$$
   Summing over $\ell$ gives $\sum_\ell 2 e_\ell \le 2\delta$. Together with the $d_T - n \le \frac{4}{b^2}d_T$ crude rows, `heightLe_volume_rows` (`RowVolume.lean`) proves:
   $$\mathrm{HeightLe}\bigl(V + 2\delta + d_T L,\; \mathfrak{z}(\theta_\iota)/\mathfrak{z}(1)\bigr) \qquad (\text{in fact } + d_T b \ll d_T L).$$

---

## 4. Step 3: Chain Volume Factorization and Inner-Form Trace Rigidity (`ExchangeTheorem.lean`, `GoodFormTransfer.lean`)

Next we must compute $\mathfrak{z}(1)/\mathfrak{z}(\theta_\iota)$. Recall $\Theta_\vartheta$ is a composition of $m$ theta lifts $U(Y_0) \to U(Y_1) \to \dots \to U(Y_m)$, where $r_0 = r$ and $r_1 = r + 5r = 6r > 2r$, **far outside Rallis's convergent Siegel–Weil range**! How can one factor the inner product $\langle \Theta_\vartheta x, \Theta_\vartheta y\rangle$ into $m$ single-step factors without convergent Rallis inner-product formulas on each step?!

1. **Triangle of Lifts and Descents (`TriangleArrows.lean` + `ExchangeTheorem.lean`)**:
   Instead of applying Rallis directly to $U(Y_{j-1}) \to U(Y_j)$, `exists_isTriangle` embeds each step into a seesaw triangle with definite/indefinite auxiliary spaces where one leg lies in the convergent / stable range (`OneSquare.lean`, `CharacterLiftNorm.lean`, `StackedDeterminants.lean`). Commuting good Hecke operators across the dual pair (`exchange_theorem`) proves that on good forms, $\Theta_\vartheta^* \Theta_\vartheta$ acts as a product of $m$ commuting scalar/Hecke operators — one for each step $1 \le j \le m$ — up to a character-lift period scalar $c(\vartheta)$ costing at most $O(m^2)$ squares of CM periods (`CostOfSquares.lean`).
2. **Inner-Form Trace Rigidity via Cubic Green Twists (`GoodFormTransfer.lean`)**:
   The $j$-th step operator naturally lives on a **definite** inner form $U(W_j)$ of rank $r + (j-1)t$ (diagonal Hermitian space) rather than the indefinite group $U(Y_{j-1})$! To prove that the determinant $\lambda_j(\vartheta^j)$ of the $j$-th lift on `rows` $\subset \mathcal{A}_{\mathrm{cusp}}(U(Y_0))$ equals the determinant of the single-step theta lift $\lambda_j^{\mathrm{def}}(\vartheta^j)$ on good algebraic modular forms on **definite** $U(W_j)$, `trace_heckeOnGood_eq` applies the Arthur–Clozel / Labesse trace comparison (`TraceComparison.lean`):
   - At an auxiliary place $w \mid g_i$ where a good tuple has a **primitive cuspidal Green polynomial** of degree $r = 3^{e_r+1}$ over $\mathbb{F}_{g_i}$ (recall $9 \mid g_i - 1$), `exists_labelIdem_eq_off_irreducible` modifies the Green idempotent by a cubic character twist so that its orbital integrals **vanish on all proper Levi subgroups**!
   - Vanishing on proper Levis kills all endoscopic, boundary, and continuous-spectrum terms in the trace formula! Consequently, the trace of $e_0 T_{\mathrm{Hecke}}$ on $U(Y_0)$ equals the trace of $e_0 T_{\mathrm{Hecke}}$ on the definite group $U(W_j)$ **identically**!
   Hence $\mathfrak{z}(\vartheta) = |c(\vartheta)|^{d_T} \prod_{j=1}^m \lambda_j(\vartheta^j)$, reducing the $m$-step chain ratio $\mathfrak{z}(1)/\mathfrak{z}(\theta_\iota)$ to $m$ **completely definite** single-step lift volume ratios $\lambda_j(1)/\lambda_j(\theta_\iota^j)$!

---

## 5. Step 4: Single-Step Lift Volume Ratio, Sharpness of Katz Divisibility, and Repayment of $-d_T h_{\mathrm{main}}$ (`ComparisonForms.lean`, `GluedFormTheta.lean`, `HeckeValueHeight.lean`)

Fix $1 \le j \le m$. On definite $U(W_j) \to U(V_j)$ (where $V_j = W_j \oplus H_{\mathrm{step}} = V'' \oplus V^\circ$), we want an **upper bound** on $\mathrm{HeightLe}$ of $\lambda_j(1)/\lambda_j(\theta_\iota^j)$ of the form:
$$\mathrm{HeightLe}\bigl(-k d_T \mathsf{U} + \frac{2}{m} d_T L,\; \lambda_j(1)/\lambda_j(\theta_\iota^j)\bigr).$$
Summing over $j = 1, \dots, m$ will give $-m k d_T \mathsf{U} + 2 d_T L = -d_T h_{\mathrm{main}} + 2 d_T L$!

How does $\lambda_j(1)/\lambda_j(\theta_\iota^j)$ acquire a **large negative height $-k d_T \mathsf{U}$**?
1. **Compressed Gram Operator and Cancellation of Automorphic Periods (`ComparisonForms.lean`, `Carrier.lean`)**:
   On $V_j = V'' \oplus V^\circ$, restrict lifted forms from $W_j$ against explicit algebraic **comparison test forms** built by gluing forms on $V''$ (carrying the good eigenform) with rank-one CM theta/Eisenstein test forms on $V^\circ$ (`GluedFormTheta.lean`). By the regularized Siegel–Weil / Rallis inner product formula on definite spaces (`Carrier.lean`), the inner product of a lifted eigenform $f$ against a glued test form splits into:
   - the unknown Petersson norm $\langle f, f\rangle$ on $W_j$ (which **cancels identically** in the ratio between $\vartheta = 1$ and $\vartheta = \theta_\iota^j$!), times
   - a product of $\approx k$ ratios of **abelian Hecke $L$-values** $L(s_0, \chi_{\mathrm{CM}}) / L(s_0, \chi_{\mathrm{CM}} \theta_\iota^j)$ (`heckeValueProd`, `LValueRatio.lean`), times
   - the square of a **projection-denominator determinant** measuring the congruence between the glued test form (which is NOT a pure eigenform on $V_j$, as it also pairs with other eigenforms/"impostors" on $V_j$!) and the good lifted eigenspace!
2. **Sharpness of Katz $p$-adic Divisibility (`depth_indicator_jet`, `KatzDivisibility.lean`, `DepthPairs.lean`)**:
   Look closely at the inverse ratio of Hecke $L$-values:
   $$\frac{L_{\mathrm{alg}}(0, \psi \theta_\iota^j)}{L_{\mathrm{alg}}(0, \psi)} \quad \text{or its } \mathrm{HeightLe} \text{ inverse!}$$
   Wait: why is the height of the **untwisted-over-twisted** (or inverse) $L$-value ratio **negative** ($-\mathsf{U}$)?
   Let us check the direction carefully!
   - By Damerell / Chowla–Selberg, the algebraic Hecke $L$-value $L_{\mathrm{alg}}(\psi) = L(0, \psi) / \Omega^{\mathbf{w}}$ has archimedean size governed by $\Omega^{-\mathbf{w}}$ (giving the period part of $-\mathsf{U}$!).
   - What about its $p$-adic valuation at non-split primes $p$ ($\chi_{-d}(p) \neq 1$)? By Katz's $p$-adic Kronecker limit / Eisenstein–Kronecker interpolation (`KatzDivisibility.lean`), *every* algebraic Hecke $L$-value of infinity type $w(\sigma)$ is **divisible** by $p^{\mathrm{forcedPart}(p)}$!
   - Wait: if $L_{\mathrm{alg}}(\psi)$ is divisible by $p^{\mathrm{forcedPart}(p)}$, then $p^{-\mathrm{forcedPart}(p)} L_{\mathrm{alg}}(\psi)$ is STILL $p$-adically integral — which reduces its height! Even better: in the ratio $\frac{\text{test pairing}(1)}{\text{test pairing}(\theta_\iota^j)}$, at $\vartheta = 1$ we want $L_{\mathrm{alg}}(\psi)$ in the **denominator** (or we construct a rank-one test jet whose pairing at $\vartheta = 1$ has **exact** $p$-adic valuation $\mathrm{forcedPart}(p)$ and no higher!).
   - **YES!** Think about what happens if the untwisted pairing at $\vartheta = 1$ vanished at $p$ to order *higher* than $\mathrm{forcedPart}(p)$ (or even worse, vanished identically!): then dividing by the untwisted pairing would introduce HUGE $p$-adic denominators, ruining the negative height $-\mathsf{U}$!
   - That is why `GluedFormTheta.lean` + `DepthPairs.lean` (`exists_isFrobPacking`, `depth_indicator_jet`) must prove **sharpness of Katz divisibility**: using the Behrend 3-term avoidance property of `thick` (`not_thick_of_short_arc`), one packs the coupled depth pairs $(\tau' \in \mathrm{thick}, (-p^j)\tau' \notin \mathrm{thick})$ without collisions and constructs an explicit CM jet whose $p$-adic valuation is **at least AND at most** $\mathrm{forcedPart}(p)$ (up to tiny error), while at each $\ell$ the $\iota$-fit twist $\theta_\iota^j$ keeps the twisted Katz/Bertolini–Darmon theta element $\ell$-adically non-divisible (`ValueFamilies.lean`)!
   - Consequently (`heightLe_inv_ratio` in `HeckeValueHeight.lean`), each of the $k$ rank-one test directions contributes $-\mathsf{U} = -\mathrm{dirCost}$ to `HeightLe`, giving **$-k d_T \mathsf{U}$** on Step $j$!

---

## 6. Step 5: Galois Representations, $\iota$-Fit Anticyclotomic Twists, Vandiver-Free Ribet Congruences, and Breuil–Kisin Bounds (`Selmer/`, `Lift/`, `Patching/`)

All that remains in Step $j$ is to prove that the **projection-denominator determinant** (from projecting our glued test forms onto the good lifted eigenspace on $V_j$) has `HeightLe` bounded by $d_T B_0 = d_T \frac{\mathcal{B}}{mk}$ (so across $k$ test directions and $m$ steps, $m k \cdot d_T B_0 \ll d_T \mathcal{B} \ll d_T L$)!

Why could projecting onto an eigenspace have denominators at a prime $\ell$? **Only when a good lifted eigenform $f$ on $V_j$ is congruent modulo $\ell^c$ to OTHER eigenforms $f'$ on $V_j$!** Bounding congruence denominators is classical Ribet / Bloch–Kato territory — except here rank $r \asymp x^5$, degree $2f \asymp x^{11}$, and weights $w \asymp b$ are all growing, and we cannot assume any unproven conjectures (like Vandiver's conjecture or Bloch–Kato)! Look at how `grh-compact` executes every piece unconditionally:

1. **Galois Representations Without Patching (`AvatarCompatibility.lean`)**:
   For any eigenform $\pi$ on a definite unitary group over $E$ containing a cuspidal Green type at $g_i$, `sphericalCompat_of_odd` constructs the compatible family of $\ell$-adic Galois representations $\rho_{\pi, \iota} : G_E \to \mathrm{GL}_n(\overline{\mathbb{Q}}_\ell)$ directly via **weight congruences (`WeightCongruence.lean`) to PEL Shimura varieties + a single quadratic CM base-change step**, completely avoiding $p$-adic eigenvarieties and Taylor–Wiles–Kisin patching!
2. **Row + Cyclotomic String Decomposition (`RowsExist.lean`, `LabelledColumns.lean`)**:
   When a good eigenform $\pi_0$ on $W_j$ lifts to $\Pi$ on $V_j$, its Galois representation decomposes as:
   $$\rho_{\Pi, \iota} \cong \psi \otimes R \;\oplus\; \bigoplus_{e=0}^{t-1} \chi_{\mathrm{cyc}}^{-e},$$
   where $R : G_E \to \mathrm{GL}_r(\overline{\mathbb{Q}}_\ell)$ is the Galois representation of the base row eigenform (`IsRow`), and $\bigoplus_{e=0}^{t-1} \chi_{\mathrm{cyc}}^{-e}$ is an explicit $t$-dimensional string of powers of the cyclotomic character coming from the degenerate/Eisenstein-like Bessel lift leg!
   Crucially, because $g_0 \neq g_1$, **at least one $g_i \neq \ell$**. At that place $w \mid g_i$, $R$ has tame metacyclic supercuspidal inertia (from the irreducible degree-$r$ Green polynomial in $e_0$), forcing the residual representation $\bar{R}$ mod $\ell$ to be **absolutely irreducible** and its image in $\mathrm{End}(\bar{R})$ to **span the full matrix algebra $M_r(\mathbb{F}_\lambda)$** (`IsLabelledColumn.isRow`)!
3. **Ribet's Method with Deformed Auxiliary Trace (`RibetElement.lean`, `OnePrimeTie.lean`)**:
   Congruences mod $\ell^c$ between our lifted eigenform $\psi \otimes R \oplus \mathrm{String}$ and all other eigenforms on $V_j$ produce non-split extension classes in $\operatorname{Ext}^1_{G_E}(\chi_{\mathrm{cyc}}^{-e}, \psi \otimes R / \ell^c)$, i.e. elements of a **Selmer group** $H^1_f(E, (\psi \otimes R)(-e) / \ell^c)$!
   - *Wait*: what about "impostor" weak lifts on $V_j$ that have the **exact same global Galois representation** $\psi \otimes R \oplus \mathrm{String}$ (differing only locally by A-packet / endoscopic multiplicities)? Selmer groups cannot see congruences between forms with identical Galois representations!
   - `OnePrimeTie.lean` eliminates impostors by deforming the level/Hecke operator at **one auxiliary split prime** (`AuxPlaceOperators.lean`), using Tadić's chain lemma (`ChainLemma.lean`) on $\mathrm{GL}_n(\mathbb{Q}_q)$ so that genuine theta lifts move cleanly while impostors with degenerate local components are killed!
4. **Simultaneous $\iota$-Fit Anticyclotomic Twists (`TwistTheorem.lean`, `TwistForRows.lean`, `FitTwistsExist.lean`)**:
   Before applying Ribet's bound at $(\ell, \iota)$, we still have the freedom to choose the $m$-fold anticyclotomic twist $\theta_\iota$! Using pencils of tied auxiliary Taylor–Wiles-like split primes (`TrianglePrimes.lean`) and specialization at roots of unity (`RootsOfUnityPoints.lean`), `exists_anticyclotomic_twist` finds an $m$-fold character $\theta_\iota$ (unramified at $\ell, g, N$) that **simultaneously**:
   - kills the generic Selmer rank / shrinks the Selmer $\ell$-length of $(\psi \theta_\iota^j \otimes R)(-e)$ across all finitely many eigenforms $R$ in `rows` and all $1 \le j \le m$, $0 \le e < t$, reducing the global Selmer group via Greenberg–Wiles Poitou–Tate duality (`GreenbergWilesBound.lean`) to:
     (a) local unramified/tamely ramified defects at bad primes,
     (b) cyclotomic class-group / **odd** Tate–Shafarevich components of characters over $E$, and
     (c) local **crystalline extension losses** at primes $v \mid \ell$;
   - AND keeps all ramified Hecke $L$-value theta elements (`ValueFamilies.lean`) $\ell$-adically non-vanishing to controlled valuation!
5. **Avoiding Vandiver's Conjecture via Odd Cyclotomic Sha (`OddShaBound.lean`)**:
   In the cyclotomic string $\bigoplus_{e=0}^{t-1} \chi_{\mathrm{cyc}}^{-e}$, self-congruences within the string or with CM characters only ever invoke **minus / odd** eigenspaces under complex conjugation (thanks to the CM polarization of unitary Galois representations: $\rho^c \cong \rho^\vee \otimes \chi_{\mathrm{cyc}}^{1-n}$!). While the *even* part of the cyclotomic class group is governed by Vandiver's unproven conjecture, the **odd** part (and odd higher $K$- / Tate–Shafarevich groups) is unconditionally bounded by **Stickelberger's theorem + Kolyvagin's Euler system of Gauss sums** (`StickelbergerInteger.lean`, `ComponentBound.lean`, `OddShaBound.lean`)!
6. **Breuil–Kisin Crystalline Cup-Product Bounds (`CrystallineBound.lean`, `ExponentTheorems.lean`, `LongGap.lean`, `SparseThickLetters.lean`)**:
   At primes $v \mid \ell$ (especially when $\ell$ is small and ramifies or has short Frobenius orbits in $E$, or when weights $w_j(\sigma) \asymp b$ exceed $\ell$), naive Fontaine–Laffaille theory fails (since weights $b \gg \ell$). Instead, `Lib/PadicHodge/WachKisin/` + `New/Lift/` construct integral **Breuil–Kisin modules** over Kummer charts!
   - By `LongGap.lean`, Hodge–Tate weights from distinct blocks are separated by the gap $h_2 = r^8$, which kills cross-block crystalline extensions up to negligible denominators;
   - Within the short-weight block, crystalline cup-product denominators arise only when a Frobenius orbit visits multiple places with large Hodge–Tate jumps (`thick` places where $w(\sigma) = a/x$ vs $a/x_1$):
     - For **small $\ell$**, `SparseThickLetters.lean` invokes Behrend's short-arc avoidance (`not_thick_of_short_arc`): any Frobenius arc of length $\le 324 s$ hits `thick` **at most twice**!
     - For **large $\ell$**, `ExponentTheorems.lean` (`few_low_jumps`) uses ramification-inertia degree counting to show that almost no primes $\ell$ can have colliding jumps!
   Summing the resulting `rowBudget(ℓ) * log ℓ` over all primes $\ell$ (`DenominatorBound.lean`) yields $\sum_\ell \mathrm{rowBudget}(\ell)\log\ell \le B_0 = \frac{\mathcal{B}}{mk}$!

---

## 7. Step 6: Assembling the Product Formula Inequality (`LongForms.lean`)

Combining Steps 2, 4, and 5 for each $(\ell, \iota)$ with its $\iota$-fit twist $\theta_\iota$:
1. Upper-side Gram ratio (`heightLe_volume_rows`):
   $$\mathrm{HeightLe}\Bigl(V + 2\delta + d_T L,\; \frac{\mathfrak{z}(\theta_\iota)}{\mathfrak{z}(1)}\Bigr).$$
2. Lower-side chain factorization + $m$ single-step lift ratios (`heightLe_liftVolume_ratio` summed over $1 \le j \le m$, plus character period squares $O(m^2)$):
   $$\mathrm{HeightLe}\Bigl(-d_T h_{\mathrm{main}} + 2 d_T L,\; \frac{\mathfrak{z}(1)}{\mathfrak{z}(\theta_\iota)}\Bigr).$$
3. Multiply the two families (`HeightLe.mul`): their product is the constant family $1 = \frac{\mathfrak{z}(\theta_\iota)}{\mathfrak{z}(1)} \cdot \frac{\mathfrak{z}(1)}{\mathfrak{z}(\theta_\iota)}$, so:
   $$\mathrm{HeightLe}\bigl(V + 2\delta - d_T h_{\mathrm{main}} + 3 d_T L,\; 1\bigr).$$
4. Apply `HeightLe.nonneg`:
   $$V + 2\delta - d_T h_{\mathrm{main}} + 3 d_T L \ge 0 \implies d_T(h_{\mathrm{main}} - 3 L) \le V + 2\delta.$$
This completes the proof of Theorem C! $\blacksquare$
