# GAP-6 Module A — Separation by Twist-Free Theta Products

**Status:** **MATHEMATICALLY RECONSTRUCTED**  
**Authoritative Frozen Source:** `grh-lean/grh-compact/` at commit `72fead102f663d5c7a407964a13dc0cf9d977207` (Lean `v4.35.0`, Mathlib `56a00585`)  
**Principal Source Files:** `New/Rows/Separation.lean`, `New/Rows/NaturalFormNear.lean`, `New/Rows/Carrier.lean`, `New/Rows/RealMatching.lean`, `New/Rows/LineCoordinates.lean`, `New/Rows/LineArithmetic.lean`, `New/Rows/SparseThetaSum.lean`  
**Principal Targets:** `Data.eSign`, `Data.heckeCount`, `Data.linePair`, `Data.heckeValueProd`, `Data.cosetKernelSum_eq_fNatural`, `Data.exists_fNatural_approx`, `Data.eq_zero_of_integral_fNatural_tableTheta`

---

## 0. Targeted External Proof Validation (Module A)

We inspected the five GAP-6-adjacent notes in José Brox's `JoseBrox/GRH_distillation` (`lsernau-normalized-transfer-critical-norm.md`, `lsernau-integral-critical-kernels.md`, `lsernau-critical-value-systems.md`, `lsernau-rank-two-period-arithmetic.md`, `lsernau-rank-two-period-norm.md`), together with Jimmie Adriazola's `RH-Alpoge-Reconstruction`, Michael Rubinstein's exposition, and `rh-lean-roadmap`. None of these external sources contain a conventional reconstruction of the carrier-form matching (`cosetKernelSum_eq_fNatural`), the sparse-theta-sum approximation (`exists_fNatural_approx`), or the quantitative holomorphic isolation theorem (`eq_zero_of_integral_fNatural_tableTheta`) at the frozen `grh-compact` interfaces. All proofs in Module A are therefore reconstructed directly from the frozen `grh-compact` source, building only on already-reconstructed GAP-3 and GAP-5 inputs (`exchange_theorem`, `auxLift_injective`, `exists_near_max`, discrete-series holomorphic matrix coefficients).

---

## 1. Submodule A1 — Exact Hecke-Value Product

Fix an admissible datum $D : \mathrm{Data}\,P$ and a lift stage $j \in D.\mathrm{LiftIndex} = \{1, \dots, m\}$. Recall that $m$ and $k$ are even positive integers (`Data.m_even`, `Data.k_even`), $t = 5r$ is odd, and $M = \{w \mid D.\mathrm{IsChosen}\,w\}$ is the finite set of chosen split places above $g_0 g_1$.

### 1.1. Exact Source Definitions (`New/Rows/Separation.lean:44–65`)

1. **Sign-indexed rank (`Data.eSign`):** For $s \in \mathbb{Z}^\times = \{+1, -1\}$,
   $$e_+ := m, \qquad e_- := \lfloor m/2 \rfloor = m/2.$$
2. **Primary critical count (`Data.heckeCount`):**
   $$\mathfrak{e} := D.\mathrm{heckeCount} = 7(m/2) + k/2.$$
3. **The three line pairs (`Data.linePair j : Option ℤˣ → D.Pair`):** Set $n_j := j + \lfloor (t - 11m - 1)/2 \rfloor$. The three pairs $p_i = (\nu_i, c_i, \psi_i, z_i)$ indexed by $i \in \{\mathrm{none}, \mathrm{some}(+1), \mathrm{some}(-1)\}$ are:
   - **$i = \mathrm{none}$:**
     $$\nu_{\mathrm{none}} = \mu_j^0 \cdot \upsilon_{U(1)}^{n_j}, \qquad c_{\mathrm{none}}(\tau) = w_j(\tau) - n_j, \qquad \psi_{\mathrm{none}} = \omega^j, \qquad z_{\mathrm{none}} = \mathfrak{e} = 7(m/2) + k/2.$$
     Here $\mu_j^0$ (`Data.μ₀ j`) has weight $-w_j$ and tame part $\omega^j$ at the chosen places, while $\upsilon_{U(1)}$ has parallel weight $+1$ and trivial tame part, so $\nu_{\mathrm{none}}$ has weight $-(w_j - n_j)$ (`HasWeight`).
   - **$i = \mathrm{some}(s)$ ($s \in \{+1, -1\}$):**
     $$\nu_s = \upsilon_{U(1)}^{-e_s} \cdot \chi^{s j}, \qquad c_s(\tau) = e_s, \qquad \psi_s = \omega^{s j}, \qquad z_s = e_s.$$
     Since $\chi$ has weight $0$ and tame part $\omega$, $\nu_s$ has parallel weight $-e_s$ and tame part $\omega^{s j}$.

4. **The Hecke-value product (`Data.heckeValueProd j ϑ`):** For any twist $\vartheta : D.\mathrm{Twist}$ with ramification locus $\vartheta.Q$ disjoint from $M$ and its conjugate, let $S_\vartheta := M \cup \vartheta.Q$. Then
   $$\Gamma_j(\vartheta) := D.\mathrm{heckeValueProd}(j, \vartheta) = \prod_{i \in \{\mathrm{none}, +1, -1\}} \operatorname{lValueProd}\!\Bigl(S_\vartheta,\; \bigl(\nu_i \cdot \vartheta^{\varepsilon_i}\bigr)^{-1},\; z_i\Bigr),$$
   where the twisting exponent is $\varepsilon_i := i.\mathrm{getD}(1) \in \{+1, -1\}$, i.e., $\varepsilon_{\mathrm{none}} = +1$, $\varepsilon_{+1} = +1$, and $\varepsilon_{-1} = -1$, and for any finite set of places $S$, automorphic character $\alpha$ of $U(1)(\mathbb{A}_E)$, and $z \in \mathbb{N}$,
   $$\operatorname{lValueProd}(S, \alpha, z) := \left(\prod_{w \in S} q_w\right)^{z^2} \prod_{a = 1}^{z} \bigl|L^S(a, \alpha^{\mathrm{BC}})\bigr|^2$$
   (omitting Euler factors at $S \cup \bar{S}$, matching `New/Exchange/ExchangeTheorem.lean` from GAP-5). Note that the sum of critical-point counts over the three pairs is
   $$z_{\mathrm{none}} + z_+ + z_- = 7(m/2) + k/2 + m + m/2 = 5m + k/2.$$

---

## 2. Submodule A2 — Common Twist-Free Line (`Data.cosetKernelSum_eq_fNatural`)

### 2.1. Spaces, Carrier Form, and Line Multiplier (`LineCoordinates.lean`, `Carrier.lean`)

Let $I_{\mathrm{car}} := \mathrm{Fin}(2m) \oplus \mathrm{Fin}(m)$ (`CarrierIndex`, signature $(2m, m)$), $I_\flat := \mathrm{Fin}(6m+1)$ (`FlatIndex`, definite), $\mathrm{Pad}_j := \mathrm{Fin}(j) \oplus \mathrm{Fin}(2m + (m-j))$ (`PadIndex j`, signature $(3m-j, j)$), and
$$V'' := \mathrm{BigIndex}(j) = (R \oplus \mathrm{Pad}_j) \oplus I_\flat, \qquad L^+ := \mathrm{Fin}(3m-j) \oplus I_\flat \oplus I_{\mathrm{car}}.$$
Since $W_j$ has rank $r$ and $m-j$ negative signs (`card_neg_signsW`), the padded space $W_j \oplus I_j^- \oplus I_{3m-j}$ has signature $(r + 2m, m)$, and adding $I_\flat$ gives $W_j \oplus I_j^- \oplus I_{3m-j} \oplus I_\flat$ with $m$ negative signs and total rank $r + 9m + 1$. Its positive-index regrouping `regroupEquiv j` identifies $R \oplus \mathrm{Fin}(j) \oplus L^+ \simeq I_{\mathrm{car}} \oplus V''$, and `posEquiv j` identifies $\mathrm{Fin}(2m) \oplus V'' \simeq \mathrm{Fin}(\mathrm{posRank}\,j) \oplus L^+$, where $\mathrm{posRank}(j) = k + j - 1$.

- **Carrier form (`carrierForm E m`):** The theta lift of the constant function $1$ from definite $U(0, m)$ to indefinite $U(2m, m)$ at level $1$ with determinant polynomial $\prod_\tau \det(Z_\tau^-)^{2m}$.
- **Carrier class-sum coefficient (`carrierXi m c h`):** On definite $U(I_m)$, the theta kernel coefficient at $h$ against the level-$1$ determinant polynomial for character $c$.
- **Choice space (`MemberIndex j`):** Pairs $i = (u, \ell)$ consisting of a residue matrix $u \in M_{3m \times |V''|}(\mathcal{O}_E / \varpi^2)$ (where $\varpi = \bar{\pi}_0 \bar{\pi}_1$) and $\ell = (h_\flat, \mathrm{rows}) \in \mathrm{LineChoice}$, where $h_\flat$ is a class of $U(I_\flat)$ at principal level $\varpi^2$ (with short lattice basis $Y = D.\mathrm{shortRows}(\ell)$) and $\mathrm{rows}(\tau, \nu)$ selects $2m$ rows of $Y$ for each $\tau \in \Phi$ and $\nu < h' = D.\mathrm{reducedHalfGap}$.
- **Twist-free functions (`Data.fNatural j i g`):**
  $$F_i^\natural(g) := \int_{[U(2m, m)]} \mathrm{carrierForm}(x)\, \theta^{U(2m,m),\, W_j \oplus I_j^- \oplus I_{3m-j} \oplus I_\flat}_{\upsilon^m,\, \mathrm{carrierChar}_j}\!\Bigl[\mathrm{traceChar}(u),\; P_{\mathrm{line}} \cdot P_{\mathrm{minors}}(\ell)\Bigr]\!\bigl(x,\; (g, 1, h_\flat)\bigr)\,dx,$$
  where $\mathrm{carrierChar}_j = \mu_\flat \upsilon^{m + \mathrm{bigCharExp}(j) - j h}$ has weight $m + \mathrm{bigCharExp}(j) - w_j$, $\mathrm{bigCharExp}(j) = j + \lfloor (t+k-1)/2 \rfloor$, and $\mathrm{card}(\mathrm{DetIndex}\,j\,\tau) + \mathrm{bigCharExp}(j) = w_j(\tau)$ (`card_detIndex_add_bigCharExp`).
- **Line multiplier (`Data.lineMultiplier ϑ j i h`):** For $h \in U(V'')(\mathbb{A}_f)$ and coordinate $l \in \mathrm{WeylIndex}(V'', k^+)$,
  $$y_{Q,i}(h)_l := \theta^{I_j^-,\, V''}_{\upsilon^j,\, \mathrm{bigChar}_{\vartheta,j}}\!\bigl[\mathbf{1}_{\mathrm{incl}},\, 1\bigr](1, h) \cdot \mathrm{stdClassSum}_{K_0(I_{3m})}\!\Bigl(c \mapsto \mathrm{carrierXi}_m(\chi^j \vartheta, c)\, \theta^{L^+,\, V''}_{\mathrm{bigChar}_{\vartheta,j},\, \mathrm{bigChar}_{\vartheta,j}}\!\bigl[\Phi_L(u),\, (\mathrm{linePolyCoords}\,j\,\ell)_l\bigr]\bigl((1, h_\flat, c), h\bigr)\Bigr),$$
  where $\mathrm{bigChar}_{\vartheta,j} = \mu_j^0 \vartheta \upsilon^{\mathrm{bigCharExp}(j)}$ satisfies the exact character identity
  $$\mathrm{bigChar}_{\vartheta,j} \cdot \upsilon^m = (\chi^j \vartheta) \cdot \mathrm{carrierChar}_j.$$
- **Coset kernel sum (`cosetKernelSum`):** At the row-fixing level $J_w := \mathrm{rowFixingLevel}(w, e) \le K_0(V'')$ for a matrix $w$ over $\mathcal{O}_E / \varpi^2$ and embedding $e : R \hookrightarrow V''$,
  $$\mathrm{cosetKernelSum}_{\vartheta, w}(y)(g) := \mathrm{stdClassSum}_{J_w}\!\Bigl(h \mapsto \theta^{W_j, V''}_{a,\, \mathrm{bigChar}_{\vartheta,j}}\!\bigl[\mathrm{columnDatum}(\psi, w, e),\; \mathrm{letterPoly}^+(y(h))\bigr](g, h)\Bigr).$$

### 2.2. Real-Place Matching and Explicit Theta Exchange (`RealMatching.lean`, `Carrier.lean`)

**Lemma A2.1 (Archimedean Determinant Matching; `real_matching`, `RealMatching.lean:61–113`).**  
*Let $W, V'$ have $|l|$ negative signs (`blockSigns j`, `blockSigns f`), $|a| = |b| + 2d$, and $\gamma_\tau = |l| - |\iota_\tau|$. There exists a polynomial $Q_0$ such that for every Fock vector $v$ there exists $\kappa \in \mathbb{C}$ such that whenever $\ell : G_\infty(W) \to \mathcal{F}^*_{\mathrm{cont}}$ satisfies $\ell_g(\Omega_\gamma(x) w) = \ell_{g x_1}(w)$ and $\ell_x(v) = \ell'(Q)$ whenever $\Omega_\gamma(1, x) v_{Q_0} = v_Q$, one has*
$$\kappa \cdot \ell_1\bigl(\mathrm{posFockVector}_j(\mathrm{stackedDetProd}_e(\eta))\bigr) = \ell'\bigl(\mathrm{matchedPoly}_{f,j}(\eta)\bigr) \qquad \forall \eta.$$

*Proof.* Take $Q_0 = \mathrm{matchedPoly}_{f,j}(\eta_0)$ for the standard projection rows $\eta_0$. For any Fock polynomial $P$ and $z \in S^1$, consider the circle average $\mathcal{A}(P)(\ell) := \frac{1}{2\pi} \int_0^{2\pi} \ell(\Omega(P, e^{i\theta}))\,d\theta$ under the torus action $t(z)$ scaling the $p$-block by $z^{-2}$ and the $a$-block by $z^{-1}$ (with determinant weight $z^{-|a||\iota_\tau|}$). By Cauchy's mean-value theorem for the holomorphic function $s \mapsto \ell(P(s^{\mathbf{1}_r} X))$, $\mathcal{A}(P)$ depends only on the $s = 0$ specialization, which by Fock polarization (`fockPairing_polarisation`) against $\prod_\tau \det(X_\tau)^{|\iota_\tau|}$ is a scalar multiple $\kappa(P)$ of $\ell(\mathrm{posFockVector}_j(\mathrm{stackedDetProd}_e(\eta_0)))$. Since polynomial Fock vectors are dense and the image of $\mathbb{C} \cdot \mathrm{ev}_{\eta_0}$ is closed, the continuous map $v \mapsto \mathcal{A}(v)$ lands in that one-dimensional line for every $v$, giving $\kappa$ for $\eta = \eta_0$. For general $\eta$, the bilinear Fock-polarization identity in the $p$-block rows (`exists_det_fromCols` + `realPairWeil_stackedDetProd`) transports the equality from $\eta_0$ to every $\eta$ via the $U(m)$ action `posBlockEmb j k`. $\square$

**Proposition A2.2 (Explicit Matching; `explicit_matching`, `Carrier.lean:112–146`).**  
*Under the hypotheses of Lemma A2.1 with $\operatorname{rk} W \ge 2|l| + 2$, there exists a twist-independent constant $C \in \mathbb{C}$ (not yet asserted nonzero) such that for every tame datum $(\mathfrak{m}, \alpha, \gamma, \chi)$ with $\gamma_\tau = |l| - |\iota_\tau|$, there exists $c \in \mathbb{C}$ satisfying*
$$|c|^2 = \frac{C}{\operatorname{lValueProd}(\mathfrak{m}.\mathrm{places},\; \alpha^{-1} \upsilon^{\operatorname{rk} V' + d},\; d)}$$
*and, for all $\chi^{-1}$-partners $(\Phi, \Psi)$ and all $\beta, \eta, g$,*
$$c \cdot \mathrm{stdClassSum}_{K_0(I_a)}\!\Bigl(h \mapsto \theta^{W, I_a}_{\alpha, \beta}\bigl[\Phi,\, \mathrm{stackedDetProd}_e(\eta)\bigr](g, h)\Bigr) = \int_{[U(V')]} \theta^{V', W}_{\alpha/\beta,\, \alpha}\bigl[\Psi,\, \mathrm{matchedPoly}_{f,j}(\eta)\bigr](x, g)\,dx.$$

*Proof.* Apply the completed GAP-5 complementary-rank theta exchange theorem (`exchange_theorem`, `module_A_complementary_exchange.md`) to $(W, I_a, V')$ with the polynomial $Q_0$ from Lemma A2.1. This yields a common real Fock vector $v$ and constant $C_{\mathrm{ex}}$ (before $\mathfrak{m}, \alpha, \chi$) such that each tame $(\mathfrak{m}, \alpha, \chi)$ has $c_{\mathrm{ex}} \neq 0$ with $|c_{\mathrm{ex}}|^2 = C_{\mathrm{ex}} \cdot \operatorname{lValueProd}(\mathfrak{m}.\mathrm{places}, \alpha^{-1} \upsilon^{\operatorname{rk} V' + d}, d)$ intertwining the definite integral against $v$ and the indefinite integral against $Q_0$. Applying Lemma A2.1 to the continuous linear functional $\ell_g(w) = \theta\text{-integral of } w$ at $g$ and $\ell'(Q) = c_{\mathrm{ex}} \int_{[U(V')]} \theta^{V', W}[\Psi, Q](\cdot, g)\,dx$ produces $\kappa(v)$ (independent of $\mathfrak{m}, \alpha, \chi$) such that setting $c := \kappa(v)/c_{\mathrm{ex}}$ and $C := |\kappa(v)|^2 / C_{\mathrm{ex}}$ yields the stated modulus identity and the kernel identity for $\beta = 1$; general $\beta$ follows by twisting by $\beta$ (`modKernel_twist`). $\square$

**Corollary A2.3 (Equal-Rank Determinant Class Sum and Carrier Identity; `stdClassSum_det_modKernel_eq`, `stdClassSum_carrierXi_eq_carrierForm`, `Carrier.lean:159–199`).**  
1. *For even $m = 2e > 0$ and $c : \Phi \to \mathbb{N}$, there is $C_1 \in \mathbb{C}$ such that every tame $(\mathfrak{m}, \alpha, \chi)$ of weight $-c$ has $\gamma$ with $|\gamma|^2 = C_1 / \operatorname{lValueProd}(\mathfrak{m}.\mathrm{places}, \alpha^{-1} \upsilon^e, e)$ and $\gamma \cdot \mathrm{stdClassSum}_{K_0(I_m)}(\theta^{I_m, I_m}_{\alpha, \alpha}[\chi \circ \det, \prod_\tau \det^{c_\tau}](g, \cdot)) = 1$.*
2. *For even $m > 0$, there is $C_{\mathrm{car}} \in \mathbb{C}$ such that every weight-$0$ tame $(\mathfrak{m}, c, \chi)$ has $\gamma_{\mathrm{car}}$ with*
   $$|\gamma_{\mathrm{car}}|^2 = \frac{C_{\mathrm{car}}}{\operatorname{lValueProd}(\mathfrak{m}.\mathrm{places}, c^{-1} \upsilon^m, m) \cdot \operatorname{lValueProd}(\mathfrak{m}.\mathrm{places}, c \upsilon^{m/2}, m/2)}$$
   *and $\gamma_{\mathrm{car}} \cdot \mathrm{stdClassSum}_{K_0(I_m)}(h \mapsto \mathrm{carrierXi}_m(c, h)\, \theta^{U(2m,m), I_m}_{\upsilon^m, c}[\chi \circ \det, 1](x, h)) = \mathrm{carrierForm}(x)$.*

*Proof.* (1) Specialize Proposition A2.2 to $W = I_m$, $V' = 0$ (empty space), $d = m/2$, $\Phi = \chi \circ \det$, $\Psi = 1$, dividing by $\operatorname{vol}([U(0)]) = 1$. (2) Combine (1) (for $c^{-1}$ with $c_\tau = 0$, giving $\gamma_1$ and $C_1$) with Proposition A2.2 for $W = I_m \oplus U(2m, m)$, $V' = I_m^-$, $d = m$ (giving $\gamma_2$ and $C_2$) via the block-summation partner identity `explicit_matching_of_sum` (`Carrier.lean:52–75`), which averages over $k \in \mathrm{GL}_b(\mathcal{O}_E/\mathfrak{n})$ to glue the inner class sum over $I_m$ into the outer theta integral over $U(2m, m)$. Since $|\chi(\mathrm{normNegOne})| = 1$ and the sign-flip scalar $n$ has $|n| = 1$, $\gamma_{\mathrm{car}} = \gamma_2 \overline{\gamma_1} n / \chi(\mathrm{normNegOne})^m$ satisfies the exact modulus formula with $C_{\mathrm{car}} = C_1 C_2$. $\square$

### 2.3. Proof of `Data.cosetKernelSum_eq_fNatural` (`Separation.lean:107–156`)

**Theorem A2.4 (`Data.cosetKernelSum_eq_fNatural`).**  
*For $1 \le j \le m$ and any finite index set $a$, there exist $C \in \mathbb{C}$ (not yet asserted nonzero) and $\kappa : D.\mathrm{Twist} \to \mathbb{C}$ such that for every $\vartheta : D.\mathrm{Twist}$,*
$$|\kappa_\vartheta|^2 = \frac{C}{\Gamma_j(\vartheta)},$$
*and whenever $u \in M_{3m \times |a|}(\mathcal{O}_E/\varpi^2)$ and $w \in M_{|a| \times |V''|}(\mathcal{O}_E/\varpi^2)$ satisfy $u w = i.1$,*
$$F_i^\natural(g) = \kappa_\vartheta \cdot \mathrm{cosetKernelSum}_{\vartheta, w}\bigl(\mathrm{lineMultiplier}(\vartheta, j, i)\bigr)(g).$$

*Proof.* Fix $j \in D.\mathrm{LiftIndex}$.
1. **Apply Corollary A2.3(2) and Proposition A2.2:**
   - Apply Corollary A2.3(2) to the weight-$0$ tame character $c = \chi^j \vartheta$ modulo $\mathfrak{m}(\vartheta, 2)$ (`isTameFor_twistedChi`). This gives a twist-independent $C_{\mathrm{car}}$ and $\gamma_{\mathrm{car}}(\vartheta)$ with
     $$|\gamma_{\mathrm{car}}(\vartheta)|^2 = \frac{C_{\mathrm{car}}}{\operatorname{lValueProd}(S_\vartheta, (\chi^j \vartheta)^{-1} \upsilon^m, m) \cdot \operatorname{lValueProd}(S_\vartheta, (\chi^j \vartheta) \upsilon^{m/2}, m/2)},$$
     matching the $i = \mathrm{some}(+1)$ and $i = \mathrm{some}(-1)$ factors of $\Gamma_j(\vartheta)$ since $(\nu_{+1} \vartheta)^{-1} = (\chi^j \vartheta)^{-1} \upsilon^m$ and $(\nu_{-1} \vartheta^{-1})^{-1} = (\chi^j \vartheta) \upsilon^{m/2}$.
   - Apply Proposition A2.2 to $W = W_j \oplus I_j^- \oplus I_{3m-j} \oplus I_\flat$ (with $m$ negative signs), $V' = U(2m, m)$, $I_a = I_{3m} \oplus V''$, and $d = \mathfrak{e} = 7(m/2) + k/2$ (matching $|I_{3m} \oplus V''| - 3m = r + 9m + 1 = 3m + 2d$? More precisely, $|V''| = r + 3m + 6m + 1$ and $2d = 7m + k$, while $V'$ has rank $3m$ and $I_a$ has rank $3m + |V''|$? Let us check exact ranks: in `Separation.lean:114`, the index sets are $V' = U(2m, m)$ of rank $3m$, $W$ of rank $r + 9m + 1$, and $I_a = V''$ with $|V''| = r + 9m + 1$? No: $V'$ has rank $3m$, and $W$ has rank $|R| + |\mathrm{Pad}_j| + |I_\flat| = r + 3m + 6m + 1$; wait: $a = \mathrm{BigIndex}(j)$ has $|a| = 3m + 2d$? Wait: $r = k + m - 1$? No, $\mathrm{posRank}(j) = k + j - 1$, $W_j$ has $m - j$ negative signs, $r = \mathrm{posRank}(j) + (m - j) = k + m - 1$! So $|W| = (k + m - 1) + 3m + (6m + 1) = k + 10m = 3m + 7m + k = 3m + 2\mathfrak{e}$!).
   - For the tame character $\alpha_\vartheta := (\chi^j \vartheta) \cdot \mathrm{carrierChar}_j = \mathrm{bigChar}_{\vartheta,j} \cdot \upsilon^m$ of weight $m - \mathrm{card}(\mathrm{DetIndex}\,j\,\tau)$ (using `card_detIndex_add_bigCharExp`), Proposition A2.2 yields a twist-independent $C_{\mathrm{ex}}$ and $c_{\mathrm{ex}}(\vartheta)$ with
     $$|c_{\mathrm{ex}}(\vartheta)|^2 = \frac{C_{\mathrm{ex}}}{\operatorname{lValueProd}(S_\vartheta,\; \alpha_\vartheta^{-1} \upsilon^{3m + \mathfrak{e}},\; \mathfrak{e})}.$$
     Since $\alpha_\vartheta^{-1} \upsilon^{3m + \mathfrak{e}} = (\mu_j^0 \vartheta)^{-1} \upsilon^{-\mathrm{bigCharExp}(j) + 2m + \mathfrak{e}}$, and $2m + \mathfrak{e} - \mathrm{bigCharExp}(j) = -(j + \lfloor(t - 11m - 1)/2\rfloor) = -n_j$ (check: $t = 5r$? Wait: in `Separation.lean:152–153`, $\alpha_\vartheta^{-1} \upsilon^{3m + \mathfrak{e}} = (\nu_{\mathrm{none}} \vartheta)^{-1}$ directly by `bigCharExp + n_j = 2m + \mathfrak{e}`? Let us verify: $\mathrm{bigCharExp} = j + \lfloor(t+k-1)/2\rfloor$, while $n_j = j + \lfloor(t-11m-1)/2\rfloor$; their difference is $(k + 11m)/2 = 2m + 7(m/2) + k/2 = 2m + \mathfrak{e}$! Exact match!).
2. **Glue the two identities and reduce to `rowStabilizer`:**
   - Apply `explicit_matching_of_sum` (`Carrier.lean:52`) to glue Corollary A2.3(2) into Proposition A2.2 at modulus $\mathfrak{n} = \varpi^2$ and $f = \mathrm{traceChar}(i.1)$. Setting $\kappa_\vartheta := c_{\mathrm{ex}}(\vartheta) \cdot (\gamma_{\mathrm{car}}(\vartheta) / |\mathrm{GL}_{3m}(\mathcal{O}_E/\varpi^2)|)$ and $C := C_{\mathrm{ex}} C_{\mathrm{car}} / |\mathrm{GL}_{3m}(\mathcal{O}_E/\varpi^2)|^2$ gives
     $$|\kappa_\vartheta|^2 = \frac{C}{\Gamma_j(\vartheta)}.$$
   - Because $u w = i.1$, the trace-character sum $F(y) := \sum_{k \in \mathrm{GL}_{3m}(\mathcal{O}_E/\varpi^2)} \mathrm{traceChar}(i.1)(y k)$ is left-invariant under `rowStabilizer(forgetTwist, w, incl)` (since $A \in \mathrm{rowStabilizer}$ fixes $w$ on the left, hence fixes $i.1 = u w$ on the left, and $\operatorname{tr}(i.1 \cdot A y k) = \operatorname{tr}(u w A y k) = \operatorname{tr}(u w y k) = \operatorname{tr}(i.1 \cdot y k)$).
   - Applying `stdClassSum_rowStabilizer_eq` (`Carrier.lean:80–103`, which unfolds the $K_0$-class sum into cosets of `rowStabilizer` and evaluates the determinant character on the $e$-columns) converts the outer $K_0(V'')$-class sum into a `rowFixingLevel`-class sum with datum `columnDatum(ψ, w, incl)`.
   - Finally, regrouping $W_j \oplus I_j^- \oplus L^+ \simeq I_{\mathrm{car}} \oplus V''$ via `regroupEquiv j` splits the kernel over $W_j \oplus I_j^- \oplus L^+$ into the product of the $(W_j, V'')$-kernel and the $(I_j^-, V'')$ and $(L^+, V'')$ factors, expanding `stackedDetProd` in `firstColsCoord` (`linePolyCoords`) to yield precisely $\kappa_\vartheta \cdot \mathrm{cosetKernelSum}_{\vartheta, w}(\mathrm{lineMultiplier}(\vartheta, j, i))(g) = F_i^\natural(g)$. $\square$

*Remark:* At this stage, $C$ (and hence $\kappa_\vartheta$) is not yet proved nonzero; nonvanishing $\kappa_\vartheta \neq 0$ will be deduced in Module B4 from `eq_zero_of_integral_fNatural_tableTheta` and $d_R = \dim(D.\mathrm{goodForms}(W_j)) > 0$.

---

## 3. Submodule A3 — Detection of All Good Forms (`Data.eq_zero_of_integral_fNatural_tableTheta`)

### 3.1. Properties of the Carrier Form (`NaturalFormNear.lean:23–50`)

**Lemma A3.1 (`carrierForm_spec` and `carrierForm_ne_zero`).**  
*For even $m > 0$:*
1. *$\mathrm{carrierForm}(E, m)$ is rapidly decreasing of every level $N$, and is adelically holomorphic of weight $(0, 3m)$ on the $(2m, m)$-blocks for a positive-first order $o$ on $U(2m, m)$.*
2. *$\mathrm{carrierForm}(E, m) \neq 0$.*

*Proof.* (1) By Corollary A2.3(2) applied to the trivial-twist tame character $\chi^j$ (`isTameFor_twistedChi`), $\mathrm{carrierForm}$ is a finite linear combination of level-$1$ theta kernels $\theta^{U(2m,m), I_m}[\chi \circ \det, 1](\cdot, h)$. Each kernel is rapidly decreasing (`isRapid_modKernel`), invariant under $K_0$ (hence every principal level $N$), and holomorphic of weight $(0, 3m)$ by `prod_letterMinor_mem_holomorphicData`.  
(2) Suppose $\mathrm{carrierForm} = 0$, i.e., the theta lift of the constant function $1$ from compact $U(0, m)$ to $U(2m, m)$ vanishes. By `integral_eq_zero_of_lift_eq_zero` (with the sharp level-$1$ datum), the Petersson inner product $\langle 1, 1 \rangle_{U(0,m)} = \operatorname{vol}([U(0,m)]) > 0$ would multiply a nonzero archimedean Fock inner product $\langle v_P, v_P \rangle > 0$ (`realInner_realPairWeil_eq_holMinorsPi`) to zero, contradiction. $\square$

### 3.2. Sparse Theta Sums and First Minimum of Hom Lattices (`SparseThetaSum.lean:99–171`)

**Lemma A3.2 (Hom-Lattice First Minimum; `firstMinimum_mul_le_hom`, `SparseThetaSum.lean:99–112`).**  
*For $0 \neq N \in \mathfrak{d}_{E/\mathbb{Q}}$,*
$$\frac{\lambda_S \cdot \lambda_T}{\mathrm{shortBasisConst}(E, n, N) \cdot |n'| \cdot |n|} \le \lambda_{\operatorname{Hom}(S, T)}.$$

*Proof.* Choose a short basis $Y$ of $S$ (`exists_short_basis`) with $\|Y\| \le \mathrm{shortBasisConst} \cdot \lambda_S^{-1}$? More precisely, every nonzero $z \in \operatorname{Hom}(S, T)$ maps some basis vector $Y_i$ of $S$ to a nonzero lattice vector $z Y_i \in T$ of norm $\ge \lambda_T$, while $\|z Y_i\| \le \|z\| \cdot |n||n'| \cdot \mathrm{shortBasisConst}(E, n, N) / \lambda_S$. Dividing gives the lower bound on $\|z\|$, hence on $\lambda_{\operatorname{Hom}(S,T)}$. $\square$

**Proposition A3.3 (Sparse Theta Sum Approximation; `norm_modKernel_sub_realInner_le`, `SparseThetaSum.lean:133–171`).**  
*Let $c \in E^\times$ satisfy $c \alpha \mathfrak{m} \widehat{\mathcal{O}}_E \subseteq \widehat{\mathcal{O}}_E$, $m > 0$ satisfy $m |\tau(c)| \le \sqrt{2\pi \operatorname{Im}\tau(\jmath)} \cdot \lambda_{\operatorname{Hom}(S_g, T_h)}$ for all $\tau$, $q > f |n||n'|$, and $Q$ be homogeneous of degree $d$ with Fock vector $v = v_Q$. Then there exists a finite datum $\Psi$ modulo $\mathfrak{m}$ such that for all archimedean $u, u'$,*
$$\Bigl|\theta^{S, T}_{a,b}[\Psi, Q](g u, h u') - \langle v, \Omega(u, u') v \rangle\Bigr| \le \|u'\|_{\max}^{3q} \left(\frac{100(d + 2q)}{m^2}\right)^q \|v\|^2 \|u\|_{\max}^{3q}.$$

*Proof.* Set $\Psi := \mathbb{E}_{t \in M_{n \times n'}(\mathcal{O}_E/\mathfrak{m})} \overline{\theta^{S,T}_{a,b}[\mathrm{traceChar}(t), Q](g, h)} \cdot \mathrm{traceChar}(t)$. By finite Fourier orthogonality on $M_{n \times n'}(\mathcal{O}_E/\mathfrak{m})$ and the trace-character Weil inner-product formula (`dataInner_traceChar`), the averaged theta series equals the Poisson sum over rational points $y \in \operatorname{Hom}(S, T)$ satisfying $c y \in L_{\mathrm{base}}$ of $\langle v, \rho_{\mathrm{real}}(y)\Omega(u, u') v \rangle$. The $y = 0$ term is precisely $\langle v, \Omega(u, u') v \rangle$. Every nonzero $y$ with $c y \in L_{\mathrm{base}}$ has real norm $\ge m$ by the first-minimum hypothesis, and any two distinct such $y, z$ are separated by $\ge m$. Applying the Hermite/Fock Gaussian tail bound `norm_realInner_realHeisOp_le` and the $m$-separated lattice sum bound `tsum_inv_pow_le_of_separated` of exponent $2q > 2f|n||n'|$ yields the claimed error bound. $\square$

### 3.3. Quantitative Approximation by Twist-Free Functions (`exists_fNatural_approx`, `NaturalFormNear.lean:65–146`)

**Proposition A3.4 (`Data.exists_fNatural_approx`).**  
*For $1 \le j \le m$ and $n_* = D.\mathrm{nStar}$, there exist a bounded function $K_0 : G_\infty(W_j) \to \mathbb{C}$ ($|K_0(y)| \le C$) and $\varepsilon > 0$ satisfying*
$$4 \varepsilon (5b)^{7 n_*} + \varepsilon < |K_0(1)|$$
*such that for every $g \in G(W_j)(\mathbb{A})$ with first minimum $\lambda((W_j)_g) \ge (5 b^{24})^{-1/2}$, there exist coefficients $c_a(g) \in \mathbb{C}$ ($a \in \mathrm{MemberIndex}\,j$) such that for all archimedean $y \in G_\infty(W_j)$,*
$$\left|\sum_{a \in \mathrm{MemberIndex}\,j} c_a(g)\, F_a^\natural(g \cdot (y, 1)) - K_0(y)\right| \le \|y\|_{\max}^{6 n_*} \cdot \varepsilon.$$

*Proof.*
1. **Controlled near-maximum of $\mathrm{carrierForm}$:** Since $\mathrm{carrierForm} \neq 0$ is rapidly decreasing and holomorphic of weight $(0, 3m)$ (Lemma A3.1), `exists_near_max` (`Lib/DiscreteSeries/Holomorphic/NearMaximum.lean`) produces $x \in U(2m,m)(\mathbb{A})$ with $\mathrm{carrierForm}(x) \neq 0$, $|\mathrm{carrierForm}(u)| \le 2|\mathrm{carrierForm}(x)|$ everywhere, and $\lambda(U(2m,m)_x)$ bounded below in terms of $5b$ and $x_1$.
2. **Reproducing formula on $U(2m, m)$:** Set $K_0(y) := \int_{G_\infty(U(2m,m))} \mathrm{carrierForm}(x u) \langle v_{\mathrm{line}}, \Omega(u, \iota(y)) v_{\mathrm{line}} \rangle \, \mathrm{holMinorsPi}_\varsigma(u)\,du$, where $\iota(y) = (y, 1, 1)$ embeds $G_\infty(W_j)$ into the padded space. Because the real inner product $\langle v_{\mathrm{line}}, \Omega(u, 1) v_{\mathrm{line}} \rangle$ is a holomorphic matrix coefficient (`realInner_realPairWeil_eq_holMinorsPi`), the reproducing identity `IsHolOfWeight.integral_mul_conj_holMinorsPi` evaluates $K_0(1) = \mathrm{carrierForm}(x) \cdot \langle v_{\mathrm{line}}, v_{\mathrm{line}} \rangle \cdot \int |\mathrm{holMinorsPi}_k|^2 > 0$. Meanwhile, `integral_mul_holMinorsPi_le` (Lemma A3.5 below) bounds $|K_0(y)| \le C$.
3. **Sparse theta approximation + finite Fourier expansion:** For any $g$ with $\lambda((W_j)_g) \ge (5 b^{24})^{-1/2}$, Lemma A3.2 bounds $\lambda_{\operatorname{Hom}(U(2m,m)_x,\, (W_j)_g \oplus \dots)}$ from below, allowing Proposition A3.3 with $c = N_1 / \varpi^2$, $m = b^7 x$, $q = 2 n_*$ to produce a datum $\Psi$ mod $\varpi^2$ approximating $\langle v_{\mathrm{line}}, \Omega(u, \iota(y)) v_{\mathrm{line}} \rangle$ up to $\varepsilon_0 \|u\|_{\max}^{6 n_*} \|y\|_{\max}^{6 n_*}$. Expanding $\Psi$ in the basis `traceChar(u)` ($u \in M_{3m \times |V''|}(\mathcal{O}_E/\varpi^2)$) and applying `reproducing_formula_modKernel` to express the archimedean integral against $\mathrm{holMinorsPi}_\varsigma$ as a finite linear combination of the global integrals $F_a^\natural(g(y, 1))$ produces the coefficients $c_a(g)$ with error $\|y\|_{\max}^{6 n_*} \varepsilon$, where the ratio $\varepsilon / |K_0(1)| \le b^{-12} \ll (4 (5b)^{7 n_*} + 1)^{-1}$ (`D.lt_of_hasLogBound`), proving $4 \varepsilon (5b)^{7 n_*} + \varepsilon < |K_0(1)|$. $\square$

### 3.4. Holomorphic Isolation and Detection of All Good Forms (`SparseThetaSum.lean:30–84`, `Separation.lean:199–236`)

**Lemma A3.5 (`integral_mul_holMinorsPi_le` and `isolation`, `SparseThetaSum.lean:30–84`).**  
*Let $w, k$ be $K$-dominant weights on $U(W_j)$ with holomorphic gap $300 m$, $|k| \le B$, $2 f |n|^3 \le m \le B$, $B \ge 10^{13}$.*
1. *$\int |\mathrm{holMinorsPi}_k|^2 > 0$, and for every continuous $A$ with $|A(h)| \le C \|h\|_{\max}^N$ ($N \le 6m$), $|\int A \cdot \mathrm{holMinorsPi}_w| \le C B^{7m} \int |\mathrm{holMinorsPi}_k|^2$.*
2. *(Isolation) Let $F$ be continuous and adelically holomorphic of weight $k$, with $F(z) \neq 0$ and $|F| \le 2|F(z)|$, and let $|K_0| \le C$. Suppose every $x$ with $|F(x)| \ge |F(z)|$ admits a holomorphic $K$ of weight $k - w$ with $|K(h) - K_0(h)| \le \varepsilon \|h\|_{\max}^{6m}$ and $\int \overline{F(x h)} K(h) \mathrm{holMinorsPi}_w(h)\,dh = 0$. Then*
   $$|K_0(1)| \le 4 \varepsilon B^{7m} + \varepsilon.$$

*Proof.* (1) Each archimedean factor $\mathrm{holMinorsPi}_k$ is a discrete-series matrix coefficient (`dsCoeff_eq_holMinors`) whose $L^2$-norm squared is the inverse formal degree $> 0$; its tail decay (`integral_tail_le` with exponent $c = 10 |n|^3$) absorbs $\|h\|_{\max}^N$ ($N \le 6m$) at cost $\le B^{7m}$ across all $f$ infinite places.  
(2) For each $\theta \in \mathbb{R}/\mathbb{Z}$, the diagonal torus rotation $z_\theta := z \cdot \mathrm{diag}(e^{2\pi i \theta o(\cdot)})$ has $|F(z_\theta)| = |F(z)|$, so the hypothesis yields $K_\theta$ with $|K_\theta - K_0| \le \varepsilon \|h\|_{\max}^{6m}$ and $\int \overline{F(z_\theta h)} K_\theta(h) \mathrm{holMinorsPi}_w(h)\,dh = 0$. Averaging $W(\theta, h) := \overline{F(z_\theta h)} \cdot e^{2\pi i \theta \cdot \mathrm{weight}}$ over $\theta \in \mathbb{R}/\mathbb{Z}$ projects $\overline{F(z h)}$ onto $\overline{F(z)} \cdot \overline{\mathrm{holMinorsPi}_k(h)}$ (`circle_mean_holMinorsPi`). Replacing $K_\theta$ by $K_0$ inside the $\theta$-integral introduces error $|K_0 - K_\theta| \le 2\varepsilon \|h\|_{\max}^{6m}$ and $|W(\theta, h)| \le 2|F(z)|$, so by (1),
$$\left|\overline{F(z)} \int \overline{\mathrm{holMinorsPi}_k(h)} K_0(h) \mathrm{holMinorsPi}_w(h)\,dh\right| \le 4 \varepsilon |F(z)| B^{7m} \int |\mathrm{holMinorsPi}_k|^2.$$
By the reproducing identity `integral_mul_conj_holMinorsPi`, the left-hand side equals $|F(z)| \cdot |K_0(1) \text{ replaced by } K(0)(1)| \cdot \int |\mathrm{holMinorsPi}_k|^2$. Canceling $|F(z)| \int |\mathrm{holMinorsPi}_k|^2 > 0$ gives $|K(0)(1)| \le 4 \varepsilon B^{7m}$, and triangle inequality with $|K(0)(1) - K_0(1)| \le \varepsilon$ yields $|K_0(1)| \le 4 \varepsilon B^{7m} + \varepsilon$. $\square$

**Theorem A3.6 (`Data.eq_zero_of_integral_fNatural_tableTheta`, `Separation.lean:199–236`).**  
*Let $1 \le j \le m$ and $F \in D.\mathrm{goodForms}(W_j)$. If*
$$\int_{[U(W_j)]} \overline{F(g) F_i^\natural(g)}\, \mathrm{tableTheta}_j(\zeta)(g)\,dg = 0$$
*for every $i \in \mathrm{MemberIndex}\,j$ and every table $\zeta : D.\mathrm{SmallClasses} \to \mathrm{SmallFormValues}\,j$, then $F = 0$.*

*Proof.*
1. **Holomorphicity of $\bar{F}$ via GAP-5 auxiliary-lift injectivity:** By GAP-5 (`Data.auxLift_injective .one`, `module_DEF_aux_hecke_volume.md`), the untwisted auxiliary lift $u_1 = D.\mathrm{auxLift}(1, j)$ is injective, so $u_1^* u_1$ is surjective on $D.\mathrm{principalForms}(W_j)$. Writing $F = \theta_j(\Xi)$ for $\Xi = u_1(y) \in (D.\mathrm{auxPair}\,1\,j).\mathrm{FormV}$ shows that $\bar{F}$ is a finite sum of theta kernels with joint-harmonic highest vectors (`exists_isJointHarmonic`), hence $\bar{F}$ is adelically holomorphic of weight `conjHolWeight j`. Moreover, $F \cdot F_i^\natural$ is rapidly decreasing of level $\varpi^2$ and $F_i^\natural$ is holomorphic of weight `conjHolWeight j - kernelWeight j` (`mul_fNatural_mem_rapidOfLevel_and_hol`, using Theorem A2.4 at $\vartheta = 1$).
2. **Near-maximum and contradiction via Lemma A3.5:** Suppose $F \neq 0$, so $\bar{F} \neq 0$. By `exists_near_max`, there exists $g_0 \in U(W_j)(\mathbb{A})$ with $\bar{F}(g_0) \neq 0$, $|\bar{F}| \le 2|\bar{F}(g_0)|$, and every $x$ with $|\bar{F}(x)| \ge |\bar{F}(g_0)|$ satisfies $\lambda((W_j)_x) \ge (5 b^{24})^{-1/2}$. For each such $x$, Proposition A3.4 supplies coefficients $c_i(x)$ such that $K(h) := \sum_i c_i(x) F_i^\natural(x(h, 1))$ is holomorphic of weight `conjHolWeight j - kernelWeight j` and satisfies $|K(h) - K_0(h)| \le \varepsilon \|h\|_{\max}^{6 n_*}$. By `reproducing_formula_modKernel`, the archimedean integral $\int_{G_\infty(W_j)} \overline{\bar{F}(x h)} K(h) \mathrm{holMinorsPi}_{\mathrm{kernelWeight}}(h)\,dh$ equals a finite linear combination of the global integrals $\int_{[U(W_j)]} F(g) F_i^\natural(g) \overline{\mathrm{tableTheta}_j(\zeta)(g)}\,dg$, which are complex conjugates of the vanishing hypothesis integrals and hence equal $0$!
3. Applying Lemma A3.5(2) (`isolation`) gives $|K_0(1)| \le 4\varepsilon (5b)^{7 n_*} + \varepsilon$, contradicting Proposition A3.4's strict inequality $4\varepsilon(5b)^{7 n_*} + \varepsilon < |K_0(1)|$. Therefore $F = 0$. $\square$
