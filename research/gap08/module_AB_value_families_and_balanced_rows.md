# GAP-8 Modules A & B: Exact Interfaces, Integral Critical-Value Families, and Balanced Rows

**Authoritative Frozen Source:** `grh-lean/grh-compact/` at commit `72fead102f663d5c7a407964a13dc0cf9d977207`  
**Scope:** Exact GAP-8 definitions & conceptual distinctions (§1), Module A (`New/Selmer/ValueFamilies.lean`, §2), and Module B (`New/Selmer/RowBalanced.lean`, `New/Selmer/CrystallineRank.lean`, §3).

---

## 1. Exact GAP-8 Mathematical Interfaces and Conceptual Distinctions

Every definition below is recovered directly from the frozen Lean source without inference from names. Throughout, $D : \mathrm{Data}\,P$ is an admissible datum over the unramified CM field $E \subset \mathbb{Q}(\zeta_{N_{\mathrm{cyc}}})$ of degree $2f$ ($f = \mathrm{numInfPlaces}(E)$), $\ell$ is a rational prime, $\iota_\ell : \mathbb{C} \simeq \overline{\mathbb{Q}}_\ell$ is a fixed isomorphism (`PadicIso ℓ`), and $O : \mathrm{CoeffRing}\,\ell$ denotes the integer ring of a finite extension of $\mathbb{Q}_\ell$ inside $\overline{\mathbb{Q}}_\ell$ with normalized additive valuation $v_O = \mathrm{addVal}_O$ (so $v_O(\varpi_O) = 1$) and normalized length
\[
\operatorname{normLength}_O(L) := \frac{L}{e(O/\mathbb{Z}_\ell)} = \frac{L}{v_O(\ell)} \in [0,\infty],
\]
so that $\operatorname{normLength}_O(\operatorname{length}_O(O/\ell^m O)) = m$ and $\operatorname{normLength}_O(v_O(x)) = v_\ell(x) = \mathrm{ellVal}(x)$ for all $x \in O \setminus \{0\}$.

### 1.1 Exact Source Definitions (16 Core Predicates and Budgets)

| Symbol / Name | Source File & Line | Exact Mathematical Definition |
|---|---|---|
| `IsAuxiliary S I` | `Corepresentable.lean:55` | Every $v \in I$ satisfies $v \notin S$, $q_v = N(v)$ is prime, $\bar{v} \notin I$, and $\bar{v} \notin S$. |
| `IsAuxTwist S Q ψ c` | `Corepresentable.lean:166` | `IsAuxiliary S Q`, `IsFromU1 (placesDividing E ℓ) Q ψ`, and there exist tame generators $\sigma_P$ at places over $P \in Q$ (`IsNewPlaces 0 Q σ 1`) with $\sum_{P \in Q} v_\ell(\psi(\sigma_P) - 1) \le c$. |
| `IsFamily S ν val` | `Corepresentable.lean:60` | Continuous characters $\nu_i : G_E \to (\overline{\mathbb{Q}}_\ell)^\times$ ($i \in T$) and values $\operatorname{val}(I, \chi) \in \overline{\mathbb{Q}}_\ell$ such that: (1) for every auxiliary $I$, $\operatorname{val}(I,\chi) = \sum_{a \in \alpha} c_a \chi(g_a)$ with $\|c_a\|_\ell \le 1$; (2) for $P \notin I$ with $I \cup \{P\}$ auxiliary, $\chi \in \mathrm{IsFromU1}(S_\ell, I)$, arithmetic Frobenius $\varphi$ at $A \mid P$, if $v_\ell(1 - \nu_i(\varphi)\chi(\varphi)^t) \le c$ for all $i \in T, t \in \{\pm 1\}$, then $v_\ell(\operatorname{val}(I \cup \{P\}, \chi)) \le v_\ell(\operatorname{val}(I, \chi)) + 8c$; (3) $\operatorname{val}(\emptyset, 1) \neq 0$. |
| `IsBalanced ℓ S ρ L γ β M` | `Corepresentable.lean:227` | For $\rho : G_E \to \mathrm{GL}_n(O)$: (1) $\rho \bmod \ell^M$ is locally constant; (2) $\rho$ is trivial on inertia outside $S$; (3) $\operatorname{span}_O(\rho(G_E)) = M_n(O)$; (4) $\gamma \in I(S \setminus S_\ell)$ with $\rho(\gamma) = \rho(\gamma^{-c}) = s \cdot I_n$ and $s \pm 1 \in O^\times$; (5) $|k_O| > 4n + 2$; (6) every coboundary $g \mapsto \rho(g)b - b$ over $O/a$ obeys $L$; (7) $\exists g, \alpha, \alpha'$ with $\rho(g) = \alpha I_n$, $\rho(g^{-c}) = \alpha' I_n$, and for all $a \mid \ell^M$, $\sum_{v \in S} \inf_{A \mid v} \operatorname{length}_O(\mathrm{localCocycles}(\rho, L, A, O/a)) + n\, v_O(\alpha - \chi_{\mathrm{cyc}}(g^c)\alpha') \le (|S| + f)\operatorname{length}_O((O/a)^n) + \beta$. |
| `IsPencil ℓ S₀ U W N P₀ J x` | `Corepresentable.lean:243` | Auxiliary $J$ for $S_0$, helper prime $P_0 \in J$, data $x_v = (l_v, t_v) \in \mathrm{AuxPrimeData}(E, \ell^N) \times (\iota \to O)$ with: `IsAnticyclotomicAt S_ℓ v l_v` for all $v \in J$; for $v \in J \setminus \{P_0\}$ and $w \in J$, $h_w(\varphi_v) = 1 \in \mathbb{Z}/\ell^N$ if $w = P_0$ and $0$ otherwise; $\varphi_{P_0} \in W$; and if $t_v(i) \neq 0$, then $U_i(\varphi_v)$ and $U_i(\varphi_v^{-c})$ hold. |
| `SelmerLengthLe ψ R Q m γ z` | `AptTupleDefs.lean:34` | For all sufficiently large $O : \mathrm{CoeffRing}\,\ell$, there exist a lattice $u$ in $R$, an $O$-valued lift $\psi'$ of $\psi$, and $y \in O$ lifting $z$ with $\rho = \psi' u$ satisfying $\rho(\gamma) = y I_n$, $y - 1 \in O^\times$, $\chi_{\mathrm{cyc}}(\gamma) = 1$, and $\operatorname{normLength}_O\bigl(\operatorname{length}_O(\mathrm{selmerModule}(\rho, S_\ell \cup S_g \cup (Q \cup \bar{Q}), \mathrm{crysRels}(\rho), O/\ell^m) \cap \ker(\mathrm{ev}_\gamma))\bigr) \le (10fn + 1)\,\mathrm{crudeUnit}(\ell, D)$. |
| `IsPrimeTriangle ν w τ φ a t ty h c` | `Corepresentable.lean:152` | Ordered finite set $(J, \le)$ with monotone map $\mathrm{ty} : J \to \{1, \dots, t-1\}$ and places $w_j \nmid \ell$, tame generators $\tau_j$, Frobenii $\varphi_j \in \ker(\chi_{\mathrm{cyc}} \bmod \ell^\nu)$ (`IsNewPlaces`) such that: (1) $\exists s \subset G_E$ with $(|J| + |s|)h \le c$ detecting all cocycles in $\mathrm{selmerModule}(O(-e)/\ell^\nu, S_\ell, \emptyset)$; (2) $\prod_{k \neq e}(\chi_{\mathrm{cyc}}(a^{-1})^e - \chi_{\mathrm{cyc}}(a^{-1})^k) \mid \ell^h$; (3) for $z \in \mathrm{evenClasses}(O, \mathrm{range}(w), \nu, \mathrm{ty}_j)$ vanishing on $\tau_i$ ($i < j$) and $\varphi_i$ ($i < j, \mathrm{ty}_i = \mathrm{ty}_j$), $\ell^h z(\tau_j) = 0$; (4) for $0 < e < t$, $4(\chi_{\mathrm{cyc}}^{-e}(a) - 1)^2 \mid \ell^h$, and every $z \in \mathrm{evenClasses}(O, \emptyset, \nu, e)$ vanishing on $\{\varphi_j : \mathrm{ty}_j = e\}$ satisfies $(\chi_{\mathrm{cyc}}^{-e}(a) - 1)(2z)(g) = (\chi_{\mathrm{cyc}}^{-e}(g) - 1)(2z)(a)$. |
| `HasTriangleCost Z τ φ I C b` | `RibetFirstOrder.lean:20` | For $Z \le (G \to B)$, $\exists L \subseteq G$ such that: (1) for $j \in I$ and $c \in Z$ vanishing on $L$, if $c(\tau_{i, \mathrm{true}}) = c(\tau_{i,\mathrm{false}})$ for all $i < j$ and $c(\varphi_{i,\mathrm{true}}) = c(\varphi_{i,\mathrm{false}})$ for all $i < j$ in $I$, then $C \cdot c(\tau_{j,\mathrm{true}}) = C \cdot c(\tau_{j,\mathrm{false}})$; (2) for every $S \le Z \cap \ker(\mathrm{res}_L)$ vanishing on all $\tau_k$ and equal on $\varphi_{j,\mathrm{true}}, \varphi_{j,\mathrm{false}}$ ($j \in I$), $\mathrm{relLength}(Z, \ker(\mathrm{res}_L)) + \mathrm{relLength}(S, S[C]) \le b$. |
| `IsTraceIdeal 𝒥 u p τ φ k ε` | `RibetFirstOrder.lean:67` | $S \le (Y \to L[X_J])$ contains all $X_j$ and all charpoly coefficients $x \mapsto \mathrm{coeff}_k(\mathrm{charpoly}(u_x(g)))$; the $S$-submodule $\mathcal{J}$ contains $x \mapsto p \operatorname{tr}(u_x(g))$ and $x \mapsto \operatorname{tr}((u_x(\tau_i) - 1)u_x(g)) - X_{k(i)} \operatorname{tr}(((T - 1)\varepsilon_{k(i)})(u_x(\varphi_i))u_x(g))$ for all $g \in G$ and $i$. |
| `IsRibetElement 𝒥 β π c` | `RibetFirstOrder.lean:75` | $(x \mapsto \beta(x)) \in S$, and $\exists f \in S$ with $f \cdot \beta \in \mathcal{J}$ such that on $\mathcal{X}$, $\beta(x) = 0$ and every coefficient of $f(x)$ at a multi-index $d < \mathbf{1}_J$ (i.e. properly dividing $\prod_{j \in J} X_j$) vanishes, while $[ \prod_{j \in J} X_j ] f(\pi) = c$. |
| `DenominatorLe ι O E Z β` | `FitTwists.lean:50` | For $d = \dim_{\mathbb{C}} Z$ and all $y_a, y'_b \in \mathrm{FormV}$ ($1 \le a,b \le d$) with $y_a$ integral at all embeddings $\mathbb{C} \to \mathbb{C}_\ell$, $y'_b$ integral at $\iota$ and `O.IsTested E Z^⊥ (y'_b)`, we have $\|\iota(\det(\langle y_a, \operatorname{pr}_Z(y'_b)\rangle))\|_\ell \le \exp(d \cdot \operatorname{rank}(W) \cdot \beta)$. |
| `Data.IsFitFamily θ` | `FitTwists.lean:256` | For $\theta : \mathcal{P} \to D.\mathrm{MFoldTwist}$: (1) $\gcd(\ell, N(Q_\iota)) = 1$; (2) for each $1 \le j \le m$, $\exists \gamma : \mathbb{N} \to \mathbb{R}$ with $\sum_{\ell \in T} \gamma(\ell) \le B_0$ for all finite prime sets $T$, such that for all $\iota = (\ell, \iota_\ell)$, `DenominatorLe` holds with bound $\gamma(\ell)$ for both $\operatorname{im}(\mathrm{goodLift}(\theta_\iota^j, j))$ and every rank-one line $\mathbb{C}\Xi_p$ ($p.\mathrm{IsRankOne}\,j$); (3) for every $j$, ramified $p$, sign $s$, $\mathrm{HeightLe}(x^{999}, \iota \mapsto \rho_p(\theta_\iota^j, s)^{-1})$. |
| `crudeUnit ℓ D` | `AptTupleDefs.lean:27` | $\operatorname{crudeUnit}(\ell, D) := v_\ell(M_k) + 2^{-\ell} \in \mathbb{R}_{\ge 0}$, where $M_k = D.\mathrm{chosenGroupOrder}$. |
| `lambdaLoss h b ℓ` | `DeterminantBound.lean:74` | $\operatorname{lambdaLoss}(h, b, \ell) := v_\ell\Bigl((2b)! \cdot \bigl(\prod_{k \in (b - 30h^3,\, b + 30h^3]} k\bigr)^{h^3}\Bigr)$. |
| `loss D ℓ` | `DeterminantBound.lean:78` | $\operatorname{loss}(D, \ell) := 10^6 \cdot \frac{D.m}{D.k}\bigl(D.b_1 \, v_\ell(g_0 g_1) + \operatorname{lambdaLoss}(D.h_2, D.b_1, \ell)\bigr)$. |
| `rowBudget D ℓ` | `RibetElement.lean:36` | $\operatorname{rowBudget}(D, \ell) := D.h_2^{27}\bigl(\operatorname{crudeUnit}(\ell, D) + v_\ell(X)\bigr) + 4 D.f \operatorname{loss}(D, \ell)$, where $X \ge 1$ is the common integer from `exists_length_shaOdd_le` for $E$ and $D.t$. |

### 1.2 Eight Essential Conceptual Distinctions

1. **Continuous cocycles vs. cohomology classes:** `selmerModule ρ S L B` consists of *explicit locally constant 1-cocycles* $c : G_E \to B^n$ (not $H^1$ classes modulo coboundaries). Imposing $c(\gamma) = 0$ where $\rho(\gamma) = s \cdot I_n$ with $s - 1 \in O^\times$ kills all coboundaries (since $(\rho(\gamma) - 1)b = (s-1)b = 0 \implies b = 0$), identifying the $\ker(\mathrm{ev}_\gamma)$ submodule with a cohomology group without losing exact torsion lengths.
2. **Integral crystalline cocycles vs. torsion cocycles:** `ZfAt v u` $= Z_f(L_v) \subset Z^1_{\mathrm{cts}}(D_v, O^n)$ is the module of *characteristic-zero integral* crystalline cocycles; `crysRels u` is the set of all $O$-linear relations vanishing on $Z_f(L_v)$. A torsion cocycle $c : G_E \to (O/\ell^M)^n$ obeying `crysRels u` is *not* assumed to lift to $Z_f(L_v)$, only to satisfy every finite $O$-linear relation that holds on $Z_f(L_v)$; `obeyingCocycles u ρ (ℓ^M)` is the module of *not-necessarily-continuous* cocycles obeying all $O$-linear relations among $u_x(g) - 1$, whose relative length modulo `crysRels` is `blockLoss`.
3. **Ordinary module length vs. normalized length:** `length O M` counts composition factors over $O$ (so $\operatorname{length}_O(O/\ell O) = v_O(\ell) = e(O/\mathbb{Z}_\ell)$), whereas `O.normLength` divides by $e(O/\mathbb{Z}_\ell)$, making inequalities invariant under finite coefficient-ring enlargements $O \le O'$.
4. **Selmer group vs. cocycle module with relations:** `selmerModule ρ S L B` is the intersection of continuous cocycles unramified off $S$ with `obeying L B`; in `TiltingLemma` and `TwistTheorem`, $L$ is augmented by `tieRelations J x i` (linear ties $c(\gamma_P) = t_P c(\varphi_P)$) and `ev_\gamma = 0`.
5. **Local annihilator bound vs. global denominator bound:** `exists_diagOp_mem_ellIntegralForms` produces a single integral diagonal Hecke operator clearing denominators at a *fixed* prime $\ell$ and embedding $\iota_\ell$ for one base level; `DenominatorLe` translates this via `norm_gram_det_le_of_operators` into an $\ell$-adic determinant bound on Gram matrices of projected test forms.
6. **Odd classes vs. even classes:** For $c \in \mathrm{selmerModule}(O(-e)/\ell^\nu, \dots)$, complex conjugation acts by $(c^c)(g) := c(g^c)$. Even classes satisfy $c(g^c) = c(g)$ (and vanish on `shaLocalSet ℓ E 1`, i.e., decomposition groups above $\ell$ in $\ker \chi_{\mathrm{cyc}}$); odd classes (`shaOdd`) satisfy $c(g^c) = -c(g)$ (for $e > 0$) and vanish on `shaLocalSet`. Even classes are *never* bounded in length (which would require Vandiver's conjecture); they are eliminated by the triangular Taylor–Wiles primes (`IsPrimeTriangle`).
7. **Trace ideal vs. arbitrary matrix coefficients:** `IsTraceIdeal` requires only *traces* $\operatorname{tr}((u(\tau_i) - 1)u(g)) - X_{k(i)}\operatorname{tr}(((T-1)\varepsilon_{k(i)})(u(\varphi_i))u(g)) \in \mathcal{J}$ and $p \operatorname{tr}(u(g)) \in \mathcal{J}$, because Hecke operators only supply trace/charpoly relations, never individual matrix entries in an arbitrary basis.
8. **First multilinear coefficient vs. total-degree leading term:** `IsRibetElement` requires that on the genuine-lift locus $\mathcal{X}$, $f(x) \in L[X_J]$ has *zero coefficient at every multi-index $d < \mathbf{1}_J$* (every proper divisor of $\prod_{j \in J} X_j$), while controlling the valuation of the exact coefficient of $\prod_{j \in J} X_j$ at $\pi$. Total-degree truncation would fail because higher-degree monomials in a strict subset of variables $X_j$ would not vanish on $\mathcal{X}$.

---

## 2. Module A — Integral Critical-Value Families (`New/Selmer/ValueFamilies.lean`)

### 2.1 Integral Interpolation (`Data.Pair.exists_isIntegralMeasure`)

**Statement.** Let $p = (\nu, z) : D.\mathrm{Pair}$ be ramified (meaning $p.\psi(w) \neq 1 \iff D.\mathrm{IsChosen}(w)$). Then there exist a function $F : D.\mathrm{TameChar} \to \mathbb{C}$, a subset $K \subseteq \{0, 1\}$, and an integer $a \in \{0, 1\}$ such that:
1. $F(1) \neq 0$;
2. For every $\vartheta \in D.\mathrm{TameChar}$, $F$ is an integral measure at the modulus of $\vartheta$ (i.e., $F(\vartheta')$ for twists $\vartheta'$ of modulus dividing $\vartheta$ is a $\mathbb{Z}$-linear combination of character values with coefficients integral away from $N(\vartheta.Q)$);
3. For $\vartheta, \vartheta' \in D.\mathrm{TameChar}$ with $\vartheta'.Q = \vartheta.Q \cup \{v\}$ ($v \notin \vartheta.Q$), $\vartheta'.\mathrm{toAutChar} = \vartheta.\mathrm{toAutChar}$, and $\vartheta'.\psi = \vartheta.\psi$,
   \[
   F(\vartheta') = F(\vartheta) \prod_{k \in K} \prod_{\epsilon \in \{\pm 1\}} \bigl(1 - y^\epsilon q_v^{k - z}\bigr),
   \qquad y := (p.\nu \cdot \vartheta.\mathrm{toAutChar})^{\mathrm{bc}}(\varpi_v);
   \]
4. For every $\vartheta \in D.\mathrm{Twist}$,
   \[
   F(\vartheta) = F(1)\, N(\vartheta.Q)^a \, \rho_p(\vartheta)^{a+1},
   \qquad \rho_p(\vartheta) := p.\mathrm{ratio}(\vartheta).
   \]

**Proof.** By the definition of `Data.Pair`, $z \ge 1$. We split into the two cases $z \ge 2$ and $z = 1$.

**Case 1: $z \ge 2$ (take $K = \{0\}$, $a = 0$).**  
Let $F(\vartheta) := p.\mathrm{intAlgPart}(\vartheta)$, the algebraic part of the rank-one theta-lift norm (constructed in `New/Rows/Carrier.lean` from Katz's $p$-adic $L$-function / Bertolini–Darmon–Chida–Hsieh theta element on $U(1)$).
- *Nonvanishing at $1$:* Since $z \ge 2 > 1$, the Euler product $L(z, (p.\nu)^{-1})$ converges absolutely and is nonzero, so $F(1) = p.\mathrm{intAlgPart}(1) \neq 0$.
- *Integrality:* `isIntegralMeasure_intAlgPart` shows that $p.\mathrm{intAlgPart}$ is represented at each modulus $\mathfrak{m}(\vartheta, 2)$ as an integral finite sum over class-group representatives (integral away from $N(\vartheta.Q)$).
- *Euler-factor relation:* Writing $F(\vartheta) = C \cdot L^{S(\vartheta)}(z, (p.\nu \cdot \vartheta)^{-1})$ where $S(\vartheta)$ is the set of places dividing $\mathfrak{m}(\vartheta, 2)$, inserting $v \notin \vartheta.Q$ removes both $v$ and $\bar{v}$ from the Euler product (since $v$ is split and $v \neq \bar{v}$, and neither lies in $\vartheta.Q$ or the chosen places). By `eulerProd_erase` for the absolutely convergent Euler product at $z \ge 2$, removing $\{v, \bar{v}\}$ multiplies the $L$-value by
  \[
  (1 - a_v q_v^{-z})(1 - a_{\bar{v}} q_{\bar{v}}^{-z}).
  \]
  Because $(p.\nu \cdot \vartheta)^{\mathrm{bc}}$ is the base change of a unitary character of $U(1)$, its uniformizer values satisfy $a_{\bar{v}} = a_v^{-1}$ (`atUnif_star`), and $q_{\bar{v}} = q_v$. Putting $y = (p.\nu \cdot \vartheta)^{\mathrm{bc}}(\varpi_v) = a_v^{-1}$, this product is $\prod_{\epsilon \in \{\pm 1\}} (1 - y^\epsilon q_v^{-z})$, matching $K = \{0\}$.
- *Twist ratio:* By definition of `Data.Pair.ratio` for $z \ge 2$, $\rho_p(\vartheta) = F(\vartheta) / F(1)$, so $F(\vartheta) = F(1) \cdot N(Q)^0 \cdot \rho_p(\vartheta)^1$, i.e., $a = 0$.

**Case 2: $z = 1$ (take $K = \{0, 1\}$, $a = 1$).**  
Let $c(\tau) := p.c(\tau) - 1 \ge 0$ for each CM-type embedding $\tau$, and consider the shifted unitary character $\chi_\vartheta := p.\nu \cdot \vartheta.\mathrm{toAutChar} \cdot \upsilon_{U(1)}$ of weight $(-c(\tau))_\tau$. Define the rank-two determinant period on $U(2)$:
\[
\Lambda(\vartheta) := \mathrm{detPeriod}\bigl(2,\, \chi_\vartheta,\, c,\, \mathfrak{m}(\vartheta, 2),\, p.\psi \cdot \vartheta.\psi\bigr).
\]
By `exists_modKernel_integral_bound` for $U(2)$ with total weight $2 \sum_\tau c(\tau)$, there exists a positive integer $N$ such that $N$ clears the denominators of the determinant kernel `detKernel` across all standard class representatives, while `D.chosenGroupOrder` is divisible by the stabilizer orders $|\mathrm{Aut}(x)|$ of all standard classes $x \in \mathrm{StdClasses}(K_f)$. Set
\[
F(\vartheta) := \bigl\| D.\mathrm{chosenGroupOrder} \cdot N \cdot \Lambda(\vartheta) \bigr\|^2.
\]
- *Nonvanishing at $1$:* By `stdClassSum_det_modKernel_eq`, $|\Lambda(\vartheta)|^2$ is a nonzero explicit multiple of the completed $L$-value product $p.\mathrm{lValueProd}(1, \vartheta)$ (which is nonzero at $z = 1$ since the character is ramified and hence nontrivial). Since $D.\mathrm{chosenGroupOrder} \cdot N \neq 0$, $F(1) > 0$.
- *Integrality:* Expressing $\Lambda(\vartheta)$ as the finite class sum over $(x, h) \in \mathrm{StdClasses}(K_f) \times \mathrm{GL}_2(O_E/\mathfrak{m}(\vartheta, 2))$ weighted by $1/|\mathrm{Aut}(x)|$, multiplying by $D.\mathrm{chosenGroupOrder} \cdot N$ clears both the stabilizer denominators (since $|\mathrm{Aut}(x)| \mid D.\mathrm{chosenGroupOrder}$) and the kernel denominators (at all primes $\ell \nmid N(\vartheta.Q)$), yielding an integral measure for $\Lambda(\vartheta)$; taking $\|\cdot\|^2 = \Lambda \cdot \overline{\Lambda}$ yields an integral measure for $F(\vartheta)$ (`IsIntegralMeasure.norm_sq`).
- *Euler-factor relation:* By `detPeriod_insert`, inserting a split place $v \notin \vartheta.Q$ into the modulus $\mathfrak{m}(\vartheta, 2)$ multiplies $\Lambda(\vartheta)$ by
  \[
  (1 - y_0)(1 - y_0 q_v^{-1}),
  \]
  where $y_0 = \mathrm{frobValue}_v(\chi_\vartheta)$ has $|y_0| = 1$ (so $\overline{y_0} = y_0^{-1}$) and equals $y = (p.\nu \cdot \vartheta)^{\mathrm{bc}}(\varpi_v)$ up to the unitary base-change convention. Multiplying by the complex conjugate gives
  \[
  |\Lambda(\vartheta')|^2 = |\Lambda(\vartheta)|^2 \cdot (1 - y)(1 - y^{-1})(1 - y q_v^{-1})(1 - y^{-1} q_v^{-1})
  = |\Lambda(\vartheta)|^2 \prod_{k \in \{0, 1\}} \prod_{\epsilon \in \{\pm 1\}} (1 - y^\epsilon q_v^{k - 1}),
  \]
  matching $K = \{0, 1\}$ and $z = 1$.
- *Twist ratio:* Comparing `stdClassSum_det_modKernel_eq` at $\vartheta$ and at $1$ with `p.lValueProd_eq 1 ϑ`, the ratio $|\Lambda(\vartheta)|^2 / |\Lambda(1)|^2$ equals $N(\vartheta.Q) \cdot \rho_p(\vartheta)^2$ (the factor $N(\vartheta.Q)$ coming from the local level-volume normalization at the added split primes $Q$ in $U(2)$), giving $F(\vartheta) = F(1) \, N(\vartheta.Q)^1 \, \rho_p(\vartheta)^2$, i.e., $a = 1$. $\square$

### 2.2 Transfer to the Galois Side (`coprime_q_of_isAuxiliary`, `exists_tameChar_invAvatar_eq`, `exists_isFamily`)

**Lemma A.1 (`coprime_q_of_isAuxiliary`).** If `IsAuxiliary (badPlaces D ℓ) I`, then $\gcd(\ell, \prod_{w \in I} q_w) = 1$ and $\gcd(g_0 g_1 D.N, \prod_{w \in I} q_w) = 1$.

*Proof.* For each $w \in I$, $q_w$ is prime (`(c w h).2.1`) and $w \notin \mathrm{badPlaces}(D, \ell)$ (which contains all places dividing $\ell$, $g_0 g_1$, and $D.N$). If a prime factor $p \mid \ell g_0 g_1 D.N$ divided $q_w$, then $p = q_w \in w$, contradicting $w \notin \mathrm{badPlaces}(D, \ell)$. $\square$

**Lemma A.2 (`exists_tameChar_invAvatar_eq`).** Let `IsAuxiliary (badPlaces D ℓ) I` and let $\psi : G_E \to \overline{\mathbb{Q}}_\ell^\times$ satisfy `IsFromU1 (placesDividing E ℓ) I ψ`. Then there exists $\tau \in D.\mathrm{TameChar}$ with $\tau.Q = I$ and $\psi = \tau.\mathrm{invAvatar}$.

*Proof.* By definition of `IsFromU1`, $\psi$ factors through the Artin map $\mathrm{artinMap} : \mathbb{A}_{E,f}^\times \to G_E^{\mathrm{ab}}$ via a continuous finite-order character $\varphi : \mathbb{A}_{E,f}^\times / E^\times \to \overline{\mathbb{Q}}_\ell^\times$ that is trivial on the image of $U(1)(E)$ (via $u \mapsto u$) and on principal units off $I$ (and on $\widehat{\mathcal{O}}_{E,v}^\times$ for $v \notin I \cup S_\ell$, as well as on $1 + \varpi_v \mathcal{O}_{E,v}$ for $v \in I$). Composing with $\iota_\ell^{-1}$ and the norm-one map $U(1)(\mathbb{A}_{E,f}) \hookrightarrow \mathbb{A}_{E,f}^\times$ yields a continuous finite-order character of $U(1)(\mathbb{A}_{E,f}) / U(1)(E)$ unramified outside $I$ and tamely ramified at $I$, i.e., an element $\mu \in \mathrm{tameChars}(I)$. Setting $\tau := \mathrm{tameCharOfAuxiliary}(I, h_I, \mu^{-1}) \in D.\mathrm{TameChar}$, we have $\tau.Q = I$ and, for any $x \in \mathbb{A}_{E,f}^\times$ with $\mathrm{artinMap}(x) = g$,
\[
\tau.\mathrm{invAvatar}(g) = \iota_\ell\bigl((\mu^{-1})^{\mathrm{bc}}_{\mathrm{fin}}(x)^{-1}\bigr) = \iota_\ell\bigl(\mu^{\mathrm{bc}}_{\mathrm{fin}}(x)\bigr) = \varphi(x) = \psi(g),
\]
using `invAvatar_eq_of_artinMap_eq` and surjectivity of `artinMap`. $\square$

**Theorem A.3 (`exists_isFamily`).** Fix a chosen place $w \nmid \ell$ with tame generator $\sigma_w$, a ramified pair $p : D.\mathrm{Pair}$, and a sign $s \in \{\pm 1\}$. Then there exist $\nu : (\mathrm{Fin}\,2 \times \{\pm 1\}) \to G_E \to \overline{\mathbb{Q}}_\ell^\times$ and $\operatorname{val}$ such that:
1. `IsFamily (badPlaces D ℓ) ν val`;
2. For all $i \in \mathrm{Fin}\,2 \times \{\pm 1\}$, $v_\ell(\nu_i(\sigma_w) - 1) \le v_\ell(q_w - 1)$;
3. For every $\tau \in D.\mathrm{Twist}$ with `IsAuxiliary (badPlaces D ℓ) τ.Q` and every $c \ge 0$,
   \[
   v_\ell(\operatorname{val}(\tau.Q, \tau.\mathrm{invAvatar})) \le c + v_\ell(\operatorname{val}(\emptyset, 1))
   \implies v_\ell(\iota_\ell(p.\mathrm{ratio}(\tau, s))) \le c.
   \]

*Proof.* Let $(F, K, a)$ be supplied by `Data.Pair.exists_isIntegralMeasure p hp`.
- *Construction of $\operatorname{val}$:* For each auxiliary set $I$, the integral measure property of $F$ gives finite data $(u_{I,h}, c_{I,h}) \in U(1)(\mathbb{A}_{E,f}) \times \mathbb{C}$ (with $c_{I,h}$ integral away from $N(I)$) representing $F$ on tame characters of modulus $I$. By Hilbert's Theorem 90 for $U(1)$ (`exists_divStar`), each $u_{I,h} = y_{I,h} / \overline{y_{I,h}}$ for some $y_{I,h} \in \mathbb{A}_{E,f}^\times$, so for every $\tau \in D.\mathrm{TameChar}$ of modulus $I$, $\tau.\mathrm{toAutChar}(u_{I,h}) = \tau.\mathrm{toAutChar}^{\mathrm{bc}}_{\mathrm{fin}}(y_{I,h})$. Define
  \[
  \operatorname{val}(I, \chi) := \sum_a \iota_\ell(c_{I,a}) \, \chi\bigl(\mathrm{artinMap}(y_{I,a})^{-s}\bigr).
  \]
  Then for every $\tau \in D.\mathrm{TameChar}$ of modulus $I$, $\operatorname{val}(I, \tau.\mathrm{invAvatar}) = \iota_\ell(F(\tau^s))$, and $\operatorname{val}(\emptyset, 1) = \iota_\ell(F(1)) \neq 0$. Because $\gcd(\ell, N(I)) = 1$ (Lemma A.1), $\|\iota_\ell(c_{I,a})\|_\ell \le 1$, verifying the interpolation clause of `IsFamily`.
- *Characters $\nu$ and Euler-factor insertion:* Set $\nu_{(k, \epsilon)} := \bigl((p.\nu^\epsilon)_{\mathrm{alg}}(0, -(z - k))\bigr).\mathrm{avatar}$. For $P \notin I$ with $I \cup \{P\}$ auxiliary, $\chi \in \mathrm{IsFromU1}(S_\ell, I)$, and arithmetic Frobenius $\varphi$ at $A \mid P$, Lemma A.2 writes $\chi = \tau.\mathrm{invAvatar}$ for $\tau \in D.\mathrm{TameChar}$ with $\tau.Q = I$. Since $P \nmid \ell$ and $P, \bar{P}$ are not chosen places, $\tau^s$ and $p.\nu$ are unramified at $P$, and by `avatar_frob` at geometric Frobenius $\varphi^{-1}$,
  \[
  \iota_\ell\bigl((p.\nu \cdot \tau^s)^{\mathrm{bc}}(\varpi_P)^\epsilon q_P^{-(z - k)}\bigr)
  = \nu_{(k, -\epsilon)}(\varphi) \cdot \chi(\varphi)^{s \epsilon}.
  \]
  Hence by the Euler-factor relation of $F$,
  \[
  v_\ell(\operatorname{val}(I \cup \{P\}, \chi)) - v_\ell(\operatorname{val}(I, \chi))
  \le \sum_{(k, \epsilon) \in K \times \{\pm 1\}} v_\ell\bigl(1 - \nu_{(k, -\epsilon)}(\varphi)\chi(\varphi)^{s\epsilon}\bigr)
  \le |K \times \{\pm 1\}| \cdot c \le 4c \le 8c.
  \]
- *Valuation at the chosen tame generator $\sigma_w$:* Since $w$ is chosen and $w \nmid \ell$, $\sigma_w$ is the image under local Artin reciprocity of a unit $u_w \in \mathcal{O}_{E,w}^\times$ whose image $\gamma \in k_w^\times$ generates $k_w^\times$ (of order $q_w - 1$). Because $p$ is ramified at $w$ (`(hp w).2 hw`), $p.\psi_w(\gamma) \neq 1$, while $p.\psi_w(\gamma)^{q_w - 1} = 1$. Since $\nu_{(k,\epsilon)}(\sigma_w) = \iota_\ell(p.\psi_w(\gamma))^{\pm 1}$ is a nontrivial $(q_w - 1)$-st root of unity, the elementary $p$-adic bound $\|q_w - 1\|_\ell \le \|\zeta - 1\|_\ell$ (for any root of unity $\zeta \neq 1$ with $\zeta^{q_w - 1} = 1$, since $X^{q_w - 1} - 1 = (X - 1)\prod_{\eta \neq 1}(X - \eta)$ evaluated at $1$ gives $q_w - 1 = \prod_{\eta \neq 1}(1 - \eta)$ with all factors integral) yields
  \[
  v_\ell(\nu_{(k,\epsilon)}(\sigma_w) - 1) \le v_\ell(q_w - 1).
  \]
- *Implication for $\rho_p(\tau, s)$:* Suppose $v_\ell(\operatorname{val}(\tau.Q, \tau.\mathrm{invAvatar})) \le c + v_\ell(\operatorname{val}(\emptyset, 1))$. Since $\operatorname{val}(\tau.Q, \tau.\mathrm{invAvatar}) = \iota_\ell(F(\tau^s)) = \iota_\ell(F(1)) \cdot N(\tau.Q)^a \cdot \iota_\ell(\rho_p(\tau, s))^{a+1}$ and $\gcd(\ell, N(\tau.Q)) = 1$ (so $v_\ell(N(\tau.Q)) = 0$), subtracting $v_\ell(\iota_\ell(F(1))) < \infty$ gives
  \[
  (a + 1)\, v_\ell(\iota_\ell(\rho_p(\tau, s))) \le c \implies v_\ell(\iota_\ell(\rho_p(\tau, s))) \le \frac{c}{a + 1} \le c. \qquad \square
  \]

---

## 3. Module B — Balanced Rows and Local Selmer Conditions (`New/Selmer/RowBalanced.lean`, `New/Selmer/CrystallineRank.lean`)

### 3.1 Tame Types and Local Representation Classes (`isTameType_of_roots`, `inClass_of_isLatticeIn`)

**Lemma B.1 (`isTameType_of_roots`).** Let $M$ be a multiset of at most $N$ elements of $\overline{\mathbb{Q}}_\ell$, each satisfying $y^{\ell^a - 1} = 1$ for some $1 \le a \le r$. Then any predicate $K$ on $O[X]$ containing all polynomials vanishing on $M$ satisfies `Lift.IsTameType ℓ r (N * r) K`.

*Proof.* Let $L = \operatorname{lcm}_{1 \le a \le r}(\ell^a - 1)$. Every $y \in M$ satisfies $y^L - 1 = 0$, so $X^L - 1 \in K$. For each $y \in M$, choose $1 \le a \le r$ with $y^{\ell^a - 1} = 1$; then $y$ lies in the unramified Witt-vector ring $W(\mathbb{F}_{\ell^a}) \subset \overline{\mathbb{Z}}_\ell$ of rank $a \le r$ over $\mathbb{Z}_\ell$. Thus the minimal polynomial $m_y(X) \in \mathbb{Z}_\ell[X]$ of $y$ is monic of degree $\le a \le r$. The product $Q(X) := \prod_{y \in M} m_y(X) \in \mathbb{Z}_\ell[X]$ is monic, has $\deg Q \le |M| \cdot r \le N r$, and vanishes on every $y \in M$, so $Q \in K$. $\square$

**Lemma B.2 (`inClass_of_isLatticeIn`).** Let $R$ be a column (`IsColumn D t τ S R`), $u : G_E \to \mathrm{GL}_n(O)$ an $O$-lattice in $R$, $w \mid \ell$, and $\mathcal{R}$ a class of representations containing $R$. Then the local lattice $v := u|_{D_w}$ has Hodge–Tate jumps $J(g) = \tau(\mathrm{complexEmbOf}(e_w, g))$ for every $g \in G_{\mathbb{Q}_\ell}$ and lies in `Lift.InClass F K U`, where $F = \bot$ if $w \mid g_0 g_1$ and $F = \top$ otherwise, $U$ records the jump set, and $K(s, Q)$ requires $w \mid g_0 g_1$ and that for every $R' \in \mathcal{R}$ there is $P$ with `PolyKillsAt R' w s P` whose roots are all roots of $Q$.

*Proof.* Since $u$ is a lattice in $R$, there is $P \in \mathrm{GL}_n(\overline{\mathbb{Q}}_\ell)$ conjugating $u$ to $R$. Extending scalars from $O$ to $\mathbb{C}_\ell$ via $\mathrm{coeffEmb}_O(g)$ preserves Hodge–Tate jumps (`jump_baseChange`), transferring `HasJumpsAt R w τ` to $v$. Because $R$ is potentially crystalline at $w$ (and crystalline if $w \nmid g_0 g_1$), $v$ inherits potential crystallinity (and crystallinity if $w \nmid g_0 g_1$). Finally, if $w \mid g_0 g_1$ and $Q \in K(s)$, pick $P$ killing the linearized Frobenius/inertia action of $s$ on $R$; since every root of $P$ is a root of $Q$ and the linearized operator commutes with Frobenius and has finite order on $R$, $Q$ annihilates the linearized action of $s$ on $v$ as well (`map_eq_zero_of_roots`). $\square$

### 3.2 Crystalline Cocycle Rank and Integral Local Duality (`finrank_crysCocycles_eq_add_neg_jumps`, `relLength_obeyingCocycles_le`)

**Theorem B.3 (`finrank_crysCocycles_eq_add_neg_jumps`).** Let $j : \Gamma \hookrightarrow G_{\mathbb{Q}_\ell}$ identify $\Gamma$ with the local Galois group of $E_w$ at $e : E \hookrightarrow \overline{\mathbb{Q}}_\ell$ ($w \mid \ell$), and let $L$ be a potentially crystalline $O[\Gamma]$-lattice with jumps $J(\iota_\ell^{-1} g^{-1} e)$ at each embedding $\mathrm{coeffEmb}_O(g)$. Then
\[
\operatorname{rk}_O Z_f(L) = \operatorname{rk}_O(L) + \sum_{\sigma \mid w} \#\{\text{negative jumps in } J(\sigma)\}.
\]

*Proof.* By the characteristic-zero Bloch–Kato rank formula over $\mathbb{Z}_\ell$ (`crysCocycles.finrank_eq`, from Bloch–Kato 1990 / Fontaine–Perrin-Riou), $\operatorname{rk}_{\mathbb{Z}_\ell} Z_f(L) = \operatorname{rk}_{\mathbb{Z}_\ell}(L) + \sum_{\tau : O \hookrightarrow \mathbb{C}_\ell} \#\{\text{negative jumps of } L \text{ at } \tau\}$ summed over the $[E_w : \mathbb{Q}_\ell]$ embeddings of $E_w$ into $\overline{\mathbb{Q}}_\ell$ (i.e., over the cosets of $j(\Gamma)$ in $G_{\mathbb{Q}_\ell}$). Multiplying the desired identity by $[O : \mathbb{Z}_\ell] = |\operatorname{Hom}_{\mathbb{Z}_\ell}(O, \mathbb{C}_\ell)|$, the left-hand side is $\operatorname{rk}_{\mathbb{Z}_\ell} Z_f(L)$ and the first term on the right is $\operatorname{rk}_{\mathbb{Z}_\ell}(L)$. For the jump sum, the map $G_{\mathbb{Q}_\ell} \to \{\sigma \mid w\} \times \operatorname{Hom}_{\mathbb{Z}_\ell}(O, \mathbb{C}_\ell)$ has fibers of uniform size, and permuting the sum over $\tau$ by $G_{\mathbb{Q}_\ell}$-transitivity shows that the total number of negative jumps over $\mathbb{Z}_\ell$ equals $[O : \mathbb{Z}_\ell] \sum_{\sigma \mid w} (J(\sigma)).\mathrm{countP}(< 0)$. Cancelling $[O : \mathbb{Z}_\ell] > 0$ yields the formula. $\square$

**Theorem B.4 (`relLength_obeyingCocycles_le`).** Let $\eta : \Gamma \to G$ be a homomorphism from the local Galois group $\Gamma$ (with open embedding $j : \Gamma \hookrightarrow G_{\mathbb{Q}_\ell}$), let $u_x : G \to \mathrm{GL}_n(O)$ ($x \in X$ finite) and $\rho : G \to \mathrm{GL}_d(O)$ be representations such that all $u_x \circ \eta$ and $L := \rho \circ \eta$ lie in `Lift.InClass F K U`. Then for every $m \ge 1$,
\[
\operatorname{relLength}_O\Bigl(\mathrm{obeyingCocycles}(u, \rho, \ell^m),\; \eta^{-1}\bigl(\mathrm{obeying}(\mathrm{relationsOn}(Z_f(L)))\bigr)\Bigr)
\le
\operatorname{relLength}_O\Bigl(Z_f(L^\vee(1)),\; \mathrm{cupOrthogonal}(\mathrm{InClass}\, F\, K\, U,\, L^\vee(1))\Bigr).
\]

*Proof.* Let $\tau : L \twoheadrightarrow L/\ell^m L$ be reduction mod $\ell^m$ (with kernel $\ell^m L$). The proof proceeds in five steps:
1. *Reduction to local duality index:* Pulling back along $\eta$ cannot increase relative length, and every element of $Z_f(L)$ reduces via $\tau$ to a cocycle obeying $\mathrm{relationsOn}(Z_f(L))$. By integral Tate local duality (`IsPotCrys.relIndex_dvd_of_orthogonal` in `Lib/ClassField/LocalDuality/CrystallineDuality.lean`), the relative index of the image of $\mathrm{obeyingCocycles}(u, \rho, \ell^m)$ modulo $\tau(Z_f(L))$ divides the relative index of $Z_f(L^\vee(1))$ modulo its orthogonal complement under the local Tate cup-product pairing $\langle \cdot, \cdot \rangle_{\mathrm{Tate}}$, provided every $s \in \eta(\mathrm{obeyingCocycles}(u, \rho, \ell^m))$ pairs to $0$ with every element of $\mathrm{cupOrthogonal}(\mathrm{InClass}\,F\,K\,U, L^\vee(1))$.
2. *Graph subrepresentation (Artin–Rees):* For $w \in \mathrm{obeyingCocycles}(u, \rho, \ell^m)$, `obeyingCocycles.exists_graph_subrepresentation` (`BlocksAndCocycles.lean:22`) applies the Artin–Rees lemma to the image $L_0$ of $\theta \mapsto \sum_g \theta(g)(u_\bullet(g) - 1)$ inside $\prod_x M_n(O)$: there exists $k \ge 1$ such that $(\ell^m)^k \prod_x M_n(O) \cap L_0 \subseteq \ell^m L_0$. Thus the submodule
   \[
   Y := \operatorname{im}\bigl((\theta, v) \mapsto (\sum_g \theta(g)(u_\bullet(g) - 1) + \ell^{mk} v,\; \sum_g \theta(g) w(g))\bigr) \subseteq \Bigl(\prod_x M_n(O)\Bigr) \times (O/\ell^m)^d
   \]
   is $G$-stable, its projection to the first factor is *injective* (by Artin–Rees and the defining relations of `obeyingCocycles`), and $((u_\bullet(g) - 1) + \ell^{mk} v, w(g)) \in Y$ for all $g, v$.
3. *Membership in `InClass` and integral cocycle:* Restricting $Y$ along $\eta$, the injective projection $Y \hookrightarrow \prod_x M_n(O)$ embeds $Y$ into a finite direct sum of copies of $u_x \circ \eta$, so $Y \in \mathrm{InClass}\,F\,K\,U$ (`InClass.of_jointly_injective`). The second projection $t : Y \to (O/\ell^m)^d$ is $\Gamma$-equivariant. Moreover, the map $a(g) := ((u_\bullet(\eta(g)) - 1), w(\eta(g))) \in Y$ satisfies $\ell^{mk} a(g) = \eta(g) \cdot e_1 - e_1$ (a coboundary of $e_1 = (I_n, 0) \in Y$? Specifically $e_1 = (\ell^{mk} I_n, 0) + (0,0)$), so $a \in Z_f(Y)$ (`crysCocycles.of_smul`) and $t \circ a = w \circ \eta = s$.
4. *Projective lift and coboundary:* Since $Y$ is free over $O$ and $\tau : L \twoheadrightarrow L/\ell^m L$ is surjective, lift $t$ to an $O$-linear map $p : Y \to L$ with $\tau \circ p = t$. Because $t$ is $\Gamma$-equivariant, $g \cdot p - p \in \operatorname{Hom}_O(Y, \ell^m L)$ for all $g \in \Gamma$. Dualizing via the perfect pairing $f : L \times L^\vee(1) \to O(1)$ gives $\psi(p) \in (Y \otimes L^\vee(1))^\vee(1)$ whose coboundary $g \cdot \psi(p) - \psi(p)$ is divisible by $\ell^m$, hence $\ell^{-m}(g \cdot \psi(p) - \psi(p)) \in Z_f((Y \otimes L^\vee(1))^\vee(1))$.
5. *Cup-product vanishing:* By the exact definition of `cupOrthogonal` (which requires all pairings of $Z_f(L^\vee(1))$ with $Z_f(Y)$ via such $\ell^{-m}$-rescaled coboundaries from $Y \in \mathrm{InClass}\,F\,K\,U$ to vanish), every element of $\mathrm{cupOrthogonal}$ is orthogonal to $s = \tau(p \circ a)$ under Tate local duality. Hence the relative index divisibility gives the claimed relative-length inequality. $\square$

> **Interface with GAP-9:** Theorem B.4 reduces `blockLoss` to `relLength (crysCocycles L.tateDual.ρ) (cupOrthogonal (InClass F K U) _)`. Bounding the latter by $[G_{\mathbb{Q}_\ell}:j(\Gamma)] \cdot \operatorname{rk}_O(L) \cdot \operatorname{loss}(D,\ell)/a_c$ (`block_defect_le_at_place`) is the exact local crystalline-defect input isolated in GAP-9.

### 3.3 Balanced Rows (`IsRow.eventually_isBalanced`)

**Theorem B.5 (`IsRow.eventually_isBalanced`).** Let $R$ be a row (`IsRow D t J R`) of rank $n$, $w \in \mathrm{placesAboveG}(D) \setminus S_\ell$ a chosen place, $M \ge 1$, and $S := S_\ell \cup \mathrm{placesAboveG}(D)$. Then for all sufficiently large $O : \mathrm{CoeffRing}\,\ell$, there exist an $O$-lattice $u$ in $R$, an inertial element $\gamma$, and a bound $\beta \in \mathbb{N}$ such that:
1. `IsBalanced ℓ S u (crysRels u) γ β M`;
2. $\operatorname{normLength}_O\Bigl(\beta + \sum_{b \in \{0, 1\}} v_O\bigl(\det(u(\sigma_w^{(b)}) - I_n)\bigr)\Bigr) \le 10 f n \, \operatorname{crudeUnit}(\ell, D)$, where $\sigma_w^{(0)} = \sigma_w$ and $\sigma_w^{(1)} = \sigma_w^{-c}$.

*Proof.* By GAP-7 (`IsRow.span_and_scalar` and `eventually_exists_isLatticeIn`), for all sufficiently large $O$ there exists an $O$-lattice $u : G_E \to \mathrm{GL}_n(O)$ in $R$ such that $\operatorname{span}_O(u(G_E)) = M_n(O)$ and there exists $g_1 \in G_E$ with $\chi_{\mathrm{cyc}}(g_1) = D.g(i)^n$ and $u(g_1) = \alpha I_n$.
- *Scalar inertia and conjugate-inverse:* By `IsRow.exists_scalar_inertia`, there is $\gamma_0 \in I(\mathrm{placesAboveG}(D) \setminus S_\ell)$ with $u(\gamma_0) = s I_n$ and $\|s^j - 1\|_\ell = 1$ for $1 \le j \le 4n + 2$ (hence $s - 1, s + 1 \in O^\times$, and the residue field $k_O$ has $> 4n + 2$ elements since $\bar{s}$ has order $> 4n + 2$). Moreover, whenever $u(g) = \lambda I_n$, conjugate self-duality (`r.trace_conj`) together with $\operatorname{span}_O(u(G_E)) = M_n(O)$ and nondegeneracy of the trace pairing implies
  \[
  u(g^{-c}) = \bigl(\chi_{\mathrm{cyc}}(g)^{-(t-1)} \lambda\bigr) I_n.
  \]
  In particular, since $\chi_{\mathrm{cyc}}(\gamma_0) = 1$ (as $\gamma_0$ is inertial away from $\ell$), $u(\gamma_0^{-c}) = s I_n$, verifying `scalar_inertia`. And for $g_1$, $u(g_1^{-c}) = \alpha' I_n$ with $\alpha' = \chi_{\mathrm{cyc}}(g_1)^{-(t-1)}\alpha$, so
  \[
  \alpha - \chi_{\mathrm{cyc}}(g_1^c)\alpha' = \alpha\bigl(1 - \chi_{\mathrm{cyc}}(g_1)^{-t}\bigr) = \alpha\bigl(1 - D.g(i)^{-nt}\bigr),
  \]
  using $\chi_{\mathrm{cyc}}(g_1^c) = \chi_{\mathrm{cyc}}(g_1)^{-1}$. Since $\alpha \in O^\times$, $v_\ell(\alpha - \chi_{\mathrm{cyc}}(g_1^c)\alpha') = v_\ell(D.g(i)^{nt} - 1) \le \operatorname{crudeUnit}(\ell, D)$ (as $1 \le nt \le D.r \cdot D.t$ divides $D.\mathrm{chosenGroupOrder}$ via `ellVal_le_crudeUnit`).
- *Coboundaries and local conditions:* Every coboundary $g \mapsto u(g)b - b$ over $O/a$ reduces from an integral coboundary in $Z_f(u|_{D_v})$ at every $v \mid \ell$, hence obeys `crysRels u`.
- *Local cocycle length bound:* Partition $S = S_\ell \sqcup S'$, where $S' = \mathrm{placesAboveG}(D) \setminus S_\ell$. For $a \mid \ell^M$:
  - At $v \in S_\ell$: by `length_obeying_relationsOn_le` and Theorem B.3,
    \[
    \operatorname{length}_O(\mathrm{localCocycles}(u, \mathrm{crysRels}\, u, A_v, O/a)) \le \operatorname{rk}_O(Z_f(u|_{D_v})) \cdot \operatorname{length}_O(O/a)
    = \bigl(n + \sum_{\sigma \mid v} \#\{\text{neg. jumps at }\sigma\}\bigr)\operatorname{length}_O(O/a).
    \]
    Summing over $v \in S_\ell$ and using `sum_complexEmbOf_le` and `IsRowType.card_neg_le` (at most $n$ negative jumps per conjugate pair $\{\sigma, \bar{\sigma}\}$, so at most $fn$ total negative jumps across all $2f$ embeddings) gives at most $(|S_\ell| + f) \cdot \operatorname{length}_O((O/a)^n)$.
  - At $v \in S'$: by `IsRow.inertia_above_g`, there is a tame element $\gamma_v$ with $u$ killed on $I_v^N$ ($v \nmid N$) and $v_\ell(\det(u(\gamma_v^{(b)}) - I_n)) \le n \operatorname{crudeUnit}(\ell, D)$. By `length_localCocycles_le`,
    \[
    \operatorname{length}_O(\mathrm{localCocycles}(u, \mathrm{crysRels}\,u, A_v, O/a)) \le \operatorname{length}_O((O/a)^n) + v_O\bigl(\det(u(\gamma_v) - I_n)\bigr).
    \]
  Combining the two sums with the mirror term $n\, v_O(\alpha - \chi_{\mathrm{cyc}}(g_1^c)\alpha')$, we obtain `local_length_le` with
  \[
  \beta := \sum_{v \in S'} v_O\bigl(\det(u(\gamma_v) - I_n)\bigr) + n\, v_O(\alpha - \chi_{\mathrm{cyc}}(g_1^c)\alpha').
  \]
- *Normalized bound:* Note $|S'| \le |\mathrm{placesAboveG}(D)| \le 4f$ (at most $2f$ places above each of $g_0, g_1$). Taking $\operatorname{normLength}_O$ and adding $\sum_{b \in \{0,1\}} v_\ell(\det(u(\sigma_w^{(b)}) - I_n)) \le 2n \operatorname{crudeUnit}(\ell, D)$, we get
  \[
  \operatorname{normLength}_O\Bigl(\beta + \sum_{b \in \{0,1\}} v_O(\det(u(\sigma_w^{(b)}) - I_n))\Bigr)
  \le (4f + 1 + 2) n \operatorname{crudeUnit}(\ell, D) \le 10 f n \operatorname{crudeUnit}(\ell, D),
  \]
  since $f \ge 1$. $\square$
