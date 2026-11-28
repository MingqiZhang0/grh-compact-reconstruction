# GAP-8 Modules F, G, H & GAP-9 Interface: Hecke Strings, One-Prime Ties, Projection Denominators, Global Budgets, and Fit Families

**Authoritative Frozen Source:** `grh-lean/grh-compact/` at commit `72fead102f663d5c7a407964a13dc0cf9d977207`  
**Principal Sources:** `New/Selmer/HeckeString.lean`, `New/Selmer/BaseLevelOfLabel.lean`, `New/Patching/OnePrime.lean`, `New/Patching/OnePrimeTie.lean`, `New/Selmer/DenominatorBound.lean`, `New/Selmer/FitTwistsExist.lean`, `New/Selmer/OnePlaceDefect.lean`, `New/Selmer/CrystallineBound.lean`.

---

## F. Module F — Hecke Strings, One-Prime Ties, and Projection Denominators

### F1. Weak Lifts and Hecke Strings (`HeckeString.lean`)

A **weak lift** is an eigenform $f \in x.1$ ($f \neq 0$) in an isotypic component $x$ of `stdSpace _ n` whose normalized Galois representation $N_x := \mathrm{normalisedRep}(O, x.\mathrm{galRep})$ has **eigenvalue $1$ at every $g \in G_E$**, i.e., $\det(I_n - N_x(g)) = 0$ for all $g \in G_E$.

**Lemma F.1 (`exists_integral_multiple_eval_one`, `HeckeString.lean:15`).** Let $A, A', B, C \in \overline{\mathbb{Q}}_\ell[X]$ with $B$ monic, $C \in \overline{\mathbb{Z}}_\ell[X]$, $\|A B - C\|_{\sup} < 1$, $\|C - A' B\|_{\sup} < 1$, and $\|A'(1)\|_\ell \ge 1$. Then there exists an integral polynomial $e \in \overline{\mathbb{Z}}_\ell[X]$ with $A \mid e$ in $\overline{\mathbb{Q}}_\ell[X]$ and $e(1) = 1$.

*Proof.* Since $B$ is monic, the Gauss-norm inequality gives $\|A - A'\|_{\sup} \le \|(A - A')B\|_{\sup} \le \max(\|AB - C\|_{\sup}, \|C - A'B\|_{\sup}) < 1$, hence $\|A(1) - A'(1)\|_\ell < 1$ and $\|A(1)\|_\ell = \|A'(1)\|_\ell \ge 1$. Likewise $\|A\|_{\sup} \le \|AB\|_{\sup} \le \max(\|AB - C\|_{\sup}, \|C\|_{\sup}) \le 1$. Thus $e := A(1)^{-1} A$ has all coefficients in $\overline{\mathbb{Z}}_\ell$, is divisible by $A$, and satisfies $e(1) = 1$. $\square$

**Lemma F.2 (`exists_eventually_no_eigenvalue_one`, `HeckeString.lean:30`).** Let $T : G_E \to M_n(\overline{\mathbb{Q}}_\ell)$ be continuous, $\delta_i \in G_E$ ($i \in \mathbb{N}$) with $T(\delta_i) = y^i A$, and $\|y^j - 1\|_\ell = 1$ for $1 \le j \le 4n + 2$. Then there exists $i$ such that $\|\det(I_n - T(\varphi))\|_\ell \ge 1$ for all $\varphi$ in a neighborhood of $\delta_i$.

*Proof.* Suppose for contradiction that for each $0 \le i \le n$, $\|\det(I_n - y^i A)\|_\ell < 1$. Write $\det(I_n - X \cdot A) = \prod_{\lambda \in \mu} (1 - \lambda X)$ (degree $\le n$). For each $0 \le i \le n$, some root $\lambda_i \in \mu$ satisfies $\|1 - \lambda_i y^i\|_\ell < 1$. By pigeonhole over $n + 1$ indices and $\le n$ roots, two indices $0 \le i < j \le n$ share the same root $\lambda$, giving $\|1 - \lambda y^i\|_\ell < 1$ and $\|1 - \lambda y^j\|_\ell < 1$. Subtracting gives $\|\lambda y^i (y^{j-i} - 1)\|_\ell < 1$, contradicting $\|\lambda y^i\|_\ell = 1$ and $\|y^{j-i} - 1\|_\ell = 1$. $\square$

**Proposition F.3 (`isRoot_hecke_string`, `eventually_heckePoly_eq_string_mul`, `HeckeString.lean:52, 68`).** Let $f \in x.1$ ($f \neq 0$) be a weak lift whose normalized representation $N_x$ has integral characteristic polynomials.
1. At every split place $w \nmid \ell$ of prime norm $q_w$ where $f$ has Hecke polynomial $S$, the full string of $t := O.\mathrm{rankDiff} = n - r$ numbers $\nu_w q_w^i$ ($0 \le i < t$, $\nu_w = O.a.\mathrm{frobValue}(r, w)$) are roots of $S$.
2. For generic geometric Frobenii $y \in \mathrm{mostFrobenii}$: if $\operatorname{charpoly}(N_x(y.\mathrm{frob})) \equiv S \cdot \prod_{i=0}^{t-1}(X - \chi_{\mathrm{cyc}}^{-1}(y.\mathrm{frob})^i) \pmod{\mathfrak{m}_{\overline{\mathbb{Z}}_\ell}}$ with $\|S(1)\|_\ell \ge 1$, then the rescaled Hecke polynomial of $x$ at $y.w$ factors as $\prod_{i=0}^{t-1}(X - q_w^i) \cdot T(X)$ where $\iota_\ell(T)$ divides an integral polynomial $e \in \overline{\mathbb{Z}}_\ell[X]$ with $e(1) = 1$.

*Proof.*
1. By GAP-7 spherical local-global compatibility (`sphericalCompat_std`), the eigenvalue $1$ of $N_x(\mathrm{Frob}_w^{\mathrm{geom}})$ translates into the root $\nu_w$ of $S$. Because the local representation $\pi_w$ of $\mathrm{GL}_n(E_w)$ is **unitary** and spherical (`isUnitary_localFormRep`), Tadić's classification of the spherical unitary dual of $\mathrm{GL}_n$ (`isRoot_string_of_norm`, Tadić 1986) forces the entire complementary-series/Speh string $\{\nu_w q_w^i : 0 \le i < t\}$ to appear as roots of $S$ (since $q_w^{(t-1)/2}$ lies beyond the unitary bound unless paired with the full string of length $t$).
2. Since the $q_w^i$ ($0 \le i < t$) are pairwise distinct, $\prod_{i=0}^{t-1}(X - q_w^i)$ divides the rescaled Hecke polynomial, leaving a cofactor $T(X)$. For $y \in \mathrm{mostFrobenii}$, `attached_galRep` makes $\iota_\ell$ of the rescaled Hecke polynomial congruent to $\operatorname{charpoly}(N_x(y.\mathrm{frob}))$ within $1/2 < 1$, and $\chi_{\mathrm{cyc}}^{-1}(y.\mathrm{frob}) = q_w$. Applying Lemma F.1 with $B = \prod_{i=0}^{t-1}(X - q_w^i)$, $A = \chi_1(y.\mathrm{frob})^n \iota_\ell(T)$, $A' = S$, and $C = \operatorname{charpoly}(N_x(y.\mathrm{frob}))$ yields the required integral $e$ with $e(1) = 1$. $\square$

---

### F2. Common Base Level (`BaseLevelOfLabel.lean:23`)

**Proposition F.4 (`exists_baseLevel`).** For `IsApt O c ϑ` and `IsAuxiliary (badPlaces D ℓ) ϑ.Q`, there exist a jump type $J$ and a `BaseLevel` $B$ over $\overline{\mathbb{Z}}_\ell$ with stabilizer factor $M_k = D.\mathrm{chosenGroupOrder}$ such that:
1. Every $y \in \operatorname{im}(\mathrm{tupleProj}\,O\,c)$ lies in $B.\mathrm{formsOfLevel}\,![]$;
2. If $y \in \mathrm{ellIntegralForms}$, then $M_k \cdot (\mathrm{tupleProj}\,O\,c\,y) \in \mathrm{ellIntegralForms}$;
3. For every finite set of places $u : K \to \mathrm{FinPlace}(E)$ off `badPlaces D ℓ` and every eigensystem $x \in B.\mathrm{Eigensystem}\,u$, the normalized representation $R := \mathrm{normalisedRep}(O, x.\mathrm{galRep})$ satisfies `IsLabelledColumn O O.rankDiff J (twistedLabel O c · * (X - 1)^O.rankDiff) (Q ∪ Q̄ ∪ u ∪ ū) R` and the quadratic inertia identity $(R(g) - \vartheta.\mathrm{invAvatar}(g)I)(R(g) - I) = 0$ on $I(Q \cup \bar{Q})$.

*Proof.* Define the base-level space as the image of the fixed-point subspace $\rho = 1$ for the action of the central idempotent $\mathrm{tupleIdem}(r, c)$ on `levelSpace π _ O.levelChar` (where $\pi$ is translation on `stdSpace _ n` restricted to `O.places`).
- Integrality of $M_k \cdot \mathrm{tupleProj}(O, c)$ follows from $|\mathrm{ChosenGL}(r)| \mid M_k$ (`card_GL_dvd_chosenGroupOrder`) and integrality of the character values of the central idempotent `tupleIdem` and the finite-order character $\prod_i O.\psi(\det g_i)$.
- For every eigensystem $x \in B.\mathrm{Eigensystem}\,u$, the `IsLabelledColumn` property and the quadratic inertia identity on $I(Q \cup \bar{Q})$ are direct applications of GAP-7 (`isLabelledColumn_of_hasProductLabel`, `IsLabelledColumn.twist_avatar`, and `normalisedRep_quadratic_on_inertia`, using `HasParahoricType.hasProductLabel` at the chosen places). Moreover, by `BaseLevel.charpoly_mem_heckeAlgebra` (`OnePrimeTie.lean:66`), every coefficient of $\operatorname{charpoly}(N_x(g))$ lies in the closed $\overline{\mathbb{Z}}_\ell$-Hecke algebra $B.\mathrm{heckeAlgebra}\,L$ (as the limit of spherical Hecke operators at `mostFrobenii`). $\square$

---

### F3. One-Prime Operator (`OnePrime.lean`, `BaseLevel.exists_tie` in `OnePrimeTie.lean:96`)

**Lemma F.5 (`exists_line_stabilizer_log`, `OnePrime.lean:15`).** Let $m \mid q_w - 1$ and let $u \in \mathcal{O}_{E,w}^\times$ reduce to a generator of $k_w^\times$. Let $H \le \mathrm{GL}_N(k_w)$ be the parabolic stabilizer of the first coordinate line. Then there exist a character $a : H \to \mathbb{Z}/m$ (factoring through the $(0,0)$-entry and sending $u \mapsto 1$), functions $\mathrm{lg}, d$ with $a.\mathrm{transfer}(g) = d(\det g)$ (both trivial on the pro-$p$ Iwahori subgroup), and $\gamma \in \mathrm{GL}_N(k_w)$ with $a.\mathrm{transfer}(\gamma) = d(u)$ and $N! \cdot a.\mathrm{transfer}(\gamma) = N!$ in $\mathbb{Z}/m$.

*Proof.* Define $a(h) := l(h_{0,0})$ where $l : k_w^\times \to \mathbb{Z}/m$ sends $\bar{u} \mapsto 1$. Since $\mathrm{SL}_N(k_w)$ is generated by transvections (of order $p$, prime to $q_w - 1$, hence killed by $a.\mathrm{transfer}$), $a.\mathrm{transfer}$ factors through $\det : \mathrm{GL}_N(k_w) \to k_w^\times$. On scalar matrices $u I_N$, $a.\mathrm{transfer}(u I_N) = l(u)^{[\mathrm{GL}_N(k_w) : H]}$; since $[\mathrm{GL}_N(k_w) : H] = \frac{q_w^N - 1}{q_w - 1} \equiv N \pmod{q_w - 1}$ and $d(u^N) = N d(u)$, multiplying by $(N-1)!$ yields $N! \cdot d(u) = N! \in \mathbb{Z}/m$. $\square$

**Lemma F.6 (`one_prime_first_order`, `OnePrime.lean:81`).** Let $\sigma : R \to S$ kill $m$, $\rho : \Gamma \to R^\times$, $N = \sum_{g \in \Gamma} \rho(g)$, $H \le \Gamma$, $a : H \to \mathbb{Z}/m$, $B : (\mathbb{Z}/m \to \mathbb{Z}) \to R$ shifting by $a$ under $H$ ($B(f)\rho(p) = B(f(\cdot - a(p)))$), $\mathcal{A} \le R$ containing $\rho(\Gamma)$ and $\operatorname{im}(B)$ and commuting with $\mathrm{ac}$, $\sum_{p \in H} \rho(p^{-1})\Psi\rho(p) = n$, $\rho(H)$ fixing $B(1)$, $L B(1) = 0$, $L \rho(g) = L$, $|\Gamma|$ regular on $R$, and $k \cdot a.\mathrm{transfer}(\gamma) = k$ in $\mathbb{Z}/m$. Set $T := \sum_{\eta \in \Gamma/H} \rho(\eta.\mathrm{out})$, $U := \sum_{\eta \in \Gamma/H} \rho(\eta.\mathrm{out}^{-1})$, and $v : \mathbb{Z}/m \to \mathbb{Z}$ the minimal-absolute-value lift. Then $F := T \cdot B(-v) \cdot U \in \mathcal{A}$ satisfies:
1. For every $g \in \Gamma$, there exists $Z_g$ with $\sigma(n F (\rho(g) - 1)) = \sigma(N Z_g)$ and $L Z_g = 0$;
2. Whenever $B(f(\cdot - k) - f)\,\mathrm{ac}(t) = \mathrm{weightedSum}(\rho|_H, a, f(\cdot - k) - f)\,\mathrm{ac}(t')$ and $\mathrm{weightedSum}(\rho, a.\mathrm{transfer}, f)\,\mathrm{ac}(t') = (\rho(\gamma) - 1)\mathrm{weightedSum}(\rho, a.\mathrm{transfer}, f)\, r$ for all $f : \mathbb{Z}/m \to \mathbb{Z}$, we have
   \[
   (2k) \cdot \sigma(F)\sigma(\mathrm{ac}(t)) = (2k) \cdot \sigma(N)\sigma(r).
   \]

*Proof.*
1. From $\sum_{p \in H} \rho(p^{-1})\Psi\rho(p) = n$ and $\rho(H)B(1) = B(1)$, we have $N \cdot (\Psi B(1)) = n T B(1)$. Computing $n F (\rho(g) - 1) = n T B(-v) U (\rho(g) - 1)$ via the coset shift $v(x - y) \equiv v(x) - v(y) \pmod m$ yields $Z_g := \Psi B(1) \sum_{\eta \in \Gamma/H} v(a(w(g, \eta))) \rho(\eta.\mathrm{out}^{-1})$, and $L Z_g = 0$ follows from $L \rho(g) = L$, $L B(1) = 0$, and regularity of $|\Gamma|$.
2. Take the quadratic weight $f(x) := -v(x)(v(x) + k)$; then $f(x - k) - f(x) \equiv 2 k v(x) \pmod m$! Multiplying the first weighted-sum identity on the left by $T$ and on the right by $U$ (which commutes with $\mathrm{ac}(t)$ and $\mathrm{ac}(t')$), and using $\sigma(T \cdot \mathrm{weightedSum}(\rho|_H, a, v) \cdot U) = \sigma(\mathrm{weightedSum}(\rho, a.\mathrm{transfer}, v))$ (definition of transfer!), we get $(2k) \sigma(F)\sigma(\mathrm{ac}(t)) = -\sigma(\mathrm{weightedSum}(\rho, a.\mathrm{transfer}, (2k)v)\mathrm{ac}(t'))$. Applying the second identity and $(\rho(\gamma) - 1)\mathrm{weightedSum}(\rho, a.\mathrm{transfer}, (2k)v) \equiv -(2k) N \pmod m$ (since $k \cdot a.\mathrm{transfer}(\gamma) = k$) gives $(2k) \sigma(N)\sigma(r)$. $\square$

**Theorem F.7 (`BaseLevel.exists_tie`, `OnePrimeTie.lean:96`).** Let $Q$ be Taylor–Wiles places of level $\ell^\nu$ off the base level, $e \in \overline{\mathbb{Z}}_\ell[X]$, $t \neq 0$, and $T \in D.\mathrm{heckeAlgebra}(Q.w)$ such that every base-level eigensystem $x$ with $T(x) \neq 0$ satisfies `HasRootString (x.heckePolyAt (Q.w j)) e q_j (a(φ_j))^{-1} t`. Let $\sigma : \mathrm{integralEnd}(Q.w) \to R$ kill $\ell^\nu$, $\rho_j := \mathrm{residueRep}_j$ of $\mathrm{GL}_n(k_{w_j})$, and $N_j := \sum_{g \in \mathrm{GL}_n(k_{w_j})} \rho_j(g)$. Then there exists an integral local operator $F \in D.\mathrm{localOps}(Q, j)$ such that:
1. For every $g \in \mathrm{GL}_n(k_{w_j})$, there exists $Z$ with $\sigma(c \cdot F(\rho_j(g) - 1)) = \sigma(N_j Z)$ and $\mathrm{heckeAction}(T) \cdot (\sum_h \mathrm{residueRep}(h)) \cdot Z = 0$;
2. For every $g \in G_E$, putting $r := \sigma(\mathrm{heckeAction}(\mathrm{traceElem}(X - 1, \tau_j, g)))$, we have $\sigma(N_j) r = 0$ and
   \[
   (2 n!) \cdot \sigma(F) r = (2 n!) \cdot \sigma(N_j) \sigma\bigl(\mathrm{heckeAction}(\mathrm{traceElem}((X - 1)e, \varphi_j, g))\bigr).
   \]

*Proof.* Apply Lemma F.5 at $w_j$ with $m = \ell^\nu \mid q_j - 1$, getting $(H, a, \mathrm{lg}, d, \gamma)$ with $n! \cdot a.\mathrm{transfer}(\gamma) = n!$. Set $p(X) := X e(X) - q_j^{t-1} e(X)$ and $G(X) := p(a(\varphi_j) X)$, and define $B(f)$ as the pro-$p$ Iwahori Hecke operator $G(U_{\varpi, 0})$ (where $U_{\varpi, 0} = \mathrm{heckeCoset}(\mathrm{proIwahori}, \mathrm{diag}(\varpi, 1, \dots, 1))$) composed with $\mathrm{weightedSum}(\rho_j|_H, a, f)$. By `heckeCoset_mem_parahoricEigenspace` (`HeckeOnLineStabiliser.lean:31`), $B(f)$ preserves the parahoric eigenspaces of $H$.
- *Orthogonality $L B(1) = 0$ where $L = \mathrm{heckeAction}(T) \sum_h \mathrm{residueRep}(h)$:* For any base-level eigenform $w$ in an eigensystem $x$ with $T(x) \neq 0$, $x$ satisfies `HasRootString` with polynomial $e$ and length $t$. By the **chain lemma** (`chain_lemma`, following Tadić 1986 / Casselman 1980 / Clozel–Harris–Taylor 2008 §3.4), $w$ is orthogonal to $\operatorname{im}(G(U_{\varpi, 0})) = \operatorname{im}(B(1))$! Hence $L B(1) = 0$.
- *Two weighted-sum identities:* Testing on eigenvectors (`BaseLevel.weightedSum_ext`):
  1. On a vector where $\mathrm{GL}_n(k_{w_j})$ acts through $\psi \circ a.\mathrm{transfer} = \psi \circ d \circ \det$, local-global compatibility for parahoric types (`galRep_of_parahoric_type`) shows that $\tau_j$ acts by the diamond scalar $\psi(d(u))$, giving the second weighted-sum identity $\mathrm{weightedSum}(\rho_j, a.\mathrm{transfer}, f) \cdot r = (\rho_j(\gamma) - 1)\mathrm{weightedSum}(\rho_j, a.\mathrm{transfer}, f) \cdot P_g$ (and for $f = 1$, $\sigma(N_j) r = 0$).
  2. On a vector where $H$ acts by $\psi \circ a$, `hecke_eq_frob_on_parahoricEigenspace` identifies $G(U_{\varpi, 0})$ with $G(N_x(\varphi_j))$, yielding the first weighted-sum identity with $k = n!$!
- Applying Lemma F.6 (`one_prime_first_order`) with $k = n!$ (and Higman operator $\Psi$ with $n = c$) yields $F \in D.\mathrm{localOps}(Q, j)$ with both conclusions, noting $p(X) \equiv (X - 1)e(X) \pmod{\ell^\nu}$ since $q_j \equiv 1 \pmod{\ell^\nu}$. $\square$

---

### F4. Extracting the Multilinear Coefficient (`BaseLevel.exists_diagOp_mem_ellIntegralForms`, `OnePrimeTie.lean:190`)

**Theorem F.8 (`BaseLevel.exists_diagOp_mem_ellIntegralForms`).** Given $b : B.\mathrm{Eigensystem}(Q.w) \to \overline{\mathbb{Q}}_\ell$, $p \in \overline{\mathbb{Z}}_\ell[X]$, $\mathcal{X}$, $\pi \in \mathcal{X}$, $e_j \in \overline{\mathbb{Z}}_\ell[X]$, $t \neq 0$, such that:
1. Every base-level eigensystem $x$ with $p(b(x)) \neq 0$ and congruent to $\pi$ mod $\mathfrak{m}$ satisfies `HasRootString` with $e_j$ at every $Q.w_j$;
2. $(2 n!) \cdot (p(0) c^2)^{|J| + 1} \mid \ell^\nu$;
3. For the trace ideal $\mathcal{J}$ of $Q.w$ in $S = \operatorname{im}(\overline{\mathbb{Z}}_\ell[X_J] \otimes D.\mathrm{heckeAlgebra}(Q.w))$, there exists a Ribet element `IsRibetElement 𝒥 b π d` with $v_\ell(m d) \le \gamma$.

Then there exists a diagonal Hecke eigenvalue function $s$ with $v_\ell(m \cdot s(\pi)) \le \gamma$ such that for every base-level form $l$ with $d \cdot l \in \mathrm{ellIntegralForms}$ and every base-level form $y$ supported on $\mathcal{X}$ that agrees with $l$ wherever $p(b(x)) \neq 0$, we have
\[
d \cdot c \cdot \mathrm{diagOp}(s)(y) \in \mathrm{ellIntegralForms}.
\]

*Proof.* From `IsRibetElement 𝒥 b π d`, we obtain $b \in D.\mathrm{heckeAlgebra}(Q.w)$ and $f \in D.\mathrm{heckeAlgebra}(Q.w)[X_J]$ with $b \cdot f \in \mathcal{J}$, $b|_{\mathcal{X}} = 0$, $f_e|_{\mathcal{X}} = 0$ for all $e < \mathbf{1}_J$, and $f_{\mathbf{1}_J}(\pi) = d$. Set $k := |J| + 1$. For each eigensystem $x$ not congruent to $\pi$ mod $\mathfrak{m}$, pick $u_x \in D.\mathrm{heckeAlgebra}(Q.w)$ with $u_x(x) = 0$ and $\|u_x(\pi)\|_\ell \ge 1$; put $A := \prod_x u_x$, $T := A \cdot p(b)$, and $P := c^2 T$. Since $P^k \equiv (p(0) c^2)^k A^k \pmod{b}$, write $P^k - (p(0) c^2)^k A^k = v \cdot b$. Take $s := A^k f_{\mathbf{1}_J}$; since $\|A(\pi)\|_\ell \ge 1$, $v_\ell(m s(\pi)) \le v_\ell(m d) \le \gamma$.

To prove $d \cdot c \cdot \mathrm{diagOp}(s)(y) \in \mathrm{ellIntegralForms}$, form the $\overline{\mathbb{Z}}_\ell$-module $B_l := \mathrm{integralEnd}(Q.w) / \{V : \ell^\nu V(l) = 0\}$ with representation $\sigma$ (killed by $\ell^\nu$) and distinguished element $z = \Psi \bmod \ell^\nu$ (where $\Psi$ is the Higman operator satisfying $(\sum_g \mathrm{residueRep}(g)) \Psi(l) = c \cdot l$). For each $j \in J$, Theorem F.7 supplies $F_j \in D.\mathrm{localOps}(Q, j)$ with $\sigma(c F_j(\rho_j(g) - 1)) = \sigma(M_j Z_{j, g})$ ($M_j = \sum_g \rho_j(g)$). Because the local operators at distinct places $w_j$ commute, define for each multi-index $e : J \to \mathbb{N}$:
\[
\Theta_e := \prod_{j \in J} \Phi_j(e_j), \qquad \Phi_j(0) := \sigma(F_j), \quad \Phi_j(1) := \sigma(M_j), \quad \Phi_j(\ge 2) := 0.
\]
Then $\Theta_{\mathbf{1}_J} = \sum_g \sigma(\mathrm{residueRep}(g))$, and the linear map $L(\sum_e X^e s_e) := \sum_{e \le \mathbf{1}_J} \Theta_e \sigma(\mathrm{heckeAction}(s_e))$ satisfies $(2 n!) \cdot L(\mathcal{J}) = 0$ by Theorem F.7(2)! In particular, $(2 n!) \cdot L(v b f) = 0$.

Now prove by induction on $m$ (`F2`, "lifts do not move"): if $k \le \deg(e) + m$ and $\Theta_{\mathbf{1}_J} \sigma(\mathrm{heckeAction}(T))(z') = 0$, then $\sigma(\mathrm{heckeAction}(P^m)) \Theta_e(z') = 0$ (each step uses $c F_j(\rho_j(g) - 1) = M_j Z_{j, g}$ to raise $\deg(e)$ by $1$ until $\deg(e) > |J|$, where $\Theta_e = 0$). Since $f_e|_{\mathcal{X}} = 0$ for every $e < \mathbf{1}_J$, we have $\mathrm{heckeAction}(f_e)(y) = 0$, so `F2` kills $P^k \Theta_e \sigma(\mathrm{heckeAction}(f_e))(z)$ for every $e < \mathbf{1}_J$!

Writing $\ell^\nu = w \cdot (2 n!) \cdot (p(0) c^2)^k$ and applying $w \cdot (2 n!) L(v b f) = 0$ to $z$ cancels all $e < \mathbf{1}_J$ terms and leaves
\[
\sigma\bigl(\mathrm{heckeAction}(w (2 n!) (p(0) c^2)^k A^k f_{\mathbf{1}_J})\bigr)\bigl(\Theta_{\mathbf{1}_J} z\bigr) = 0 \quad\text{in } B_l,
\]
i.e., there exists $V \in \mathrm{integralEnd}(Q.w)$ with $\ell^\nu V(l) = c \cdot \ell^\nu \mathrm{heckeAction}(A^k f_{\mathbf{1}_J})(y)$. Cancelling $\ell^\nu \neq 0$ gives $c \cdot \mathrm{diagOp}(s)(y) = V(l)$, so $d \cdot c \cdot \mathrm{diagOp}(s)(y) = V(d \cdot l) \in \mathrm{ellIntegralForms}$. $\square$

---

### F5–F6. Eliminating Impostors and Projection Denominator Bound (`denominatorLe_rowBudget`, `DenominatorBound.lean:47`)

**Theorem F.9 (`denominatorLe_rowBudget` — conditional only on GAP-9 `block_defect_le_at_place`).** Let $\vartheta \in D.\mathrm{Twist}$ satisfy `IsAuxTwist (badPlaces D ℓ) ϑ.Q ϑ.invAvatar (crudeUnit ℓ D)`, and let $Z$ be a subspace of `O.FormV` spanned by lifts $y \in A$ each lying in $\operatorname{im}(\mathrm{tupleProj}\,O\,c) \le \operatorname{im}(O.\mathrm{groupAlgAction}\,E)$ for an apt label `IsApt O c ϑ` and having a row $R$ with `SelmerLengthLe ϑ.invAvatar R ϑ.Q M γ s`, where $M := \lfloor D.r \cdot \mathrm{rowBudget}(D, \ell) \rfloor + 1$. Then
\[
\mathrm{DenominatorLe}\bigl(\iota_\ell,\, O,\, E,\, Z,\, \mathrm{rowBudget}(D, \ell) \log \ell\bigr).
\]

*Proof.* By `norm_gram_det_le_of_operators` (`DeterminantBound.lean:111`), to bound $\|\iota_\ell(\det(\langle y_a, \operatorname{pr}_Z(y'_b) \rangle))\|_\ell \le \exp(d \cdot r \cdot \mathrm{rowBudget}(D, \ell) \log \ell)$, it suffices to construct, for each nonzero $v_0 \in A$ (with apt label $c$ and isotypic component $x_0 \in \mathcal{X}$), a linear operator $G$ acting as a scalar $l_v$ on each $v \in A$ such that:
1. $v_\ell(M_k^3 l_{v_0}) \le r \cdot \mathrm{rowBudget}(D, \ell)$;
2. For every $a, b$ and $w \in Z$ with $w.\mathrm{toSmoothForm} = G(\operatorname{pr}_Z(y'_b))$, $\|M_k^3 \iota_\ell(\langle y_a, w \rangle)\|_\ell \le 1$.

We construct $G$ in four steps:
1. *Base level and generic normalizer:* Proposition F.4 gives a base level $B$ (with $c_{\mathrm{base}} = M_k$) containing $\operatorname{im}(\mathrm{tupleProj}\,O\,c)$, and Lemma D.3 (`exists_cycChar_pow_sub_one_dvd`) gives $(h, g_1)$ with $h \le v_\ell(M_k)$. Let $s_{\mathrm{weak}} := \{x \in B.\mathrm{Eigensystem}(![]) : \forall g, \det(I - N_x(g)) = 0\}$ be the set of weak lifts. For every non-weak-lift $x \notin s_{\mathrm{weak}}$, some $g$ has $\det(I - N_x(g)) \neq 0$; by polynomial avoidance over the finite set $s_{\mathrm{weak}}^c$, there exists a single $\theta : G_E \to_{\mathrm{fin}} \mathbb{N}$ such that $\beta(x) := \det(\mathrm{linearCombination}(N_x - I, \mathrm{ribetNormaliser}(\gamma_0, g_1^{-1}, y_0, \ell^{M + D.h_2 h}, \theta))) \neq 0$ for **all** $x \notin s_{\mathrm{weak}}$! Because $s_{\mathrm{weak}}^c$ is finite, there exists a polynomial $p \in \overline{\mathbb{Z}}_\ell[X]$ with $p(0) \neq 0$ and $p(\beta(x)) = 0$ for all $x \notin s_{\mathrm{weak}}$ (so $p(\beta(x)) \neq 0 \implies x \in s_{\mathrm{weak}}$!).
2. *Triangular primes avoiding eigenvalue $1$:* Apply Theorem D.5 (`exists_isPrimeTriangle`) with $y = D.h_2$ and $W$ requiring: (a) off-level and away from `badPlaces`; (b) the weak-lift Hecke-string conclusion of Proposition F.3(2) for all weak lifts $x \in s_{\mathrm{weak}}$ congruent to $x_0$ mod $\mathfrak{m}$; and (c) $\|\det(I - \psi(\varphi) R_{x_0}(\varphi))\|_\ell \ge 1$ (supplied by Lemma F.2 using `IsRow.exists_scalar_inertia`!). Choose $\nu$ large enough that $(2 n!)(p(0) M_k^2)^{|J| + 1} \mid \ell^\nu$, obtaining Taylor–Wiles places $Q$ of level $\ell^\nu$.
3. *Ribet element and integral diagonal operator:* Applying Theorem E.7 (`ribet_columns`) inside Theorem F.8 (`BaseLevel.exists_diagOp_mem_ellIntegralForms`) produces a diagonal Hecke operator $s$ with $v_\ell(M_k^3 s(x_0)) \le r \cdot \mathrm{rowBudget}(D, \ell)$ such that $M_k \cdot M_k \cdot \mathrm{diagOp}(s)(y)$ is integral whenever $l$ is base-level with $M_k l$ integral, $y$ is supported on $\mathcal{X}$, and $l, y$ agree on all $x$ with $p(\beta(x)) \neq 0$.
4. *Eliminating weak-lift impostors via tested comparison forms:* Take $l := \mathrm{tupleProj}(O, c)(y'_b)$ (so $M_k l \in \mathrm{ellIntegralForms}$ by Proposition F.4(2)) and $y := \mathrm{tupleProj}(O, c)(\operatorname{pr}_Z(y'_b))$ (supported on $\mathcal{X}$). Why do $l$ and $y$ agree on every $x$ with $p(\beta(x)) \neq 0$?
   - Any $x$ with $p(\beta(x)) \neq 0$ lies in $s_{\mathrm{weak}}$ (a weak lift!).
   - By Proposition F.3(1), at a split place $w$ off the level, every weak lift is killed by the Hecke polynomial operator $O.\mathrm{heckePolyOnForms}(w, O.\mathrm{testValue}(w))$.
   - Because $y'_b$ is **tested** (`O.IsTested E Z^⊥ (y'_b)`), $y'_b - \operatorname{pr}_Z(y'_b) \in Z^\perp$ is orthogonal to $\operatorname{im}(O.\mathrm{groupAlgAction}\,E) \cap \ker(O.\mathrm{heckePolyOnForms}(w, O.\mathrm{testValue}(w))) \cap Z^\perp$.
   - Since $\mathrm{tupleProj}(O, c)$ is self-adjoint and its range is contained in $\operatorname{im}(O.\mathrm{groupAlgAction}\,E)$, $l - y = \mathrm{tupleProj}(O, c)(y'_b - \operatorname{pr}_Z(y'_b))$ lies in $\operatorname{im}(\mathrm{tupleProj}\,O\,c) \cap Z^\perp$ and is orthogonal to all weak lifts in $\operatorname{im}(\mathrm{tupleProj}\,O\,c) \cap Z^\perp$, hence its projection onto every weak-lift isotypic component $x \in s_{\mathrm{weak}}$ is **zero**!
   - Thus $M_k^2 \cdot w.\mathrm{toSmoothForm} \in \mathrm{ellIntegralForms}$ (for $w = \mathrm{diagOp}(s)(\operatorname{pr}_Z(y'_b))$), and pairing with the integral form $y_a$ (which picks up one more factor of $M_k$ from `card_classAut_dvd_chosenGroupOrder`) yields $\|M_k^3 \iota_\ell(\langle y_a, w \rangle)\|_\ell \le 1$.

Applying `norm_gram_det_le_of_operators` completes the proof. $\square$

---

## G. Module G — Global Arithmetic Budgets (`FitTwistsExist.lean:38–54`)

**Proposition G.1 (Unconditional Prime-Sum Budgets).** Independently of GAP-9, for every finite set $T$ of rational primes:
\[
\sum_{\ell \in T} \mathrm{rowBudget}(D, \ell) \log \ell \le D.B_0
\qquad\text{and}\qquad
\sum_{\ell \in T} 9 \, \mathrm{crudeUnit}(\ell, D) \log \ell \le D.x^{999}.
\]

*Proof.* First observe two elementary bounds valid for any finite set $T$ of primes:
1. For any positive integer $a$, $\sum_{\ell \in T} v_\ell(a) \log \ell \le \sum_{\ell \text{ prime}} v_\ell(a) \log \ell = \log a = \log^+ a$.
2. Using $\log \ell \le \ell$ for all $\ell \ge 1$ and the geometric series $\sum_{n=0}^\infty n \cdot 2^{-n} = 2$:
   \[
   \sum_{\ell \in T} 2^{-\ell} \log \ell \le \sum_{\ell \in T} \ell \cdot 2^{-\ell} \le \sum_{n=0}^\infty n \cdot 2^{-n} = 2.
   \]

Now expand the two sums using the exact source definitions:
- **Crude-unit sum:** Since $\mathrm{crudeUnit}(\ell, D) = v_\ell(M_k) + 2^{-\ell}$,
  \[
  \sum_{\ell \in T} 9 \, \mathrm{crudeUnit}(\ell, D) \log \ell \le 9(\log M_k + 2) \le D.x^{999}
  \]
  by the datum hierarchy (`D.le_of_hasLogBound`).
- **Row-budget sum:** Recall $\mathrm{rowBudget}(D, \ell) = D.h_2^{27}\bigl(v_\ell(M_k) + 2^{-\ell} + v_\ell(X)\bigr) + 4 D.f \cdot 10^6 \frac{D.m}{D.k}\bigl(D.b_1 v_\ell(g_0 g_1) + \mathrm{lambdaLoss}(D.h_2, D.b_1, \ell)\bigr)$. We split into two halves, each bounded by $D.B_0 / 2$ via `D.le_of_hasLogBound`:
  1. *First half (group order + geometric tail + odd Sha):* By Theorem D.2, $X \le 2^{4(N_{\mathrm{cyc}} + D.t + 3)^{27}} h_E$, and by Minkowski's bound `classNumber_le`, $h_E$ is bounded explicitly in terms of $|\mathrm{disc}(E)| = \mathrm{rootDiscr}(E)^{2 D.f}$. Hence
     \[
     D.h_2^{27}\sum_{\ell \in T} \bigl(v_\ell(M_k) + 2^{-\ell} + v_\ell(X)\bigr)\log \ell
     \le D.h_2^{27}\Bigl(\log M_k + 2 + 4(N_{\mathrm{cyc}} + D.t + 3)^{27}\log 2 + \log h_E\Bigr)
     \le \frac{D.B_0}{2}.
     \]
  2. *Second half (level prime + `lambdaLoss`):* By definition, $\mathrm{lambdaLoss}(D.h_2, D.b_1, \ell) = v_\ell\bigl((2 D.b_1)! \cdot (\prod_{k \in (D.b_1 - 30 D.h_2^3,\, D.b_1 + 30 D.h_2^3]} k)^{D.h_2^3}\bigr)$. Bounding the product of at most $60 D.h_2^3$ integers by $(D.b_1 + 30 D.h_2^3)^{60 D.h_2^3}$ gives
     \[
     4 D.f \cdot 10^6 \frac{D.m}{D.k} \sum_{\ell \in T} \bigl(D.b_1 v_\ell(g_0 g_1) + \mathrm{lambdaLoss}(D.h_2, D.b_1, \ell)\bigr)\log \ell
     \le 4 \cdot 10^6 D.f \frac{D.m}{D.k}\Bigl(D.b_1 \log(g_0 g_1) + \log((2 D.b_1)!) + 60 D.h_2^6 \log(D.b_1 + 30 D.h_2^3)\Bigr)
     \le \frac{D.B_0}{2}.
     \]
  Adding the two halves yields $\sum_{\ell \in T} \mathrm{rowBudget}(D, \ell)\log \ell \le D.B_0$. $\square$

---

## H. Module H — Parent Proof of Fit-Family Existence (`Data.exists_isFitFamily`, `FitTwistsExist.lean:24`)

**Theorem H.1 (`Data.exists_isFitFamily` — conditional only on GAP-9 `block_defect_le_at_place`).** For every admissible datum $D : \mathrm{Data}\,P$, there exists a family $\theta : \mathcal{P} \to D.\mathrm{MFoldTwist}$ satisfying `Data.IsFitFamily θ`.

*Proof.* Fix any $\kappa = (\ell, \iota_\ell) \in \mathcal{P}$. Assemble the finite set of all required twist-free row representations at $\kappa$ using GAP-7:
1. *High-rank rows:* For each lift index $j \in \{1, \dots, D.m\}$ and each good eigensystem $q$ appearing in `D.goodForms (D.spaceW j)` (finitely many by `Data.finite_eigenPart`), GAP-7 (`exists_hasRow_auxPair`) constructs a single twist-free row $R_{j, q}$ (of rank $D.r$) satisfying `HasRow (D.auxPair ϑ j) q R_{j,q}` for every twist $\vartheta$.
2. *Rank-one rows:* For each pair $(p, j)$ satisfying `p.IsRankOne j` (finitely many), GAP-7 (`exists_row_for_all_twists` applied to the trivial rank-one representation) constructs a twist-free rank-one row $R'_{p, j}$ satisfying `HasRow` for the rank-one `LValueData` auxiliary pair.

Apply Theorem C.13 (`exists_mFoldTwist_selmerLengthLe`) to this finite union of rows at modulus $M := \lfloor D.r \cdot \mathrm{rowBudget}(D, \ell) \rfloor + 1$, obtaining a **single** $m$-fold twist $\theta(\kappa) \in D.\mathrm{MFoldTwist}$ whose first $D.m$ powers $\vartheta_j := \theta(\kappa).\mathrm{powTwist}(j)$ simultaneously satisfy:
- `IsAuxTwist (badPlaces D ℓ) ϑ_j.Q ϑ_j.invAvatar (crudeUnit ℓ D)`;
- `SelmerLengthLe ϑ_j.invAvatar R ϑ_j.Q M γ y` for every row $R$ in the finite family (both $R_{j, q}$ and $R'_{p, j}$);
- $\|\iota_\ell(p.\mathrm{ratio}(\vartheta_j, s)^{-1})\|_\ell \le \exp(9 \mathrm{crudeUnit}(\ell, D) \log \ell)$ for every ramified pair $p$ and sign $s$.

We verify all three clauses of `Data.IsFitFamily θ`:
1. *Coprimality:* By Lemma A.1 (`coprime_q_of_isAuxiliary`) applied to $\vartheta_1$, $\gcd(\ell, N(\theta(\kappa).Q)) = 1$.
2. *Denominator bounds:* Set $\gamma(\ell) := \mathrm{rowBudget}(D, \ell) \log \ell$. By Proposition G.1, $\sum_{\ell \in T} \gamma(\ell) \le D.B_0$ for every finite set $T$ of primes. For each $1 \le j \le D.m$ and $\kappa = (\ell, \iota_\ell)$:
   - *Good-lift space $\operatorname{im}(\mathrm{goodLift}(\vartheta_j, j))$:* Every good form on $W_j$ decomposes into finitely many simultaneous Hecke eigenspaces $q$ that are nonzero on `goodForms (spaceW m)` by the validated inner-form trace transfer (`Data.goodForms_inf_eigenPart_eq_bot`, established unconditionally in `research/trace_transfer/good_form_trace_transfer.md` via Harris–Labesse 2004, bypassing `LabelRigidity.lean`). Applying Theorem F.9 (`denominatorLe_rowBudget`) with the rows $R_{j, q}$ gives `DenominatorLe ι_ℓ _ D.e₀ (D.goodLift ϑ_j j).range (γ ℓ)`.
   - *Rank-one lines $\mathbb{C}\Xi_p$ ($p.\mathrm{IsRankOne}\,j$):* Applying Theorem F.9 with the rank-one row $R'_{p, j}$ gives `DenominatorLe ι_ℓ _ (tupleIdem _ (X - 1)) (ℂ ∙ trivialLift) (γ ℓ)`.
3. *Height bound for ramified pairs:* By Proposition G.1, $\sum_{\ell \in T} 9 \mathrm{crudeUnit}(\ell, D) \log \ell \le D.x^{999}$, which combines with the pointwise bound $\|\iota_\ell(p.\mathrm{ratio}(\vartheta_j, s)^{-1})\|_\ell \le \exp(9 \mathrm{crudeUnit}(\ell, D) \log \ell)$ to establish `HeightLe (D.x ^ 999) (fun ι ↦ (p.ratio ((θ ι).powTwist j) s)⁻¹)`. $\square$

---

## I. Explicit Interface with GAP-9 (Isolated Crystalline-Defect Dependencies)

Every step of Modules A–H is now completely reconstructed **except** for one cleanly isolated local $p$-adic Hodge-theoretic input invoked in Proposition E.6 (`sum_blockLoss_le`):

### Exact Unresolved Target: `block_defect_le_at_place` (`New/Selmer/OnePlaceDefect.lean:15`)

Let $v \mid \ell$ be a place of $E$ with local completion group $j : \Gamma \hookrightarrow G_{\mathbb{Q}_\ell}$ (`IsCompletionGroup e j`), and let `IsRowType D r t J` hold. For all sufficiently large $O : \mathrm{CoeffRing}\,\ell$, given lattices $L_c$ ($c \in \mathrm{Option}(\mathrm{Fin}\,t)$, with $L_{\mathrm{none}}$ of rank $r$ and jumps $J$, and $L_{\mathrm{some}\,e}$ of rank $1$ and jump $\{e\}$) and a class `Lift.InClass F K U` where:
- Either $\ell = D.g(n)$ (tame case, $w \mid g_0 g_1$) and `Lift.IsTameType ℓ D.r ((D.r + D.t) * D.r) (K s)` holds for all inertial $s$,
- Or $F = \top, K = \bot$ (crystalline case, $w \nmid g_0 g_1$),
and $U(g)$ is contained in the union of the jumps of the $L_i$, prove that for every $c \in \mathrm{Option}(\mathrm{Fin}\,t)$ with $L_c \in \mathrm{InClass}\,F\,K\,U$:
\[
\operatorname{normLength}_O\Bigl(\operatorname{relLength}_O\bigl(Z_f(L_c^\vee(1)),\; \mathrm{cupOrthogonal}(\mathrm{InClass}\,F\,K\,U,\, L_c^\vee(1))\bigr)\Bigr)
\le [G_{\mathbb{Q}_\ell} : j(\Gamma)] \cdot \operatorname{rk}_O(L_c) \cdot \frac{\operatorname{loss}(D, \ell)}{a_c},
\]
where $a_{\mathrm{none}} = 1$ and $a_{\mathrm{some}\,e} = D.t$.

Inside `OnePlaceDefect.lean` and `CrystallineBound.lean`, this target reduces to four Breuil–Kisin / Kummer-chart theorems in `New/Lift/ExponentTheorems.lean` and `New/Lift/SparseThickLetters.lean` (all belonging to **GAP-9**):
1. **`tame_types_exponent`** (`ExponentTheorems.lean`): Tame ramification case ($\ell = D.g(n)$), cup-killing exponent $3 r^2 (N + 1)^2 + 150(\eta + W + 1)$ independent of ramification index $e$.
2. **`scaledCupBounds_sparse_thick`** (`SparseThickLetters.lean`): Small-prime crystalline case ($\ell \le Q$, possibly ramified), using the Behrend two-hit sparsity condition `not_thick_of_short_arc`.
3. **`scaledCupBounds_two_sizes`** (`SparseThickLetters.lean`): Large-prime crystalline case ($\ell > Q$, unramified, $\ell \ge 7$) with large $\lambda = \mathrm{lambdaLoss}(D.h_2, D.b_1, \ell) \ge D.h_2^3$.
4. **`KummerChart.few_low_jumps`** (`ExponentTheorems.lean`): Large-prime crystalline case ($\ell > Q$, $\lambda < D.h_2^3$, so $\ell > 9 G$ divides no integer near $b_1$), bounding the defect by $11 f(\mu(a+1) + \operatorname{rk}(L)(W+1))$ (or $0$ when there are no small negative weights).

Discharging `block_defect_le_at_place` in GAP-9 will immediately close `sum_blockLoss_le`, `ribet_columns`, `denominatorLe_rowBudget`, `Data.exists_isFitFamily`, and thereby **Theorem C** unconditionally.
