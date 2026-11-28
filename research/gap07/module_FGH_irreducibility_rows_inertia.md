# GAP-7 Modules F, G, H — Tame Inertia, Residual Irreducibility, Twist-Free Rows, and Auxiliary-Prime Quadratic Inertia

**Frozen Source Baseline:** `grh-lean/grh-compact/` at commit `72fead102f663d5c7a407964a13dc0cf9d977207`  
**Target Declarations:**
- `norm_pow_sub_pow_eq_one`, `exists_inertia_eigenvalues`, `IsLabelledColumn.isRow`, `normalisedRep_quadratic_on_inertia` (`New/Selmer/LabelledColumns.lean`)
- `IsLatticeIn.span_eq_top_of_tame_pair` (`Lib/General/Groups/ResidualIrreducibility.lean`)
- `frobenius_conj_pow_injOn` (`Lib/LocalGL/Green/LabelIdempotents.lean`)
- `exists_row_for_all_twists`, `exists_hasRow_auxPair` (`New/Selmer/RowsExist.lean`)
- `isRowType_auxPair` (`New/Rows/Separation.lean:35`)
- Rank-one rows in `exists_isFitFamily` (`New/Selmer/FitTwistsExist.lean:25-32`)

---

## 1. Module F — Tame Inertia and Residual Irreducibility

### F1. Unit Separation of Tame Roots (`norm_pow_sub_pow_eq_one`)

**Lemma F.1 (`LabelledColumns.lean:25-32`).**  
*Let $\zeta \in \overline{\mathbb{Q}}_\ell$ be a root of unity, and let $a, b \in \mathbb{N}$ satisfy $(\zeta^a)^{\ell^u} \neq (\zeta^b)^{\ell^u}$ for all $u \in \mathbb{N}$. Then $|\zeta^a - \zeta^b|_\ell = 1$.*

*Proof.* Factor the finite order of $\zeta$ as $\operatorname{ord}(\zeta) = \ell^u k$ with $\ell \nmid k$. Since $\zeta \in \mathcal{O}_{\overline{\mathbb{Q}}_\ell}^\times$, we have $|\zeta^a - \zeta^b|_\ell \le 1$. On the other hand, let $x = (\zeta^a)^{\ell^u}$ and $y = (\zeta^b)^{\ell^u}$. By hypothesis $x \neq y$, and both $x, y$ are $k$-th roots of unity: $x^k = (\zeta^{\ell^u k})^a = 1 = y^k$. Since $x \neq y$ are distinct $k$-th roots of unity, $\prod_{j=1}^{k-1}(1 - \xi_k^j) = k$ implies $|k|_\ell \le |x - y|_\ell$ (`norm_natCast_le_norm_sub_of_pow_eq_one`, `LevelPlacesChosen.lean:44`). Because $\ell \nmid k$, $|k|_\ell = 1$. Finally, $\zeta^a - \zeta^b$ divides $(\zeta^a)^{\ell^u} - (\zeta^b)^{\ell^u} = x - y$ in $\mathcal{O}_{\overline{\mathbb{Q}}_\ell}$, so
$$1 = |k|_\ell \le |x - y|_\ell \le |\zeta^a - \zeta^b|_\ell \le 1. \qquad \square$$

### F2. Uniform Inertia Eigenvalues (`exists_inertia_eigenvalues`)

**Proposition F.2 (`LabelledColumns.lean:40-62`).**  
*Assume `IsApt O c ϑ`, let $v$ be a finite place of $D.E$ above $g_l$ ($l \in \{0, 1\}$), let $A \mid v$, and let $t \in \mathbb{N}$. Then there exists $\gamma \in I_A$ (equal to `hA.tameGenerator` whenever $D.\mathrm{IsChosen}\,v$) such that for every $s \in I_A$, there exists a multiset $\mu$ of elements of $\overline{\mathbb{Q}}_\ell$ of cardinality $|r| + t$ satisfying:*
1. *For every $y \in \mu$: (i) if $t = 0$ and $s = \gamma$, then $y \neq 1$; (ii) $y^{g_l^{|r|!} - 1} = 1$; (iii) there exists $d \in [1, D.r]$ with $y^{g_l^d - 1} = 1$.*
2. *For **every** `IsLabelledColumn` $R$ (of any rank $m$, jump multiset $J$, level $S$) with labels `twistedLabel O c · * (X - 1)^t`, the polynomial $P_\mu(X) = \prod_{y \in \mu} (X - y)$ satisfies both*
   $$\mathrm{PolyKillsAt}\; R\; A\; s\; P_\mu \qquad \text{and} \qquad \mathrm{PolyKillsAt}\; R\; (\mathrm{conjPlace}\,A)\; (\mathrm{conjGal}\,s^{-1})\; P_\mu.$$

*Proof.* By conjugate-place symmetry (replacing $(v, A, s)$ with $(\bar{v}, \mathrm{conjPlace}(A), \mathrm{conjGal}(s^{-1}))$ when $v$ is not chosen), assume $D.\mathrm{IsChosen}\,v$, so $v = O.\mathrm{chosenPlace}(i)$ and $q_v = g_l$. Take $\gamma = hA.\mathrm{tameGenerator}$. For any $s \in I_A$, `exists_isTameExponent` yields $a \in \mathbb{N}$ with `IsTameExponent v A T (|r|!) s a` and $\gcd(a, g_l^{|r|!} - 1) = 1$ when $s = \gamma$. Let $L_i(X) = \mathrm{twistedLabel}\,O\,c\,i \cdot (X - 1)^t \in k_v[X]$ (which has degree $|r| + t$ since `twistedLabel O c i` is a label of degree $|r|$), and define the multiset
$$\mu := \bigl\{\, \iota_\ell\bigl((T^a)(x)\bigr) \;\big|\; x \in \operatorname{roots}_{\overline{k}_v}(L_i) \,\bigr\}$$
with multiplicities. Note that $\mu$ depends **only** on $(O, c, t, A, s)$ and **not** on $R$!
- For any root $x$ of `twistedLabel O c i`, `IsLabel.root_pow_eq_one` gives $x^{g_l^{|r|!} - 1} = 1$ and $\exists d \in [1, |r|] \subseteq [1, D.r]$ with $x^{g_l^d - 1} = 1$; applying $\iota_\ell \circ T^a$ preserves both identities. When $t = 0$ and $s = \gamma$, $\gcd(a, g_l^{|r|!} - 1) = 1$, so $(T^a)(x) = 1 \implies x^a = 1 \implies x = 1$, contradicting `IsApt.isLabel_twistedLabel` ($1$ is not a root of `twistedLabel O c i`). For the $t$ roots $x = 1$ of $(X - 1)^t$, $y = 1$ satisfies $1^{g_l^1 - 1} = 1$ with $d = 1 \in [1, D.r]$.
- For **any** `IsLabelledColumn` $R$ with labels $L_i$, the `labelled` clause directly gives `PolyKillsAt R A s P_μ`, and `local_clauses_of_conjPlace` (Proposition E.2) gives `PolyKillsAt R (conjPlace A) (conjGal s⁻¹) P_μ`. $\square$

### F3. Residual Irreducibility and Matrix-Algebra Spanning (`IsLabelledColumn.isRow`)

First we record the two compact algebraic lemmas powering residual irreducibility:

**Lemma F.3 (`frobenius_conj_pow_injOn`, `LabelIdempotents.lean:26-35`).**  
*Let $q = |k| \equiv 1 \pmod 9$, $r = 3^{e+1}$, $\xi \in \overline{k}^\times$ a primitive $(q^r - 1)$-th root of unity, and $\ell$ any prime. Then for every $a \in \mathbb{N}$, the $r$ elements $\{(\xi^{\ell^a})^{q^j} : 0 \le j < r\}$ are pairwise distinct.*

*Proof.* The minimal period of $\xi^{\ell^a}$ under the $q$-th power Frobenius map $z \mapsto z^q$ divides $r = 3^{e+1}$, so if it is strictly less than $r$ then it divides $r/3 = 3^e$, meaning $(\xi^{\ell^a})^{q^{3^e} - 1} = 1$. Since $\operatorname{ord}(\xi) = q^{3^{e+1}} - 1$, this forces
$$\frac{q^{3^{e+1}} - 1}{q^{3^e} - 1} = q^{2 \cdot 3^e} + q^{3^e} + 1 \;\Big|\; \ell^a.$$
Write $q^{3^e} = 1 + 9s$ (possible since $9 \mid (q - 1) \mid (q^{3^e} - 1)$). Then
$$q^{2 \cdot 3^e} + q^{3^e} + 1 = (1 + 9s)^2 + (1 + 9s) + 1 = 3\bigl(27s^2 + 9s + 1\bigr).$$
This integer is divisible by $3$ but NOT by $9$, and is strictly greater than $3$ (since $q \ge 10 \implies s \ge 1$). Hence it cannot divide any prime power $\ell^a$ (for $\ell \neq 3$ it is divisible by $3$; for $\ell = 3$ it has a prime factor $\neq 3$). Contradiction! $\square$

**Lemma F.4 (`IsLatticeIn.span_eq_top_of_tame_pair`, `ResidualIrreducibility.lean:13-41`).**  
*Let $u : G \to M_n(\mathcal{O})$ be an $\mathcal{O}$-lattice in $R : G \to \operatorname{GL}_n(\overline{\mathbb{Q}}_\ell)$ for a finite-extension DVR $\mathcal{O} \subset \mathcal{O}_{\overline{\mathbb{Q}}_\ell}$. Suppose $\gamma, \varphi \in G$, $q \in \mathbb{N}$, and $\zeta \in \mathcal{O}$ satisfy:*
1. *$R(\gamma^q) = R(\varphi^{-1} \gamma \varphi)$ and $R(\gamma^{q^n}) = R(\gamma)$;*
2. *$\zeta$ is a root of $\operatorname{charpoly}(R(\gamma))$ and $|\zeta^{q^i} - \zeta^{q^j}|_\ell = 1$ for all $0 \le i < j < n$.*

*Then $\operatorname{span}_{\mathcal{O}}(u(G)) = M_n(\mathcal{O})$, and there exists $\alpha \in \mathcal{O}$ such that $u(\varphi^{-n}) = \alpha I_n$.*

*Proof.* Let $\tau : G \to \operatorname{End}_k(k^n)$ be the reduction of $u$ modulo the maximal ideal $\mathfrak{m}_{\mathcal{O}}$ ($k = \mathcal{O}/\mathfrak{m}_{\mathcal{O}}$). Since $\bar{\zeta}$ is a root of $\operatorname{charpoly}(\tau(\gamma))$, pick a nonzero eigenvector $v \in k^n$ with $\tau(\gamma) v = \bar{\zeta} v$. From $R(\gamma \varphi^j) = R(\varphi^j \gamma^{q^j})$ (by induction on $j$ from (1)), we get
$$\tau(\gamma) \bigl(\tau(\varphi)^j v\bigr) = \tau(\varphi)^j \tau(\gamma^{q^j}) v = \bar{\zeta}^{q^j} \bigl(\tau(\varphi)^j v\bigr) \qquad (0 \le j < n).$$
By hypothesis (2), the $n$ eigenvalues $\bar{\zeta}, \bar{\zeta}^q, \dots, \bar{\zeta}^{q^{n-1}} \in k$ are pairwise distinct! Hence the eigenvectors $v_j := \tau(\varphi)^j v$ ($0 \le j < n$) form a $k$-basis of $k^n$. We claim the $n^2$ matrices $\{\tau(\varphi^a \gamma^b) : 0 \le a, b < n\}$ are $k$-linearly independent in $M_n(k)$: if $\sum_{a,b} c_{a,b} \tau(\varphi^a \gamma^b) = 0$, applying this to $v_l = \tau(\varphi)^l v$ gives
$$0 = \sum_{a=0}^{n-1} \left(\sum_{b=0}^{n-1} c_{a,b} (\bar{\zeta}^{q^l})^b\right) \tau(\varphi)^{a + l} v = \sum_{a=0}^{n-1} \left(\sum_{b=0}^{n-1} c_{a,b} (\bar{\zeta}^{q^l})^b\right) \tau(\varphi)^l v_a.$$
Since $\tau(\varphi)^l$ is invertible and $\{v_a\}$ is a basis, $\sum_{b=0}^{n-1} c_{a,b} (\bar{\zeta}^{q^l})^b = 0$ for all $a, l$; since the Vandermonde matrix $((\bar{\zeta}^{q^l})^b)_{l,b}$ is invertible, every $c_{a,b} = 0$. Therefore the $n^2 \times n^2$ determinant of $\{u(\varphi^a \gamma^b)\}$ in the standard basis of $M_n(\mathcal{O})$ is a unit in $\mathcal{O}$, proving $\operatorname{span}_{\mathcal{O}}\{u(\varphi^a \gamma^b)\} = M_n(\mathcal{O})$, hence $\operatorname{span}_{\mathcal{O}}(u(G)) = M_n(\mathcal{O})$. Finally, since $R(\gamma^{q^n}) = R(\gamma)$, $R(\varphi^{-n})$ commutes with $R(\gamma)$ and $R(\varphi)$, so $u(\varphi^{-n})$ commutes with the entire spanning set $u(\varphi^a \gamma^b)$ of $M_n(\mathcal{O})$ and must therefore be a scalar matrix $\alpha I_n$. $\square$

**Theorem F.5 (`IsLabelledColumn.isRow`, `LabelledColumns.lean:67-125`).**  
*Assume `IsApt O c ϑ`, let $R$ satisfy `IsLabelledColumn (m := r) O k J (twistedLabel O c) ∅ R`, and assume `IsRowType D (card r) k J`. Then `IsRow D k J R` holds.*

*Proof.* We verify all three extra clauses of `IsRow` (`AptTupleDefs.lean:50-59`):

1. **`inertia_above_g`** (for every $v \in \Sigma_g \setminus \Sigma_\ell$ and $A \mid v$, with $v \mid g_i$):
   Apply Proposition F.2 (`exists_inertia_eigenvalues` with $t = 0$) to obtain $\gamma \in I_A$ (equal to `hA.tameGenerator` if $v$ is chosen) and for each $s \in I_A$ the multiset $\mu_s$ of size $|r|$ killing $s$ and $(s^{-1})^c$. Set $N := g_i^{|r|!} - 1$. Since $v \mid g_i$, $g_i \nmid N$, so $A(N) = 1$. Every $y \in \mu_s$ satisfies $y^N = 1$, so by `IsFiniteTypeAt.aeval_eq_zero_of_roots` (`GoodCriterion.lean:40`, since $v \nmid \ell$ and $R(I_A)$ is finite), $X^N - 1$ kills $R(s)$, i.e. $R(s^N) = 1$ for all $s \in I_A$. For the determinant valuation bound at $\gamma^{\pm c}$ (`idOrConjInv b γ`): every eigenvalue $x$ of $R(\gamma^{\pm c})$ is a root of $P_{\mu_\gamma}$, so $x \neq 1$ and $x^{g_i^d - 1} = 1$ for some $d \in [1, D.r] \subseteq [1, D.r \cdot D.t]$. By `norm_natCast_le_norm_sub_of_pow_eq_one`, $|g_i^d - 1|_\ell \le |x - 1|_\ell$, so
   $$v_\ell(x - 1) \le v_\ell(g_i^d - 1) \le \mathrm{cr}_\ell$$
   by `ellVal_le_crudeUnit` (`AptTuples.lean:24`, since $g_i^d - 1 \mid |\mathrm{GL}_d(\mathbb{F}_{g_i})| \mid D.\mathrm{chosenGroupOrder}$). Summing over the $|r|$ eigenvalues of $R(\gamma^{\pm c})$ gives
   $$v_\ell\bigl(\det(R(\gamma^{\pm c}) - I)\bigr) = \sum_{x} v_\ell(x - 1) \le |r| \cdot \mathrm{cr}_\ell.$$

2. **`span_and_scalar`** (two-level-prime $g_0 \neq g_1$ argument):
   Since $g_0 \neq g_1$ (`D.g_injective`), choose $l \in \{0, 1\}$ with $g_l \neq \ell$. By `IsApt.exists_primitive l`, there is a chosen place $w = O.\mathrm{chosenPlace}(i)$ above $g_l$ (so $q_w = g_l \neq \ell$) such that either:
   - *(High-rank case, $|r| = D.r = 3^{e_r+1}$)*: $c_i$ is a **primitive label** of degree $|r|$. Because $O.\psi = D.\omega^j \vartheta.\psi$ with $\vartheta.\psi_w = 1$ (`isChosen_chosenPlace`), $(O.\psi_w)^{-1}$ has order dividing $M_\omega$, and $M_\omega^2 \mid (g_l - 1)$ (`D.dvd_card_resField_sub_one`). Hence by `IsPrimitiveLabel.scaleRoots` (`BadShare.lean:35`), $c'_i := \mathrm{twistedLabel}\,O\,c\,i$ is still a **primitive label** of degree $|r|$! Pick a tame element $s \in I_A$ of exponent $a = 1$ (`exists_isTameExponent`), let $\zeta$ be an eigenvalue of $R(s)$, so $\zeta = \iota_\ell(T(\xi))$ for a primitive $(g_l^{|r|} - 1)$-th root of unity $\xi$ of $c'_i$. By Lemma F.3 (`frobenius_conj_pow_injOn`, using $9 \mid (g_l - 1)$), the $|r|$ Frobenius conjugates $\{(\xi^{\ell^u})^{g_l^a} : 0 \le a < |r|\}$ are pairwise distinct for every $u \in \mathbb{N}$; applying Lemma F.1 (`norm_pow_sub_pow_eq_one`) gives $|\zeta^{g_l^a} - \zeta^{g_l^b}|_\ell = 1$ for all $0 \le a < b < |r|$! Let $\varphi \in D_A$ be an arithmetic Frobenius (`IsFrob A w.q φ`). Because $w \nmid \ell$ and $R(I_A)$ is finite of order prime to $g_l$ (by `inertia_above_g`, killed by $N = g_l^{|r|!} - 1$), $R|_{D_A}$ factors through the tame quotient, giving the metacyclic tame inertia relation $R(s^{g_l}) = R(\varphi^{-1} s \varphi)$. Also every root $\xi'$ of $c'_i$ satisfies $(\xi')^{g_l^{|r|}} = \xi'$, so `aeval_eq_zero_of_roots` yields $R(s^{g_l^{|r|}}) = R(s)$. For every sufficiently large coefficient ring $\mathcal{O}$ containing $\zeta$, Lemma F.4 (`span_eq_top_of_tame_pair`) applies to every $\mathcal{O}$-lattice $u$ in $R$, yielding $\operatorname{span}_{\mathcal{O}}(u(G_E)) = M_{|r|}(\mathcal{O})$ and $u(\varphi^{-|r|}) = \alpha I$ with $\chi_{\mathrm{cyc}}(\varphi^{-|r|}) = g_l^{|r|}$!
   - *(Rank-one case, $|r| = 1$ and $c_i = X - 1$)*: $M_1(\mathcal{O}) = \mathcal{O}$ is trivially spanned by $u(1) = 1$, and $u(\varphi^{-1})$ is automatically a $1 \times 1$ scalar matrix with $\chi_{\mathrm{cyc}}(\varphi^{-1}) = g_l^1$!

3. **`exists_scalar_inertia`**:
   In the high-rank case, let $y_0 = \prod_{\xi' \in \operatorname{roots}(c'_i)} \xi' \in k_w^\times$ be the norm of the primitive root $\xi$, and $e = (g_l^{|r|} - 1)/(g_l - 1)$. By `IsPrimitiveLabel.isPrimitiveRoot_prod_roots` (`BadShare.lean:45`), every root $\xi'$ of $c'_i$ satisfies $(\xi')^e = y_0$ and $y_0$ has exact order $g_l - 1$. In the rank-one case, $c'_i = X - \operatorname{charName}_T((D.\omega_w)^{-j})$, so take $e = 1$ and $y_0 = \operatorname{charName}_T((D.\omega_w)^{-j})$, whose order is $M_\omega / \gcd(j, M_\omega)$. In both cases, $\gamma := s^e \in I_A$ is killed by $X - y$ where $y = \iota_\ell(T(y_0))$ (by `aeval_eq_zero_of_roots`), so $R(\gamma) = y I$. Moreover, for any prime $p \neq \ell$ dividing $P.N_0 \cdot P.d$ (which exists since $2, 5 \mid P.N_0 \cdot P.d$), $y_0^x = 1 \implies M_\omega \mid j \cdot x$. If $((y^{\ell^a})^t)^{\ell^c} = 1$ for some $a, c \in \mathbb{N}$ and $1 \le t \le 4|r| + 2$, then $M_\omega \mid j \cdot t \cdot \ell^{a+c}$; since $p \neq \ell$, $p^{v_p(M_\omega)} \mid j \cdot t$, which forces $M_\omega \le j \cdot t \le D.m \cdot (4 D.r + 2)$, contradicting the datum scale hierarchy `D.nat_lt_of_hasLogBound`. By Lemma F.1 (`norm_pow_sub_pow_eq_one`), $\|(y^{\ell^a})^t - 1\|_\ell = 1$ for all $a \in \mathbb{N}$ and $1 \le t \le 4|r| + 2$. $\square$

---

## 2. Module G — Twist-Free Rows and Theta-Lift Galois Structure

### G1. Unramified Theta Correspondence Hecke Identity (`RowsExist.lean:41-55`)

Let $O : \mathrm{AuxPair}\,D.E\,r\,n$ have rank difference $t_{\mathrm{diff}} = |n| - |r| > 0$ (odd, so $|n|$ is even and $|r| - t_{\mathrm{diff}}$ is even; set $a = (|r| - t_{\mathrm{diff}})/2 \in \mathbb{Z}$), character $O.\mu$, and let $\vartheta \in D.\mathrm{TameChar}$ be any tame character. Let $V : \mathrm{AuxPair}\,D.E\,r\,n$ have $V.\mu = O.\mu \cdot \vartheta$, and let $y$ be an eigenform on $U(V)$ (`IsEigenform y H`) lifting an eigensystem $b$ on $U(W)$ (`V.Lifts y b`). Let $S : G_E \to \operatorname{GL}_n(\overline{\mathbb{Q}}_\ell)$ satisfy `Attached H S`.

At every split unramified place $w \nmid \ell$ of prime norm $q = q_w$, the unramified theta correspondence (`V.Lifts y b`, `isSphericalWith_of_heckeSplit`) gives the polynomial identity in $T \in \mathbb{C}$:
$$H_w^{\mathrm{eval}}(T) = \Bigl(\prod_{e=0}^{t_{\mathrm{diff}} - 1} \bigl(1 - \nu_{V,w} q^e T\bigr)\Bigr) \cdot B_w^{\mathrm{eval}}\bigl(\lambda_{V,w} T\bigr),$$
where $H_w^{\mathrm{eval}}(T) = \sum_{i=0}^{|n|} (-T)^i q^{\binom{i}{2}} h_{w,i}$ (`heckePolyEval`, so $H_w^{\mathrm{eval}}(T) = T^{|n|} H_w(T^{-1})$), $B_w^{\mathrm{eval}}(T) = \sum_{i=0}^{|r|} (-T)^i q^{\binom{i}{2}} b_{w,i}$, $\nu_{V,w} = V.a.\mathrm{frobValue}\,r\,w$, and $\lambda_{V,w} = \nu_{V,w} \cdot \vartheta_w(\varpi_w)^{-1} \cdot O.\mu_w(\varpi_w)^{-1} \cdot q^a$.

Evaluating both sides at $T = 0$ gives $H_w^{\mathrm{eval}}(0) = 1 = B_w^{\mathrm{eval}}(0)$. Taking $-\frac{d}{dT}\big|_{T=0}$ of both sides (`congr(-deriv ($(k ·)) 0)` in `RowsExist.lean:47-55`) gives:
$$h_{w, 1} = \lambda_{V,w} \cdot b_{w, 1} + \nu_{V,w} \sum_{e=0}^{t_{\mathrm{diff}} - 1} q^e.$$
Multiplying both sides by $\nu_{V,w}^{-1} = \iota_\ell^{-1}(\mathrm{chiOneInv}\,V\,s)$ (where `chiOneInv V s = ιℓ(ν_{V,w})⁻¹` at geometric Frobenius $s$ by `chiOneInv_spec`, `AptTupleDefs.lean:73`):
$$\iota_\ell(\nu_{V,w}^{-1} h_{w, 1}) = \vartheta^{-1}_\ell(s) \cdot \bigl((O.\mathrm{hasWeight}.\mathrm{inv}.\mathrm{toAlgebraic}\,0\,a).\mathrm{avatar}(s) \cdot \iota_\ell(b_{w,1})\bigr) + \sum_{e=0}^{t_{\mathrm{diff}} - 1} \chi_{\mathrm{cyc}}^{-1}(s)^e.$$

### G2. One Twist-Free Row for All Twists (`exists_row_for_all_twists`)

**Theorem G.1 (`RowsExist.lean:29-55`).**  
*Assume `IsApt O c 1`, let $R$ satisfy `IsLabelledColumn (m := r) O (card r) J c ∅ R` with trace matching $b$ along `mostFrobeniiAt E g` ($\iota_\ell(b_{y.w, 1}) \to \operatorname{tr}(R(g))$), and assume `IsRowType D (card r) O.rankDiff` holds for the shifted jumps $J'(\sigma) = J(\sigma) - \bigl(\frac{|r| - O.\mathrm{rankDiff}}{2} - \mathrm{cmSign}(\sigma) O.\mathrm{weight}(\mathrm{mk}\,\sigma)\bigr)$. Then there exists a **single** representation $T : G_E \to \operatorname{GL}_r(\overline{\mathbb{Q}}_\ell)$ (independent of $\vartheta$) such that `HasRow O b T` holds.*

*Proof.* Set $a = (|r| - O.\mathrm{rankDiff})/2 \in \mathbb{Z}$, and define the **twist-free** representation
$$T := \operatorname{twistByChar}\bigl((O.\mathrm{hasWeight}.\mathrm{inv}.\mathrm{toAlgebraic}\,0\,a).\mathrm{avatar},\; R\bigr).$$
Notice that $T$ depends **only** on $(O, R)$ and is chosen **before** any twist $\vartheta$ is introduced!
1. **`IsRow D O.rankDiff J' T`**: By Proposition E.4 (`IsLabelledColumn.twist_avatar`, with $k' = 0$, $j = a$, $b = O.\mathrm{rankDiff}$, noting $(O.\mathrm{rankDiff} - 1) + 2a = |r| - 1$), $T$ is an `IsLabelledColumn` for $O.\mathrm{rankDiff}$ with labels `twistedLabel O c` and shifted jumps $J'$. Since `IsRowType D |r| O.rankDiff J'` holds by hypothesis, Theorem F.5 (`IsLabelledColumn.isRow`) proves `IsRow D O.rankDiff J' T`.
2. **Global trace identity for every twist $\vartheta$**: Fix any $\vartheta \in D.\mathrm{TameChar}$, any $V$ with $V.\mu = O.\mu \cdot \vartheta$, any eigenform $y$ lifting $b$ with system $H$, and any $S$ with `Attached H S`. For any $g \in G_E$, along the non-trivial filter `mostFrobeniiAt E g`:
   - $\operatorname{tr}((\mathrm{normalisedRep}\,V\,S)(y.\mathrm{frob})) = \mathrm{chiOneInv}(V, y.\mathrm{frob}) \cdot (-\operatorname{coeff}_{|n|-1}(\operatorname{charpoly}(S(y.\mathrm{frob}))))$ converges to $\operatorname{tr}((\mathrm{normalisedRep}\,V\,S)(g))$ by continuity, and equals $\iota_\ell(\nu_{V, y.w}^{-1} h_{y.w, 1}) + o(1)$ by `Attached H S`;
   - The right-hand side of §G1 converges along `mostFrobeniiAt E g` to $\vartheta^{-1}_\ell(g) \operatorname{tr}(T(g)) + \sum_{e=0}^{t_{\mathrm{diff}} - 1} \chi_{\mathrm{cyc}}^{-1}(g)^e$ by continuity of $\vartheta^{-1}_\ell$, $(O.\mathrm{inv}.\mathrm{toAlgebraic}\,0\,a).\mathrm{avatar}$, $\chi_{\mathrm{cyc}}^{-1}$, and the hypothesis $\iota_\ell(b_{y.w, 1}) \to \operatorname{tr}(R(g))$.
   By uniqueness of limits in $\overline{\mathbb{Q}}_\ell$, for every $g \in G_E$,
   $$\operatorname{tr}\bigl((\mathrm{normalisedRep}\,V\,S)(g)\bigr) = \vartheta^{-1}_\ell(g)\operatorname{tr}(T(g)) + \sum_{e=0}^{V.\mathrm{rankDiff}-1} \chi_{\mathrm{cyc}}^{-1}(g)^e. \qquad \square$$

### G3. Every Good Eigensystem Has a Row (`exists_hasRow_auxPair`)

**Theorem G.2 (`RowsExist.lean:61-89`).**  
*For every eigensystem $p$ occurring in a nonzero good form on $W_m$ ($D.\mathrm{goodForms}(W_m) \cap D.\mathrm{eigenPart}(p) \neq \bot$) and every lift index $j \in D.\mathrm{LiftIndex}$, there exists $T$ satisfying `HasRow (D.auxPair 1 j) p T`.*

*Proof.*
1. Pick a nonzero $z \in D.\mathrm{goodForms}(W_m) \cap D.\mathrm{eigenPart}(p)$. Since $W_m$ is positive definite with strictly decreasing archimedean Harish-Chandra parameter `paramW`, `exists_isHCParam_of_hasGap` yields a weight $\kappa = (d, \kappa_1)$ and the Gross algebraic-form realization $f = L(z) \in (\mathrm{stdSpace}\,D.E\,D.\mathrm{RowIndex}).\mathrm{forms}(\kappa)$ (`toAlgForm`), fixed by `D.chosenLevel` and satisfying `IsEigenform f p` (`isEigenform_of_hasHeckePolyAt`).
2. Since $z \in \operatorname{im}(D.e_0)$ and $D.e_0 = \sum_{c \in D.\mathrm{goodTupleFamilies}} e_c$, some good label tuple $c \in D.\mathrm{goodTupleFamilies}$ satisfies $e_c(z) \neq 0$, so `IsApt (D.auxPair 1 j) c 1` holds (`isApt_auxPair`, `HeckeStableSubspaces.lean:22`) and $f$ has `HasProductLabel` with label $c_i$ and $s = 0$ (no extra blocks) at every chosen place $i$.
3. By Theorem B.1 (`sphericalCompat_std`), there exists $R$ with `Attached p R`, and by Proposition E.3 (`isLabelledColumn_of_hasProductLabel`), $R$ is an `IsLabelledColumn` for $D.\mathrm{auxPair}\,1\,j$, rank $|r| = D.r$, jumps $\mathrm{jumps}(\kappa, D.r)$, labels $c$, and empty extra level $\emptyset$.
4. **Verification of `isRowType_auxPair`** (`Separation.lean:35-41`): Under the shift $u \mapsto u - \bigl(\frac{D.r - D.t}{2} - \mathrm{cmSign}(\sigma) D.w(j, \mathrm{mk}\,\sigma)\bigr)$, the jumps $\mathrm{jumps}(\kappa, D.r)(\sigma)$ become the multiset
   $$\Bigl\{\, \lfloor D.t / 2 \rfloor - \mathrm{cmSign}(\sigma)\bigl(D.\mathrm{rowParameter}(\mathrm{mk}\,\sigma, q) + D.w(j, \mathrm{mk}\,\sigma)\bigr) \;\Big|\; 0 \le q < D.r \,\Bigr\}.$$
   By the datum definition of `rowParameter`: for $q < D.k$, $\mathrm{rowParameter}(\sigma, q)$ is near $0$ (giving high jumps within $D.t$ of $\mp D.w(j, \sigma)$); for $q \ge D.k$, $|\mathrm{rowParameter}(\sigma, q) + D.w(j, \sigma)|$ lies in the low window $[D.h_2/2, D.h_2^2]$ (since $(q + 2 - D.k + j) D.h \le D.h_2^2$); the count of low jumps is at most $D.r + 1 - D.k$, and $(D.r + 1 - D.k) D.k \le D.r \cdot D.m$; and for each $q$, at most one of $\sigma, \bar{\sigma}$ gives a negative jump, so the combined negative count at $\{\sigma, \bar{\sigma}\}$ is at most $D.r$. Thus `IsRowType D D.r D.t` holds!
5. Applying Theorem G.1 (`exists_row_for_all_twists`) yields $T$ with `HasRow (D.auxPair 1 j) p T`. $\square$

### G4. Rank-One Rows (`FitTwistsExist.lean:25-32`)

For each rank-one pair $p = (\nu, z)$ with `p.IsRankOne j` (`AuxPair` of lift from $U(1)$ to $U(2z)$):
- Take the trivial eigensystem $b = 1$, trivial $1$-dimensional representation $R = 1 : G_E \to \operatorname{GL}_1(\overline{\mathbb{Q}}_\ell)$, jump multiset $J(\sigma) = \{0\}$, and constant label $c_i = X - 1$.
- `isApt_rank_one` (`HeckeStableSubspaces.lean:34`) verifies `IsApt` (monic squarefree $X - 1$, degree $1$, and $1$ is not a root of $(X - 1).\mathrm{scaleRoots}(\operatorname{charName}_T(\omega_w^{-j}))$ since $\omega_w^j \neq 1$).
- `isFiniteTypeAt_char` gives `IsLabelledColumn` for $R = 1$ with empty level $\emptyset$ and label $X - 1$.
- The shifted jump at $\sigma$ is $u = \lfloor (2z - 1)/2 \rfloor - \mathrm{cmSign}(\sigma) \cdot p.\mathrm{weight}(\mathrm{mk}\,\sigma)$, which satisfies `IsRowType D 1 (2z - 1)` (it is a high jump since $2 D.h_2^2 + D.t < D.w(j, \sigma)$, so the low-jump count is $0$, and at most one of $\sigma, \bar{\sigma}$ is negative).
- Theorem G.1 (`exists_row_for_all_twists`) therefore produces a single twist-free rank-one row $R'$ satisfying `HasRow` for all twists $\vartheta$!

---

## 3. Module H — Local Conditions at Auxiliary Twist Primes (`normalisedRep_quadratic_on_inertia`)

**Theorem H.1 (`LabelledColumns.lean:130-156`).**  
*Assume `IsApt O c ϑ` and `IsAuxiliary (badPlaces D ℓ) ϑ.Q` (so no place in $\vartheta.Q \cup \overline{\vartheta.Q}$ divides $\ell$, $g_0 g_1$, or $N$). Let $f \in (\mathrm{stdSpace}\,D.E\,n).\mathrm{forms}(O.\kappa, O.\mathrm{detExp})$ satisfy `IsEigenform f H`, `Attached H R`, and at each $i$ corresponding to $w \in \vartheta.Q$, `HasParahoricType` with empty block $0$ and two blocks of characters $![1, (O.\psi_w)^{-1}]$. Then for every $s \in \mathrm{inertiaAbove}(\mathrm{conjClosure}(\vartheta.Q))$,*
$$\bigl(\widetilde{R}(s) - \vartheta^{-1}_\ell(s) I\bigr)\bigl(\widetilde{R}(s) - I\bigr) = 0,$$
*where $\widetilde{R} = \mathrm{normalisedRep}\,O\,R = \mathrm{chiOneInv}(O) \otimes R$.*

*Proof.* Let $s \in I_A$ for $A \mid w$ with $w \in \vartheta.Q \cup \overline{\vartheta.Q}$. Since $Q$ is auxiliary off `badPlaces D ℓ`, $w \nmid \ell$. By `chiOneInv_spec` (`AptTupleDefs.lean:73`, with $k = 0$), $\mathrm{chiOneInv}(O, s) = 1$ on $I_A$, so $\widetilde{R}(s) = R(s)$. Thus it suffices to prove
$$\mathrm{IsFiniteTypeAt}\; R\; A \quad \text{and} \quad \mathrm{PolyKillsAt}\; R\; A\; s\; \bigl((X - \vartheta^{-1}_\ell(s))(X - 1)\bigr).$$
1. **Reduction to $w \in \vartheta.Q$**: If $w \in \overline{\vartheta.Q}$, then $\bar{w} \in \vartheta.Q$ and $\mathrm{conjGal}(s^{-1}) \in I_{\mathrm{conjPlace}(A)}$. By `avatar_conjGal_mul` (Module C, with $k = j = 0$), $\vartheta^{-1}_\ell(\mathrm{conjGal}(s^{-1})) = (\vartheta^{-1}_\ell(s^{-1}))^{-1} = \vartheta^{-1}_\ell(s)$! Applying Proposition E.2 (`local_clauses_of_conjPlace`, using `isConjSelfDual_of_attached`) transports both `IsFiniteTypeAt` and `PolyKillsAt` with the **same** quadratic polynomial $(X - \vartheta^{-1}_\ell(s))(X - 1)$ back from $\bar{w}$ to $w$.
2. **Case $w \in \vartheta.Q$**: Since $w \notin \Sigma_g$, $D.\omega_w = 1$, so $O.\psi_w = \vartheta.\psi_w \neq 1$ (`ϑ.psi_ne_one`). The parahoric type has empty block $0$ ($c = 1, d = 0$) and two distinct characters $\chi = ![1, (\vartheta.\psi_w)^{-1}]$, so `HasParahoricType.hasProductLabel` yields `HasProductLabel f _ T 0 1 ![1, (ϑ.ψ_w)⁻¹] t`. Applying Theorem D.1 (`Attached.isLabelledAt`) gives `IsFiniteTypeAt R A` and `PolyKillsAt R A s Q_s`, where every root of $Q_s$ is either $1$ or $\iota_\ell((T^a)(\operatorname{charName}_T((\vartheta.\psi_w)^{-1})))$. By `isLabelledAt_avatar` (`LevelPlacesChosen.lean:78`, since $\vartheta.\psi_{\bar{w}} = 1$), $\iota_\ell((T^a)(\operatorname{charName}_T((\vartheta.\psi_w)^{-1}))) = \vartheta^{-1}_\ell(s)$. Therefore every root of $Q_s$ is a root of the squarefree quadratic polynomial $(X - \vartheta^{-1}_\ell(s))(X - 1)$. Since $w \nmid \ell$ and `IsFiniteTypeAt R A` holds, `IsFiniteTypeAt.aeval_eq_zero_of_roots` (`GoodCriterion.lean:40`, which uses the finite order of $R(s)$ to pass from any annihilating polynomial to the minimal polynomial dividing the squarefree polynomial with the same roots!) immediately yields
   $$\bigl(R(s) - \vartheta^{-1}_\ell(s) I\bigr)\bigl(R(s) - I\bigr) = 0. \qquad \square$$
*(Note: No global semisimplicity of $R(s)$ is assumed beyond the proved finite order of $R(s)$ on $I_A$ from `IsFiniteTypeAt R A`, which makes $R(s)$ diagonalizable over $\overline{\mathbb{Q}}_\ell$ so its minimal polynomial is squarefree and divides $(X - \vartheta^{-1}_\ell(s))(X - 1)$ even when $\vartheta^{-1}_\ell(s) = 1$!)*

---

## 4. Downstream Interface Audit (Section 13)

Auditing all imports and declaration-level calls across `New/Selmer/` and `New/Trace/`:

| Downstream File | GAP-7 Inputs Consumed | GAP-8 / GAP-9 Scope (Not Started Here) |
|---|---|---|
| `New/Selmer/BaseLevelOfLabel.lean` (`exists_baseLevel`) | `isLabelledColumn_of_hasProductLabel`, `IsLabelledColumn.twist_avatar`, `normalisedRep_quadratic_on_inertia`, `isApt_auxPair` | Construction of `BaseLevel` integral form space for GAP-8 Ribet/one-prime-tie argument. |
| `New/Selmer/HeckeString.lean` (`isRoot_hecke_string`, `eventually_heckePoly_eq_string_mul`) | `sphericalCompat_std`, `Attached`, `chiOneInv_spec` | Impostor elimination via Tadić chain lemma (`New/Patching/OnePrimeTie.lean`, GAP-8). |
| `New/Selmer/RowBalanced.lean` (`IsRow.eventually_isBalanced`, `inClass_of_isLatticeIn`) | `IsRow`, `IsColumn`, `IsFiniteTypeAt`, `HasJumpsAt`, `PolyKillsAt`, `ellVal_le_crudeUnit` | `crysCocycles`, `relLength_obeyingCocycles_le`, `IsBalanced` (GAP-8/GAP-9). |
| `New/Selmer/TwistForRows.lean` (`exists_mFoldTwist_selmerLengthLe`) | `IsRow` (from `exists_hasRow_auxPair` and rank-one rows) | `exists_anticyclotomic_twist` (Greenberg–Wiles, GAP-8), `ValueFamilies` (GAP-8). |
| `New/Selmer/FitTwistsExist.lean` (`exists_isFitFamily`) | `exists_hasRow_auxPair`, `exists_row_for_all_twists` (rank-one), `isApt_auxPair`, `isApt_rank_one`, `trivialLift_mem_range_tupleProj_rank_one` | `exists_mFoldTwist_selmerLengthLe` (GAP-8), `denominatorLe_rowBudget` (GAP-8/9), `exists_length_shaOdd_le` (GAP-8). |
| `New/Trace/LabelRigidity.lean` & `New/GaloisRep/LabelUniqueness.lean` | **NONE REQUIRED** — Only invoked in `GoodFormTransfer.lean` (lines 20, 51, 91, 100, 118), `RowVolume.lean:56`, and `FitTwistsExist.lean:60-61` (to call `goodForms_inf_eigenPart_eq_bot`). | **VALIDLY BYPASSED** by the two-place Harris–Labesse trace transfer (`research/trace_transfer/good_form_trace_transfer.md`), which proves `goodForms_inf_eigenPart_eq_bot` unconditionally without `HasRigidLabels`! |

**Audit Conclusion:** Every single Galois representation, local-global compatibility, labelled column, residual irreducibility, twist-free row, and auxiliary-prime quadratic inertia input required by `New/Selmer/` (GAP-8 and GAP-9) is now completely established.
