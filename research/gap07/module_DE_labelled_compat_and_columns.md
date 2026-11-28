# GAP-7 Modules D & E — Labelled Local Compatibility, Conjugate Self-Duality, and Labelled Columns

**Frozen Source Baseline:** `grh-lean/grh-compact/` at commit `72fead102f663d5c7a407964a13dc0cf9d977207`  
**Target Declarations:**
- `HasProductLabel`, `HasParahoricType.hasProductLabel` (`Lib/GaloisRep/LocalGlobal/ParahoricTypeLabel.lean`)
- `IsTameExponent`, `IsLabelledAt`, `exists_isTameExponent` (`Lib/GaloisRep/LocalGlobal/TameExponent.lean`)
- `Attached.local_global_of_eigencharacter` (`Lib/GaloisRep/LocalGlobal/EigencharCompatibility.lean:37`)
- `exists_baseChange_hasLabel` (`Lib/GaloisRep/BaseChange/BaseChangeLabel.lean:93`)
- `Attached.isLabelledAt` (`Lib/GaloisRep/LocalGlobal/LabelCompatibility.lean:24`)
- `isConjSelfDual_of_attached`, `local_clauses_of_conjPlace` (`New/Selmer/HeckeStableSubspaces.lean:59, 83`)
- `isLabelledColumn_of_hasProductLabel`, `IsLabelledColumn.twist_avatar` (`New/Selmer/LabelledColumns.lean:167, 187`)

---

## 1. Module D — Labelled Local Compatibility (`Attached.isLabelledAt`)

### D1. Exact Definitions: Labels, Tame Exponents, and Parahoric Types

Fix a split finite place $w$ ($w \neq \bar{w}$) of $E$ with residue field $k_w = \mathcal{O}_E / w$ of cardinality $q_w = |k_w|$, an algebraic extension $K / k_w$ containing $\overline{k}_w$ (e.g. $K = \overline{k}_w$), and an injective multiplicative character $T : K^\times \hookrightarrow \mathbb{C}^\times$ (`IsFaithfulMulChar K T`, canonically `faithfulChar (ResField w)`).

1. **Character naming (`charName T χ`)**: Since $T|_{k_w^\times}$ generates $\widehat{k_w^\times}$, every multiplicative character $\chi : k_w^\times \to \mathbb{C}^\times$ is uniquely of the form $\chi = \theta_x$ for a unique $x = \operatorname{charName}_T(\chi) \in k_w^\times$, where $\theta_x(y) = T(y)^{\log_g(x)}$ satisfies $(T^a)(x) = \chi(y)$ whenever $T(y) = \exp(2\pi i/(q_w - 1))^a$.
2. **Labels and product labels (`HasProductLabel`, `ParahoricTypeLabel.lean:24-26`)**:
   - A **label** of degree $d$ (`IsLabel d c`) is a monic, squarefree polynomial $c \in k_w[X]$ of degree $d$ with $c(0) \neq 0$.
   - Given $c \in k_w[X]$, characters $\chi_1, \dots, \chi_s : k_w^\times \to \mathbb{C}^\times$, and multiplicities $t_1, \dots, t_s \in \mathbb{N}$, `HasProductLabel f hw T d c χ t` asserts:
     1. `IsLabel d c`;
     2. $c(X) \prod_{l=1}^s (X - \operatorname{charName}_T(\chi_l))$ is separable (so the $\chi_l$ are pairwise distinct and no $\operatorname{charName}_T(\chi_l)$ is a root of $c$);
     3. $d + \sum_{l=1}^s t_l = n$;
     4. $f$ has depth-zero finite label $\Xi = \operatorname{labelChar}_T(c) * \prod_{l=1}^s (\chi_l \circ \det_{\operatorname{GL}_{t_l}})$ at $w$ (`HasLabel`), meaning $f$ is fixed by the principal congruence subgroup $K_w^+ = 1 + \varpi_w M_n(\mathcal{O}_{E_w})$ and $\sum_{g \in \operatorname{GL}_n(k_w)} \overline{\Xi(g)}\, (g \cdot f) \neq 0$, where $*$ is parabolic induction in Green's Hall algebra.
   - **Parahoric type $\implies$ product label (`HasParahoricType.hasProductLabel`, `ParahoricTypeLabel.lean:31-56`)**: If $f$ transforms under a standard parahoric subgroup $P_b(\mathcal{O}_{E_w})$ (block $0$ of size $d = |\rho|$ acting via $\psi \circ \det$ and a representation $\sigma$ with $e_c \cdot y \neq 0$, and blocks $1, \dots, s$ of sizes $t_l$ acting via distinct characters $\chi_l \circ \det$ avoiding the scaled roots of $c$), then by Frobenius reciprocity for finite parabolic induction $\operatorname{Ind}_{P_b(k_w)}^{\operatorname{GL}_n(k_w)}$, $f$ satisfies `HasProductLabel` with $c'(X) = c.\mathrm{scaleRoots}(\operatorname{charName}_T(\psi))$ (since $\Xi_c(g)\psi(\det g) = \Xi_{c'}(g)$ by `labelChar_mul_det`, `LabelIdempotents.lean:39`).
3. **Tame exponents (`IsTameExponent` and `IsLabelledAt`, `TameExponent.lean:21-31`)**:
   - Let $A \mid w$ be a closure place, $f \ge 1$, $Q = q_w^f$, $s \in I_A$, and $a \in \mathbb{N}$. `IsTameExponent w A T f s a` holds iff there exist a ring homomorphism $\varphi : \mathcal{O}_\Omega \to K$ with $\ker\varphi \supseteq \mathfrak{m}_A$ extending $\mathcal{O}_E \to k_w$, a uniformizer $\pi \in E$ at $A$, and $z \in \Omega$ with $z^{Q-1} = \pi$, such that $t = s(z)/z \in \mathcal{O}_\Omega$ satisfies
     $$T(\varphi(t)) = \exp\!\left(\frac{2\pi i}{Q - 1}\right)^a.$$
   - By `exists_isTameExponent` (`TameExponent.lean:60`), for $f = d!$, every $s \in I_A$ admits a tame exponent $a$ (which is coprime to $q_w^{d!} - 1$ when $s$ is the chosen tame generator `hA.tameGenerator`), and some $s \in I_A$ has exponent $a = 1$.
   - `IsLabelledAt A T f P Q_poly` means: whenever `IsTameExponent w A T f s a` holds, the predicate $P(s, \prod_{x \in \operatorname{roots}_K(Q_{\mathrm{poly}})} (X - \iota_\ell((T^a)(x))))$ holds (with multiplicities of roots).
   - **Link with local Artin reciprocity (`IsTameExponent.pow_apply_charName`, `TameExponent.lean:36`)**: If `IsTameExponent w A T f s a` holds and $u \in \mathcal{O}_{E_w}^\times$ has $\mathrm{localArtin}(u) = s$, then for every $\chi : k_w^\times \to \mathbb{C}^\times$, $(T^a)(\operatorname{charName}_T(\chi)) = \chi(\bar{u})$.

### D2. Proof of `Attached.isLabelledAt` (Away from $\ell$ and at $\ell$)

**Theorem D.1 (`Attached.isLabelledAt`, `LabelCompatibility.lean:24-84`).**  
*Let $E$ be a CM field with `WeilData E`, $f \in (\mathrm{stdSpace}\,E\,n).\mathrm{forms}(\kappa)$ with `IsEigenform f P`, `Attached P r`, and `HasProductLabel f hw T d c χ t` at a split place $w$. Let $A \mid w$. Then:*
1. *`IsFiniteTypeAt r A`;*
2. *`HasJumpsAt r A (jumps κ n)`;*
3. *`IsLabelledAt A T (d!) (fun s Q ↦ PolyKillsAt r A s Q ∧ (A.valuation ℓ = 1 → det(r(s)) = Q.roots.prod)) (c * ∏ l, (X - C (charName T (χ l))) ^ (t l))`.*

**Remark on the two proofs (Classical LLC vs. Compact Cyclic Base Change):**
- *Away from $\ell$ ($w \nmid \ell$)*: By Green's classification and depth-zero Bernstein-block theory (Moy–Prasad / Bushnell–Kutzko), any irreducible representation $\Pi_w$ of $\operatorname{GL}_n(E_w)$ containing the finite parabolic induction $\tau_c \times \prod_l (\chi_l \circ \det_{t_l})$ on $\operatorname{GL}_n(\mathcal{O}_{E_w})$ is a subquotient of the parabolically induced representation $\operatorname{Ind}_P^{\operatorname{GL}_n}(\bigotimes_j \sigma_j \otimes \bigotimes_l \mathrm{unr}_{t_l}(\chi_l))$, where the irreducible factors $c = \prod_j c_j$ ($\deg c_j = d_j$) correspond to pairwise non-isomorphic depth-zero supercuspidal representations $\sigma_j$ of $\operatorname{GL}_{d_j}(E_w)$, and each $\chi_l \circ \det_{t_l}$ forces the corresponding $\operatorname{GL}_{t_l}$-block to be an **unramified** twist of $\chi_l$ (not Steinberg, since Steinberg twists have no $\chi_l \circ \det$-fixed vector!). Under LLC for $\operatorname{GL}_n(E_w)$, $\sigma_j$ corresponds to $\operatorname{Ind}_{W_{E_{w, d_j}}}^{W_{E_w}}(\widetilde{\theta}_j)$ (tame induction of a regular character whose restriction to tame inertia has Frobenius orbit $\{(T^a)(x) : c_j(x) = 0\}$), and the $\chi_l$-block corresponds to a sum of $t_l$ characters restricting on inertia to $\chi_l \circ \mathrm{Art}_w^{-1}$ with **zero monodromy** $N = 0$. Since all inertial characters are pairwise distinct between different blocks and $N = 0$ on every block, local-global compatibility away from $\ell$ (Harris–Taylor / Taylor–Yoshida / Caraiani) gives $r(I_A)$ finite, $\det(r(s)) = \prod_{\alpha \in \operatorname{roots}(Q)} \alpha$, and $Q(r(s)) = 0$!
- *At $w \mid \ell$ (and uniformly for ALL $w$, including $w \nmid \ell$)*: Notice that BLGGT ($l = p$, II, Thm. 1.1) gives $\iota_\ell\operatorname{WD}(r|_{G_{E_w}})^{\mathrm{F\text{-}ss}} \prec \operatorname{rec}(\Pi_w \otimes |\det|^{(1-n)/2})$ (with exact equality up to semisimplification), and since $\operatorname{rec}(\Pi_w)$ has $N = 0$ for the exact reason just proved, $\prec$ forces $N_{\mathrm{WD}} = 0$! Hence $r|_{G_{E_w}}$ is **potentially crystalline** (`IsPotCrys`), with $\operatorname{WD}(r|_{G_{E_w}})|_{I_A}$ matching the exact tame inertial eigenvalues $\{(T^a)(x)\}$!
- **Even better — Direct Compact Proof via Cyclic Base Change and Shintani Lifting** (`LabelCompatibility.lean:32-84`, `EigencharCompatibility.lean:37-112`, `BaseChangeLabel.lean:58-110`): To verify every detail of the compact source without any hidden Bernstein-block or monodromy subtlety, we also record the exact induction on $d!$ from the frozen source, which reduces `Attached.isLabelledAt` directly to `sphericalCompat_std` (Module B):

*Proof by induction on prime factors of $d!$ (`LabelCompatibility.lean:36-84`):*
We prove for any $m \mid d!$ (starting with $m = d!$, inducting on the number of prime factors of $m$): whenever `IsTameExponent w A T m s a` holds and every root $x$ of $c$ satisfies $x^{q_w^m - 1} = 1$, conclusions (1)–(3) hold for $(s, a)$. (For $m = d!$, every root $x$ of a degree-$d$ label $c$ lies in $\mathbb{F}_{q_w^{d_j}}^\times$ with $d_j \le d$, so $d_j \mid d!$ and $x^{q_w^{d!}-1} = 1$ by `IsLabel.root_pow_eq_one`.)

**Base case ($m = 1$):** Every root of $c$ lies in $k_w^\times$, so $c(X) = \prod_{j=1}^d (X - \operatorname{charName}_T(\psi_j))$ splits completely into distinct linear factors over $k_w$, and $\Xi_c * \prod_l (\chi_l \circ \det_{t_l})$ is a parabolically induced principal-series character of $\operatorname{GL}_n(k_w)$ from the Borel subgroup!
1. By `exists_sorted_of_detChar` (standard Iwahori–Hecke theory for $\operatorname{GL}_n(E_w)$), the $G(E^+_v)$-cyclic span of $f$ contains a nonzero tame Iwahori eigenform $z$ with eigencharacter $\operatorname{torusChar}(\xi) = \prod_{i=1}^n \xi_i(t_i) |t_i|^{n-i}$ sorted so that $|\xi_1(\varpi_w)| \ge \dots \ge |\xi_n(\varpi_w)|$ (`Antitone`), where on $\mathcal{O}_{E_w}^\times$ the characters $\xi_i$ are precisely the inflation of $\psi_1, \dots, \psi_d$ (each once) and $\chi_1, \dots, \chi_s$ (with multiplicities $t_1, \dots, t_s$).
2. By `Attached.local_global_of_eigencharacter` (`EigencharCompatibility.lean:37-112`):
   - First, for $k = 0$ (inertia $s \in I_A$ with $s = \mathrm{localArtin}(u)$, $v_w(u) = 1$), choose a geometric Frobenius $\varphi^{-1} = \mathrm{localArtin}(\varpi_w)$ and reduce $k = 0$ to $k = n > 0$ using $s \varphi^{-n} = \mathrm{localArtin}(u \varpi_w^n)$ and the Zariski/algebraic lemma `eval₂_eq_zero_of_pos_pow` (if $A, B$ commute, $P(B) = 0$, and $P_n(AB^n) = 0$ for all $n \ge 1$ with roots scaling by $\beta_i^n$, then $P_0(A) = 0$).
   - For $k > 0$, let $D \le E_w^\times$ be the finite-index subgroup of elements whose image under $\operatorname{torusChar}(\xi)$ lies in $\langle \operatorname{torusChar}(\xi)(x) \rangle$. Induct strongly on $[E_w^\times : D]$:
     - If $[E_w^\times : D] = 1$, then $k = 1$ and $\operatorname{torusChar}(\xi)$ is **unramified** (factors through valuation), so averaging $z$ over $K_w = \operatorname{GL}_n(\mathcal{O}_{E_w})$ produces a nonzero **spherical** eigenform (non-vanishing by the sorted/antitone dominance condition `eq_zero_of_eq_zero_on_spherical`!) with Hecke polynomial $\prod_{i=1}^n (X - \xi_i(x))$, and `sphericalCompat_std` (Module B) immediately gives `IsFiniteTypeAt`, `HasJumpsAt`, and `PolyKillsAt`!
     - If $[E_w^\times : D] > 1$, choose a prime $p \mid [E_w^\times : D]$ and an order-$p$ character $\chi : E_w^\times / D \to \mathbb{Q}/\mathbb{Z}$ trivial on $\mathcal{O}_{E_w}^\times$? No, trivial on principal units and on $x$. By Grunwald–Wang (`exists_step_of_local_char`), construct a prime-degree cyclic CM extension $E'/E$ (inert/ramified locally according to $\chi$, with $x$ a local norm) and base-change $z$ to $z'$ on $U(n)_{E'}$ (`exists_baseChange_isIwahoriEigen`). The index $[E_u'^\times : D']$ strictly decreases, so the induction hypothesis yields `IsFiniteTypeAt`, `HasJumpsAt`, and `PolyKillsAt` for $r'$, which descend to $r$ via `IsWeakBaseChange.exists_attached_descent` (`AttachedDeterminant.lean:202`)!
3. Finally, for $w \nmid \ell$, `Attached.exists_det_eq_avatar` (`AttachedDeterminant.lean:241`) identifies $\det(r(g)) = \theta_{\ell,\iota}(g)$ where $\theta_w(u)$ equals the central-character scalar of $u \cdot I_n$ on $z$, which is $\prod_{i=1}^n \xi_i(u) = \prod_{x \in \operatorname{roots}(c \prod (X - x_{\chi_l})^{t_l})} (T^a)(x)$ by `IsTameExponent.pow_apply_charName`. This gives the exact determinant identity $\det(r(s)) = \prod_{\alpha \in \operatorname{roots}(Q)} \alpha$!

**Inductive step ($m = p \cdot g$ with $p$ prime):**
1. By Grunwald–Wang (`exists_step_of_local_char`), choose a degree-$p$ cyclic CM extension $E' = \mathrm{stepField}(\mu) / E$ that is **unramified and inert** at $w$ (so a unique split place $u \mid w$ with $q_u = q_w^p$, and $\mu_w = 1$).
2. Let $\phi$ be the Frobenius generator of $\operatorname{Gal}(k_u / k_w)$. By Shintani lifting in Green's Hall algebra (`shintani_lift_labelChar` and `lift_detChar`), the character $\Xi = \operatorname{labelChar}_T(c) * \prod_l (\chi_l \circ \det_{t_l})$ on $\operatorname{GL}_n(k_w)$ Shintani-lifts to the character $\Xi' = \operatorname{labelChar}_T(c_{k_u}) * \prod_l ((\chi_l \circ N_{k_u/k_w}) \circ \det_{t_l})$ on $\operatorname{GL}_n(k_u)$, where $c_{k_u}$ is the image of $c$ in $k_u[X]$ and $\operatorname{charName}_T(\chi_l \circ N_{k_u/k_w}) = \operatorname{charName}_T(\chi_l) \in k_w^\times \subset k_u^\times$.
3. By `exists_baseChange_hasLabel` (`BaseChangeLabel.lean:93`), matching the inflated class functions via `isLocalMatching_shintani` yields an eigenform $f'$ over $E'$ that is a weak base change of $f$ off $\{w\}$ and has label $\Xi'$ at $u$ (`HasProductLabel` with $c_{k_u}$ and $\chi_l \circ N_{k_u/k_w}$).
4. Since $q_u^g = (q_w^p)^g = q_w^m$ and $u/w$ is unramified, the uniformizer $\pi$ of $E$ remains a uniformizer of $E'$ at $u$, so `IsTameExponent u B T g s a` holds for the **same** $(s, a)$ (since $s \in I_A = I_B \le G_{E'}$)!
5. Apply `sphericalCompat_std` over $E'$ to obtain $r'$ attached to $f'$, apply the induction hypothesis at $g$ to $r'$, and descend `IsFiniteTypeAt`, `HasJumpsAt`, `PolyKillsAt`, and $\det(r(s)) = \det(r'(s))$ from $r'$ to $r$ via `IsWeakBaseChange.exists_attached_descent` (`AttachedDeterminant.lean:202`). $\square$

---

## 2. Module E — Conjugate Self-Duality and Labelled Columns

### E1. Conjugate Self-Duality (`isConjSelfDual_of_attached`)

**Proposition E.1 (`HeckeStableSubspaces.lean:59-77`).**  
*Let $f$ be a rank-$n$ eigenform (`IsEigenform f Q`) and `Attached Q r`. Then $r$ satisfies `IsConjSelfDual n r`: $r$ is continuous, `IsTraceNondeg r`, and for all $g \in G_E$,*
$$\operatorname{tr}\bigl(r(c g c)\bigr) = \chi_{\mathrm{cyc}}^{-1}(g)^{n - 1} \operatorname{tr}\bigl(r(g^{-1})\bigr),$$
*where `conjGal g = c g c` and `cycInv ℓ E (PadicAlgCl ℓ) g = (cycCharIn E Ω ℓ g)⁻¹` (so `cycInv(Frob_w^{geom}) = q_w`).*

*Proof.* Continuity and `IsTraceNondeg r` are immediate from `Attached Q r`. For $n = 0$ the identity is $0 = 0$; assume $n = k + 1 \ge 1$. At any split place $w \nmid \ell$ where $f$ has spherical Hecke polynomials $Q_w$ at $w$ and $Q_{\bar{w}}$ at $\bar{w}$, the duality identity for spherical Hecke operators on unitary groups (`heckeSplit_dual`) gives
$$T_{\bar{w}, j} = q_w^{j(n - j)} \cdot T_{w, n}^{-1} \cdot T_{w, n - j} \qquad (0 \le j \le n).$$
In terms of the Hecke polynomial $Q_w(X) = \sum_{j=0}^n (-1)^j q_w^{\binom{j}{2}} t_{w,j} X^{n-j}$, setting $j = 0$ gives $t_{\bar{w}, 0} = 1$, $t_{\bar{w}, n} t_{w, n} = 1$, and for $j = 1$ (coefficient of $X^{n-1}$):
$$\operatorname{coeff}_0(Q_w) \cdot \operatorname{coeff}_{n-1}(Q_{\bar{w}}) = q_w^{n - 1} \cdot \operatorname{coeff}_1(Q_w).$$
For any $y = (w, A, s) \in \mathrm{mostFrobenii}(E)$ with $w \nmid \ell$ and both $w, \bar{w}$ unramified, the conjugate datum $\bar{y} = (\bar{w}, A^c, csc)$ also lies in $\mathrm{mostFrobenii}(E)$ (`mostFrobenii_push`), and `cycInv(s) = q_w`. Taking the limit along `mostFrobeniiAt E g` using `Attached.tendsto_charpoly_coeff`:
$$\operatorname{coeff}_0(\operatorname{charpoly}(r(g))) \cdot \operatorname{coeff}_{n-1}(\operatorname{charpoly}(r(cgc))) = \operatorname{coeff}_1(\operatorname{charpoly}(r(g))) \cdot \chi_{\mathrm{cyc}}^{-1}(g)^{n-1}.$$
For any invertible $n \times n$ matrix $M$, $\operatorname{coeff}_0(\operatorname{charpoly}(M)) = (-1)^n \det(M)$, $\operatorname{coeff}_1(\operatorname{charpoly}(M)) = (-1)^{n-1} \det(M) \operatorname{tr}(M^{-1})$, and $\operatorname{coeff}_{n-1}(\operatorname{charpoly}(N)) = -\operatorname{tr}(N)$. Dividing both sides by $(-1)^{n-1} \det(r(g)) \neq 0$ yields
$$\operatorname{tr}(r(cgc)) = \chi_{\mathrm{cyc}}^{-1}(g)^{n-1} \operatorname{tr}(r(g^{-1})). \qquad \square$$

### E2. Conjugate-Place Transport (`local_clauses_of_conjPlace`)

**Proposition E.2 (`HeckeStableSubspaces.lean:83-110`).**  
*Let $R : G_E \to \operatorname{GL}_r(\overline{\mathbb{Q}}_\ell)$ satisfy `IsConjSelfDual j R` and `IsFiniteTypeAt R (conjPlace A)`. Then:*
1. *`IsFiniteTypeAt R A`;*
2. *For any weight $\kappa$, `HasJumpsAt R (conjPlace A) (jumps κ j)` $\implies$ `HasJumpsAt R A (jumps κ j)`;*
3. *For every $s \in I_{\mathrm{conjPlace}(A)}$ and every $Q \in \overline{\mathbb{Q}}_\ell[X]$, `PolyKillsAt R (conjPlace A) s Q` $\implies$ `PolyKillsAt R A (conjGal s⁻¹) Q`.*

*Proof.* Define the twisted contragredient representation
$$r'(g) := \chi_{\mathrm{cyc}}(g)^{1 - j} \cdot \bigl(R(g^{-1})\bigr)^T \qquad (g \in G_E).$$
Since `IsTraceNondeg R` holds, `IsTraceNondeg r'` also holds (transposition and twisting by a scalar character preserve trace non-degeneracy). By `IsConjSelfDual j R`, for all $g \in G_E$,
$$\operatorname{tr}\bigl(R(cgc)\bigr) = \chi_{\mathrm{cyc}}(g)^{1 - j} \operatorname{tr}\bigl(R(g^{-1})\bigr) = \operatorname{tr}(r'(g)).$$
Since $g \mapsto R(cgc)$ also has semiprime span, Brauer–Nesbitt (`exists_conj_of_trace_eq`) yields a matrix $P \in \operatorname{GL}_r(\overline{\mathbb{Q}}_\ell)$ such that
$$R(cgc) = P \cdot r'(g) \cdot P^{-1} \qquad \text{for all } g \in G_E.$$
Using the open homeomorphism `conjGal : G_E → G_E` sending $D_A$ to $D_{\mathrm{conjPlace}(A)}$ (`local_clauses_of_retract`):
- **Clause (1)**: Away from $\ell$, $\chi_{\mathrm{cyc}}$ is trivial on $I_{\mathrm{conjPlace}(A)}$ (`cycChar_of_mem_inertiaGroup`), so $r'$ is trivial on an open neighborhood of $1$ in $I_{\mathrm{conjPlace}(A)}$; above $\ell$, the dot-product duality pairing $\langle x, y \rangle = x^T y$ satisfies $\langle r'(g) x, R(g) y \rangle = \chi_{\mathrm{cyc}}(g)^{1 - j} \langle x, y \rangle$, so `IsPotCrys` for $R$ at $\mathrm{conjPlace}(A)$ transfers to `IsPotCrys` for $r'$ (`IsPotCrys.of_pairing`), hence to $R$ at $A$!
- **Clause (2)**: By the duality pairing (`jump_eq_of_pairing`), the Hodge–Tate jumps of $r'$ at $\sigma$ are obtained from the jumps of $R$ at $\sigma$ by $u \mapsto (j - 1) - u$. Pulling back along `conjGal` swaps $\sigma$ with $\bar{\sigma}$. By the exact definition of `jumps κ j`:
  $$\mathrm{jumps}(\kappa, j)(\bar{\sigma}) = \bigl\{\, (j - 1) - u \;\big|\; u \in \mathrm{jumps}(\kappa, j)(\sigma) \,\bigr\},$$
  so `HasJumpsAt R (conjPlace A) (jumps κ j)` transfers verbatim to `HasJumpsAt R A (jumps κ j)`!
- **Clause (3)**: Let $s \in I_{\mathrm{conjPlace}(A)}$. Away from $\ell$, $\chi_{\mathrm{cyc}}(s) = 1$, so $r'(s^{-1}) = R(s)^T$, hence $R((s^{-1})^c) = P R(s)^T P^{-1}$; since transposition and conjugation preserve polynomial annihilation, $Q(R(s)) = 0 \implies Q(R((s^{-1})^c)) = 0$. Above $\ell$, $s \in I_{\mathrm{conjPlace}(A)}$ means `IsWeilPair (j s) 0` (so $k = 0$), and the pairing transfers $Q(\beta_{s, 0}) = 0$ on $D_{\mathrm{pcris}}(R)$ to $Q(\beta_{s^{-1}, 0}) = 0$ on $D_{\mathrm{pcris}}(r')$, hence to `PolyKillsAt R A (conjGal s⁻¹) Q`. $\square$

### E3. Labelled Columns (`isLabelledColumn_of_hasProductLabel`)

Recall from `AptTupleDefs.lean:43-45, 92-100, 114-116`:
- **`IsApt O c ϑ`** (for an auxiliary pair $O : \mathrm{AuxPair}\,D.E\,r\,n$, label tuple $c$, and twist $\vartheta$) asserts: (i) $O$ has the level places of $\vartheta$; (ii) $O.\psi = D.\omega^j \vartheta.\psi$ for some $1 \le j \le D.m$; (iii) $|r|$ and $O.\mathrm{rankDiff} = |n| - |r|$ are odd; (iv) $|r| \le D.r$ and $O.\mathrm{rankDiff} \le D.t$; (v) each $c_i$ is a label of degree $|r|$; (vi) over each $g_k$ ($k \in \{0, 1\}$), some chosen place $i$ has either $|r| = D.r$ and `IsPrimitiveLabel |r| (c i)`, or $|r| = 1$ and $c_i = X - 1$; (vii) $1$ is not a root of `twistedLabel O c i` (where `twistedLabel O c i := (c i).scaleRoots (charName T (O.ψ _)⁻¹)`).
- **`IsColumn D k J S R`** extends `IsConjSelfDual k R` by requiring that for every $v \notin S \setminus (\Sigma_\ell \cup \Sigma_g)$ and $A \mid v$: `IsFiniteTypeAt R A`, `HasJumpsAt R A J`, and if $v \notin \Sigma_g$ then `IsGoodAt R A`.
- **`IsLabelledColumn O k J c S R`** extends `IsColumn D k J S R` by requiring that at every chosen place $i$ of $O$ and every $A \mid O.\mathrm{chosenPlace}(i)$, `IsLabelledAt A T (|r|!) (PolyKillsAt R A) (c i)`.

**Proposition E.3 (`isLabelledColumn_of_hasProductLabel`, `LabelledColumns.lean:187-197`).**  
*Assume `IsApt O d ϑ`, let $f \in (\mathrm{stdSpace}\,D.E\,m_{\mathrm{rep}}).\mathrm{forms}(\kappa)$ satisfy `IsEigenform f H`, `Attached H R`, sphericality at every place $v \notin S \setminus (\Sigma_\ell \cup \Sigma_g)$ that is neither a chosen place nor conjugate to a chosen place, and `HasProductLabel f _ T |r| (c i) 1 t` (with trivial characters $\chi = 1$) at every chosen place $i$ of $O$. Then $R$ satisfies*
$$\mathrm{IsLabelledColumn}\; O\; m_{\mathrm{rep}}\; (\mathrm{jumps}\,\kappa\,m_{\mathrm{rep}})\; \bigl(c_i(X)(X - 1)^{m_{\mathrm{rep}} - |r|}\bigr)\; S\; R.$$

*Proof.*
1. `IsConjSelfDual m_rep R` holds by Proposition E.1 (`isConjSelfDual_of_attached`).
2. For any $v \notin S \setminus (\Sigma_\ell \cup \Sigma_g)$ and $A \mid v$:
   - If $v$ is a chosen place $O.\mathrm{chosenPlace}(i)$, then `Attached.isLabelledAt` (Theorem D.1) gives `IsFiniteTypeAt R A`, `HasJumpsAt R A (jumps κ m_rep)`, and `IsLabelledAt A T (|r|!) (PolyKillsAt R A) (c_i(X) \prod_l (X - 1)^{t_l})`. Since $|r| + \sum_l t_l = m_{\mathrm{rep}}$ (clause 3 of `HasProductLabel`), $\prod_l (X - 1)^{t_l} = (X - 1)^{m_{\mathrm{rep}} - |r|}$, giving the exact `labelled` clause!
   - If $\bar{v}$ is a chosen place, applying Theorem D.1 at $\bar{v}$ and transporting via Proposition E.2 (`local_clauses_of_conjPlace`) gives `IsFiniteTypeAt R A` and `HasJumpsAt R A (jumps κ m_rep)` (and $v \in \Sigma_g$, so `IsGoodAt` is not required).
   - Otherwise $f$ is spherical at $v$, so Theorem B.1 (`sphericalCompat_std`) gives `IsGoodAt R A` (hence `IsFiniteTypeAt R A` by `isGoodAt_iff`) and `HasJumpsAt R A (jumps κ m_rep)`. $\square$

### E4. Avatar Twisting (`IsLabelledColumn.twist_avatar`)

**Proposition E.4 (`LabelledColumns.lean:167-182`).**  
*Let $R$ satisfy `IsLabelledColumn O k J c S R`, let $a$ be an automorphic character of $U(1)$ with weight $e$ and tame part $\psi$ (`AutChar.HasWeight a e ψ`) such that $\psi_v = 1$ for all non-chosen places $v$ (in particular $\psi_{\bar{v}} = 1$ for chosen $v$). Let $k', j \in \mathbb{Z}$ and $b \in \mathbb{N}$ satisfy $(b - 1) + (2j - k') = k - 1$, and let $\mu = (h_\mu.\mathrm{toAlgebraic}\,k'\,j).\mathrm{avatar}$ be the $\ell$-adic avatar of $\theta = \mathrm{bc}(a)\cdot \upsilon^{-k'} \cdot |\cdot|^{j - k'/2}$. Then $\mu \otimes R$ satisfies*
$$\mathrm{IsLabelledColumn}\; O\; b\; \bigl(\sigma \mapsto J(\sigma) - \theta.\mathrm{type}(\sigma)\bigr)\; \bigl(i \mapsto c_i.\mathrm{scaleRoots}(\operatorname{charName}_T(\psi_{w_i}))\bigr)\; S\; (\mu \otimes R).$$

*Proof.*
1. **Conjugate self-duality**: Continuity and `IsTraceNondeg` are preserved under twisting by a continuous scalar character $\mu$. By `avatar_conjGal_mul` (Module C), $\mu(cgc)\mu(g) = \chi_{\mathrm{cyc}}(g)^{2j-k'}$, so $\mu(cgc) = \chi_{\mathrm{cyc}}(g)^{2j-k'} \mu(g^{-1})$. Multiplying by $\operatorname{tr}(R(cgc)) = \chi_{\mathrm{cyc}}(g)^{1 - k} \operatorname{tr}(R(g^{-1}))$ gives
   $$\operatorname{tr}((\mu \otimes R)(cgc)) = \chi_{\mathrm{cyc}}(g)^{(2j - k') + (1 - k)} \operatorname{tr}((\mu \otimes R)(g^{-1})) = \chi_{\mathrm{cyc}}(g)^{1 - b} \operatorname{tr}((\mu \otimes R)(g^{-1})),$$
   since $(b - 1) + (2j - k') = k - 1$.
2. **Local conditions**: By Theorem C.1 (`avatarCompatAt_of_stablyUnram`), $\mu$ has `IsFiniteTypeAt`, jump $-\theta.\mathrm{type}(\sigma)$, and is unramified (hence `IsGoodAt` via `sphericalClause_of_unramified`) at every place $v \notin \Sigma_g$ (since $\psi_v = \psi_{\bar{v}} = 1$ there). Tensoring local clauses (`local_clauses_twist`) preserves `IsFiniteTypeAt`, `IsGoodAt` outside $\Sigma_g$, and shifts all jumps in $J(\sigma)$ by $-\theta.\mathrm{type}(\sigma)$.
3. **Labelled inertia**: At each chosen place $w_i$, $\psi_{\bar{w}_i} = 1$, so by `isLabelledAt_avatar` (`LevelPlacesChosen.lean:78`, deduced immediately from `avatarCompatAt_of_stablyUnram` and `IsTameExponent.pow_apply_charName`), for any `IsTameExponent` $(s, a)$, $\mu$ is killed by $X - \iota_\ell((T^a)(\operatorname{charName}_T(\psi_{w_i})))$. Since $R$ is killed by $\prod_{x \in \operatorname{roots}(c_i)} (X - \iota_\ell((T^a)(x)))$, tensoring by $\mu$ scales every root by $\iota_\ell((T^a)(\operatorname{charName}_T(\psi_{w_i}))) = \iota_\ell((T^a)(x_{\psi_{w_i}}))$, which matches the roots of $c_i.\mathrm{scaleRoots}(\operatorname{charName}_T(\psi_{w_i}))$. $\square$
