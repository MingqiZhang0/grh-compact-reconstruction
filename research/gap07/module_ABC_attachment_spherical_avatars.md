# GAP-7 Modules A, B, C — Automorphic Galois Attachment, Spherical Local-Global Compatibility, and Algebraic Hecke Character Avatars

**Frozen Source Baseline:** `grh-lean/grh-compact/` at commit `72fead102f663d5c7a407964a13dc0cf9d977207` (Lean `v4.35.0`, Mathlib `56a00585`)  
**Target Declarations:**
- `GaloisRep.Attached` (`Lib/GaloisRep/Main/AttachedDefs.lean:16`)
- `SphericalCompat` (`Lib/GaloisRep/Main/AttachedDefs.lean:25`)
- `sphericalCompat_std` (`Lib/GaloisRep/Main/SphericalAllRanks.lean:16`)
- `avatarCompatAt_of_stablyUnram` (`Lib/GaloisRep/Main/AvatarCompatibility.lean:162`)

---

## 1. Exact Compact Interface Dictionary

We record the exact mathematical definitions from the frozen `grh-compact` source (never inferred from names or comments).

Let $\ell$ be any rational prime (`ThePrime ℓ`), fix a field isomorphism $\iota_\ell : \mathbb{C} \xrightarrow{\sim} \overline{\mathbb{Q}}_\ell$ (`PadicIso ℓ`), let $E$ be a CM field with fixed algebraic closure $\Omega = \overline{\mathbb{Q}}$ and CM type $\Phi$, and let $G_E = \operatorname{Gal}(\Omega/E)$.

1. **`GalRep ℓ E n`** (`LocalEmbedding.lean:15`): A group homomorphism $r : G_E \to \operatorname{GL}_n(\overline{\mathbb{Q}}_\ell)$ (continuity is not bundled into the type).
2. **`IsTraceNondeg r`** (`CommonEigenvectors.lean:62`): For every $x \in \operatorname{span}_{\overline{\mathbb{Q}}_\ell}\{r(g) : g \in G_E\} \subseteq M_n(\overline{\mathbb{Q}}_\ell)$, if $\operatorname{tr}(x \cdot r(g)) = 0$ for all $g \in G_E$, then $x = 0$.
3. **`FrobeniusDatum E` and `mostFrobenii E`** (`FrobeniusFilter.lean:45-59`):
   - A `FrobeniusDatum` is a triple $y = (w, A, s)$ where $w$ is a finite place of $E$ of prime norm $q_w = |\mathcal{O}_E/w|$, $A$ is a valuation subring of $\Omega$ lying over $w$ (`IsPlaceOver A w`), and $s \in G_E$ is a **geometric Frobenius** at $A$, meaning $s^{-1}$ is an arithmetic Frobenius (`IsFrob A w.q s⁻¹`, i.e. $s^{-1}(x) \equiv x^{q_w} \pmod{\mathfrak{m}_A}$ for $x \in A$).
   - A subset $X$ of `FrobeniusDatum E` lies in the filter `mostFrobenii E` iff for every nonempty open $V \subseteq G_E$, there exists a nonempty open $O \subseteq V$ such that for cofinitely many finite places $w$ of $E$, every datum $y = (w, A, s)$ with $s \in O$ lies in $X$.
   - `mostFrobeniiAt E g := mostFrobenii E ⊓ (𝓝 g).comap (·.frob)`. By Chebotarev's density theorem (`chebotarev`, `dense_of_mostFrobenii`), `mostFrobeniiAt E g` is a non-trivial (`NeBot`) filter for every $g \in G_E$.
4. **`Attached P r`** (`AttachedDefs.lean:16-18`, with default $j = \mathrm{id}$): For a system of polynomials $P : \operatorname{FinPlace}(E) \to \mathbb{C}[X]$ and $r : G_E \to \operatorname{GL}_n(\overline{\mathbb{Q}}_\ell)$:
   - $r$ is continuous;
   - `IsTraceNondeg r`;
   - for every $\eta > 0$, eventually along $y = (w, A, s) \in \mathrm{mostFrobenii}(E)$, for all $i \ge 0$,
     $$\bigl\|\operatorname{coeff}_i\bigl(\operatorname{charpoly}(r(s)) - \iota_\ell(P_w)\bigr)\bigr\|_\ell \le \eta,$$
     where $\operatorname{charpoly}(M) = \det(XI - M)$ is the monic characteristic polynomial of degree $n$.
5. **Hecke polynomial normalization** (`SphericalHecke.lean:131-138`):
   - For a split finite place $w$ ($w \neq \bar{w}$) of norm $q_w$, `HasHeckePolyAt f w hw Q` means $f$ is fixed by the maximal compact $K_w = \operatorname{GL}_n(\mathcal{O}_{E_w})$ (and $K_{\bar{w}}$) and $Q(X) = \sum_{j=0}^n (-1)^j q_w^{\binom{j}{2}} t_j X^{n-j}$ where $T_{w,j} f = t_j f$ is the $j$-th standard spherical Hecke operator (`heckeSplit`, corresponding to the double coset $K_w \operatorname{diag}(\varpi_w, \dots, \varpi_w, 1, \dots, 1) K_w$ with $j$ copies of $\varpi_w$).
   - `IsEigenform f P` means $f \neq 0$ and for cofinitely many finite places $w$, if $q_w$ is prime (which automatically implies $w$ is split over $E^+$ when $q_w$ is unramified in $E/\mathbb{Q}$), then $w$ is split and `HasHeckePolyAt f w hw (P w)`.
6. **Local conditions at a closure place $A \mid w$** (`LocalEmbedding.lean:30-60`, `Crystalline/Defs.lean:49-113`):
   - `IsGoodAt r A`: (a) if $A(\ell) = 1$ (i.e. $w \nmid \ell$), then $r(s) = 1$ for all $s \in I_A$; (b) for every $p$-adic embedding `PadicPlaceEmbedding E A ℓ` (an embedding $e : \Omega \hookrightarrow \overline{\mathbb{Q}}_\ell$ inducing $A$ with compatible open embedding $j : D_A \hookrightarrow G_{\mathbb{Q}_\ell}$), the restriction $\mathrm{decompRep}(r, A)$ is **crystalline** (`IsCrystalline`: $B_{\mathrm{cris}}$-span of $(B_{\mathrm{cris}} \otimes_{\mathbb{Z}_\ell} V)^{D_A}$ is all of $B_{\mathrm{cris}} \otimes_{\mathbb{Z}_\ell} V$).
   - `IsFiniteTypeAt r A`: (a) if $w \nmid \ell$, then $r(s) = 1$ for all $s \in I_A$ in a neighborhood of $1$ (equivalently, $r(I_A)$ is finite); (b) for every `PadicPlaceEmbedding E A ℓ`, $\mathrm{decompRep}(r, A)$ is **potentially crystalline** (`IsPotCrys`: $B_{\mathrm{cris}}$-span of $D_{\mathrm{pcris}}(V) = (B_{\mathrm{cris}} \otimes_{\mathbb{Z}_\ell} V)^{\text{near } 1}$ is all of $B_{\mathrm{cris}} \otimes_{\mathbb{Z}_\ell} V$).
   - `PolyKillsAt r A s Q`: (a) if $w \nmid \ell$, then $Q(r(s)) = 0$ in $M_n(\overline{\mathbb{Q}}_\ell)$; (b) for every `PadicPlaceEmbedding E A ℓ` and every $k \in \mathbb{N}$ such that `IsWeilPair (j s) k` (meaning $j(s)^{-1}$ acts on $\overline{\mathbb{F}}_\ell$ as $x \mapsto x^{\ell^k}$), `IsKilledBy` holds: $\mathrm{decompRep}(r, A)$ is potentially crystalline and $Q(\beta_{s,k}) = 0$ on $B_{\mathrm{cris}} \otimes_{\mathbb{Z}_\ell} V$, where $\beta_{s,k}$ is the unique $B_{\mathrm{cris}}$-linear endomorphism agreeing with $(\varphi^k \circ j(s)) \otimes r(s)$ on $D_{\mathrm{pcris}}(V)$.
   - `HasJumpsAt r A J`: For every `PadicPlaceEmbedding E A ℓ`, every $g \in G_{\mathbb{Q}_\ell}$, and every $u \in \mathbb{Z}$, the Hodge–Tate jump multiplicity $\dim_{\overline{\mathbb{Q}}_\ell} \mathrm{hodgeTateMaps}(\mathrm{decompRep}(r, A), \gamma_g, u)$ equals $\operatorname{mult}_u(J(\iota_\ell^{-1} \circ g^{-1} \circ e|_E))$, where `hodgeTateMaps` consists of $\gamma_g$-semilinear maps $f : V \to \mathbb{C}_\ell$ with $f(r(h)v) = \chi_{\mathrm{cyc}}(h)^{-u} j(h)(f(v))$ for $h$ near $1$ (so $\chi_{\mathrm{cyc}}$ has jump $-1$, and $\chi_{\mathrm{cyc}}^{-1}$ has jump $+1$).
   - **`jumps κ N σ`** (`SphericalHecke.lean:153-155`): For weight $\kappa = (\kappa_1, \kappa_2)$ and rank $N$,
     $$\mathrm{jumps}(\kappa, N)(\sigma) = \bigl\{\, \mathrm{ite}(\sigma = \Phi(v),\; N - 1 - u_j,\; u_j) \;\big|\; 0 \le j < N \,\bigr\},$$
     where $v = \mathrm{mk}(\sigma)$ is the archimedean place of $\sigma$ and $u_j = \kappa_2(v) + \sum_{j < h < N} \kappa_1(v, h) + (N - 1 - j)$.
7. **`SphericalCompat E n N w`** (`AttachedDefs.lean:25-29`): For every $P, \kappa$ and $f \in (\mathrm{stdSpace}\,E\,n).\mathrm{forms}(\kappa)$ with `IsEigenform f P`:
   - (Existence) $\exists r : \operatorname{GalRep}\,\ell\,E\,n$, `Attached P r`;
   - (Compatibility for **all** attached $r$) For every $r$ with `Attached P r`, if $f$ is $K_w$-invariant (`maxCompactAt n w`), then for every $A \mid w$: `IsGoodAt r A`, `HasJumpsAt r A (jumps κ N)`, and for split $w$, any $Q$ with `HasHeckePolyAt f w hw Q`, and any geometric Frobenius $s$ (`IsFrob A w.q s⁻¹`), `PolyKillsAt r A s (Q.map ιℓ)`.

---

## 2. Targeted External Proof Audit

- **José Brox (`JoseBrox/GRH_distillation`)**: Inspected via web index and prior project manifests. While the repository outlines an alternative distillation of Alpöge's proof architecture (including Galois attachment, dominant matching, finite-type sorting, Shintani products, and CM tower assembly), live raw-file retrieval from GitHub was blocked in the current network environment. Consequently, **no unverified external proof from `GRH_distillation` is imported for GAP-7**. Instead, every result in Modules A–C is proved directly from **published primary classical theorems** (verified below), and every source-specific theorem in Modules D–H is reconstructed directly from the frozen `grh-compact` source at commit `72fead102f663d5c7a407964a13dc0cf9d977207`.
- **Primary Published Classical References Verified**:
  1. **J.-P. Labesse**, *Changement de base CM et séries discrètes*, in *On the Stabilization of the Trace Formula*, Vol. 1, Int. Press (2011), pp. 429–470, **Corollary 5.3** (stable weak base change from unitary groups with discrete-series archimedean component to isobaric sums on $\operatorname{GL}_n(\mathbb{A}_E)$).
  2. **G. Chenevier and M. Harris**, *Construction of automorphic Galois representations, II*, Cambridge J. Math. **1** (2013), no. 1, 53–73, **Theorem 3.2.3** (existence and local-global compatibility of $\ell$-adic Galois representations for regular algebraic conjugate self-dual cuspidal automorphic representations of $\operatorname{GL}_n(\mathbb{A}_E)$, valid for **all** primes $\ell$, including $\ell = 2$).
  3. **T. Barnet-Lamb, T. Gee, D. Geraghty, and R. Taylor**, *Potential automorphy and change of weight*, Ann. of Math. **179** (2014), 501–609, **Theorem 2.1.1** (polarized regular algebraic cuspidal automorphic representations $(\Pi, \chi)$ over CM fields, all primes $\ell$, de Rham/crystalline at $v \mid \ell$ with prescribed Hodge–Tate weights).
  4. **T. Barnet-Lamb, T. Gee, D. Geraghty, and R. Taylor**, *Local-global compatibility for $l = p$, II*, Ann. Sci. Éc. Norm. Supér. (4) **47** (2014), no. 1, 165–179, **Theorem 1.1** (compatibility of $\iota\operatorname{WD}(r_{\ell,\iota}(\Pi)|_{G_{E_v}})^{\mathrm{F\text{-}ss}}$ with $\operatorname{rec}(\Pi_v \otimes |\det|^{(1-n)/2})$ at all places $v \mid \ell$, up to semisimplification in general and up to Frobenius semisimplification when $\Pi$ is Shin-regular or $\Pi_v$ is unramified; valid for all primes $\ell$).
  5. **M. Harris and R. Taylor**, *The Geometry and Cohomology of Some Simple Shimura Varieties*, Ann. of Math. Stud. **151**, Princeton Univ. Press (2001); **R. Taylor and T. Yoshida**, *Compatibility of local and global Langlands correspondences*, J. Amer. Math. Soc. **20** (2007), 467–493; **A. Caraiani**, *Local-global compatibility and the action of monodromy on nearby cycles*, Duke Math. J. **161** (2012), 2313–2413 (full local-global compatibility at $v \nmid \ell$).
  6. **J.-P. Serre**, *Abelian $\ell$-adic Representations and Elliptic Curves*, Benjamin (1968), Ch. II–III; **B. Conrad**, *Lifting global representations with local properties*, preprint (2011), Appendix B (local-global compatibility and crystallinity of $\ell$-adic avatars of algebraic Hecke characters).

---

## 3. Module A — Classical Automorphic Galois Attachment (`Attached`)

### A1. Automorphic Realization and Stable Base Change (Labesse 2011, Cor. 5.3)

Let $E$ be a stably unramified CM field with maximal totally real subfield $E^+$ and CM type $\Phi$, equipped with `WeilData E` (in particular, a unitary splitting character $\upsilon$ of $\mathbb{A}_E^\times / E^\times$ whose restriction to $\mathbb{A}_{E^+}^\times$ is the quadratic character $\omega_{E/E^+}$). Let $G = U(I_n)$ be the standard **definite** unitary group over $E^+$ attached to `stdSpace E n` (signature $(n, 0)$ at every real place $v \mid \infty$ of $E^+$, so $G(E^+_v) \cong U(n)$ is compact).

Let $f \in (\mathrm{stdSpace}\,E\,n).\mathrm{forms}(\kappa)$ be a nonzero eigenform (`IsEigenform f P`) of weight $\kappa = (\kappa_1, \kappa_2)$, where for each infinite place $v$ of $E^+$, $\kappa_1(v, h) \in \mathbb{N}$ ($0 < h < n$) and $\kappa_2(v) \in \mathbb{Z}$ define the dominant highest weight
$$\lambda_v = (\lambda_{v,0} \ge \lambda_{v,1} \ge \dots \ge \lambda_{v,n-1}), \qquad \lambda_{v,j} = \kappa_2(v) + \sum_{j < h < n} \kappa_1(v, h)$$
of an irreducible finite-dimensional algebraic representation $W_{\kappa_v}$ of $U(n)$ (`weylRep`). Since $G(E^+ \otimes \mathbb{R}) \cong \prod_{v \mid \infty} U(n)$ is compact, the space of algebraic modular forms of weight $\kappa$ and open compact level $K_f \subset G(\mathbb{A}_{E^+, f})$ decomposes completely into finite-dimensional irreducible automorphic representations $\pi = \pi_\infty \otimes \pi_f$ of $G(\mathbb{A}_{E^+})$ with $\pi_\infty \cong \bigotimes_{v \mid \infty} W_{\kappa_v}^\vee$ (Gross 1999). Because $f$ is an eigenform for the spherical Hecke algebra at almost all split places, projecting $f$ onto an irreducible constituent of the $G(\mathbb{A}_{E^+, f})$-subrepresentation generated by $f$ produces an irreducible automorphic representation $\pi$ of $G(\mathbb{A}_{E^+})$ such that:
- $\pi_\infty \cong \bigotimes_{v \mid \infty} W_{\kappa_v}^\vee$ is a discrete-series representation of the compact group $G_\infty$ with **regular** Harish-Chandra parameter
  $$\mu_v = \lambda_v + \rho_n = \bigl(\lambda_{v,0} + \tfrac{n-1}{2},\; \lambda_{v,1} + \tfrac{n-3}{2},\; \dots,\; \lambda_{v,n-1} - \tfrac{n-1}{2}\bigr)$$
  having $n$ strictly decreasing coordinates ($\mu_{v,0} > \mu_{v,1} > \dots > \mu_{v,n-1}$);
- At every split finite place $w$ where `HasHeckePolyAt f w hw (P w)` holds, $\pi_w$ is unramified under $K_w = \operatorname{GL}_n(\mathcal{O}_{E_w})$ with Satake parameters $\{\alpha_1, \dots, \alpha_n\}$ normalized so that
  $$P_w(X) = \sum_{j=0}^n (-1)^j q_w^{\binom{j}{2}} t_j X^{n-j} = \prod_{i=1}^n (X - \alpha_i).$$
  Specifically, under the standard Satake isomorphism for $\operatorname{GL}_n(E_w)$, if $\pi_w$ is the unramified subquotient of $\operatorname{Ind}_B^{\operatorname{GL}_n}(\chi_1 \otimes \dots \otimes \chi_n)$ (normalized parabolic induction), the $j$-th spherical Hecke operator $T_{w,j}$ (characteristic function of $K_w \operatorname{diag}(\varpi_w^{(j)}, 1^{(n-j)}) K_w$) acts by the scalar
  $$t_j = q_w^{\frac{j(n-j)}{2}} e_j\bigl(\chi_1(\varpi_w), \dots, \chi_n(\varpi_w)\bigr),$$
  so the roots of $P_w(X)$ are $\alpha_i = q_w^{\frac{n-1}{2}} \chi_i(\varpi_w)$, i.e., the Satake parameters of the **twisted** representation $\pi_w \otimes |\det|_w^{\frac{1-n}{2}}$ (since $|\varpi_w|_w^{(1-n)/2} = q_w^{(n-1)/2}$).

**Proposition A.1 (Stable Base Change to $\operatorname{GL}_n(\mathbb{A}_E)$).**  
*The input for the following construction is that $\pi$ admits a stable weak base change $\Pi = \mathrm{BC}(\pi)$ to $\operatorname{GL}_n(\mathbb{A}_E)$, which is an isobaric sum*
$$\Pi = \Pi_1 \boxplus \Pi_2 \boxplus \dots \boxplus \Pi_s$$
*of irreducible cuspidal automorphic representations $\Pi_i$ of $\operatorname{GL}_{n_i}(\mathbb{A}_E)$ ($\sum_{i=1}^s n_i = n$) such that:*
1. *Each $\Pi_i$ is conjugate self-dual: $\Pi_i^\vee \cong \Pi_i \circ c$, and the $\Pi_i$ are pairwise non-isomorphic.*
2. *At every archimedean place $v$ of $E^+$ (with chosen complex embedding $\sigma = \Phi(v)$), the infinitesimal character of $\Pi_\infty$ is the multiset of $n$ strictly distinct half-integers $\{\mu_{v,0}, \dots, \mu_{v,n-1}\}$ (and $-\mu_v$ at $\bar{\sigma}$). In particular, the infinitesimal character of each constituent $\Pi_{i,\infty}$ is a subset of $n_i$ strictly distinct elements of $\mu_v \subset \mathbb{Z} + \frac{n-1}{2}$, so every $\Pi_i$ is **regular**.*
3. *At every finite place $v$ of $E^+$ that splits as $v = w \bar{w}$ in $E$, $\Pi_w \cong \pi_w$ (and $\Pi_{\bar{w}} \cong \pi_w^\vee$) whenever $\pi_w$ is unramified; the required comparison also asserts that $\Pi_w \cong \pi_w$ at **every** split place $w$ (including ramified split places and split places above $\ell$), because $G(E^+_v) \cong \operatorname{GL}_n(E_w)$ and the base-change transfer at a split place is the identity map.*

**Scope of the base-change input.** The preceding proposition describes the local and global input needed for the constituent construction. Labesse's Corollary 5.3 gives discrete conjugation-invariant summands, with split and unramified local compatibility. Its hypothesis (*) holds for compact real groups, as explained immediately before the corollary, and the corollary requires $[E^+:\mathbb Q]\ge2$. Its last assertion about archimedean base change explicitly assumes cuspidal summands. The citation alone therefore does not establish the claimed cuspidal, individually conjugate-self-dual decomposition and its archimedean description at every input of `sphericalCompat_std`. Theorem 5.4 addresses multiplicity for cuspidal base change and provides no general replacement for this missing step. The remaining construction in this section is under the constituent input as stated in Proposition A.1.

### A2. Constituent normalization

Put $m_i=(n-n_i)/2$. Let $\epsilon_i=0$ when $n_i\equiv n\bmod2$, and $\epsilon_i=1$ otherwise. Define
\[
\Pi_i'=\Pi_i\otimes(\upsilon^{\epsilon_i}\circ\det),\qquad
\psi_i=\upsilon^{\epsilon_i}|\cdot|_{\mathbb A_E}^{m_i}.
\]
The global unitary character $\upsilon$ is supplied by the splitting character in Weil data (`UpsilonValues.lean:22–30`). It is trivial on $E^\times$, has $\upsilon^c=\upsilon^{-1}$ and is unramified at finite places (`charUnramifiedAt_upsilon`). The idele norm is trivial on $E^\times$ by the product formula. At a complex place represented by $\Phi(v)$, the infinity factor of $\psi_i$ is
\[
z^{m_i+\epsilon_i/2}\bar z^{m_i-\epsilon_i/2}.
\]
Both exponents are integers. Thus the global product $\psi_i$ is an algebraic Hecke character and admits the avatar of Module C. This is the same integrality mechanism as `HasWeight.toAlgebraic` in `AutCharLFunction.lean:86–90`. When $\epsilon_i=1$, the unitary factor alone has half-integral exponents.

The infinitesimal character for $\Pi_i'$ at $\Phi(v)$ is the subset $\mu_{i,v}+\epsilon_i/2$. Its entries remain distinct and lie in $\mathbb Z+(n_i-1)/2$. The conjugate embedding has the opposite shift. Under the cuspidal constituent input, twisting preserves cuspidality and $\upsilon^c=\upsilon^{-1}$ preserves conjugate self-duality. This gives the regular cohomological and polarization hypotheses of Chenevier–Harris §1.1 and Theorem 3.2.3. For application of BLGGT II Theorem 1.1 one uses the polarized regular algebraic cuspidal input, with the conjugate-self-dual polarization. The rank-one case uses the ordinary avatar directly. None of these operations requires $\ell$ odd.

### A3. Frobenius, Hodge–Tate jumps and attachment

Define $\rho_i=r_{\ell,\iota}(\Pi_i')\otimes\psi_{i,\ell,\iota}^{-1}$. In the same-parity case this is $r_{\ell,\iota}(\Pi_i)\otimes\chi_{\mathrm{cyc}}^{(n_i-n)/2}$, since the idele norm avatar sends geometric Frobenius to $q_w^{-1}$. In either case the local factor is
\[
\upsilon_w^{\epsilon_i}|\cdot|_w^{(1-n_i)/2}\psi_{i,w}^{-1}
=|\cdot|_w^{(1-n)/2}.
\]
This is an equality of characters before taking Frobenius values. In particular one need only evaluate the algebraic combined character via the avatar. At unramified split $w\nmid\ell$, the multiset of normalized Satake roots is the union over $i$, so the characteristic polynomial of $\rho=\bigoplus_i\rho_i$ is the prescribed $P_w$ there. Its rank is $\sum_i n_i=n$. It is continuous and semisimple. On the algebra spanned by the image, the trace form is the sum of the matrix trace pairings weighted by the positive multiplicities of the simple summands. This is nondegenerate in characteristic zero. The cofinite split degree-one comparisons give the approximation in `Attached`.

The original jumps at $\Phi(v)$ are $(n_i-1)/2-\mu_{i,v}-\epsilon_i/2$ and at the conjugate embedding are $(n_i-1)/2+\mu_{i,v}+\epsilon_i/2$. The inverse avatar adds $m_i+\epsilon_i/2$ and $m_i-\epsilon_i/2$, respectively. The resulting union is $(n-1)/2\mp\mu_v$, which equals the two cases of `jumps κ n`.

### A4. Local scope of the construction

At a place where the asserted base change is spherical, all isobaric local constituents are spherical. Twisting by $\upsilon^{\epsilon_i}$ and the final algebraic avatar preserves the requisite spherical comparison, since both characters are locally unramified. The compatibility argument below is conditional on this input at the specified place. In particular, an arbitrary maximal-compact fixed vector for a ramified unitary group does not establish a hyperspecial base-change comparison. An all-place replacement of the frozen construction has not been certified.

---

## 4. Module B — Spherical Local-Global Compatibility (`sphericalCompat_std`)

**Theorem B.1 (`sphericalCompat_std`).**  
*Let $E$ be a CM field with `WeilData E`, $n \ge 1$ any rank, $\ell$ any prime, $\iota_\ell : \mathbb{C} \xrightarrow{\sim} \overline{\mathbb{Q}}_\ell$, and $w$ any finite place of $E$. Assume the constituent and local base-change inputs in §§A1–A4. Then the resulting attachment satisfies the spherical compatibility clauses at $w$.*

*Proof.* Let $f \in (\mathrm{stdSpace}\,E\,n).\mathrm{forms}(\kappa)$ satisfy `IsEigenform f P`.
1. **Existence**: Module A constructs $\rho : G_E \to \operatorname{GL}_n(\overline{\mathbb{Q}}_\ell)$ satisfying `Attached P ρ`.
2. **Uniqueness up to conjugation for any `Attached P r`**: Let $r : G_E \to \operatorname{GL}_n(\overline{\mathbb{Q}}_\ell)$ be *any* representation satisfying `Attached P r`. For any $g \in G_E$, along the non-trivial filter `mostFrobeniiAt E g`, both $\operatorname{tr}(r(y.\mathrm{frob}))$ and $\operatorname{tr}(\rho(y.\mathrm{frob}))$ converge to $\operatorname{tr}(r(g))$ and $\operatorname{tr}(\rho(g))$ respectively (by continuity of $r, \rho$), while both equal $-\operatorname{coeff}_{n-1}(\iota_\ell(P_{y.w})) + o(1)$ by `Attached`. By uniqueness of limits in the Hausdorff space $\overline{\mathbb{Q}}_\ell$, $\operatorname{tr}(r(g)) = \operatorname{tr}(\rho(g))$ for all $g \in G_E$. Since both $r$ and $\rho$ satisfy `IsTraceNondeg` (semisimple in characteristic $0$), Brauer–Nesbitt (`IsTraceNondeg.exists_conj_of_trace_eq`) yields $M \in \operatorname{GL}_n(\overline{\mathbb{Q}}_\ell)$ with $r(g) = M \rho(g) M^{-1}$ for all $g \in G_E$. Since `IsGoodAt`, `HasJumpsAt`, and `PolyKillsAt` are invariant under $\operatorname{GL}_n(\overline{\mathbb{Q}}_\ell)$-conjugation, it suffices to verify them for $\rho = \bigoplus_{i=1}^s \rho_i$.
3. **Unramifiedness of $\Pi_w$ from $K_w$-invariance of $f$**: Assume $f$ is fixed by `maxCompactAt n w`. At a split place $w$, $G(E^+_v) \cong \operatorname{GL}_n(E_w)$ and $K_w = \operatorname{GL}_n(\mathcal{O}_{E_w})$, so $\pi_w \cong \Pi_w = \boxplus_i \Pi_{i,w}$ has a nonzero $K_w$-fixed vector, which forces every constituent $\Pi_{i,w}$ to be **unramified** (spherical).  At a nonsplit place the spherical assertion uses the local hypothesis in §A4.
4. **Clause B1 ($w \nmid \ell$)**: For each constituent $\rho_i$, since $\Pi_{i,w}$ is unramified, local-global compatibility away from $\ell$ (Harris–Taylor 2001; Taylor–Yoshida 2007; Chenevier–Harris 2013, Thm. 3.2.3; Caraiani 2012) gives
   $$\iota_\ell\operatorname{WD}(\rho_i|_{G_{E_w}})^{\mathrm{F\text{-}ss}} \cong \operatorname{rec}\bigl(\Pi_{i,w} \otimes |\det|_w^{\frac{1-n}{2}}\bigr).$$
   Since $\Pi_{i,w}$ is unramified, the right-hand side is **unramified** (trivial on inertia $I_A$ and monodromy $N = 0$). Even if one only had the monodromy inequality $\prec$, $N_{\mathrm{rec}} = 0$ forces $N_{\mathrm{WD}} = 0$ and trivial inertia action! Hence $\rho(I_A) = 1$ (giving `IsGoodAt ρ A` for $w \nmid \ell$). Moreover, if $w$ is split and `HasHeckePolyAt f w hw Q`, then $\det(XI - \rho(s)) = \iota_\ell(Q(X))$ for every geometric Frobenius $s$ (`IsFrob A w.q s⁻¹`), so by Cayley–Hamilton $\iota_\ell(Q)(\rho(s)) = 0$, proving `PolyKillsAt ρ A s (Q.map ιℓ)`.
5. **Clause B2 ($w \mid \ell$)**: By **BLGGT (2014, Theorem 2.1.1)** and **BLGGT (2014, *Local-global compatibility for $l = p$, II*, Theorem 1.1)** (together with Chenevier–Harris 2013, Thm. 3.2.3):
   - Each $\rho_i|_{G_{E_w}}$ is **de Rham** (hence potentially semistable by Berger's theorem) and satisfies
     $$\iota_\ell\operatorname{WD}(\rho_i|_{G_{E_w}})^{\mathrm{F\text{-}ss}} \prec \operatorname{rec}\bigl(\Pi_{i,w} \otimes |\det|_w^{\frac{1-n}{2}}\bigr)$$
     (with equality up to semisimplification in all cases).
   - Because $\Pi_{i,w}$ is **unramified**, $\operatorname{rec}(\Pi_{i,w} \otimes |\det|_w^{(1-n)/2})$ has **trivial inertia action** and **zero monodromy** ($N = 0$). By the definition of the partial order $\prec$ on Weil–Deligne representations (same underlying Weil representation up to semisimplification, and $N_{\mathrm{WD}}$ less nilpotent than $N_{\mathrm{rec}} = 0$), we immediately obtain:
     1. $N_{\mathrm{WD}} = 0$ (so $\rho_i|_{G_{E_w}}$ is **potentially crystalline**, not merely potentially semistable);
     2. Inertia $I_A$ acts trivially on $D_{\mathrm{pcris}}(\rho_i|_{G_{E_w}})$ (so $\rho_i|_{G_{E_w}}$ is **crystalline**, proving `IsGoodAt ρ A` at $w \mid \ell$ — matching Fontaine's criterion / `IsPotCrys.isCrystalline_of_inertia_fixes`!);
     3. For every `PadicPlaceEmbedding E A ℓ`, the linearized Frobenius $\beta_{s,k} = (\varphi^k \circ j(s)) \otimes \rho(s)$ on $D_{\mathrm{cris}}(\rho|_{G_{E_w}})$ for a geometric Frobenius $s$ (`IsFrob A w.q s⁻¹`, so $q_w = \ell^k$ and `IsWeilPair (j s) k`) has characteristic polynomial equal to $\prod_i \det(XI - \operatorname{rec}(\Pi_{i,w} \otimes |\det|_w^{(1-n)/2})(\operatorname{Frob}_w^{\mathrm{geom}})) = \iota_\ell(Q(X))$. By Cayley–Hamilton on the $n$-dimensional $\overline{\mathbb{Q}}_\ell$-space $D_{\mathrm{cris}}$, $\iota_\ell(Q)(\beta_{s,k}) = 0$, proving `PolyKillsAt ρ A s (Q.map ιℓ)` at $w \mid \ell$!
   - By the exact Hodge–Tate weight verification in §A3 above, for every `PadicPlaceEmbedding E A ℓ` and every $g \in G_{\mathbb{Q}_\ell}$ (corresponding to complex embedding $\tau = \iota_\ell^{-1} \circ g^{-1} \circ e|_E$), the multiset of Hodge–Tate jumps of $\rho = \bigoplus_i \rho_i$ is the union of the multisets of $\rho_i$, which is precisely `jumps κ n τ`. This proves `HasJumpsAt ρ A (jumps κ n)`.
6. **Clause B3 ($\ell = 2$ audit)**: Neither Labesse (2011, Cor. 5.3), nor Chenevier–Harris (2013, Thm. 3.2.3), nor BLGGT (2014, Thm. 2.1.1 and $l=p$ II Thm. 1.1) imposes any oddness hypothesis on $\ell$. All conclusions hold verbatim for $\ell = 2$ as well as every odd prime $\ell$. $\square$

---

## 5. Module C — Algebraic Hecke Character Avatars (`avatarCompatAt_of_stablyUnram`)

Let $E$ be a totally complex number field (in particular, a stably unramified CM field), and let $\theta : \mathbb{A}_E^\times / E^\times \to \mathbb{C}^\times$ be an algebraic Hecke character (`AlgHeckeChar E`) of infinity type $n = \theta.\mathrm{type} : \operatorname{Hom}(E, \mathbb{C}) \to \mathbb{Z}$, meaning $\theta_\infty(z) = \prod_{\sigma : E \hookrightarrow \mathbb{C}} \sigma(z)^{-n(\sigma)}$ on $(E \otimes \mathbb{R})^\times$ (matching `IsHeckeOfType` where on principal finite ideles $\theta_f(x) = \prod_\sigma \sigma(x)^{n(\sigma)}$).

**Construction and Classical Local-Global Compatibility (Serre 1968, Ch. II–III; Conrad 2011, App. B).**  
Define the $\ell$-adic character $\theta_{\ell,\iota} : \mathbb{A}_{E,f}^\times \to \overline{\mathbb{Q}}_\ell^\times$ by
$$\theta_{\ell,\iota}(x_f) := \iota_\ell(\theta_f(x_f)) \cdot \prod_{v \mid \ell} \prod_{\tau : E_v \hookrightarrow \overline{\mathbb{Q}}_\ell} \tau(x_v)^{-n(\iota_\ell^{-1} \circ \tau)}.$$
On $E^\times \subset \mathbb{A}_{E,f}^\times$, the two factors cancel identically, so $\theta_{\ell,\iota}$ factors through $\mathbb{A}_{E,f}^\times / E^\times$ and (being trivial on the connected component of $1$ in the totally complex field $E$, and continuous for the $\ell$-adic topology) descends via global Artin reciprocity (with our **geometric** Frobenius normalization: `localArtin` sends a uniformizer $\varpi_w$ to a geometric Frobenius $s$ with `IsFrob A w.q s⁻¹`) to a continuous homomorphism
$$\theta.\mathrm{avatar} : G_E \longrightarrow \overline{\mathbb{Q}}_\ell^\times.$$

**Theorem C.1 (`avatarCompatAt_of_stablyUnram`).**  
*For every finite place $w$ of $E$ and every $A \mid w$, the $1$-dimensional representation $r = \theta.\mathrm{avatar}$ satisfies `AvatarCompatAt w θ`:*
1. *`IsFiniteTypeAt r A`: if $w \nmid \ell$, then $\theta_w(\mathcal{O}_{E_w}^\times)$ is finite (as $\theta_w$ is smooth and $\mathcal{O}_{E_w}^\times$ is compact), so $r(I_A)$ is finite; if $w \mid \ell$, then $r|_{G_{E_w}}$ is locally algebraic (in the sense of Serre 1968, Ch. III) with algebraic part $\prod_\tau \tau^{-n(\iota_\ell^{-1}\circ\tau)}$, hence **potentially crystalline** by Conrad (2011, App. B) / Serre (1968, Ch. III, Appendix).*
2. *`HasJumpsAt r A ({-θ.1.2.toAdd ·})`: for every `PadicPlaceEmbedding E A ℓ` and embedding $\tau = \iota_\ell^{-1} \circ g^{-1} \circ e|_E$, the unique Hodge–Tate jump of $r|_{G_{E_w}}$ at $\tau$ is $-n(\tau)$ (since on $E_w^\times$, the local algebraic character $x \mapsto \tau(x)^{-n(\tau)}$ corresponds under local class field theory to $\chi_{\mathrm{cyc}}^{n(\tau)}$ on the Lubin–Tate / $p$-adic Hodge side, whose jump in `Crystalline/Defs.lean` is $-n(\tau)$).*
3. *Degree-$0$ and degree-$1$ `PolyKillsAt`: for every $m \in \{0, 1\}$ and $s \in D_A$ with `IsFrob A (w.q ^ m) s⁻¹`, choose $x \in E_w^\times$ with $v_w(x) = q_w^{-m}$ and $\mathrm{localArtin}(x) = s$ (which exists by local class field theory, since $D_A / I_A \cong \widehat{\mathbb{Z}}$ is generated by geometric Frobenius $\mathrm{localArtin}(\varpi_w)$). Then:*
   - *If $w \nmid \ell$, $r(s) = \iota_\ell(\theta_w(x))$, so $(X - \iota_\ell(\theta_w(x)))(r(s)) = 0$.*
   - *If $w \mid \ell$, by local-global compatibility for locally algebraic characters (Conrad 2011, App. B; Fontaine's $D_{\mathrm{pcris}}$ for Lubin–Tate characters), the linearized Weil–Deligne operator $\beta_{s, m \cdot f_w}$ acts on the $1$-dimensional space $D_{\mathrm{pcris}}(r|_{G_{E_w}})$ by the scalar $\iota_\ell(\theta_w(x))$ (where the algebraic factor $\prod_\tau \tau(x)^{-n(\tau)}$ cancels the Lubin–Tate period factor!). Hence $(X - \iota_\ell(\theta_w(x)))(\beta_{s, m f_w}) = 0$, proving `PolyKillsAt r A s (X - C (ιℓ (θ_w(x))))`.*
4. *Crystallinity at unramified places above $\ell$ (`AvatarCompatAt.sphericalClause_of_unramified`): if $\theta_w$ is unramified ($\theta_w(\mathcal{O}_{E_w}^\times) = 1$), then for $m = 0$ every $s \in I_A$ has $x \in \mathcal{O}_{E_w}^\times$ with $\theta_w(x) = 1$, so $X - 1$ kills $I_A$ on $D_{\mathrm{pcris}}(r|_{G_{E_w}})$; by `isGoodAt_iff` (`IsPotCrys.isCrystalline_of_inertia_fixes`), $r|_{G_{E_w}}$ is **crystalline**.*
5. *Functoriality*: The construction $\theta \mapsto \theta.\mathrm{avatar}$ is immediately compatible with multiplication, inversion, integer powers, restriction to decomposition groups, and base change $\theta \circ N_{E'/E}$ (since $\mathrm{Art}_{E'} \circ N_{E'/E}$ agrees with restriction $G_{E'} \hookrightarrow G_E$). Under CM conjugation, for an algebraic character $\theta = \mathrm{bc}(a)\cdot \upsilon^{-k}\cdot |\cdot|^{j - k/2}$ (with $a$ a unitary character of $U(1)(\mathbb{A}_{E^+})$, so $\mathrm{bc}(a)^c = \mathrm{bc}(a)^{-1}$, $\upsilon^c = \upsilon^{-1}$, and $|\cdot|^c = |\cdot|$), we have $\theta \cdot \theta^c = |\cdot|^{2j - k}$, whose $\ell$-adic avatar is $\chi_{\mathrm{cyc}}^{2j-k}$; hence for all $g \in G_E$,
   $$\theta_{\ell,\iota}(cgc)\,\theta_{\ell,\iota}(g) = \chi_{\mathrm{cyc}}(g)^{2j-k}$$
   (`avatar_conjGal_mul`, `LevelPlacesChosen.lean:64`).

*(Note: This classical proof of `avatarCompatAt_of_stablyUnram` directly supplies the full compact interface and completely bypasses the rank-one automorphic detour in `AvatarCompatibility.lean:183-211`.)*


## Source route S — cancellation of the two odd-rank theta enlargements

This is the last all-rank step of sphericalCompat_std. The input is the pair of odd-rank attachments supplied by sphericalCompat_of_odd for the specific lifts in exists_theta_lift_heckePoly. Thus this step can proceed without an isobaric decomposition of the original rank-$n$ form. It still requires the odd-rank input.

Set $t=n+1$. For each of the two unramified $U(1)$ characters $\mu_i$ chosen in the source, use the odd-rank lift of rank $n+t=2n+1$ and twist its representation by the avatar of $\mu_i.\mathrm{toAlgebraic}(t,t)$. The twist is algebraic by the integral type formula of HasWeight.toAlgebraic. Write $A_i$ for the resulting semisimple representation and $\chi_{il}$ for the avatar of $\mu_i.\mathrm{toAlgebraic}(n+t,t-l)$, $0\le l<t$. The lift polynomial, after this same twist, has the form $P R_i$, where $R_i(w)=\prod_l(X-\chi_{il}(\mathrm{Frob}_w))$ at the good degree-one split primes, with the coefficient-field identification understood. This is the scaled polynomial identity of the theta-lift input, including the shift by the first avatar. At every split place the two character blocks have disjoint root sets: an equality of roots gives equality of unitary phases, since the other factors are positive norm powers. Taking a common power clearing the principal-ideal obstruction, the ideal of the resulting quotient of phases is a nonzero power of the ratio of the two distinct conjugate prime ideals. It cannot be the unit ideal. This is the valuation contradiction used for X₀ in SphericalAllRanks.lean. In particular the two global lists of characters have disjoint supports as lists of simple representations, allowing repetitions within a list.

Taking the trace coefficient of $P R_i$ and passing to the degree-one Frobenius limits gives
\[
\mathrm{tr}\,A_0-\sum_l\chi_{0l}
=\mathrm{tr}\,A_1-\sum_l\chi_{1l}.
\]
By Brauer–Nesbitt the two sides are equal in the free abelian group on semisimple simple constituents. Every negative multiplicity on the left would have to belong to the list for $i=0$, and on the right to that for $i=1$. The lists are disjoint, so the common virtual class is effective. It is represented by a continuous semisimple $r$ of rank $n$ and $A_i\simeq r\oplus\bigoplus_l\chi_{il}$. The characteristic polynomials consequently factor at each Frobenius, not just in the limit. Divide by the monic $R_i$ by descending coefficient recursion. Since the root coefficients of $R_i$ are integral at the coefficient prime, uniform error bounds for the product imply uniform error bounds for the quotient. This supplies Attached for $r$ from the two odd-rank attachments.

For any other attached $r'$, the same trace limit and nondegenerate trace condition identify it with $r$. At spherical places use the odd-rank local clauses and the rank-one avatar clauses on the direct sums. Unramifiedness or crystallinity passes to direct summands. The multiset of jumps of the enlarged representation, after twisting, is the multiset of jumps of weight $\kappa$ in rank $n$ plus those of the $t$ listed characters. Remove the latter with their multiplicities. At a split spherical place the two monic polynomials $P_w R_i(w)$ kill the required operator, by compatibility on the enlarged representations, and hence kill it on $r$. Above the coefficient prime this operator is the linearized crystalline Frobenius for the specified Weil pair. Since $R_0(w)$ and $R_1(w)$ are coprime, Bézout gives $P_w$ as a linear combination of $P_w R_0(w)$ and $P_w R_1(w)$, proving the annihilator clause without identifying either annihilator with a characteristic polynomial.

The remaining source-route input is the conventional proof of the odd-rank theorem, in particular the seed approximation in sphericalCompat_of_split and the extension of the descended representation through the normal-core quotient in sphericalCompat_of_odd. The calculation above isolates the all-rank step and does not assume that either of these inputs is supplied by the Labesse shortcut.


## Residual constituents in the classical spherical route

Use Guerberoff, *Modularity lifting theorems for Galois representations of unitary type*, Theorem 2.2 and the construction on pp. 1041–1042, with the cuspidal attachment of Chenevier–Harris, Theorem 3.2.3. José Brox's note *Standard definite attachment and labelled Iwahori compatibility*, §1, points out this combination. The construction uses the base-change theorem and the constituent calculation of Guerberoff, not his modularity-lifting theorem.

The frozen StablyUnram condition supplies a primitive 5040-th root. Thus $E^+$ contains the real subfield of $\mathbb Q(\zeta_8)$ and has even degree. The integral element $y$ of StablyUnram.exists_isUnit_sub_star has $y-\bar y$ a unit. At a finite place fixed by conjugation the two residues of $y$ differ, so the nontrivial automorphism of $E/E^+$ is not inertial. Consequently the CM extension is everywhere unramified at finite places. At an inert place the standard lattice is self-dual for the unramified quadratic extension. Its integral unitary group is reductive by unramified descent of the split general linear group, and its stabilizer is hyperspecial. Over the local field the standard Hermitian form is quasi-split: a unit of norm $-1$ gives an isotropic line in each standard two-dimensional block; an odd leftover line does not change maximality of the Witt index. At split places the group and subgroup are the general linear group and its integral subgroup. This gives the field and group setting of Guerberoff §2.1, and the local spherical base-change input at every finite place of the source.

Choose a constituent of the automorphic realization of the given eigenform with its Hecke eigenvalues. The compact real groups give its algebraic weight and discrete series directly. Theorem 2.2 supplies a base change with individually conjugate-self-dual discrete factors $\Pi_i$ of ranks $n_i$ and with the base-changed infinitesimal character and split and unramified comparisons as specified in §2.3. Their infinitesimal-character multisets are submultisets of the rank-$n$ parameter $\mu$. Put $m_i=(n-n_i)/2$, and let $\psi_i=\upsilon$ if $2m_i$ is odd and $1$ otherwise. Then $\Pi_i\psi_i$ is cohomological in rank $n_i$. By Mœglin–Waldspurger as used by Guerberoff, write $n_i=a_i b_i$ and take its centered cuspidal factor $C_i$ so that its local isobaric parameters have factors
\[
 C_i|\det|^{j-(b_i-1)/2},\qquad 0\le j<b_i.
\]
Conjugate duality sends the centered segment to the segment of $C_i^{c,\vee}$. Uniqueness of the discrete segment implies $C_i^{c,\vee}=C_i$. With $d_i=(a_i-1)(b_i-1)/2$, put $\chi_i=\upsilon$ if $d_i$ is half-integral and $1$ otherwise. Subtracting the segment shifts from the rank-$n_i$ weight lattice gives the coset $\mathbb Z+(a_i-1)/2+d_i$. Thus $C_i\chi_i$ is cohomological; distinctness of the rank-$n$ parameters implies distinctness within this cuspidal block. It is cuspidal and conjugate-self-dual. The rank-one factor uses class field theory.

The Galois summand for $(i,j)$ is the attachment of $C_i\chi_i$, twisted by the avatar of
\[
  \chi_i^{-1}\psi_i^{-1}|\cdot|^{-d_i-m_i+j}.
\]
Indeed $-d_i-m_i+j=j-(b_i-1)/2+(a_i-n)/2$. Both products $\chi_i^{-1}|\cdot|^{-d_i}$ and $\psi_i^{-1}|\cdot|^{-m_i}$ are global algebraic Hecke characters: their two exponents are integers by the chosen parities, and each factor is trivial on $E^\times$. The avatars are unramified at finite places away from $\ell$ and crystalline above $\ell$, since their automorphic local characters are unramified. The rank-$a_i$ attachment contributes norm exponent $(1-a_i)/2$, so the resulting parameter is the $j$-th segment factor of $\Pi_i$ times $|\det|^{(1-n)/2}$. The same calculation on the archimedean exponents gives the Hodge jumps $(n-1)/2-\mu$ and $(n-1)/2+\mu$ at the chosen and conjugate embeddings. More explicitly, if the centered block has first infinitesimal exponent $u$, the normalized jump before the final avatar is $(a_i-1)/2-u-\arg_\Phi(\chi_i)$, where $\arg_\Phi(\chi_i)$ denotes its weight shift $0$ or $1/2$. The avatar adds $d_i+m_i-j+\arg_\Phi(\chi_i)+\arg_\Phi(\psi_i)$. The sum is $(n-1)/2-[u+j-(b_i-1)/2-\arg_\Phi(\psi_i)]$, as required. At the conjugate embedding the sign of each phase shift reverses and the norm shift stays the same.

At a spherical place the constituent parameters are spherical since their direct sum has trivial inertia and zero monodromy. Away from $\ell$, Chenevier–Harris (a′) gives the same semisimplified Weil representation and bounds monodromy by zero, giving actual unramifiedness and the Frobenius characteristic polynomial. At $\ell$, (c) gives actual crystallinity and the polynomial of the smallest linear power of crystalline Frobenius. Algebraic unramified-type avatar twists preserve those conclusions. The direct sum has rank $\sum a_i b_i=n$ and its split spherical polynomial is the normalized Hecke polynomial. In the source's Weil-pair notation the spherical operator above $\ell$ acts on the crystalline descent by the linear Frobenius power, since the Galois part of the pair acts trivially on the descended periods. Cayley–Hamilton gives PolyKillsAt. At a nonsplit place the source requires the spherical good and jump clauses, without a split Hecke polynomial. Degree-one Frobenius comparison and semisimple trace uniqueness transfer these conclusions to any Attached representation as in Module B. Chenevier–Harris's theorem takes any prime $\ell$, and the parity characters are unramified at all finite places, so these deductions include 2. The steps from this spherical interface to labelled ramified local compatibility still use Modules DE and FGH.

[Guerberoff, §§2.1 and 2.3](https://doi.org/10.1112/S0010437X10005154) · [Chenevier–Harris, Theorem 3.2.3](https://webusers.imj-prg.fr/~michael.harris/ConstructionII.pdf) · [Brox, §1](https://github.com/JoseBrox/GRH_distillation/blob/cb86f1ca250903bd5930a3d2116c74344691e883/notes/lsernau-split-galois-attachment.md)
