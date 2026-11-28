# Inner-Form Trace Transfer for Good Forms via Two Split Supercuspidal Places

**Status:** Independently Verified Mathematical Repair (Validated External Proof Reuse + Classical Literature Foundation)  
**Target Compact Declarations (`grh-compact/src/`, commit `72fead102f663d5c7a407964a13dc0cf9d977207`):**
- `Data.trace_heckeOnGood_eq` (`New/Trace/GoodFormTransfer.lean`, line 56)
- `Data.det_heckeOnGood_eq` (`New/Trace/GoodFormTransfer.lean`, line 94)
- `Data.goodForms_inf_eigenPart_eq_bot` (`New/Trace/GoodFormTransfer.lean`, line 103)
- `Data.finrank_rows_eq_finrank_goodForms` (`New/Trace/GoodFormTransfer.lean`, line 116)
- `Data.finrank_rows_le_mass` (`New/Filling/RowDimension.lean`, line 15)

**Bypassed Compact Declarations (No Longer Necessary for Trace Transfer):**
- `Data.HasRigidLabels`, `Data.hasRigidLabels_spaceW`, `Data.hasRigidLabels_spaceY_zero` (`New/Trace/LabelRigidity.lean`)
- `exists_labelIdem_eq_off_irreducible` (`New/Trace/BadShare.lean`, line 64)
- `Data.occurringLabels_subsingleton` (`New/GaloisRep/LabelUniqueness.lean`, line 23) as an input to trace transfer

**External Proof Provenance & Classical Foundation:**
- **Credited External Reconstruction:** José Brox, *Good-form multiplicities from two split cuspidal types*, `JoseBrox/GRH_distillation`, `notes/lsernau-good-form-multiplicities.md`, commit `cb86f1ca250903bd5930a3d2116c74344691e883` (SHA-256: `45fe8a086d2cc73862e8757507580d9c15c6ce84cb38606d8456502cab94348a`). Brox's note was pinned against the original `grh/src/` edition; the proof below is independently verified and adapted directly to the frozen `grh-compact/src/` definitions.
- **Primary Classical References:**
  - M. Harris and J.-P. Labesse, *Conditional base change for unitary groups*, Asian J. Math. **8** (2004), no. 4, 653–684 (author manuscript `harlab.pdf`, SHA-256: `ad415daf2d3c7faa317c6d9957cca191557f70df25fea69dffb8fd59774e3610`): Propositions 1.8.1, 1.10.6, Theorems 3.1.5, 3.1.6, and Proposition 3.1.7.
  - J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. **80** (1955), 402–447 (Theorems 2, 9, 12–14).
  - L. Clozel and P. Delorme, *Le théorème de Paley–Wiener invariant pour les groupes de Lie réductifs II*, Ann. Sci. École Norm. Sup. (4) **23** (1990), 193–228.
  - J.-P. Labesse, *Cohomologie, stabilisation et changement de base*, Astérisque **257** (1999).
  - S. Salamanca-Riba, *On the unitary dual of real reductive Lie groups and the $A_{\mathfrak{q}}(\lambda)$ modules: the strongly regular case*, Duke Math. J. **96** (1998), 521–546.
  - B. H. Gross, *Algebraic modular forms*, Israel J. Math. **113** (1999), 61–93.

---

## 1. The Cross-GAP Dependency in Theorem B

In the frozen compact source `grh-compact/src/`, Theorem B (`Data.enough_forms` in `New/Endgame/ShortAndEnough.lean`) depends on the following chain:

1. `Data.trace_heckeOnGood_eq` (`New/Trace/GoodFormTransfer.lean:56`) at $p = 1$,
2. $\longrightarrow$ `Data.finrank_rows_eq_finrank_goodForms` (`New/Trace/GoodFormTransfer.lean:116`) at $j = D.m$ (where $W_m = D.\mathrm{spaceW}\,D.m$ is positive definite, `IsStd`),
3. $\longrightarrow$ `Data.finrank_rows_le_mass` (`New/Filling/RowDimension.lean:15`), giving $d_R = \dim_\C(\mathrm{rows}) \le |\GG|\,\mathrm{besselDegree}\,\mathrm{mass}(E, r)$,
4. $\longrightarrow$ `Fits.exists_translate_finrank_comap_le` and `Data.ramifiedColumns_fill_rows` (`New/Filling/Moments.lean`, `New/Filling/FillingTheorem.lean`),
5. $\longrightarrow$ `Data.enough_forms` (`New/Endgame/ShortAndEnough.lean:173`).

**Missing Inference in Prior Theorem B Exposition:**  
In the prior Theorem B reconstruction (`paper/Theorem_B.tex`, Proposition 2.3; `research/enough_forms/enough_forms.md`, "Row dimension"), the local analytic chains of GAP-3 were reconstructed in full, but the step `Data.finrank_rows_eq_finrank_goodForms` — asserting that $\dim_\C(D.\mathrm{rows}) = \dim_\C(D.\mathrm{goodForms}(W_m))$ — was invoked by a one-sentence reference to "trace transfer for the identity Hecke operator" without supplying either a conventional proof or a verified classical reference. Because `New/Trace/GoodFormTransfer.lean` was recorded as an unresolved `BLOCKING` component of GAP-5 (and in the Lean source depended further on `New/Trace/LabelRigidity.lean` $\to$ `New/GaloisRep/LabelUniqueness.lean` in GAP-7 and lift injectivity in GAP-5), **local GAP-3 closure** did not yet yield **transitive mathematical closure of Theorem B**.

The mathematical repair below closes this exact dependency — and in fact establishes the full Hecke trace, determinant, and eigensystem-multiplicity comparison of `New/Trace/GoodFormTransfer.lean` — directly from the compact definitions and Harris–Labesse (2004), completely bypassing `LabelRigidity.lean`.

---

## 2. Compact Datum Verification and Finite Cuspidal Types

Fix an admissible datum $D : \mathrm{Data}\,P$ (`New/Data/AdmissibleData.lean`). Recall its exact compact-source parameters:
- $E = K(\zeta_{N_1})$ is a CM field with maximal totally real subfield $E^+$ of even degree $f = [E^+ : \Q]$ (since $m = 2^{e+1}$, $s = 22(e+1) \ge 22$, so $4 \mid \varphi(2^s) \mid f$).
- The rank is $r = D.r = 3^{e_r + 1}$ (`Data.r_pow`, odd) with basis index set `D.RowIndex` of cardinality $r$.
- $D.g : \mathrm{Fin}\,2 \to \N$ specifies two **distinct** rational primes $g_0 \neq g_1$ (`g_prime`, `g_injective`) satisfying $g_i \equiv 1 \pmod{N_1 d}$ (`g_modEq_one`), so both $g_0$ and $g_1$ split completely in $E$.
- For each $i \in \{0, 1\}$, `D.ChosenPlace i` is a set of $f$ pairwise nonconjugate finite places of $E$ above $g_i$ (`card_chosenPlace`, `isConjApart_chosen` in `New/Data/ChosenPlaceLevels.lean`). Each chosen place $w \in D.\mathrm{ChosenPlace}\,i$ lies over a finite place $v_w$ of $E^+$ that **splits** in $E/E^+$ (since $\bar{w} \neq w$), with residue field $k_w \cong \F_{g_i}$. Because $g_0 \neq g_1$, any $v_0$ below $w_0 \in D.\mathrm{ChosenPlace}\,0$ and any $v_1$ below $w_1 \in D.\mathrm{ChosenPlace}\,1$ have distinct residue characteristics and are therefore **distinct split places of $E^+$**.
- The finite residue group is $\GG = \prod_{i \in \{0,1\}} \prod_{w \in D.\mathrm{ChosenPlace}\,i} \GL_r(k_w)$ (`IndexTypes.lean:302`), and `D.chosenLevel` $= \mathrm{levelOf}(D.\mathrm{chosen}, \bot)$ (`ChosenPlaceLevels.lean:44`) is the open compact subgroup of $U(I_r)(\A_{E^+,f})$ equal to the maximal compact $K_v = U(I_r)(\OO_{E^+_v})$ at every finite place $v \nmid g_0 g_1$, and to the principal congruence subgroup $K_v^+ = 1 + \varpi_w M_r(\OO_{E_w}) \subset K_v = \GL_r(\OO_{E_w})$ at every split place $v \mid g_0 g_1$ (under the $w$-component identification $U(I_r)(E^+_v) \cong \GL_r(E_w)$).

### 2.1. Green's Convention and Cuspidality of Primitive Labels

In `Lib/LocalGL/Green/FrobeniusOrbits.lean` (lines 25–63) and `New/Trace/BadShare.lean` (lines 29–57):
- Fix an injective multiplicative character $T = \mathrm{faithfulChar}(k_w) : \overline{k}_w^\times \hookrightarrow \C^\times$.
- A **label** (`IsLabel r c`) is a monic, squarefree polynomial $c \in k_w[X]$ of degree $r$ with $c(0) \neq 0$.
- A **primitive label** (`IsPrimitiveLabel r c`) is an irreducible label $c$ of degree $r$ possessing a root $\xi \in \overline{k}_w^\times$ of exact multiplicative order $q^r - 1$ ($q = |k_w| = g_i$).
- Since $T|_{\F_{q^r}^\times}$ generates $\widehat{\F_{q^r}^\times}$, writing $T(\xi) = \exp(2\pi i/(q^r - 1))^a$ gives $\gcd(a, q^r - 1) = 1$. Hence the attached character $\theta_\xi = T^a|_{\F_{q^r}^\times}$ (`thetaChar`) has exact order $q^r - 1$. In particular, $\theta_\xi$ is **regular** of degree $r$: its Frobenius orbit $\{\theta_\xi, \theta_\xi^q, \dots, \theta_\xi^{q^{r-1}}\}$ has full size $r$ (if $\theta_\xi^{q^j} = \theta_\xi$ with $0 < j < r$, then $(q^r - 1) \mid (q^j - 1)$, impossible).
- For an irreducible label $c$ of degree $r$, `labelChar T c` equals `greenTau T c` $= (-1)^r (\mathrm{greenCuspidal}\,k_w\,\theta_\xi)_r$. By Green (1955, Theorems 2, 9, 12–14; also formalized in `Lib/LocalGL/Green/CuspidalFunction.lean`, `isCuspidal_greenCuspidal`), $\Xi_c = \tau_c$ is the character of an **irreducible cuspidal representation** $\tau_c$ of $\GL_r(k_w)$ of degree $\prod_{a=1}^{r-1}(q^a - 1)$, meaning its space of invariants $\tau_c^{N_P(k_w)}$ (equivalently coinvariants) under the unipotent radical of every proper parabolic subgroup $P \subsetneq \GL_r$ vanishes.
- The central idempotent attached to any label $c$ is
  $$e_c = \mathrm{labelIdem}(c) = \frac{\Xi_c(1)}{|\GL_r(k_w)|} \sum_{g \in \GL_r(k_w)} \overline{\Xi_c(g)}\, g \in \C[\GL_r(k_w)],$$
  which projects onto the $\Xi_c$-isotypic component in any finite-dimensional representation of $\GL_r(k_w)$.

By `Data.goodTupleFamilies` (`IndexTypes.lean:308–314`) and `goodTuples` (`BadShare.lean:55–57`), `Data.e₀` $= \sum_{c \in D.\mathrm{goodTupleFamilies}} e_c$ is a sum of pairwise orthogonal central idempotents $e_c = \bigotimes_{i,w} e_{c(i,w)}$ in $\C[\GG]$, and **every** tuple $c \in D.\mathrm{goodTupleFamilies}$ possesses:
- a chosen place $w_0 \in D.\mathrm{ChosenPlace}\,0$ (over a split place $v_0 \mid g_0$ of $E^+$) with `IsPrimitiveLabel r (c (0, w_0))`, and
- a chosen place $w_1 \in D.\mathrm{ChosenPlace}\,1$ (over a split place $v_1 \mid g_1$ of $E^+$) with `IsPrimitiveLabel r (c (1, w_1))`.

At all other chosen places $w \notin \{w_0, w_1\}$, $c(i, w)$ is an allowed label of degree $r$ and is **not** assumed cuspidal.

### 2.2. Depth-Zero Compact Induction Forces Local Supercuspidality

**Lemma 2.1 (Finite Cuspidal Type $\Rightarrow$ Depth-Zero Supercuspidal).**  
*Let $L$ be a nonarchimedean local field with ring of integers $\OO$, uniformizer $\varpi$, and residue field $k$. Let $G = \GL_r(L)$, $K = \GL_r(\OO)$, $K^+ = 1 + \varpi M_r(\OO)$, and $Z = L^\times I_r$. Let $\tau$ be an irreducible cuspidal representation of $\GL_r(k)$, inflated to $K$. If an irreducible admissible representation $\pi$ of $G$ contains $\tau$ upon restriction to $K$, then $\pi$ is supercuspidal; specifically, $\pi \cong \operatorname{c-Ind}_{ZK}^G \widetilde{\tau}$, where $\widetilde{\tau}$ is the unique extension of $\tau$ to $ZK$ matching the central character of $\pi$.*

*Proof.* The central character $\omega_\pi : L^\times \to \C^\times$ restricts on $\OO^\times$ to the central character of $\tau$, so $\widetilde{\tau}(z k) := \omega_\pi(z)\tau(\bar{k})$ is a well-defined irreducible representation of the open, compact-modulo-center subgroup $ZK$. We compute the intertwining of $\widetilde{\tau}$ in $G$. By the Cartan decomposition $G = \bigsqcup_{m_1 \ge \dots \ge m_r} K a K$ with $a = \diag(\varpi^{m_1}, \dots, \varpi^{m_r})$, any $g \notin ZK$ represents a double coset with a strict gap $m_s > m_{s+1}$ for some $1 \le s < r$. Let $N_s^- \subset K$ be the lower block-unipotent subgroup of matrices $\begin{pmatrix} I_s & 0 \\ X & I_{r-s} \end{pmatrix}$ with $X \in M_{(r-s) \times s}(\OO)$. For any $u \in N_s^-$ and $j > s \ge i$,
$$(a^{-1} u a)_{ji} = \varpi^{m_i - m_j} X_{ji} \in \varpi \OO$$
because $m_i \ge m_s > m_{s+1} \ge m_j$. Hence $a^{-1} N_s^- a \subseteq K^+ \subseteq \ker \widetilde{\tau}$, so $N_s^- \subseteq K \cap a K a^{-1}$. For any intertwiner $\Phi \in \operatorname{Hom}_{ZK \cap a ZK a^{-1}}(\widetilde{\tau}^a, \widetilde{\tau})$ (where $\widetilde{\tau}^a(h) = \widetilde{\tau}(a^{-1} h a)$), every $u \in N_s^-$ satisfies $\widetilde{\tau}(u)\Phi(v) = \Phi(\widetilde{\tau}^a(u)v) = \Phi(v)$. Thus $\im(\Phi) \subseteq \tau^{N_s^-(k)} = 0$ by cuspidality of $\tau$. Consequently the intertwining of $\widetilde{\tau}$ in $G$ is precisely $ZK$.

By Mackey's irreducibility criterion for compact induction from an open subgroup compact modulo center, $\sigma := \operatorname{c-Ind}_{ZK}^G \widetilde{\tau}$ is irreducible; its matrix coefficients are compactly supported modulo $Z$, so $\sigma$ is supercuspidal. By Frobenius reciprocity, $\operatorname{Hom}_G(\sigma, \pi) \cong \operatorname{Hom}_{ZK}(\widetilde{\tau}, \pi|_{ZK}) \neq 0$, whence $\pi \cong \sigma$. $\square$

---

## 3. Exact Trace-Formula Test Functions and Real Transfer Sign

Let $V, V' \in \{D.\mathrm{spaceY}\,0, D.\mathrm{spaceW}\,1, \dots, D.\mathrm{spaceW}\,m\}$. By `Space` (`Lib/Adelic/Unitary/SpaceDefs.lean:268–278`), every $V : \mathrm{Space}\,D.E\,D.\mathrm{RowIndex}\,s$ comes equipped with an adelic frame $V.x = (V.x_\infty, V.x_f)$ satisfying $V.x^* J_V V.x = \mathrm{stdForm}\,E\,s$, which equals $\diag(s)$ at every infinite place and $I_r$ at every finite place. Hence $G = U(V)$ and $G' = U(V')$ are inner forms of the quasi-split unitary group $U_r^*$ over $E^+$ equipped with an explicit identification $G(\A_{E^+,f}) \cong U(I_r)(\A_{E^+,f}) \cong G'(\A_{E^+,f})$ at all finite places.

### 3.1. Admissibility of Local Type Projectors

Fix a good tuple $c \in D.\mathrm{goodTupleFamilies}$ and its two distinguished split places $v_0 \mid g_0$ and $v_1 \mid g_1$ (under $w_0, w_1$) with irreducible cuspidal types $\tau_i = \tau_{c(i, w_i)}$ on $\GL_r(k_{w_i})$. Normalize Haar measure on $G_{v_i} = \GL_r(E_{w_i})$ so that $\vol(K_{v_i}) = 1$. Define
$$f_{\tau_i}(g) := \begin{cases} \dim(\tau_i)\,\chi_{\tau_i}(\bar{g}^{-1}), & g \in K_{v_i}, \\ 0, & g \notin K_{v_i}. \end{cases}$$
Then for any smooth representation $\pi_{v_i}$ of $\GL_r(E_{w_i})$, the operator $\pi_{v_i}(f_{\tau_i}) = \int_{K_{v_i}} f_{\tau_i}(g) \pi_{v_i}(g)\,dg$ is the exact orthogonal projector onto the $\tau_i$-isotypic subspace of $\pi_{v_i}^{K_{v_i}^+}$ (matching `labelIdem` in `FrobeniusOrbits.lean:61–63`).

**Lemma 3.1 (Expansion into Truncated Supercuspidal Coefficients).**  
*The projector $f_{\tau_i}$ is a finite linear combination of normalized diagonal truncated supercuspidal matrix coefficients in the sense of Harris–Labesse (2004, §1.9 and Proposition 1.10.6(a.1)).*

*Proof.* Choose any unitary extension $\omega_i : E_{w_i}^\times \to \C^\times$ of the central character of $\tau_i$, form $\sigma_i = \operatorname{c-Ind}_{Z_{v_i} K_{v_i}}^{\GL_r(E_{w_i})} \widetilde{\tau}_i$, and let $\{u_1, \dots, u_d\}$ ($d = \dim \tau_i$) be an orthonormal basis of the copy of $\widetilde{\tau}_i$ supported on $Z_{v_i} K_{v_i}$ inside $\sigma_i$. The contragredient $\check{\sigma}_i$ is irreducible and supercuspidal, and each normalized diagonal matrix coefficient $c_\alpha(g) = \langle \check{\sigma}_i(g) u_\alpha^*, u_\alpha^* \rangle = \langle u_\alpha, \sigma_i(g^{-1}) u_\alpha \rangle$ is supported on $Z_{v_i} K_{v_i}$ and equals $\langle u_\alpha, \widetilde{\tau}_i(g^{-1}) u_\alpha \rangle$ there. On the cocenter $E_{w_i}^\times = G_{v_i}/G_{v_i,\mathrm{der}}$, the indicator $\mathbf{1}_{\OO_{E_{w_i}}^\times}$ is compactly supported and of positive type. For $g = z k \in Z_{v_i} K_{v_i}$, we have $v_{w_i}(\det g) = r v_{w_i}(z)$, so $\det g \in \OO_{E_{w_i}}^\times \iff z \in \OO_{E_{w_i}}^\times \iff g \in K_{v_i}$. Summing over $\alpha = 1, \dots, d$ gives
$$d \cdot \mathbf{1}_{\OO_{E_{w_i}}^\times}(\det g) \sum_{\alpha=1}^d c_\alpha(g) = d\,\mathbf{1}_{K_{v_i}}(g)\operatorname{tr}\widetilde{\tau}_i(g^{-1}) = f_{\tau_i}(g).$$
More generally, replacing $\mathbf{1}_{\OO_{E_{w_i}}^\times}(\det g)$ by $\mathbf{1}_{\varpi_{w_i}^{rj}\OO_{E_{w_i}}^\times}(\det g)$ ($j \in \Z$) produces $f_{\tau_i, j}$, which is supported on $\varpi_{w_i}^j K_{v_i}$ and acts on $\pi_{v_i}$ with trace $(\omega_{\pi_{v_i}}(\varpi_{w_i}) / \omega_i(\varpi_{w_i}))^j \dim(\pi_{v_i}[\tau_i])$, separating all unramified central-character twists of $\sigma_i$. $\square$

### 3.2. Finite Hecke Test Functions Away from $\{v_0, v_1\}$

In `New/Selmer/FitTwists.lean` (lines 122–127), an element $p \in D.\mathrm{heckeAlgebra}$ is represented by a finite linear combination $a = \sum_t \alpha_t [h_t]$ of elements $h_t \in G(\A_{E^+,f})$ that are trivial at all chosen places above $g_0 g_1$ (and their conjugates) and whose right-regular action preserves `D.principalForms V` for every $V$. Let $K' := K_{\mathrm{chosen}}^{\{v_0, v_1\}}$ be the factor of `D.chosenLevel` away from $\{v_0, v_1\}$, with normalized idempotent $e_{K'} = \vol(K')^{-1}\mathbf{1}_{K'}$. Define
$$\phi_{p, c}^{\{v_0, v_1\}} := \left(\bigotimes_{w \notin \{w_0, w_1\}} f_{\tau_{c(w)}}\right) \otimes \sum_t \alpha_t \bigl(e_{K^{\mathrm{off}\text{-}g}} * \delta_{h_t} * e_{K^{\mathrm{off}\text{-}g}}\bigr) \in C_c^\infty\bigl(G(\A_{E^+,f}^{\{v_0, v_1\}})\bigr).$$
Because each $h_t$ is trivial at all places above $g_0 g_1$, the finite test function $f_{p, c, f} := f_{\tau_0} \otimes f_{\tau_1} \otimes \phi_{p, c}^{\{v_0, v_1\}}$ is smooth and compactly supported, and for every smooth representation $\pi_f$ of $G(\A_{E^+,f}) = G'(\A_{E^+,f})$,
$$\operatorname{tr}\pi_f(f_{p, c, f}) = \operatorname{tr}\bigl(p \cdot e_c \;\big|\; \pi_f^{K_{\mathrm{chosen}}}\bigr).$$

### 3.3. Real Cohomological Discrete Series, Pseudo-Coefficients, and Sign Cancellation

At each infinite place $v$ of $E^+$, the compact parameter is `D.paramW v` $= 2\lambda_v$ (`IndexTypes.lean:285`), where $\lambda_v \in \Z^r$ is strictly decreasing (`rowParameter`). Since $r = 3^{e_r + 1}$ is odd, the half-sum of positive roots $\rho = (\frac{r-1}{2}, \dots, -\frac{r-1}{2})$ lies in $\Z^r$, so $\lambda_v \in \rho + \Z^r$ is a **regular integral** Harish-Chandra parameter matching the finite-dimensional irreducible algebraic representation $\tau_v$ of $U(r)$ of highest weight $(\kappa_v, e_v)$ (`exists_isHCParam_of_hasGap` in `RowDimension.lean:17`, `WeightParameter.lean`). Let $\pi_v$ (resp. $\pi'_v$) be the unique discrete-series representation of $G_v = U(p_v, q_v)$ (resp. $G'_v = U(p'_v, q'_v)$) with Harish-Chandra parameter $\lambda_v$ and sign partition $s$ (resp. $s'$). Both $\pi_v$ and $\pi'_v$ are **cohomological** (having nontrivial $(\mathfrak{g}, K_v)$-cohomology with coefficients in $\tau_v^\vee$).

Let $f_v \in C_c^\infty(G_v)$ (resp. $f'_v \in C_c^\infty(G'_v)$) be a normalized truncated pseudo-coefficient as in Harris–Labesse §1.6 and the proof of Theorem 3.1.6 for $\pi_v$ (resp. $\pi'_v$): it is compactly supported (as the center $U(1)$ is compact), cuspidal, satisfies $\operatorname{tr}\rho_v(f_v) = 0$ unless $\rho_v$ has the same infinitesimal character as $\pi_v$, and on irreducible tempered representations $\rho_v$ satisfies $\operatorname{tr}\rho_v(f_v) = \delta_{\rho_v, \pi_v}$. Under compatible inner-form Haar normalizations (with compact $U(r)$ of volume $1$), the stable orbital integrals of $f_v$ and $f'_v$ agree up to the Kottwitz sign ratio $(-1)^{p_v q_v - p'_v q'_v}$ (Harris–Labesse 2004, §1.7, proof of 3.1.6, 3.1.7; Labesse 1999, Chap. 3).

**Sign Cancellation:**  
1. *Direct compact check (odd $r$):* Since $r = 3^{e_r+1}$ is odd, $p_v + q_v = r$ is odd at every real place $v$, so one of $p_v, q_v$ is even and $p_v q_v \equiv 0 \pmod 2$ at **every** real place $v$ individually. Hence $(-1)^{p_v q_v} = (-1)^{p'_v q'_v} = +1$ at every $v \mid \infty$.
2. *General finite-isometry check (all $r$, any CM $E/E^+$):* Setting $\delta = \det(V')/\det(V) \in (E^+)^\times$, finite local isometry implies $\delta$ is a local norm at all finite places, so the global product formula for the quadratic norm-residue symbol gives $\prod_{v \mid \infty} (-1)^{q'_v - q_v} = 1$, i.e. $\sum_v (q'_v - q_v) \equiv 0 \pmod 2$. Since $p_v q_v = (r - q_v)q_v \equiv (r - 1)q_v \pmod 2$, one has $\sum_{v \mid \infty} (p'_v q'_v - p_v q_v) \equiv 0 \pmod 2$.

Thus $f_\infty = \bigotimes_{v \mid \infty} f_v$ and $f'_\infty = \bigotimes_{v \mid \infty} f'_v$ have identical stable orbital integrals with scalar $+1$ (no sign, dimension, or L-packet cardinality factor enters).

---

## 4. Exact Comparison Theorem and Compact Interface Recovery

**Theorem 4.1 (Inner-Form Trace, Determinant, and Multiplicity Comparison for Good Forms).**  
*Let $D : \mathrm{Data}\,P$ and let $V, V' \in \{D.\mathrm{spaceY}\,0, D.\mathrm{spaceW}\,1, \dots, D.\mathrm{spaceW}\,m\}$. Then:*
1. *(Finite Hecke-module multiplicity equality): For every irreducible admissible representation $\pi_f$ of $G(\A_{E^+,f})$ with $D.e_0(\pi_f^{K_{\mathrm{chosen}}}) \neq 0$, $m_V(\pi_\infty(V,\lambda) \otimes \pi_f) = m_{V'}(\pi_\infty(V',\lambda) \otimes \pi_f)$. Consequently $D.\mathrm{goodForms}(V)$ and $D.\mathrm{goodForms}(V')$ are isomorphic as $D.\mathrm{heckeAlgebra}$-modules.*
2. *(`Data.trace_heckeOnGood_eq`): For every $p \in D.\mathrm{heckeAlgebra}$, $\operatorname{tr}_\C(D.\mathrm{heckeOnGood}\,V\,p) = \operatorname{tr}_\C(D.\mathrm{heckeOnGood}\,V'\,p)$.*
3. *(`Data.det_heckeOnGood_eq`): For every $p \in D.\mathrm{heckeAlgebra}$, $\det(D.\mathrm{heckeOnGood}\,V\,p) = \det(D.\mathrm{heckeOnGood}\,V'\,p)$.*
4. *(`Data.goodForms_inf_eigenPart_eq_bot`): For every split-off-level Hecke eigensystem $q$, $\dim_\C(D.\mathrm{goodForms}(V) \cap D.\mathrm{eigenPart}(V, q)) = \dim_\C(D.\mathrm{goodForms}(V') \cap D.\mathrm{eigenPart}(V', q))$; in particular, vanishing on $V'$ implies vanishing on $V$.*
5. *(`Data.finrank_rows_eq_finrank_goodForms` and `Data.finrank_rows_le_mass`): For every $1 \le j \le m$, $\dim_\C(D.\mathrm{rows}) = \dim_\C(D.\mathrm{goodForms}(D.\mathrm{spaceW}\,j))$, and taking $j = m$ yields*
   $$d_R = \dim_\C(D.\mathrm{rows}) \le |\GG|\,\mathrm{besselDegree}\,\mathrm{mass}(E, r).$$

*Proof.* Fix $c \in D.\mathrm{goodTupleFamilies}$ and $p \in D.\mathrm{heckeAlgebra}$, and set $f_{p,c} := f_\infty \otimes f_{p,c,f}$ on $G(\A_{E^+})$ and $f'_{p,c} := f'_\infty \otimes f_{p,c,f}$ on $G'(\A_{E^+})$. By Lemma 3.1, $f_{\tau_0}$ and $f_{\tau_1}$ are finite linear combinations of normalized diagonal truncated supercuspidal matrix coefficients at the two distinct split places $v_0, v_1$ (where $G_{v_i} = G'_{v_i} = \GL_r(E_{w_i})$, so local Jacquet–Langlands is the identity). At all other finite places $G_v = G'_v$ and the local test functions coincide; at all infinite places $f_v, f'_v$ are cuspidal discrete-series pseudo-coefficients with matching stable orbital integrals (§3.3). Therefore **Harris–Labesse (2004), Proposition 1.10.6** (case `(a.1, b.1, c)`) applies to each summand and by linearity gives
$$\operatorname{tr} R^G_{\mathrm{cusp}}(f_{p,c}) = \operatorname{tr} R^{G'}_{\mathrm{cusp}}(f'_{p,c}).$$

Let $\pi = \pi_\infty \otimes \pi_f$ be any cuspidal automorphic representation of $G(\A_{E^+})$ with $\operatorname{tr}\pi(f_{p,c}) \neq 0$.
- Since $\operatorname{tr}\pi_{v_i}(f_{\tau_i}) \neq 0$ for $i = 0, 1$, $\pi_{v_i}|_{K_{v_i}}$ contains the irreducible cuspidal type $\tau_i$, so $\pi_{v_i}$ is **supercuspidal** at both split places $v_0, v_1$ by Lemma 2.1.
- Since $\operatorname{tr}\pi_v(f_v) \neq 0$ at every real place $v \mid \infty$, $\pi_v$ is a unitary representation with the same regular integral infinitesimal character as $\pi_v(V, \lambda)$, hence is cohomological (Salamanca-Riba 1998; Clozel–Delorme 1990).
- By **Harris–Labesse (2004), Proposition 1.8.1** ($\pi$ occurs in the restriction of a cuspidal automorphic representation $\widetilde{\pi}$ of $GU(V)$) and **Theorem 3.1.5 under Condition (B)** ($|S_0| = |\{v_0, v_1\}| = 2 \ge 2$), $\pi_v$ must belong to the **discrete series** at every real place $v \mid \infty$. Note that no additional regularity condition (such as Labesse 2011's sufficiently-regular hypothesis) is required.
- By pseudo-coefficient orthogonality on tempered representations, $\operatorname{tr}\pi_v(f_v) = 1$ if $\pi_v \cong \pi_v(V, \lambda)$ and $0$ otherwise.

Hence
$$\operatorname{tr} R^G_{\mathrm{cusp}}(f_{p,c}) = \sum_{\pi_f} m_V(\pi_\infty(V,\lambda) \otimes \pi_f)\,\operatorname{tr}\bigl(p \cdot e_c \;\big|\; \pi_f^{K_{\mathrm{chosen}}}\bigr).$$
In the compact-source realization `D.principalForms V`, every form is bounded and fixed by right convolution with the cusp kernel `typeKernel D.paramW s` $= \prod_{v \mid \infty} d_{\pi_v} \psi_{\lambda_v}$ (`isCuspKernel_paramW`, `GoodIdempotent.lean:154`), hence lies in $L^2_{\mathrm{cusp}}(U(V)(E^+)\backslash U(V)(\A_{E^+}))$. On each copy of $\pi_\infty(V,\lambda)$, right convolution by the minimal idempotent $d_{\pi_v}\psi_{\lambda_v}$ is a **rank-one** orthogonal projection onto the highest-weight line $\C v^+$ (and vanishes on all other discrete series). Thus, with no factor of $\dim(\text{lowest } K\text{-type})$ or $|\Pi(\tau_\infty)|$,
$$D.\mathrm{goodForms}(V) \cong \bigoplus_{\pi_f} \bigl(D.e_0(\pi_f^{K_{\mathrm{chosen}}})\bigr)^{\oplus m_V(\pi_\infty(V,\lambda)\otimes\pi_f)}.$$
Comparing the two sides of Proposition 1.10.6 therefore gives $\operatorname{tr}_\C(p \cdot e_c \mid D.\mathrm{principalForms}(V)) = \operatorname{tr}_\C(p \cdot e_c \mid D.\mathrm{principalForms}(V'))$.

- Summing over $c \in D.\mathrm{goodTupleFamilies}$ proves **(2)** (`Data.trace_heckeOnGood_eq`).
- Varying the finite test function away from $\{v_0, v_1\}$ together with the central-character cutoffs $f_{\tau_i, j}$ ($j \in \Z$) of Lemma 3.1 at $v_0, v_1$, linear independence of admissible characters (as in Harris–Labesse 2004, proof of Theorem 3.1.6 and Proposition 3.1.7) yields $m_V(\pi_\infty(V,\lambda)\otimes\pi_f) = m_{V'}(\pi_\infty(V',\lambda)\otimes\pi_f)$, proving **(1)**.
- Since $D.\mathrm{heckeAlgebra}$ is closed under powers, **(2)** gives $\operatorname{tr}((D.\mathrm{heckeOnGood}\,V\,p)^k) = \operatorname{tr}((D.\mathrm{heckeOnGood}\,V'\,p)^k)$ for all $k \ge 0$. Over $\C$ (characteristic $0$), Newton's identities imply equality of characteristic polynomials and determinants, proving **(3)** (`Data.det_heckeOnGood_eq`).
- Taking $p = \pi_q \in D.\mathrm{heckeAlgebra}$ to be the Hecke projector onto the $q$-eigensystem (`Data.exists_hecke_proj_eigenPart`, `FitTwists.lean:162`) in **(2)** yields **(4)** (`Data.goodForms_inf_eigenPart_eq_bot`).
- Taking $p = 1$, $V = Y_0$, $V' = W_j$ in **(2)** gives $\dim_\C(D.\mathrm{rows}) = \dim_\C(D.\mathrm{goodForms}(W_j))$. For $j = m$, $W_m$ is positive definite (`IsStd`), so inclusion into `D.principalForms (W_m)`, the isomorphism `Space.algFormEquiv` with vector-valued algebraic modular forms of weight $(\kappa, e)$ (Gross 1999; `AlgebraicForms.lean:99`), triviality of class stabilizers at `D.chosenLevel` (`classAut_eq_bot_of_le_chosenLevel`), surjectivity of residue reduction (`relIndex_levelOf` $= |\GG|$), the genus mass count (`classSum_stdRatPoints_eq_mass`), and the formal-degree identity $\dim(\tau_\infty) = \prod_v d_{\pi_v} = \mathrm{besselDegree}$ (`IsHCParam.prod_formalDegree`, `WeightParameter.lean:71`) yield **(5)**:
  $$d_R = \dim_\C(D.\mathrm{goodForms}(W_m)) \le \dim_\C(D.\mathrm{principalForms}(W_m)) = |\GG|\,\mathrm{besselDegree}\,\mathrm{mass}(E, r). \qquad \square$$

---

## 5. Validity of Bypassing Compact Label Rigidity

In `grh-compact/src/`, `New/Trace/GoodFormTransfer.lean` did not formalize the full Arthur–Selberg trace formula or Harris–Labesse Proposition 1.10.6. Instead, it proved a bare-hands simple trace comparison `Space.exists_trace_eq` (`Lib/LocalGL/TraceFormula/TraceComparison.lean:195`) whose hypothesis requires every point in the support of the finite test function to have an **irreducible** characteristic polynomial at some finite place. Because a single Green cuspidal character $\tau_c$ can be nonzero on matrices whose characteristic polynomial is a proper power $P^a$ ($a > 1$) of an irreducible polynomial, the Lean proof subtracted a cubic twist $e_Q$ (`exists_labelIdem_eq_off_irreducible`) that agrees with $e_c$ off irreducible characteristic polynomials and vanishes on all occurring labels of $V$ and $V'$ in a given eigenspace — which forced the Lean proof to establish `Data.HasRigidLabels` (`New/Trace/LabelRigidity.lean`), pulling in Galois representations (`LabelUniqueness.lean`, GAP-7) and injectivity of theta lifts (`auxLift_injective`, `iotaAtLevel_injective`, GAP-5).

Under the classical two-split-supercuspidal-place route of Theorem 4.1:
- **No cubic-twist subtraction** is performed, because truncated supercuspidal coefficients at two distinct split places are already strongly cuspidal (Harris–Labesse 2004, Lemma 1.9.1 & Proposition 1.10.6).
- Consequently, `Data.HasRigidLabels` (`New/Trace/LabelRigidity.lean`), `exists_labelIdem_eq_off_irreducible` (`New/Trace/BadShare.lean`), and `Data.occurringLabels_subsingleton` (`New/GaloisRep/LabelUniqueness.lean`) are **completely bypassed and no longer necessary** for `GoodFormTransfer.lean` or `RowDimension.lean`.
- **Remaining GAP-5 obligations unaffected by this bypass:** `New/Exchange/TriangleArrows.lean` (`exists_isTriangle`), `New/Exchange/ExchangeTheorem.lean` (`exchange_theorem`), and `New/Rows/RowVolume.lean` (`auxLift_injective_and_hasSum_inner`, `Data.volume_iota_eq_prod_liftVolume`) remain **OPEN / BLOCKING** in GAP-5 for Theorem C.

---

## 6. Targeted Transitive Dependency Audit of Theorems A and B

To ensure no further hidden cross-GAP dependencies remain in the completed expositions of Theorem A (`Data.short_forms`) and Theorem B (`Data.enough_forms`), we audited the declaration-level dependency chains of both theorems in `New/Endgame/ShortAndEnough.lean` (distinguishing true mathematical dependencies from incidental file-level Lean imports such as `SeesawTheorem.lean` importing `FillingTheorem.lean` solely for the definition of `Data.poincare`).

| Dependency | Target Theorem(s) | Lean Location (`grh-compact/src/`) | Classification |
|---|---|---|---|
| CM formal parameter, log-theta normal form, tight frames, null-cone integrality, Schur-jet valuation, finite Weil vacuum, split Hecke transfer | Theorem A | `New/Curve/*`, `New/Columns/{JetExponentBound,LocalStatement,SizeEstimates}.lean`, `Lib/Weil/*` | **Already reconstructed** (GAP-1; `Theorem_A.pdf` §§2–3, `GAP01_FINAL_AUDIT.md`) |
| Orbit-saturated finite cuts, pair evaluation, `Data.seesaw`, short spanning set, archimedean chain norm, root-filtration lemma, twisted Hecke elementary divisors, level-$N$ Fourier gauge | Theorem A (and `Data.seesaw.choose` scalar in Theorem B) | `New/Seesaw/*`, `New/TwistedHecke/*`, `New/Columns/{TwistedHeckeType,LocalStatement,ColumnDefs}.lean` | **Already reconstructed** (GAP-2; `Theorem_A.pdf` §§4–6, `GAP02_MATHEMATICAL_AUDIT.md`) |
| Unipotent covolume, unfolding, shared gauge calculus, two-factor Laplace Bessel existence, degenerate cells & lattice coloring, Hua & open-cell contraction, real & finite shells, Siegel comparison, one-sided Poisson, sharp second moment, Green bad share, variance-to-spread, Wolsey covering | Theorem B | `New/Filling/*` (except `RowDimension.lean`), `New/DiscreteSeries/*`, `New/RealPlace/*`, `New/Gauge/*`, `New/Trace/BadShare.lean` (`bad_share_le`), `New/Heights/OneDeterminant.lean` (`exists_few_translates`) | **Already reconstructed** (GAP-3; `Theorem_B.pdf` §§2–9, `GAP03_MATHEMATICAL_AUDIT.md`) |
| Ramifying operator kernel bound $d_C/(N-1)$ per factor $1 - z_w$ | Theorem B | `New/Columns/ChainValuation.lean` (`ramifyingOp_finrank_comap_and_short`) | **Already reconstructed** (GAP-2/GAP-3; `Theorem_B.tex` §9) |
| **Inner-form trace transfer** (`Data.trace_heckeOnGood_eq`, `Data.finrank_rows_eq_finrank_goodForms`) | Theorem B (via `RowDimension.lean`) & GAP-5 (`RowVolume.lean`) | `New/Trace/GoodFormTransfer.lean` | **External proof validated and adapted** (Brox `cb86f1ca` + Harris–Labesse 2004, Thm. 4.1 above) |
| Algebraic modular forms isomorphism (`Space.algFormEquiv`), trivial class stabilizers at principal level $g$, genus mass, Harish-Chandra formal degree = $\dim(\tau_\infty)$ | Theorem B (`Data.finrank_rows_le_mass`) | `Lib/Adelic/CuspForms/{AlgebraicForms,WeightParameter}.lean`, `New/Data/ChosenPlaceLevels.lean`, `New/Filling/RowDimension.lean` | **Classical reference with justified applicability** (Gross 1999; Harish-Chandra / Peter–Weyl; Minkowski congruence level; verified in `Theorem_B.tex` §2.3) |
| Compact label rigidity (`Data.HasRigidLabels`, `occurringLabels_subsingleton`) & cubic Green twist (`exists_labelIdem_eq_off_irreducible`) | *(Formerly in Lean chain of Theorem B via `GoodFormTransfer.lean`)* | `New/Trace/LabelRigidity.lean`, `New/GaloisRep/LabelUniqueness.lean`, `New/Trace/BadShare.lean` | **Dependency no longer necessary** (validly bypassed by Theorem 4.1) |

**Audit Conclusion:**
- **Theorem A (`Data.short_forms`)**: **0** essential unresolved transitive dependencies.
- **Theorem B (`Data.enough_forms`)**: **0** essential unresolved transitive dependencies (the sole cross-GAP dependency `Data.finrank_rows_eq_finrank_goodForms` is now closed by Theorem 4.1).
