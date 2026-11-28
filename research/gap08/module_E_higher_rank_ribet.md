# GAP-8 Module E: Higher-Rank Ribet Method with Congruent Blocks

**Authoritative Frozen Source:** `grh-lean/grh-compact/` at commit `72fead102f663d5c7a407964a13dc0cf9d977207`  
**Principal Sources:** `New/Selmer/RibetCramer.lean`, `New/Selmer/BlocksAndCocycles.lean`, `Lib/General/Algebra/BlockFittingBound.lean`, `New/Selmer/RibetFirstOrder.lean`, `New/Selmer/RibetElement.lean`.

---

## E1. Trace-Ideal Setting, Amitsur Integrality, and Ribet's Double-Cramer Lemma

Let $O$ be a DVR, $L$ a commutative $O$-algebra, $Y$ a finite index set, $G$ a group, $J$ a finite linearly ordered set of tie variables, $S \le (Y \to L[X_J])$ an $O$-subalgebra, and $\mathcal{J} \le_S (Y \to L[X_J])$ an $S$-submodule. Recall from `RibetFirstOrder.lean:67–77`:
- `IsTraceIdeal 𝒥 u p τ φ k ε` holds when $S$ contains all $X_j$ and all characteristic-polynomial coefficients $x \mapsto \mathrm{coeff}_m(\mathrm{charpoly}(u_x(g)))$, and $\mathcal{J}$ contains $x \mapsto p \operatorname{tr}(u_x(g))$ and
  \[
  x \longmapsto \operatorname{tr}\bigl((u_x(\tau_i) - I)u_x(g)\bigr) - X_{k(i)} \operatorname{tr}\bigl(((T - 1)\varepsilon_{k(i)})(u_x(\varphi_i))u_x(g)\bigr)
  \]
  for all $g \in G$ and all $i$.
- `IsRibetElement 𝒥 β π c` holds when $\beta \in S$ and there exists $f \in S$ with $f \cdot \beta \in \mathcal{J}$ such that on the genuine-lift subset $\mathcal{X} \subseteq Y$, $\beta(x) = 0$ and $[X^d] f(x) = 0$ for every multi-index $d < \mathbf{1}_J$ (i.e., every monomial properly dividing $\prod_{j \in J} X_j$), while $[\prod_{j \in J} X_j] f(\pi) = c$.

### E1.1 Amitsur's Matrix-Block Integrality and Double Cramer (`exists_ribet_element_cramer`)

**Lemma E.1 (`amitsur_charpoly_mem_matrix`, `RibetCramer.lean:27`).** Let $\rho : \Lambda \to M_\sigma(L)$ be an $R$-algebra homomorphism such that all coefficients of $\operatorname{charpoly}(\rho(w))$ lie in $\operatorname{im}(R \to L)$ for every $w \in \Lambda$. Then for every $N \times N$ matrix $P \in M_N(\Lambda)$, all coefficients of $\operatorname{charpoly}(\mathrm{flatten}(P.\mathrm{map}(\rho)))$ lie in $\operatorname{im}(R \to L)$.

*Proof.* By Amitsur's formula for the characteristic polynomial of a sum (`amitsur_charpoly_mem_of_span`), it suffices to check this on rank-one block matrices $E_{q,q'} \otimes w$. For $q \neq q'$ the matrix is nilpotent (characteristic polynomial $T^{N|\sigma|}$), and for $q = q'$ its characteristic polynomial is $T^{(N-1)|\sigma|} \operatorname{charpoly}(\rho(w))$, whose coefficients lie in $\operatorname{im}(R \to L)$. $\square$

**Lemma E.2 (`exists_ribet_element_cramer`, `RibetCramer.lean:40`).** Let $u_x : O[G] \to M_\sigma(O)$ ($x \in Y$) have characteristic polynomials over $S$ (via $\kappa : O \to S$), let $V : O[G]^N \to O[G]$ be $O[G]$-linear, $w \in O[G]^N$, and $\beta(x) := \det u_x(V(w))$. Then $\beta \in S$, and for every $h \in O[G]$, every $M \in M_N(O[G])$, and every left ideal $\mathfrak{a} \le O[G]$ such that for every row $p \in N$,
\[
V(M_p) \in I_{\mathcal{J}} + \mathfrak{a} \cdot V(w),
\qquad
I_{\mathcal{J}} := \{r \in O[G] : \forall g \in G,\; (x \mapsto \operatorname{tr}(u_x(r g))) \in \mathcal{J}\},
\]
there exists $f \in S$ such that:
1. $f \cdot \beta \in \mathcal{J}$;
2. For every $x \in Y$ satisfying $u_x(\mathfrak{a} \cdot h) = 0$, $f(x) = \det\bigl(\mathrm{flatten}(M.\mathrm{map}(u_x))\bigr) \cdot \operatorname{tr}(u_x(h))$.

*Proof.* Package $(u_x)_{x \in Y}$ into a single $S$-algebra homomorphism $\rho : S[G] \to M_\sigma(Y \to L)$. By Amitsur's formula, $\operatorname{charpoly}(\rho(r))$ has coefficients in $S$ for every $r \in S[G]$, and by Lemma E.1 the same holds for every $M \in M_N(S[G])$. In particular, $\beta = \det \rho(V(w)) \in S$, and by Cayley–Hamilton there exist $\eta \in S[G]$ with $\rho(\eta)\rho(V(w)) = \beta I_\sigma$ and an adjugate block matrix $W \in M_N(S[G])$ with $\rho(W \cdot M) = F \cdot I_{N|\sigma|}$ where $F := \det(\mathrm{flatten}(M.\mathrm{map}(\rho))) \in S$.

Write each row relation $V(M_p) = r_p + m_p V(w)$ with $r_p \in I_{\mathcal{J}}$ and $m_p \in \mathfrak{a}$. Define
\[
a := F \cdot 1 - \sum_{p, q} w_q W_{q, p} m_p \in S[G],
\qquad
f := \operatorname{tr}\bigl(\rho(a \cdot h)\bigr) \in S.
\]
- If $u_x(\mathfrak{a} \cdot h) = 0$, then every $u_x(m_p h) = 0$, so $f(x) = \operatorname{tr}(\rho(F \cdot h))(x) = F(x) \operatorname{tr}(u_x(h))$.
- Multiplying $a$ on the right by $V(w)$ and using $\sum_q w_q W_{q,p} M_{p, q'} = F w_{q'}$ gives
  \[
  \rho\bigl(a \cdot V(w)\bigr) = \rho\Bigl(\sum_{p, q} w_q W_{q, p} r_p\Bigr).
  \]
  Hence $f \cdot \beta = \operatorname{tr}(\rho(a h) \cdot \beta I_\sigma) = \operatorname{tr}(\rho(a h \eta V(w))) = \operatorname{tr}(\rho(\eta h \cdot a V(w))) = \sum_{p, q} \operatorname{tr}(\rho(\eta h w_q W_{q, p} r_p)) \in \mathcal{J}$ because $r_p \in I_{\mathcal{J}}$. $\square$

---

## E2. First-Order Fitting-Ideal Construction (`exists_mem_fittingIdeal_block`)

Let $\Lambda := O[X_J]$. Given a finite set $s \subset G$, an $O$-linear map $\Phi : O^n \to \Lambda^s$, a map $z : G \to O^n$, a submodule $N \le \Lambda^s$, and $p \in O \setminus \{0\}$, define the **dual cocycle module** (`formsMod Φ z N p`) as the $O$-submodule of functions $G \to O/p$ of the form $g \mapsto \Psi(\Phi(z(g)))$ as $\Psi : \Lambda^s \to O/p$ ranges over $O$-linear forms vanishing on $N$. The forms are only $O$-linear. They need not kill $(X_J)\Lambda^s$ unless that submodule lies in $N$.

**Proposition E.3 (`exists_mem_fittingIdeal_block`, `RibetFirstOrder.lean:30`).** Assume $p \neq 0$, `HasTriangleCost (formsMod Φ z N p) τ φ I C b`, and:
1. $\Phi(p \cdot O^n) \subseteq N$;
2. $\Phi(z(g)) - e_g \in N$ for all $g \in s$;
3. $\Phi(z(\tau_k)) - X_{k_1} \Phi(z(\varphi_k)) \in N$ for all $k = (j, b) \in J \times \{\mathrm{true}, \mathrm{false}\}$;
4. For all $j \in I$ and $i < j$, either $i \in I$ or $X_i \Lambda^s \subseteq N$.

Then there exists $G \in O[X_J]$ such that
\[
v_O(G(0)) \le b + (|I| + |s|) v_O(C)
\qquad\text{and}\qquad
G \prod_{j \in I} X_j \in \operatorname{Fitt}_\Lambda(\Lambda^s / N).
\]

*Proof.* Let $L \subseteq G$ be the detecting subset from `HasTriangleCost`. The annihilation hypothesis for the duality step follows on every basis vector: $p e_g=\Phi(pz(g))-p(\Phi(z(g))-e_g)\in N$ by (1) and (2). Thus $p\Lambda^s\subseteq N$, and every enlarged quotient in the argument is an $O/p$-module. Linear forms into $O/p$ separate its elements: a nonzero cyclic submodule embeds in $O/p$ by the principal ideal structure, and the embedding extends since a principal Artinian local ring is injective over itself. If $p$ is a unit, the quotient is zero.
1. *Imposing vanishing on $L$:* By `exists_cost_le_relLength`, enlarging $N$ to $K := N + \operatorname{span}_\Lambda\{\Phi(z(g)) : g \in L\}$ costs a factor $e \in O$ in the Fitting ideal: $e \cdot \operatorname{Fitt}(K) \subseteq \operatorname{Fitt}(N)$ with $v_O(e) \le \operatorname{relLength}_O(\mathrm{formsMod}(N), \ker(\mathrm{res}_L))$. Every dual form in $\mathrm{formsMod}(K)$ vanishes on $L$.
2. *Triangular induction on $j \in I$ (`triangle`):* Subtracting the two tie relations (3) for $(j, \mathrm{true})$ and $(j, \mathrm{false})$ gives
   \[
   \Phi(z(\tau_{j,\mathrm{true}})) - \Phi(z(\tau_{j,\mathrm{false}})) - X_j\bigl(\Phi(z(\varphi_{j,\mathrm{true}})) - \Phi(z(\varphi_{j,\mathrm{false}}))\bigr) \in K.
   \]
   We induct in the linear order on $j \in I$ to adjoin $\Phi(z(\varphi_{j,\mathrm{true}})) - \Phi(z(\varphi_{j,\mathrm{false}}))$ to $K$: at step $j$, let $T_j$ be the submodule generated by $K$ and $\Phi(z(\varphi_{i,\mathrm{true}})) - \Phi(z(\varphi_{i,\mathrm{false}}))$ for all $i < j$ in $I$. For any dual form $c \in \mathrm{formsMod}(T_j)$, hypothesis (4) forces $c(\tau_{i,\mathrm{true}}) = c(\tau_{i,\mathrm{false}})$ for all $i < j$ (if $i \in I$, from $T_j$; if $i \notin I$, from $X_i \Lambda^s \subseteq N$), and $c(\varphi_{i,\mathrm{true}}) = c(\varphi_{i,\mathrm{false}})$ for all $i < j$ in $I$. By `HasTriangleCost`(1), $C \cdot (c(\tau_{j,\mathrm{true}}) - c(\tau_{j,\mathrm{false}})) = 0$. By duality (`mem_of_forall_form_eq_zero`), $C(\Phi(z(\tau_{j,\mathrm{true}})) - \Phi(z(\tau_{j,\mathrm{false}}))) \in T_j$, hence
   \[
   (C X_j) \cdot \bigl(\Phi(z(\varphi_{j,\mathrm{true}})) - \Phi(z(\varphi_{j,\mathrm{false}}))\bigr) \in T_j.
   \]
   By `FittingDuality.triangle`, adjoining all $\Phi(z(\varphi_{j,\mathrm{true}})) - \Phi(z(\varphi_{j,\mathrm{false}}))$ ($j \in I$) to $K$ yields a submodule $T \supseteq K$ satisfying
   \[
   \Bigl(\prod_{j \in I} C X_j\Bigr) \cdot \operatorname{Fitt}(T) \subseteq \operatorname{Fitt}(K).
   \]
3. *Reducing modulo $(X_J)$ and $C$-torsion:* Let $T' := T + (X_J)\Lambda^s$. Every dual form $c \in \mathrm{formsMod}(T')$ vanishes on $L$, on all $\tau_k$ (since $X_j \Lambda^s \subseteq T'$), and satisfies $c(\varphi_{j,\mathrm{true}}) = c(\varphi_{j,\mathrm{false}})$ for all $j \in I$. By `exists_cost_le_relLength`, adjoining $C \cdot \Phi(z(g))$ (all $g$) to $T'$ yields $M \supseteq T'$ with $f \cdot \operatorname{Fitt}(M) \subseteq \operatorname{Fitt}(T')$ and $v_O(f) \le \operatorname{relLength}_O(\mathrm{formsMod}(T'), \mathrm{formsMod}(T')[C])$.
4. *Extracting $d_4$:* Since $\Phi(z(g)) - e_g \in N \subseteq T'$ and $C \Phi(z(g)) \in M$, we have $C \cdot \Lambda^s \subseteq M$, so $C^{|s|} \in \operatorname{Fitt}(M)$, hence $f C^{|s|} \in \operatorname{Fitt}(T') \subseteq \operatorname{Fitt}(T) + (X_J)$. Write $f C^{|s|} = d_4 + r$ with $d_4 \in \operatorname{Fitt}(T)$ and $r \in (X_J)$ (so $d_4(0) = f C^{|s|}$). Setting $G := e C^{|I|} d_4$, we have $G \prod_{j \in I} X_j = e (\prod_{j \in I} C X_j) d_4 \in \operatorname{Fitt}(N)$ and
   \[
   v_O(G(0)) = v_O(e) + |I| v_O(C) + v_O(f) + |s| v_O(C) \le b + (|I| + |s|) v_O(C)
   \]
   by `HasTriangleCost`(2). $\square$

---

## E3. The Ribet Normalizer (`ribetNormaliser`)

From `RibetCramer.lean:79`, for $\gamma, a \in G$, $y, p \in R$, and $\theta : G \to_{\mathrm{fin}} \mathbb{N}$,
\[
\mathrm{ribetNormaliser}(\gamma, a, y, p, \theta) := [\gamma a] - y [a] + p \sum_{g \in G} \theta(g) [g] \in R[G].
\]
Paired with $g \mapsto u_x(g) - I$, it yields the matrix
\[
N_x := \bigl(u_x(\gamma a) - I\bigr) - y \bigl(u_x(a) - I\bigr) + p \sum_g \theta(g)\bigl(u_x(g) - I\bigr).
\]
Its key properties are:
1. *Vanishing of $\beta(x) = \det N_x$ on genuine lifts $x \in \mathcal{X}$:* On $x \in \mathcal{X}$, $u_x = \rho_x \oplus \bigoplus_{e=0}^{t-1} \xi_e$ with $\xi_0 = 1$. On the $\xi_0$-coordinate, $u_x(g) - 1 = 0$ for *every* $g \in G$, so that column of $N_x$ is identically zero and $\beta(x) = \det N_x = 0$.
2. *Inverting the scalar inertia on the row block $\rho_\pi$:* Since $\rho_\pi(\gamma) = y I_r$, modulo $p = p_0 C$ we have
   \[
   \rho_\pi(\gamma a) - I_r - y(\rho_\pi(a) - I_r) = (y - 1) I_r \in \mathrm{GL}_r(O)
   \]
   because $y - 1 \in O^\times$! This makes $(U(\gamma) - 1) \omega$ kill coboundaries of $\rho_\pi$ and forces any cocycle in the row block to vanish at $\gamma$.
3. *Killing coboundaries in the character blocks $\xi_e$ ($e > 0$):* For $e > 0$, $\xi_e(\gamma) = 1$, so on a coboundary $c(g) = (\xi_e(g) - 1) m$, evaluating on $\omega$ gives
   \[
   c(\omega) = \bigl((1 - y)(\xi_e(a) - 1) + p \sum_g \theta(g)(\xi_e(g) - 1)\bigr) m.
   \]
   Because $v_O(p_0) > b_0 \ge 0$ (so $p_0 \in \mathfrak{m}_O$) and $\xi_e(a) - 1 \mid C$ (so $p = p_0 C$ is a multiple of $p_0(\xi_e(a) - 1)$), factoring out $\xi_e(a) - 1$ leaves $(1 - y + p_0 \cdot (\text{integral})) \in O^\times$! Since $(U(g) - 1)\omega \in N$ forces $(\xi_e(g) - 1) c(\omega) = 0$, we obtain $(\xi_e(a) - 1) c(g) = 0$ for all $g \in G$ — supplying the exact coboundary-annihilation hypothesis of Theorem D.7 (`hasTriangleCost_tateTwist`)!

---

## E4. First-Order Ribet Theorem (`ribet_first_order`, `RibetFirstOrder.lean:91`)

**Theorem E.4 (`ribet_first_order`).** Let $u_x : G \to \mathrm{GL}_\sigma(O)$ ($x \in Y$ finite) satisfy `IsTraceIdeal 𝒥 u p τ φ Prod.fst ε` ($p \neq 0$), and on $\mathcal{X} \subseteq Y$ (containing $\pi$) decompose as $u_x = \rho_x \oplus \bigoplus_{e=0}^{t-1} \xi_e$ with $\xi_0 = 1$, $\operatorname{span}_O(\rho_\pi(G)) = M_r(O)$, $\rho_x(\gamma_x) = y_x I_r$ ($y_x - 1 \in O^\times$), $\xi_e(\gamma_x) = 1$. Assume:
- $p \mid \varepsilon_{k_1}(\xi_e(\varphi_k)) - 1$ for all $e, k$;
- $\prod_{k \neq e}(\xi_e(a) - \xi_k(a)) \mid C$ for all $e$;
- $b_0 < v_O(p_0)$ and $\operatorname{length}_O(\mathrm{obeyingCocycles}(u, \rho_\pi, p_0) \cap \ker(\mathrm{res}_{\mathrm{range}(\tau)}) \cap \ker(\mathrm{ev}_{\gamma_\pi})) \le b_0$;
- For $v \in W$ finite, $\xi_e(\delta_v) = 1$ and $(o_v(T)(T - 1))(u_x(\delta_v)) = 0$ for all $x \in Y$;
- For each $e \in \mathrm{Fin}\,t$ and every $Z$ of cocycles in $\mathrm{obeyingCocycles}(u, \xi_e, p)$ vanishing on $\delta_v$ whose coboundaries are killed by $\xi_e(a) - 1$, `HasTriangleCost Z τ φ {j | ty j = e} C (b e)` holds and $s \subset G$ detects $Z$.

Then with $\beta(x) := \det\bigl(\mathrm{linearCombination}(u_x - I, \mathrm{ribetNormaliser}(\gamma_\pi, a, y_\pi, p_0 C, \theta))\bigr)$, there exists $c \in O$ such that `IsRibetElement 𝒥 β π c` holds and
\[
v_O(c) \le b_0 + \sum_{e=0}^{t-1} b_e + t\Bigl(\sum_{v \in W} v_O(o_v(1)) + 2|s| v_O(C)\Bigr) + (|J| + 1) v_O(C).
\]

*Proof.* Set $\Lambda := O[X_J]$, and extend $u_x, \rho_x, \xi_e$ to $\Lambda[G]$-homomorphisms $\chi_x, \psi_x, \eta_e$.
1. *Block-separating group-ring elements:*
   - Using $\rho_x(\gamma_x) = y_x I_r$, $y_x - 1 \in O^\times$, and $\xi_e(\gamma_x) = 1$, form $k := \prod_{x \in \mathcal{X}} (y_x - 1)^{-1}(y_x - [\gamma_x]) \in \Lambda[G]$: then $\eta_e(k) = 1$ for all $e$, while $\psi_x(k) = 0$ for all $x \in \mathcal{X}$.
   - Using $\prod_{k \neq e}(\xi_e(a) - \xi_k(a)) \mid C$, the Lagrange nodal polynomial at $a$ gives $q_e \in \Lambda[G]$ with $\eta_k(q_e) = \delta_{k, e} C$.
2. *The relation module $N \le \Lambda[G]^{W \sqcup s_0 \sqcup s}$:* Choose a finite generating set $s_0 \subset G$ for the $O$-module spanned by $\{u_\bullet(g) - I : g \in G\}$; put $x := \delta \sqcup s_0 \sqcup s$, $V(w) := \sum_i w_i ([x_i] - 1) \in \Lambda[G]$, and choose $z(g) \in O^{W \sqcup s_0 \sqcup s}$ representing $u_\bullet(g) - I$. Let $\omega := \sum_g \mathrm{ribetNormaliser}(\dots)_g z(g)$ and define
   \[
   N := V^{-1}\bigl(I_{\mathcal{J}} + \ker(\eta_0) \cdot V(\omega)\bigr) \le \Lambda[G]^{W \sqcup s_0 \sqcup s}.
   \]
   Then $N$ contains all cocycle relations $z(gh) - z(g) - [g]z(h)$, all coordinate relations $z(x_i) - e_i$, all kernel relations $z(\theta)$ (where $\sum \theta_g(u_\bullet(g) - I) = 0$), all trace-tie relations $z(\tau_k) - X_{k_1}\varepsilon_{k_1}([\varphi_k]) z(\varphi_k)$, all $([g]-1)\omega$, and $p \cdot \Lambda[G]^{W \sqcup s_0 \sqcup s}$.
3. *Main row block ($\rho_\pi$):* Specializing $\psi_\pi$ at $X_j = 0$ gives a surjection $\psi_0 : \Lambda[G] \twoheadrightarrow M_r(O)$. Every dual vector killed by $N$ via $\psi_0$ defines a cocycle in $\mathrm{obeyingCocycles}(u, \rho_\pi, p_0)$ vanishing on $\tau_k$ and (by §E3(2)) on $\gamma_\pi$. By `exists_rows_addVal_det_le` (`BlockFittingBound.lean:14`, using $b_0 < v_O(p_0)$), there is a square matrix $B_0$ with rows in $N$ such that $v_O(\det \psi_0(B_0)) \le b_0$.
4. *Eliminating the $s_0$ coordinates:* Because $s$ detects every character cocycle in $Z$ (and $N$ kills $\delta_v$), for each $e$ and $i \in s_0$ there is a row in $N$ whose $\eta_e$-image on $s_0$ is $e_i$ (and $0$ on $W$); combining across $e$ using $q_e$ yields rows $\nu_i \in N$ ($i \in s_0$) with $\eta_e(\nu_{i, j}) = \delta_{i, j}$ for all $e$ and $i, j \in s_0$.
5. *Character blocks ($\xi_e$) modulo the strict-divisor ideal $\mathfrak{q}$:* Let $\mathfrak{q} \triangleleft \Lambda$ be the monomial ideal spanned by all monomials $X^d$ with $d \not\le \mathbf{1}_J$ (i.e., $X_j^2 \mid X^d$ for some $j$). For each $e \in \mathrm{Fin}\,t$, project $N$ to $\Lambda^s$ via $\eta_e$ after clearing $s_0$ using $\nu_i$ (via the matrix $A_e$), and add $(\mathfrak{q} : \prod_{\mathrm{ty}(j) < e} X_j) \Lambda^s$. By §E3(3) and `hε`, Proposition E.3 (`exists_mem_fittingIdeal_block`) produces $\Gamma_e \in \Lambda$ with $v_O(\Gamma_e(0)) \le b_e + (|\{j : \mathrm{ty}(j)=e\}| + |s|) v_O(C)$ and
   \[
   \Gamma_e \prod_{\mathrm{ty}(j) = e} X_j \in \operatorname{Fitt}_\Lambda\bigl(\Lambda^s / A_e(\eta_e(N))\bigr) + \bigl(\mathfrak{q} : \prod_{\mathrm{ty}(j) < e} X_j\bigr).
   \]
   Write $\Gamma_e \prod_{\mathrm{ty}(j) = e} X_j = d_e + \zeta_e$ with $d_e \in \operatorname{Fitt}$ (expressed as a linear combination of determinants of $s \times s$ matrices $B_{e, i}$ lifted to $N$) and $\zeta_e \in (\mathfrak{q} : \prod_{\mathrm{ty}(j) < e} X_j)$. Expanding $\prod_e (d_e + \zeta_e)$ shows that
   \[
   \prod_{e=0}^{t-1} d_e \equiv \Bigl(\prod_{e=0}^{t-1} \Gamma_e\Bigr) \prod_{j \in J} X_j \pmod{\mathfrak{q}}!
   \]
   Notice why this requires the *multilinear* ideal $\mathfrak{q}$ (not total degree): each $\zeta_e$ multiplied by $\prod_{\mathrm{ty}(j) < e} X_j$ lands in $\mathfrak{q}$, so every cross-term in $\prod_e (d_e + \zeta_e) - \prod_e \Gamma_e \prod_j X_j$ lies in $\mathfrak{q}$ and hence has **zero coefficient at every $d \le \mathbf{1}_J$**!
6. *Assembling the Ribet element via Double Cramer:* For each tuple of indices $i = (i_e)_e$, assemble the block matrix $M_i \in M_{W \sqcup s_0 \sqcup s}(\Lambda[G])$ whose $W$-rows are $o_v([\delta_v]) e_v$ (in $N$ since $o_v(u_x(\delta_v))(u_x(\delta_v) - I) = 0$), $s_0$-rows are $\nu_j$, and $s$-rows are $\sum_e q_e w'_{e, i_e}$. Then $\det(\eta_e(M_i)) = a_0 \det(B_{e, i_e})$ where $a_0 := (\prod_{v \in W} o_v(1)) C^{|s|}$. Apply Lemma E.2 (`exists_ribet_element_cramer`) to $h_i := k \cdot (\prod_e w_{e, i_e}) q_0$ and the matrix $B_0 + k(M_i - B_0)$ (whose rows all lie in $N$!). Summing the resulting $f_i \in S$ gives $f := \sum_i f_i \in S$ with $f \cdot \beta \in \mathcal{J}$. On every $x \in \mathcal{X}$:
   - $\psi_x(k) = 0$ kills $k(M_i - B_0)$ on the row block, leaving $\det(\psi_x(B_0))$, while $\eta_e(k) = 1$ kills $B_0$ on the character blocks, leaving $\prod_e \det(\eta_e(M_i)) = a_0^t \prod_e \det(B_{e, i_e})$, and $\operatorname{tr}(\chi_x(h_i)) = C \prod_e w_{e, i_e}$.
   - Summing over $i$ yields, for every multi-index $d \le \mathbf{1}_J$,
     \[
     [X^d] f(x) = [X^d]\Bigl(\det(\psi_x(B_0)) \cdot C a_0^t \cdot \prod_{e=0}^{t-1} \Gamma_e \cdot \prod_{j \in J} X_j\Bigr).
     \]
   - Hence $[X^d] f(x) = 0$ for all $d < \mathbf{1}_J$, and at $x = \pi$ and $d = \mathbf{1}_J$:
     \[
     c := [X^{\mathbf{1}_J}] f(\pi) = \det(\psi_0(B_0)) \cdot C a_0^t \cdot \prod_{e=0}^{t-1} \Gamma_e(0).
     \]
   Taking $v_O$ yields $v_O(c) \le b_0 + v_O(C) + t(\sum_v v_O(o_v(1)) + |s| v_O(C)) + \sum_e (b_e + (|\{j:\mathrm{ty}_j=e\}| + |s|) v_O(C))$, which rearranges to the exact claimed bound. $\square$

---

## E5. CM-Conjugate Trace Ties (`isTraceIdeal_withConjInv`)

**Lemma E.5 (`isTraceIdeal_withConjInv`, `RibetElement.lean:55`).** Assume `IsNewPlaces ν w τ φ`, every $u_x$ is conjugate self-dual (`IsConjSelfDual t (u x)`), and `IsTraceIdeal 𝒥 u (ℓ^ν) τ φ id e`. Then `IsTraceIdeal 𝒥 u (ℓ^ν) (withConjInv τ) (withConjInv φ) Prod.fst e` holds (using the *same* tie variable $X_j$ for both $(\tau_j, \varphi_j)$ and $(\tau_j^{-c}, \varphi_j^{-c})$).

*Proof.* Only the `false` copy $(\tau_j^{-c}, \varphi_j^{-c})$ needs checking. By conjugate self-duality (`trace_conj`), for any $h \in G_E$, $i \ge 0$, and $g \in G_E$,
\[
\operatorname{tr}\bigl(u_x((h^{-c})^i g)\bigr) = \chi_{\mathrm{cyc}}^{-1}((h^{-c})^i g)^{t - 1} \operatorname{tr}\bigl(u_x(h^i g^{-c})\bigr).
\]
Since $\chi_{\mathrm{cyc}}(\tau_j^{-c}) = 1$ and $\chi_{\mathrm{cyc}}^{-1}(\varphi_j^{-c})^{(t-1)i} \equiv 1 \pmod{\ell^\nu}$ (`IsNewPlaces.cycInv_withConjInv`), write $\chi_{\mathrm{cyc}}^{-1}(\varphi_j^{-c})^{(t-1)i} = 1 + \ell^\nu d_i$. Then
\begin{align*}
\operatorname{tr}\bigl((u_x(\tau_j^{-c}) - I)u_x(g)\bigr) &- X_j \operatorname{tr}\bigl(((T-1)e_j)(u_x(\varphi_j^{-c}))u_x(g)\bigr) \\
= \chi_{\mathrm{cyc}}^{-1}(g)^{t-1}\Bigl[&\operatorname{tr}\bigl((u_x(\tau_j) - I)u_x(g^{-c})\bigr) - X_j \operatorname{tr}\bigl(((T-1)e_j)(u_x(\varphi_j))u_x(g^{-c})\bigr) \\
&- X_j \sum_i d_i \, \mathrm{coeff}_i((T-1)e_j) \cdot \ell^\nu \operatorname{tr}\bigl(u_x(\varphi_j^i g^{-c})\bigr)\Bigr] \in \mathcal{J},
\end{align*}
since the first line in brackets is the `true`-copy trace tie at $g^{-c}$ and each term in the sum is an $S$-multiple of $\ell^\nu \operatorname{tr}(u_x(\cdot)) \in \mathcal{J}$. $\square$

---

## E6. Block-Loss Summation and Source-Specific Ribet Element (`sum_blockLoss_le`, `ribet_columns`)

### E6.1 Reduction of `sum_blockLoss_le` to GAP-9 (`block_defect_le_at_place`)

**Proposition E.6 (`sum_blockLoss_le`, `RibetElement.lean:80` — conditional on GAP-9 `block_defect_le_at_place`).** Let $R$ be a row (`IsRow D t τ R`) of rank $r$, and let $R'_x$ ($x \in Y$ finite) be labelled columns (`IsLabelledColumn V t τ' (twistedLabel V c · * (X - 1)^t) S (R' x)`). Assume the GAP-9 local crystalline-defect bound `block_defect_le_at_place` (`OnePlaceDefect.lean:15`). Then for all sufficiently large $O : \mathrm{CoeffRing}\,\ell$, all lattices $u_x$ in $R'_x$ with $u_\pi = T \oplus \bigoplus_{e=0}^{t-1} O(-e)$ (where $T|_{D_v} = T_0|_{D_v}$ for an $O$-lattice $T_0$ in $R$ at all $v \mid \ell$), and any moduli $M_i \in \mathbb{N}$,
\[
\sum_{i \in \mathrm{Option}(\mathrm{Fin}\,t)} \operatorname{normLength}_O\bigl(\mathrm{blockLoss}(\mathrm{blockRep}(T, i),\, u,\, M_i)\bigr)
\le 4 r D.f \, \operatorname{loss}(D, \ell).
\]

*Proof.* For each block $i \in \{\mathrm{none}\} \cup \{\mathrm{some}\,e : e < t\}$, `obeying_crysRels` and `relLength_iInf_le` bound $\mathrm{blockLoss}_i$ by $\sum_{v \mid \ell} \mathrm{relLength}_O(\mathrm{obeyingCocycles}(u, \mathrm{blockRep}(T, i), \ell^{M_i}),\, \eta_v^{-1}(\mathrm{obeying}(\mathrm{relationsOn}(Z_f(L_{v, i})))))$. By Theorem B.4 (`relLength_obeyingCocycles_le`) and Lemma B.2 (`inClass_of_isLatticeIn`), each term at $v \mid \ell$ is bounded by $\mathrm{relLength}_O(Z_f(L_{v, i}^\vee(1)),\, \mathrm{cupOrthogonal}(\mathrm{InClass}\,F_v\,K_v\,U_v, L_{v, i}^\vee(1)))$. At $v \mid g_0 g_1$, Lemma B.1 (`isTameType_of_roots`) combined with GAP-7's `exists_inertia_eigenvalues` verifies `Lift.IsTameType ℓ D.r ((D.r + D.t) * D.r) (K_v s)`. Applying GAP-9's `block_defect_le_at_place` at each $v \mid \ell$ gives
\[
\sum_i \operatorname{normLength}_O(\mathrm{blockLoss}_i)
\le \sum_{v \mid \ell} [G_{\mathbb{Q}_\ell} : j_v(D_v)] \Bigl(r \cdot \operatorname{loss}(D, \ell) + \sum_{e=0}^{t-1} 1 \cdot \frac{\operatorname{loss}(D, \ell)}{D.t}\Bigr)
\le 2 D.f \cdot \Bigl(r + \frac{t}{D.t}\Bigr) \operatorname{loss}(D, \ell) \le 4 r D.f \, \operatorname{loss}(D, \ell),
\]
using $\sum_{v \mid \ell} [G_{\mathbb{Q}_\ell} : j_v(D_v)] = [E : \mathbb{Q}] = 2 D.f$ and $t \le D.t \implies t/D.t \le 1 \le r$. $\square$

### E6.2 Source-Specific Ribet Coefficient Bound (`ribet_columns`, `RibetElement.lean:122`)

**Theorem E.7 (`ribet_columns` — conditional only on GAP-9 `block_defect_le_at_place`).** Under the hypotheses of `RibetElement.lean:122` (`IsApt V c ϑ`, `IsAuxTwist (badPlaces D ℓ) Q ψ (crudeUnit ℓ D)`, $h \le v_\ell(M_k)$, `IsPrimeTriangle ν w τ φ a V.rankDiff ty (D.h₂ * h) (D.h₂^22 * h)`, labelled columns $u_x$ satisfying $(u_x(g) - \psi(g)I)(u_x(g) - I) = 0$ on $I(Q \cup \bar{Q})$, rows $R_x$ with `SelmerLengthLe ψ (R x) Q m₀ (γ x) (y x)` for $m_0 > \lfloor D.r \cdot \mathrm{rowBudget}(D, \ell) \rfloor$, $\operatorname{tr}(u_x(g)) = \psi(g)\operatorname{tr}(R_x(g)) + \sum_{e < t} \chi_{\mathrm{cyc}}^{-e}(g)$ on $\mathcal{X}$, `IsTraceIdeal 𝒥 u (ℓ^ν) τ φ id e` with $e_j(1) = 1$), there exists $d \in \overline{\mathbb{Q}}_\ell$ such that `IsRibetElement 𝒥 β π d` holds and
\[
v_\ell\bigl(D.\mathrm{chosenGroupOrder}^3 \cdot d\bigr) \le r \cdot \operatorname{rowBudget}(D, \ell).
\]

*Proof.* Enlarge $O'$ so that: (1) Proposition E.6 (`sum_blockLoss_le`) holds; (2) every $u_x$ has an $O'$-lattice; (3) $O'$ contains primitive $\exp((\mathbb{Z}/N_{\mathrm{cyc}})^\times)$-th roots of unity (for Theorem D.2); (4) all polynomials $e_j$ have coefficients in $O'$; and (5) `SelmerLengthLe` and `IsRow.span_and_scalar` hold for every $x \in \mathcal{X}$, yielding $T_x = \psi'_x R_{0, x}$.
- *Block-diagonal realization on $\mathcal{X}$:* For each $x \in \mathcal{X}$, $\operatorname{span}_{O'}(T_x(G_E)) = M_r(O')$ and $\operatorname{tr}(u_x) = \operatorname{tr}(T_x \oplus \bigoplus_{e < t} \chi_{\mathrm{cyc}}^{-e})$. By `IsTraceNondeg.exists_conj_of_trace_eq` (Brauer–Nesbitt for nondegenerate trace form), $u_x$ is conjugate to $T_x \oplus \bigoplus_{e < t} \chi_{\mathrm{cyc}}^{-e}$, giving an $O'$-lattice $u'_x$ in $u_x$ literally equal to $\mathrm{blockDiagonal}(T_x, \chi_{\mathrm{cyc}}^{-e})$.
- *Verifying `ribet_first_order`:*
  - `IsTraceIdeal` with conjugate-inverses holds by Lemma E.5 (`isTraceIdeal_withConjInv`).
  - `hε`: since $e_j(1) = 1$ and $\ell^\nu \mid \chi_{\mathrm{cyc}}^{-e}(\varphi_k^{(b)}) - 1$, $\ell^\nu \mid e_j(\chi_{\mathrm{cyc}}^{-e}(\varphi_k^{(b)})) - 1$.
  - `hC`: from `tri.prod_dvd` with $C = \ell^{D.h_2 h}$.
  - *Inertial annihilators $\delta_v, o_v$:* Take $W = (Q \sqcup (S_g \setminus S_\ell)) \times \{0, 1\}$ with tame generators $\delta_v = z_v^{(b)}$. On $Q \cup \bar{Q}$, take $o_v(X) = \psi'(\delta_v) - X$ (so $(o_v(X)(X-1))(u'_x(\delta_v)) = 0$ by the quadratic inertia identity, and $o_v(1) = \psi'(\delta_v) - 1$). On $(S_g \setminus S_\ell) \times \{0, 1\}$, take $o_v(X) = \sum_{i=0}^{M_k - 1} X^i$ (so $(o_v(X)(X-1)) = X^{M_k} - 1$ kills $u'_x(\delta_v)$ by GAP-7's `exists_inertia_eigenvalues` and `g_pow_sub_one_dvd_chosenGroupOrder`, and $o_v(1) = M_k = D.\mathrm{chosenGroupOrder}$).
  - *Main row bound $b_0$:* $b_0 := \mathrm{blockLoss}(\mathrm{none}) + \operatorname{length}_{O'}(\mathrm{Sel}_{m_0}(T_\pi)) < v_{O'}(\ell^{m_0})$ because $m_0 > \lfloor D.r \cdot \mathrm{rowBudget}(D, \ell) \rfloor$ and the total normalized budget is $\le r \cdot \mathrm{rowBudget}(D, \ell) \le D.r \cdot \mathrm{rowBudget}(D, \ell)$.
  - *Character block bounds $b_e$:* By Theorem D.7 (`hasTriangleCost_tateTwist`) and Theorem D.2 (`exists_length_shaOdd_le`), $b_e := \mathrm{blockLoss}(\mathrm{some}\,e) + v_{O'}(X)$ works, and $s_{\mathrm{tot}} := s_0 \cup \mathrm{im}(\mathrm{withConjInv}\,\tau)$ detects $Z$.
- *Final arithmetic absorption:* Applying Theorem E.4 (`ribet_first_order`) and taking $\operatorname{normLength}_{O'}$ (adding $3 v_\ell(M_k) \le 3 \operatorname{crudeUnit}(\ell, D)$ for $M_k^3 d$):
  \begin{align*}
  v_\ell(M_k^3 d)
  &\le 3 \operatorname{crudeUnit}(\ell, D) + (10 D.f r + 1)\operatorname{crudeUnit}(\ell, D) + \sum_{i} \operatorname{normLength}_{O'}(\mathrm{blockLoss}_i) + D.t\, v_\ell(X) \\
  &\quad + D.t\bigl(2 \operatorname{crudeUnit}(\ell, D) + 8 D.f \operatorname{crudeUnit}(\ell, D) + 6 D.h_2^{22} h\bigr) + (D.h_2^{22} + D.h_2) h \\
  &\le \Bigl(4 + 10 D.f r + D.t(2 + 10 D.f + 6 D.h_2^{22}) + D.h_2^{22} + D.h_2\Bigr)\operatorname{crudeUnit}(\ell, D) \\
  &\quad + D.t\, v_\ell(X) + 4 r D.f \operatorname{loss}(D, \ell) \\
  &\le r \Bigl(D.h_2^{27}\bigl(\operatorname{crudeUnit}(\ell, D) + v_\ell(X)\bigr) + 4 D.f \operatorname{loss}(D, \ell)\Bigr) = r \cdot \operatorname{rowBudget}(D, \ell),
  \end{align*}
  using $h \le v_\ell(M_k) \le \operatorname{crudeUnit}(\ell, D)$, $1 \le r$, $D.t \le D.h_2^{27}$, and $4 + 10 D.f + D.t(2 + 10 D.f + 6 D.h_2^{22}) + D.h_2^{22} + D.h_2 \le D.h_2^{27}$ from the datum hierarchy (`D.nat_le_of_hasLogBound`). $\square$
