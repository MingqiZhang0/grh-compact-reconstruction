# GAP-8 Module D: Odd Cyclotomic Sha and Triangular Auxiliary Primes

**Authoritative Frozen Source:** `grh-lean/grh-compact/` at commit `72fead102f663d5c7a407964a13dc0cf9d977207`  
**Principal Sources:** `Lib/Cyclotomic/OddSha/OddShaBound.lean`, `Lib/Cyclotomic/Kolyvagin/ComponentBound.lean`, `Lib/Cyclotomic/Voronoi/StickelbergerInteger.lean`, `New/Selmer/DenominatorBound.lean` (§D3), `New/Selmer/ReciprocityLaw.lean`, `New/Selmer/TrianglePrimes.lean`, `New/Selmer/TateTwistSteps.lean`.

---

## D1. Detecting Points for Cocycles Unramified off $\ell$ (`exists_detecting_points_cocycles`)

**Theorem D.1 (`exists_detecting_points_cocycles`).** Let $E \subseteq \mathbb{Q}(\zeta_N)$ ($N \ge 1$) and let $\ell$ be a prime. Then there exists a finite subset $s \subset G_E$ such that:
1. Whenever $N \le y$ and $\ell \le y^2$, $|s| \le y^{20}$;
2. For every $O$ (`PadicIntegerRing O ℓ`), every $n \ge 0$, every $e \ge 0$, and every $z \in \mathrm{selmerModule}(O(-e)/\ell^n, S_\ell, \emptyset)$,
   \[
   (\forall g \in s,\; z(g) = 0) \implies z = 0.
   \]

*Proof.* Set $M := N \ell^2 > 2$, so $K := \mathbb{Q}(\zeta_M)$ is totally complex and contains $E$. By `index_pow_at_places_le` (Dirichlet unit theorem + class-group / ray-class-group index bound at the places dividing $\ell$), the ray class group of $K$ of conductor $M$ with $M$-th powers modded out has finite order bounded by
\[
h_K \cdot [O_K^\times : \dots] \le M^{\phi(M)/2} \cdot M^{2|S_\ell(K)| + \dots}.
\]
By `exists_detecting_points_hom`, there exists a finite set $B \subset G_K$ of cardinality at most the base-2 logarithm of this ray-class-group order (plus generators for $\operatorname{Gal}(K/E)$) detecting all locally constant homomorphisms $G_K \to A$ killed by $M$ and unramified outside $S_\ell(K)$. Choose a section $s_0$ of $\chi_{\mathrm{cyc}} \bmod M : G_E \to (\mathbb{Z}/M\mathbb{Z})^\times$ (at most $\phi(M) \le M$ elements) and set $s := \operatorname{im}(s_0) \cup B \subset G_E$.

- *Cardinality bound:* Using Minkowski's class-number bound `classNumber_le`, $|\mathrm{disc}(K)| \le M^{\phi(M)}$, $|S_\ell(K)| \le [K : \mathbb{Q}] = \phi(M) \le M$, and $M = N \ell^2 \le y \cdot y^4 = y^5$, the binary logarithm of the ray-class-group order plus $\phi(M)$ is bounded by
  \[
  |s| \le \phi(M) + O(M^3 \log M) \le y^{20}.
  \]
- *Detection of cocycles (not merely cohomology classes):* Induct on $k$ where $\ell^k z = 0$ (starting from $k = n$). For $k = 0$, $z = 0$. For $k \mapsto k + 1$: let $z' := M z$. Since $M = N \ell^2$ and $\ell \mid M$, we have $\ell^k z' = 0$ and $z'$ vanishes on $s$, so by induction $M z = 0$ identically! Because $z$ is killed by $M$, on $G_K = \ker(\chi_{\mathrm{cyc}} \bmod M)$ the cyclotomic twist $\chi_{\mathrm{cyc}}^{-e}$ acts trivially on $z(G_E)$ (`cycPowDirichlet_smul_eq_self`), so $z|_{G_K}$ is a genuine **homomorphism** $G_K \to O/\ell^n$ killed by $M$ and unramified outside $S_\ell(K)$. Since $z$ vanishes on $B \subset s$, $z|_{G_K} = 0$. Finally, every $g \in G_E$ decomposes as $g = h \cdot s_0(\chi_{\mathrm{cyc}}(g) \bmod M)$ with $h \in G_K$, and the cocycle identity gives $z(g) = z(h) + \chi_{\mathrm{cyc}}^{-e}(h) z(s_0(\dots)) = 0 + 0 = 0$. $\square$

---

## D2. Uniform Odd Cyclotomic Sha Bound (`exists_length_shaOdd_le`)

**Theorem D.2 (`exists_length_shaOdd_le`).** Let $E \subseteq \mathbb{Q}(\zeta_N)$ be an abelian CM field and $t \ge 1$. Then there exists a positive integer $X$ satisfying
\[
1 \le X \le 2^{4(N + t + 3)^{27}} h_E
\]
such that for **every** rational prime $\ell$ (including $\ell = 2$), every $O$ (`PadicIntegerRing O ℓ`) containing a primitive $\operatorname{exp}((\mathbb{Z}/N\mathbb{Z})^\times)$-th root of unity (`HasEnoughRootsOfUnity`), every $0 \le e < t$, and every $n \ge 0$,
\[
\operatorname{length}_O \operatorname{Sha}_{\mathrm{odd}}(\ell, E, O, e, n) \le v_O(X).
\]

*Proof.* Set $y := N + t + 3$. By the Coates–Sinnott / Voronoi Stickelberger integer bound (`exists_isStickelbergerBound` in `StickelbergerInteger.lean:70`), for every $1 \le e < t$ there exists a positive integer $X_e$ satisfying $1 \le X_e \le 2^{(N + e + 3)^6} \le 2^{y^6}$ and `IsStickelbergerBound N e X_e` (meaning $X_e$ is a common multiple of the Stickelberger/Bernoulli denominators and twisted Bernoulli numbers at $-e$ over $\mathbb{Q}(\zeta_N)$). Define
\[
Y_e := 4 \varphi(N) \cdot (4 X_e^2) \qquad (1 \le e < t),
\qquad
X := \Bigl(\prod_{e=1}^{t-1} Y_e\Bigr)^{y^{20}} \cdot h_E.
\]
*Numerical bound on $X$:* Since $16 \varphi(N) \le 16 N \le 2^{2 y^6}$ and $X_e \le 2^{y^6}$, we have $Y_e \le 2^{4 y^6}$. Since there are $t - 1 \le y$ factors in the product,
\[
X \le \bigl((2^{4 y^6})^y\bigr)^{y^{20}} h_E = 2^{4 y^{27}} h_E = 2^{4(N + t + 3)^{27}} h_E.
\]
We now verify $\operatorname{length}_O \operatorname{Sha}_{\mathrm{odd}}(\ell, E, O, e, n) \le v_O(X)$ for all $\ell, O, e < t, n$:

- **Case 1: $e = 0$.** Here the twist is trivial and `shaLocalSet ℓ E 0` requires vanishing on all inertia groups above $\ell$ as well as away from $\ell$, so every element of $\mathrm{shaOdd}(\ell, E, O, 0, n)$ is an everywhere unramified homomorphism $G_E \to O/\ell^n$, i.e., a homomorphism from the ideal class group $\mathrm{Cl}(E)$ to $O/\ell^n$. Its $O$-length is at most $v_O(h_E) \le v_O(X)$.

- **Case 2: $e > 0$.** Since $O$ contains the $\operatorname{exp}((\mathbb{Z}/N\mathbb{Z})^\times)$-th roots of unity, we decompose any $x \in \mathrm{shaOdd}(\ell, E, O, e, n)$ into Dirichlet character components over $\operatorname{Gal}(\mathbb{Q}(\zeta_N)/\mathbb{Q}) \cong (\mathbb{Z}/N\mathbb{Z})^\times$ without dividing by $2$ or $\varphi(N)$: choosing coset representatives $s_t \in G_{\mathbb{Q}}$ for $t \in (\mathbb{Z}/N\mathbb{Z})^\times$ and elements $b(u, g) \in G_E$ representing $u(c g c^{-1} g^{-1})u^{-1}$, set
  \[
  z_\psi(g) := \sum_{t \in (\mathbb{Z}/N\mathbb{Z})^\times} (\chi_{\mathrm{cyc}}^e \psi)(s_t) \cdot x(b(s_t, g)) \in \mathrm{component}(\ell, e, \psi, n).
  \]
  By character orthogonality and the oddness condition $x(g^c) = -x(g)$ (which holds on $\mathrm{shaOdd}$ for $e > 0$), if $z_\psi = 0$ for all **odd** characters $\chi_{\mathrm{cyc}}^e \psi$ (i.e., $(\chi_{\mathrm{cyc}}^e \psi)(c) = -1$), then
  \[
  (4 \varphi(N)) \cdot x = 0.
  \]
  (Keeping the factor $4 \varphi(N)$ avoids ever inverting $2$ or $\varphi(N)$, so the argument works uniformly for $\ell = 2$ and $\ell \mid \varphi(N)$!)

  Now by the Stickelberger annihilator theorem (`nsmul_component_eq_zero` in `ComponentBound.lean:367`, proved via Jacobi-sum / Stickelberger annihilation and `sum_floorDiff_dvd`), $4 X_e^2$ annihilates every odd component $\mathrm{component}(\ell, e, \psi, n)$. Therefore, $Y_e = 4 \varphi(N) \cdot (4 X_e^2)$ annihilates the entire module $\mathrm{shaOdd}(\ell, E, O, e, n)$!

  We now bound the $O$-length by splitting on whether $\ell$ is small or large:
  - **Subcase 2a: $\ell \le y^2$ (small primes, including $\ell = 2$).** By Theorem D.1 (`exists_detecting_points_cocycles`), there is a detecting set $s \subset G_E$ of size $|s| \le y^{20}$ detecting all cocycles in $\mathrm{shaOdd}(\ell, E, O, e, n)$. Since $Y_e$ annihilates $\mathrm{shaOdd}$, `length_le_of_detecting_points` immediately gives
    \[
    \operatorname{length}_O \mathrm{shaOdd}(\ell, E, O, e, n) \le v_O\bigl(Y_e^{|s|}\bigr) \le v_O\bigl(Y_e^{y^{20}}\bigr) \le v_O(X).
    \]
  - **Subcase 2b: $\ell > y^2$ (large primes, so in particular $\ell > N + e + 3$ and $\ell \nmid 4 \varphi(N)$).** Since $\ell \nmid 4 \varphi(N)$, multiplication by $4 \varphi(N)$ is invertible on $O/\ell^n$, so $x \in \mathrm{shaOdd}$ is zero iff $z_\psi = 0$ for every odd character $\chi_{\mathrm{cyc}}^e \psi$. By the Kolyvagin–Rubin Euler system of Gauss sums (`exists_detecting_points_component` in `ComponentBound.lean:387`, after Rubin 1991 / Banaszak–Gajda 1996 / Rubin 2000 Thm. III.4.6), for each odd $\chi_{\mathrm{cyc}}^e \psi$ there exist at most $v_\ell(X_e) + 1$ Galois elements $\gamma_{\psi, i}$ detecting $\mathrm{component}(\ell, e, \psi, n)$. Pulling these back via $(t, \psi, i) \mapsto b(s_t, \gamma_{\psi, i})$ yields a detecting set for $\mathrm{shaOdd}$ of total cardinality at most
    \[
    \varphi(N) \cdot \varphi(N) \cdot \bigl(v_\ell(X_e) + 1\bigr) \le y^2 \cdot \bigl(\log_2(2^{y^6}) + 1\bigr) \le y^2 (y^6 + 1) \le y^{20}.
    \]
    Since $Y_e$ annihilates $\mathrm{shaOdd}$, `length_le_of_detecting_points` again yields
    \[
    \operatorname{length}_O \mathrm{shaOdd}(\ell, E, O, e, n) \le v_O\bigl(Y_e^{y^{20}}\bigr) \le v_O(X).
    \]
  Neither Vandiver's conjecture nor any hypothesis on the even part of the class group is ever used. $\square$

---

## D3. Cyclotomic Separation (`exists_cycChar_pow_sub_one_dvd`)

**Lemma D.3 (`exists_cycChar_pow_sub_one_dvd`, `DenominatorBound.lean:26`).** For every datum $D$ and prime $\ell$, there exist $h \le v_\ell(D.\mathrm{chosenGroupOrder})$ and $\gamma \in G_E$ such that:
1. Either $\ell \le D.h_2^2$ or $h = 0$;
2. For every $0 < a < D.t$, $\chi_{\mathrm{cyc}}(\gamma)^a - 1 \mid \ell^h$ in $\mathbb{Z}_\ell$.

*Proof.*
- **Case 1: $\ell > D.h_2^2$ (take $h = 0$).** Since $\ell > D.h_2^2 \ge D.\mathrm{cycloConductor}$, $\ell$ is unramified in $E \subseteq \mathbb{Q}(\zeta_{N_{\mathrm{cyc}}})$. Choose a primitive root $b \in (\mathbb{Z}/\ell\mathbb{Z})^\times$ (of order $\ell - 1 > D.t$). By local class field theory (`exists_inertia_cycChar_eq`), there is $\gamma \in I_\ell(G_{\mathbb{Q}})$ with $\chi_{\mathrm{cyc}}(\gamma) = b \in \mathbb{Z}_\ell^\times$. Since $\ell \nmid N_{\mathrm{cyc}}$, $\gamma$ acts trivially on $\mathbb{Q}(\zeta_{N_{\mathrm{cyc}}}) \supseteq E$, so $\gamma \in G_E$. For every $0 < a < D.t < \ell - 1$, $b^a \not\equiv 1 \pmod{\ell}$, so $\chi_{\mathrm{cyc}}(\gamma)^a - 1 \in \mathbb{Z}_\ell^\times$ divides $\ell^0 = 1$.
- **Case 2: $\ell \le D.h_2^2$ (take $h = v_\ell(D.\mathrm{chosenGroupOrder})$).** Pick a chosen place $v \nmid \ell$ (`exists_chosen_notMem_placesDividing`) with $q_v = D.g(i)$, and let $\varphi \in G_E$ be a geometric Frobenius at $v$ (`IsFrob A q_v φ⁻¹`). Then $\chi_{\mathrm{cyc}}(\varphi) = q_v = D.g(i)$ (or $q_v^{-1}$ up to unit). For every $0 < a < D.t$, `g_pow_sub_one_dvd_chosenGroupOrder` shows $D.g(i)^a - 1 \mid D.\mathrm{chosenGroupOrder}$, hence $\chi_{\mathrm{cyc}}(\varphi)^a - 1 \mid \ell^{v_\ell(D.\mathrm{chosenGroupOrder})} = \ell^h$ in $\mathbb{Z}_\ell$. $\square$

---

## D4. Triangular Taylor–Wiles Primes (`exists_isLaw`, `exists_isPrimeTriangle`)

### D4.1 Odd Kummer-Type Reciprocity Laws (`exists_isLaw`, `ReciprocityLaw.lean:48`)

**Proposition D.4 (`exists_isLaw`).** Let $E$ be stably unramified with $f = \mathrm{numInfPlaces}(E) \ge 4$, $r \ge 1$, $e \ge 0$, and let $x_i$ ($i \in I$ finite) be `IsSplitPlace r` Frobenius data over distinct primes $\mathfrak{p}_i$ of the maximal real subfield $E^+$. For any $k \le |I|$ elements $y_1, \dots, y_k \in G_E$, there exist a finite set $T$ of primes of $E^+$ and a locally constant function $z : G_E \to \mathbb{Z}/\ell^r$ such that `IsLaw r e (range (x · |>.frob)) T z` holds, $z(y_j) = 0$ for all $j$, and there exists $g \in \ker(\chi_{\mathrm{cyc}} \bmod \ell^r)$ with $z(g) \in (\mathbb{Z}/\ell^r)^\times$.

*Proof.* Work over the maximal real subfield $K = E^+$ of degree $f \ge 4$. Fix complex conjugation $c_0 \in G_K \setminus G_E$ and define $p : G_K \to G_E$ by $p(\sigma) = \sigma$ if $\sigma \in G_E$ and $\sigma c_0$ otherwise. Define the character $\kappa := \chi_{\mathrm{cyc}} \circ p : G_K \to \mathbb{Z}_\ell^\times$ and its mod-$\ell^r$ reduction $\rho : G_K \to (\mathbb{Z}/\ell^r)^\times$, which acts on $M := \mathbb{Z}/\ell^r$ by $\rho^{-e}$. Notice that every complex conjugation $c \in G_K$ has $\kappa(c) = 1$, so $c$ acts trivially on $M$.

Let $S := S_\ell(K) \cup \{\mathfrak{p}_i : i \in I\}$. By global Poitou–Tate duality (`selmerZ1.exists_split_primes_relations`) for the discrete $G_K$-module $M$ with local conditions at $S$ (vanishing on $\ker \kappa$ at $v \mid \ell$ and trivial on $\mathfrak{p}_i$ via Frobenius $x_i.\mathrm{frob}$), there is an auxiliary set of split places $s$ yielding a relation module whose $\ell$-torsion cocycle space $Z$ satisfies the Greenberg–Wiles cardinality bound:
\[
|Z| \cdot \ell^{k + 1} \le \ell^{|\iota|},
\]
where the crucial excess $\ell^{k+1}$ comes from comparing the local terms over $K = E^+$:
- At the $f$ real infinite places of $K$, $c_0$ acts trivially on $M$, contributing a factor $\ell^f$ to the denominator (since $f \ge 4$, this supplies the extra room $\ge 4$ needed to absorb the auxiliary Chebotarev places and the $+1$ for primitivity!).
- At the $|I|$ split places $\mathfrak{p}_i$, imposing vanishing on $x_i.\mathrm{frob}$ contributes a factor $\ell^{|I|} \ge \ell^k$ (killing all $y_1, \dots, y_k$).
- At $v \mid \ell$, the local cocycle space has size at most $\ell$ per place above $\ell$ (detected by a procyclic generator of $\kappa(D_v)$).

By `exists_primitive_relation`, the strict inequality $|Z| \cdot \ell^{k+1} \le \ell^{|\iota|}$ produces a primitive $\mathbb{Z}/\ell^r$-linear combination $z : G_E \to \mathbb{Z}/\ell^r$ of the dual reciprocity functionals that vanishes on all $y_1, \dots, y_k$, takes a unit value on some $g \in \ker(\chi_{\mathrm{cyc}} \bmod \ell^r)$, transforms by $\chi_{\mathrm{cyc}}^{e+1}$ under conjugation, is odd under $c_0$ (since $c_0$ acts by $-1$ on $\chi_{\mathrm{cyc}}$), and satisfies the global reciprocity law off a finite exceptional set $T$ against every even class $c \in \mathrm{evenClasses}(O, \mathrm{range}(x.\mathrm{w}), r, e)$ vanishing on $\{x_i.\mathrm{frob}\}$ (obtained by doubling $c$ to $c + c$, which descends to a $G_K$-cocycle with values in $M$ after composing with any additive homomorphism $u : O/\ell^r \to \mathbb{Z}/\ell^r$). $\square$

### D4.2 Construction of the Prime Triangle (`exists_isPrimeTriangle`, `TrianglePrimes.lean:24`)

**Theorem D.5 (`exists_isPrimeTriangle`).** Assume $E \subseteq \mathbb{Q}(\zeta_N)$ has $f \ge 4$, $N + t < y$, $\chi_{\mathrm{cyc}}(\gamma)^a - 1 \mid \ell^h$ for $0 < a < t$, $\ell \le y^2$ or $h = 0$, and $W$ is a set of Frobenius data containing, for every $\nu, g$, `mostFrobeniiAt E (δ^{ℓ^ν} g)` for some $\delta \in \ker \chi_{\mathrm{cyc}}$. Then there exist a finite linearly ordered set $(J, \le)$ and a monotone map $\mathrm{ty} : J \to \{1, \dots, t-1\}$ such that for every $\nu \ge 1$, there exist Taylor–Wiles places $Q$ of level $\ell^\nu$ with Frobenii in $W$ satisfying
\[
\mathrm{IsPrimeTriangle}\bigl(\nu,\, Q.w,\, Q.\tau,\, Q.\varphi,\, \gamma^{-1},\, t,\, \mathrm{ty},\, y h,\, y^{22} h\bigr).
\]

*Proof.* Let $s_0 \subset G_E$ be the detecting set from Theorem D.1 (`exists_detecting_points_cocycles`), with $|s_0| \le y^{20}$ when $\ell \le y^2$. Set
\[
J := \{e \in \mathrm{Fin}\,t : 0 < e\} \times_{\mathrm{lex}} s_0,
\qquad
\mathrm{ty}(e, p) := e.
\]
Note that for every $a \in \mathrm{Fin}\,t$,
\[
(\ell^h)^3 \prod_{k \neq a} (\chi_{\mathrm{cyc}}(\gamma)^a - \chi_{\mathrm{cyc}}(\gamma)^k) \mid \ell^{(t + 2)h} \mid \ell^{y h}
\]
(since $t + 2 \le N + t < y$), and $4(\chi_{\mathrm{cyc}}(\gamma)^a - 1)^2 \mid \ell^{yh}$ (using `four_dvd_cycChar_sub_one`: $4 \mid \chi_{\mathrm{cyc}}(\gamma) - 1$ when $\ell = 2$ by `StablyUnram`, and $4 \in \mathbb{Z}_\ell^\times$ when $\ell$ is odd). Also,
\[
(|J| + |s_0|) \cdot y h \le (t \cdot |s_0| + |s_0|) \cdot y h \le y \cdot y^{20} \cdot y h = y^{22} h
\]
(when $\ell \le y^2$; and when $h = 0$, both sides are $0$).

Now fix $\nu \ge 1$, and define $(x_j, T_j, z_j)$ **recursively along the lexicographic order on $J$** as follows. Suppose $(x_i, T_i, z_i)$ have been chosen for all $i < j = (e, p)$. Let $I_j := \{i < j : \mathrm{ty}(i) = e\}$.
1. *New law $r_j$:* Consider the finitely generated $\mathbb{Z}$-module $H$ of all evaluation tuples $(z(y))_{z \text{ a law}}$ as $y$ ranges over $\ker(\chi_{\mathrm{cyc}} \bmod \ell^\nu)$. Projecting $H$ onto the $|I_j|$ coordinates $\{z_i : i \in I_j\}$ gives a free $\mathbb{Z}$-module of rank $k \le |I_j|$ with basis realized by elements $y_1, \dots, y_k \in \ker(\chi_{\mathrm{cyc}} \bmod \ell^\nu)$. Apply Proposition D.4 (`exists_isLaw`) with $I = I_j$ and $y_1, \dots, y_k$ to obtain a new law $(r_j, T_j)$ for twist $e$ vanishing on $\{x_i.\mathrm{frob} : i \in I_j\}$ and on $y_1, \dots, y_k$, and an element $w \in \ker(\chi_{\mathrm{cyc}} \bmod \ell^\nu)$ with $r_j(w) \in (\mathbb{Z}/\ell^\nu)^\times$.
2. *Triangular separation element $u$:* By choice of the basis $y_1, \dots, y_k$, subtracting a $\mathbb{Z}$-linear combination of $y_1, \dots, y_k$ from $w$ produces an element $w' \in \ker(\chi_{\mathrm{cyc}} \bmod \ell^\nu)$ on which all earlier laws of the *same* twist $e$ vanish while $r_j(w') = r_j(w) \in (\mathbb{Z}/\ell^\nu)^\times$. Applying the Lagrange-nodal polynomial operator $\prod_{a \neq e} (m^d - m^a) m$ (where $m \equiv \chi_{\mathrm{cyc}}(\gamma) \pmod{\ell^\nu}$) via conjugation by $\gamma$ kills all earlier laws of *other* twists $d < e$ while multiplying $r_j(w')$ by $\prod_{a \neq e}(m^e - m^a)m \mid \ell^{yh}$. This yields $u \in \ker(\chi_{\mathrm{cyc}} \bmod \ell^\nu)$ such that $z_i(u) = 0$ for *all* $i < j$ and $2 r_j(u) \mid \ell^{yh}$!
3. *Choosing the next Frobenius $x_j$:* Put $g_p := [\gamma^{-1}, p] = (\gamma^{-1} p)^{-1}(p \gamma^{-1}) \in \ker(\chi_{\mathrm{cyc}} \bmod \ell^\nu)$. By hypothesis on $W$, there is $\delta \in \ker \chi_{\mathrm{cyc}}$ such that $W$ contains most Frobenii near
   \[
   \delta^{\ell^\nu} \cdot g_p \cdot g_p^c \cdot (u / u^c).
   \]
   Pick a split place $x_j \in W$ (away from $\ell$, $T_j$, and all earlier $\mathfrak{p}_i$ and $T_i$) whose Frobenius $\varphi_j$ agrees with $\delta^{\ell^\nu} g_p g_p^c (u / u^c)$ on $r_j$, on all earlier $z_i$ ($i < j$), and on all finitely many unramified $\mathbb{Z}/\ell^\nu(-e)$-cocycles!
   - On any **odd** law $z$ (like $r_j$ and $z_i$), $z(\delta^{\ell^\nu}) = \ell^\nu z(\delta) = 0$, $z(g_p g_p^c) = 0$ (oddness), and $z(u / u^c) = 2 z(u)$, so $z_i(\varphi_j) = 2 z_i(u) = 0$ for all $i < j$, while $2 r_j(\varphi_j) = 4 r_j(u) \mid \ell^{yh}$!
   - On any **even** class $c \in \mathrm{evenClasses}(O, \emptyset, \nu, e)$, $c(\delta^{\ell^\nu}) = 0$, $c(u / u^c) = 0$ (evenness), and $c(g_p g_p^c) = 2 c(g_p)$, so $c(\varphi_j) = 2 c(g_p) = 2 c([\gamma^{-1}, p])$.

*Verification of `IsPrimeTriangle`:*
- The `step` property follows immediately from `r_j.reciprocity` since $r_j(\varphi_i) = 0$ for all $i > j$ (by construction of $x_i$ for $i > j$) and $2 r_j(\varphi_j) \mid \ell^{yh}$!
- The `coboundary` property follows from $2 c([\gamma^{-1}, p]) = c(\varphi_j) = 0$ for all $p \in s_0$: the function $g \mapsto (\chi_{\mathrm{cyc}}^{-e}(\gamma^{-1}) - 1)(2c)(g) - (\chi_{\mathrm{cyc}}^{-e}(g) - 1)(2c)(\gamma^{-1})$ is a cocycle in $\mathrm{selmerModule}(O(-e)/\ell^\nu, S_\ell, \emptyset)$ (by Sah's identity) that vanishes at every $p \in s_0$ (since $2c([\gamma^{-1}, p]) = 0$), hence vanishes identically by Theorem D.1! $\square$

---

## D5. Removing Dependence on Even Classes (`add_conjGal_mem_evenClasses`, `hasTriangleCost_tateTwist`)

**Lemma D.6 (`add_conjGal_mem_evenClasses`, `TateTwistSteps.lean:17`).** For $e \neq 0$, if $c \in \mathrm{selmerModule}(O(-e)/\ell^\nu, S_\ell \cup S \cup \bar{S}, \emptyset)$ vanishes on `shaLocalSet ℓ E e`, then $c_+ := c + c \circ \mathrm{conjGal}$ lies in `evenClasses O S ν e`.

*Proof.* Since $S_\ell \cup S \cup \bar{S}$ is stable under complex conjugation and $\chi_{\mathrm{cyc}}(c g c^{-1}) = \chi_{\mathrm{cyc}}(g)$ (as complex conjugation acts by $-1$ on $\mu_{\ell^\infty}$, so conjugation by $c$ commutes with $\chi_{\mathrm{cyc}}$), $c \circ \mathrm{conjGal}$ is also a continuous 1-cocycle for $O(-e)/\ell^\nu$ unramified off $S_\ell \cup S \cup \bar{S}$. Clearly $c_+(g^c) = c_+(g)$, and $c_+$ vanishes on `shaLocalSet ℓ E 1` because `shaLocalSet ℓ E e` (for $e \neq 0$) is invariant under conjugation by $c$. $\square$

**Theorem D.7 (`hasTriangleCost_tateTwist`, `TateTwistSteps.lean:28`).** Assume `IsPrimeTriangle ν w τ φ γ t ty h c`. Let $e \in \mathrm{Fin}\,t$ and let $Z \le \mathrm{selmerModule}(O(-e)/\ell^\nu, S_\ell \cup \mathrm{range}(w) \cup \overline{\mathrm{range}(w)}, \emptyset)$ be a submodule such that every coboundary $c(g) = (\chi_{\mathrm{cyc}}^{-e}(g) - 1) m$ in $Z$ satisfies $(\chi_{\mathrm{cyc}}^{-e}(\gamma) - 1) c = 0$. If
\[
\operatorname{relLength}_O\bigl(Z, \mathrm{obeying}(\mathrm{crysRels}(O(-e)))\bigr) + \operatorname{length}_O \mathrm{shaOdd}(\ell, E, O, e, \nu) \le b,
\]
then `HasTriangleCost Z (withConjInv τ) (withConjInv φ) {j | ty j = e} (ℓ^h) b` holds.

*Proof.* Take $L := \mathrm{shaLocalSet}\,\ell\,E\,e$ in the definition of `HasTriangleCost`.
1. *Triangular elimination of tame inertia (Clause 1 of `HasTriangleCost`):* Let $j$ have $\mathrm{ty}(j) = e$ (so $e > 0$) and $z \in Z \cap \ker(\mathrm{res}_L)$ satisfy $z(\tau_i) = z(\tau_i^{-c})$ for all $i < j$ and $z(\varphi_i) = z(\varphi_i^{-c})$ for all $i < j$ with $\mathrm{ty}(i) = e$. By Lemma D.6, $z_+ := z + z \circ \mathrm{conjGal} \in \mathrm{evenClasses}(O, \mathrm{range}(w), \nu, e)$. Using the cocycle identity $z(g^{-1}) = -\chi_{\mathrm{cyc}}^{-e}(g^{-1}) z(g)$ and $\chi_{\mathrm{cyc}}(\tau_i) = 1$, $\chi_{\mathrm{cyc}}(\varphi_i) \equiv 1 \pmod{\ell^\nu}$ (`IsNewPlaces.cycInv_withConjInv`), we have $z_+(g) = z(g) - z(g^{-c})$ for $g \in \{\tau_i, \varphi_i\}$. Thus $z_+(\tau_i) = 0$ ($i < j$) and $z_+(\varphi_i) = 0$ ($i < j, \mathrm{ty}_i = e$). By `IsPrimeTriangle.step`, $\ell^h z_+(\tau_j) = 0$, i.e., $\ell^h z(\tau_j) = \ell^h z(\tau_j^{-c})$.
2. *Length bound without even classes (Clause 2 of `HasTriangleCost`):* Let $S \le Z \cap \ker(\mathrm{res}_L)$ consist of cocycles vanishing on all $\tau_k, \tau_k^{-c}$ and satisfying $z(\varphi_j) = z(\varphi_j^{-c})$ for all $j$ with $\mathrm{ty}(j) = e$.
   - First, $\operatorname{relLength}_O(Z, \ker(\mathrm{res}_L)) \le \operatorname{relLength}_O(Z, \mathrm{obeying}(\mathrm{crysRels}(O(-e))))$, because every integral crystalline cocycle in $Z_f(O(-e)|_{D_v})$ ($v \mid \ell$) vanishes on `shaLocalSet ℓ E e` (`crysCocycles.apply_eq_zero_of_cyclotomicGp`).
   - Second, every $z \in S$ is unramified off $S_\ell$ (`IsNewPlaces.mem_selmerModule_of_tame_eq_zero`).
     - If $e = 0$, then $S \subseteq \mathrm{shaOdd}(\ell, E, O, 0, \nu)$ directly, so $\operatorname{relLength}_O(S, S[\ell^h]) \le \operatorname{length}_O \mathrm{shaOdd}$.
     - If $e > 0$, consider the odd-projection map $\alpha : S \to \mathrm{shaOdd}(\ell, E, O, e, \nu)$ defined by $\alpha(z) := z \circ \mathrm{conjGal} - z$. Clearly $\alpha(z) \in \mathrm{shaOdd}$. What is $\ker \alpha$? If $z \in \ker \alpha$, then $z \circ \mathrm{conjGal} = z$, so $z$ is **even**, and $z_+ = 2z \in \mathrm{evenClasses}(O, \emptyset, \nu, e)$ vanishes on all $\varphi_j$ with $\mathrm{ty}(j) = e$. By `IsPrimeTriangle.coboundary`,
       \[
       d(\gamma) \cdot (4 z)(g) = d(g) \cdot (4 z)(\gamma) \qquad (d(g) := \chi_{\mathrm{cyc}}^{-e}(g) - 1),
       \]
       so $d(\gamma) \cdot (4 z)$ is a **coboundary** in $Z$! By the hypothesis $H$ on coboundaries in $Z$, $d(\gamma)$ annihilates $d(\gamma) \cdot (4 z)$, i.e., $4 d(\gamma)^2 \cdot z = 0$. Since $4 d(\gamma)^2 \mid \ell^h$ (`IsPrimeTriangle.coboundary`), we get $\ell^h z = 0$, i.e., $\ker \alpha \subseteq S[\ell^h]$!
     - Therefore $\operatorname{relLength}_O(S, S[\ell^h]) \le \operatorname{length}_O(\alpha(S)) \le \operatorname{length}_O \mathrm{shaOdd}(\ell, E, O, e, \nu)$.

Summing the two bounds yields $\operatorname{relLength}_O(Z, \ker(\mathrm{res}_L)) + \operatorname{relLength}_O(S, S[\ell^h]) \le b$. Even classes contribute **zero** uncontrolled Sha length. $\square$
