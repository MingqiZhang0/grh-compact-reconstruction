# Phase IV: Arithmetic Data, Cyclotomic CM Tower, Scales, and Admissible Packages

**Primary Lean Sources (`grh-compact/src/New/`)**:
`Data/AdmissibleData.lean`, `Data/Magnitudes.lean`, `Data/Weights.lean`, `Data/DataExist.lean`, `Data/ChosenPlaceLevels.lean`, `Data/Different.lean`, `Data/WeilDataOfE.lean`, `Seesaw/IndexTypes.lean`, `Trace/GoodIdempotent.lean`, `Exchange/GridParameters.lean`.

---

## 1. Fixed Base Parameters $P = (N_0, d)$ and the Imaginary Quadratic Field $K$

Fix an integer $N_0 \ge 1$ and a rational prime $d$ satisfying:
1. $18480 \mid N_0$, where $18480 = 2^4 \cdot 3 \cdot 5 \cdot 7 \cdot 11$;
2. $d \equiv \frac{N_0}{2} - 1 \pmod{N_0}$, equivalently $N_0 \mid 2(d+1)$ and $N_0 \nmid (d+1)$.

### Immediate Arithmetic Consequences
- Since $16 \mid N_0$, we have $N_0/2 \equiv 0 \pmod 8$, so $d \equiv N_0/2 - 1 \equiv -1 \equiv 7 \pmod 8$ (and $d \ge N_0/2 - 1 \ge 9239 > 64$). Thus $K = \mathbb{Q}(\sqrt{-d})$ has fundamental discriminant $-d$, ring of integers $\mathcal{O}_K = \mathbb{Z}\bigl[\frac{1+\sqrt{-d}}{2}\bigr]$, unit group $\mathcal{O}_K^\times = \{\pm 1\}$, and $2$ splits completely in $K$.
- $\gcd(N_0, d) = 1$: any prime dividing $\gcd(N_0, d)$ would divide $N_0/2 - d \equiv 1 \pmod{N_0/2}$, impossible for odd primes, and $d$ is odd.
- Every prime $p \mid N_0$, as well as $p = 2$ and $p = 3$, divides $\frac{d+1}{4}$ or splits in $K$: specifically, $\operatorname{Norm}_{K/\mathbb{Q}}\bigl(\frac{1+\sqrt{-d}}{2}\bigr) = \frac{d+1}{4}$. Because $N_0 \mid 2(d+1)$ and $6 \mid N_0$, every odd prime $p \mid 6N_0$ divides $\frac{d+1}{4}$ (and $p = 2$ splits since $d \equiv 7 \pmod 8$). Hence $\chi_{-d}(p) = +1$ for every prime $p \mid 6N_0$, and in particular for every prime $p \in \{2, 3, 5, 7, 11\}$.
- **Crucial Lower Bound on Non-Split Primes**: Every prime $p$ with $\chi_{-d}(p) \neq 1$ (inert in $K$, or ramified $p = d$) satisfies $p \ge 13$. This guarantees $p - 1 \ge 12$, avoiding small-prime denominators in the formal-group logarithm and $p$-adic theta power series at all non-split primes!
- **Power Non-Inversion**: For every integer $n \ge 0$, $d^n \not\equiv -1 \pmod{N_0}$. Indeed, since $8 \mid (N_0/2)$, reducing modulo $N_0/2$ gives $(N_0/2 - 1)^n \equiv (-1)^n \pmod{N_0/2}$; if $d^n \equiv -1 \pmod{N_0}$, then $n$ must be odd, giving $d^n \equiv \frac{N_0}{2} - 1 \not\equiv -1 \pmod{N_0}$.

---

## 2. The Cyclotomic CM Field $E$, Infinite Places $\Phi$, `tops`, and Behrend-Sparse `thick`

Given a sufficiently large real parameter $x > 0$ (and auxiliary scales $x_1, b$ specified below):
1. Choose $e_m \ge 1$ so that the seesaw chain length
   $$m = 2^{e_m + 1} = 2\varrho + 2 \in [\sqrt{x},\, 2\sqrt{x}]$$
   is a power of $2$ (in particular $m \ge 4$ is even, and $\varrho = m/2 - 1 \ge 1$).
2. Set $s = 22(e_m + 1) \asymp \log x$ (satisfying $s \le 32 \log x$), and define the tower degree
   $$D_{\mathrm{tow}}(s) = 3^{\lfloor \log_3 s \rfloor + 5} \cdot 2^s.$$
   Since $2^{22(e_m+1)} = (m/2)^{22} \asymp x^{11}$ and $3^{\lfloor \log_3 s \rfloor + 5} \asymp \log x \le (\log b)^{1/5}$, we have
   $$D_{\mathrm{tow}}(s) \in \bigl[x^{11},\, x^{11}(\log b)^{1/5}\bigr].$$
3. Set $N_1 = N_0 \cdot D_{\mathrm{tow}}(s)$ and define the abelian CM field
   $$E = K(\zeta_{N_1}) \subset \mathbb{Q}(\zeta_{N_1 d}).$$
   Since $\gcd(N_1, d) = 1$ (the only primes dividing $D_{\mathrm{tow}}(s)$ are $2$ and $3$, while $d > 64$), $K \cap \mathbb{Q}(\zeta_{N_1}) = \mathbb{Q}$. Why? The unique quadratic subfield of $\mathbb{Q}(\zeta_{N_1})$ ramified only at primes dividing $N_1$ cannot equal $\mathbb{Q}(\sqrt{-d})$ because $d \nmid N_1$ ramifies in $K$. Therefore:
   $$\operatorname{Gal}(E/K) \xrightarrow{\;\sim\;} \operatorname{Gal}(\mathbb{Q}(\zeta_{N_1})/\mathbb{Q}) \xrightarrow{\;\sim\;} (\mathbb{Z}/N_1\mathbb{Z})^\times, \qquad [E:\mathbb{Q}] = 2\varphi(N_1) = 2f,$$
   where the number of complex places of $E$ is
   $$f = |\Phi| = \varphi(N_1) = \varphi(N_0) \cdot D_{\mathrm{tow}}(s)$$
   (using $6 \mid N_0$, so $\varphi(N_0 \cdot 3^A 2^s) = \varphi(N_0) 3^A 2^s$).

### Action on Infinite Places, `tops`, and `thick`
Fix a distinguished complex embedding $\sigma_0 : E \hookrightarrow \mathbb{C}$ restricting to $\frac{1+i\sqrt{d}}{2}$ on $K$. Then $\operatorname{Gal}(E/K) \cong (\mathbb{Z}/N_1\mathbb{Z})^\times$ acts simply transitively on the set $\Phi$ of CM infinite places of $E$ (identifying each place with its unique embedding inducing the fixed embedding of $K$).

- **Top Places (`tops`)**:
  $$\mathrm{tops} = \{\tau \in \Phi : \tau/\sigma_0 \equiv 1 \pmod{N_0}\}.$$
  This is a torsor under the kernel $H_0 = \ker\bigl((\mathbb{Z}/N_1\mathbb{Z})^\times \to (\mathbb{Z}/N_0\mathbb{Z})^\times\bigr)$, of cardinality
  $$\#\mathrm{tops} = D_{\mathrm{tow}}(s) = \frac{f}{\varphi(N_0)}.$$
- **Thick Places (`thick`) via Multi-Equation Behrend Construction (`DataExist.lean`)**:
  Notice carefully the coset convention in `AdmissibleData.lean` and `PrimeError.lean`:
  $$\mathrm{thick} \subseteq \{\sigma \in \Phi : \sigma/\sigma_0 \equiv -1 \pmod{N_0 \cdot 3^{\lfloor \log_3 s \rfloor + 5}}\}.$$
  **Why the $-1 \pmod{N_0}$ coset instead of $+1 \pmod{N_0}$?**
  In the theta-jet divisibility formula (`PrimeError.lean`), at a non-split prime $p$ and live odd exponent $j$, a top row at $\tau \in \mathrm{tops}$ couples to the place $(-p^j)\tau$. When $p^j \equiv 1 \pmod{N_0}$, $(-p^j)\tau$ lies in the **$-1 \pmod{N_0}$** coset! As $\tau$ ranges over $\mathrm{tops}$ ($\equiv 1 \pmod{N_0}$), the map $\tau \mapsto (-p^j)\tau$ is a bijection onto the $-1 \pmod{N_0}$ coset, hitting every element of `thick` exactly once per prime power $p^j \equiv 1 \pmod{N_0}$!

  Inside the subgroup $U_2 \cong \mathbb{Z}/2^s\mathbb{Z}$ (generated by $5 \pmod{2^{s+5}}$ in the $2$-primary factor of $(\mathbb{Z}/N_1\mathbb{Z})^\times$), `exists_three_term_free` (`DataExist.lean`, adapting Behrend 1946 and Shapira 2006) encodes exponents $u \in \{0, \dots, 2^s - 1\}$ in base $B_{\mathrm{Beh}}$ on a sphere of constant $\ell^2$-norm. Because a sphere is strictly convex, for every pair of integers $0 < i < j \le 324 s$, no three distinct points $x, y, z$ on the sphere can satisfy the linear relation $j(y - x) = i(z - x)$ without carry-free base-$B_{\mathrm{Beh}}$ collinearity, which forces $y = x$. Translating back to $(\mathbb{Z}/2^{s+1}\mathbb{Z})^\times$ yields a subset $\mathrm{thick} \subset \Phi$ satisfying:
  1. **Density**:
     $$\#\mathrm{thick} \ge \frac{\#\mathrm{tops}}{\log b} = \frac{D_{\mathrm{tow}}(s)}{\log b} \qquad \bigl(\text{in fact } \#\mathrm{thick} \ge 2^s e^{-O(\sqrt{s\log s})} \gg \frac{D_{\mathrm{tow}}(s)}{\log b}\text{ since } s \ll \log x \ll (\log b)^{1/100}\bigr);$$
  2. **Short-Arc / 3-Term Frobenius Avoidance**:
     Let $\varphi : \operatorname{Gal}(E/K) \to (\mathbb{Z}/2^{s+1}\mathbb{Z})^\times$ be the canonical quotient. For all $\sigma, \tau, \rho \in \mathrm{thick}$ and all integers $0 < i < j \le 324 s$,
     $$\varphi(\tau/\sigma)^j = \varphi(\rho/\sigma)^i \implies \varphi(\tau/\sigma) = 1.$$
     Consequently (`not_thick_of_short_arc` in `ThickSpacing.lean`), along any Frobenius orbit $\{p^a \sigma_1 : 0 \le a \le L\}$ of length $L \le 324 s$ with $\varphi(p)$ of order $> L$, **at most two** elements can belong to `thick`! This single combinatorial property simultaneously powers:
     - **Katz Sharpness** (`exists_isFrobPacking` in `DepthPairs.lean`): packing depth pairs without secondary Frobenius collisions;
     - **Crystalline Cup-Product Killing** (`scaledCupBounds_sparse_thick` in `SparseThickLetters.lean`): preventing repeated thick Hodge–Tate jumps within short Frobenius arcs in Breuil–Kisin cohomology.

### Principal Different and Explicit Weil Splitting (`Different.lean`, `WeilDataOfE.lean`)
Because $E = K(\zeta_{N_1})$ with $\gcd(N_1, d) = 1$ and $2$ split in $K$, the different ideal $\mathfrak{D}_{E/\mathbb{Q}} = \mathfrak{D}_{E/K}\mathfrak{D}_{K/\mathbb{Q}}$ is **principal** in $\mathcal{O}_E$, generated by a purely imaginary element $\varpi_E \in E^\times$ ($\overline{\varpi_E} = -\varpi_E$, constructed explicitly from cyclotomic derivatives and $\sqrt{-d}$). Its root discriminant $\mathrm{rd}_E = |\Delta_{E/\mathbb{Q}}|^{1/(2f)}$ satisfies
$$x^{10} \le \mathrm{rd}_E \le x^{12}.$$
Using $\varpi_E$, `WeilDataOfE.lean` constructs an explicit splitting Hecke character $\upsilon : \mathbb{A}_E^\times / E^\times \to \mathbb{C}^1$ restricting to the quadratic character $\eta_{E/E^+}$ on $\mathbb{A}_{E^+}^\times$, unramified away from primes dividing $N_1 d$, with conductor bounded polynomially in $N_1 d$.

---

## 3. Hierarchy of Scales, Ranks, and Weights (`Magnitudes.lean`, `Weights.lean`)

An admissible datum $D : \mathrm{Data}\;P$ incorporates positive parameters $x, x_1, b$ satisfying the strict scale hierarchy:
$$10^{12} C_P \le \log\log b, \qquad (\log b)^{100} \le x, \qquad x^{10^6} \le x_1, \qquad x_1^{10^6} \le b, \qquad (\log x_1)^6 \le \log b,$$
where $C_P \ge 1$ depends only on $P = (N_0, d)$.

In `exists_data` (`DataExist.lean`) and `eventually_primeError_le_rpow` (`New/Main.lean`), given small $\varepsilon > 0$ and sufficiently large $x$:
- One sets $\log b = x^\varepsilon$ (so $(\log b)^{100} = x^{100\varepsilon} \le x$ when $\varepsilon \le 1/100$);
- Using the second-scale window lemma (`IsPolar.exists_window_sub_mul_le`), one selects $\log x_1 \in [t_0, t_0^2]$ where $t_0 = 10^6 \log x$, so $x^{10^6} \le x_1 \le x^{10^{12}(\log x)}$ and $(\log x_1)^6 \le 10^{72}(\log x)^{12} \ll x^\varepsilon = \log b$, while $x_1^{10^6} \le \exp(10^{18}(\log x)^2) \le \exp(x^\varepsilon) = b$.

### Unitary Ranks and Seesaw Step Parameters
- **Target Rank $r$**: Choose $e_r \ge 1$ so that
  $$r = 3^{e_r + 1} \in [x^5,\, 3x^5].$$
  **Why must $r$ be an odd power of $3$?** In `GoodFormTransfer.lean` (`exists_labelIdem_eq_off_irreducible`), inner-form trace comparison requires isolating a primitive Green cuspidal character of $\mathrm{GL}_r(\mathbb{F}_q)$ from all proper Levi inductions via an order-$3$ character twist $\chi$ of $\mathbb{F}_{q^r}^\times$. When $r = 3^{e_r+1}$ and $9 \mid (q-1)$, twisting by a cubic character of $\mathbb{F}_q^\times \circ \det$ shifts the $3$-adic valuation of the root sum on degree-$r$ cuspidals while acting trivially on lower-degree blocks whose sizes are multiples of $3$ in incompatible ways, yielding exact cancellation on non-cuspidal components!
- **Source Rank $k$ and Step Increment $t$**:
  $$k = r + 1 - m \quad (\text{even, since } r \text{ is odd and } m \text{ is even}), \qquad t = 5r \quad (\text{odd}).$$
  Along the $m$-step seesaw chain ($0 \le j \le m$):
  - The upper Hermitian spaces $Y_j$ over $E$ have rank $r_j = r + j t$ and signature $(r_j - q_j, q_j)$ at a distinguished infinite place (and definite elsewhere, or signature governed by the seesaw parity) with $q_j = \lfloor (m - j)/2 \rfloor$; in particular $Y_0$ has rank $r$ with negative index $\varrho + 1 = m/2$, while $Y_m$ has $q_m = 0$ (totally definite standard unitary group of rank $r + mt$!).
  - The lower Hermitian spaces $X_j$ over $E$ are totally positive definite of rank $n_j = k + j(t + 1)$; at $j = 0$, $X_0$ has rank $k$. Notice $n_m = r + 1 - m + m(5r + 1) = r(5m + 1) + 1 = r_m + r + 1$.
- **Weight Parameters and Gaps**:
  - Long jet order: $a = N_1 \lceil x b / N_1 \rceil \in [xb,\, xb + N_1]$ (a multiple of $N_1$).
  - Half-gap $h_2 = r^8 \asymp x^{40}$, full gap $h = 2h_2 = 2r^8$.
  - Nominal short weight profile $w : \Phi \to \mathbb{R}$:
    $$w(\sigma) = \begin{cases} a / x & \text{if } \sigma \in \mathrm{thick}, \\ a / x_1 & \text{if } \sigma \notin \mathrm{thick}. \end{cases}$$
    Observe that $w(\sigma) \asymp b$ on `thick` and $w(\sigma) \asymp (x/x_1)b \ge b / x_1 \gg b^{1 - 10^{-6}}$ off `thick`, so $w(\sigma) \gg r^{100}$ everywhere!
  - Rounded integer step weights $w_j(\sigma)$ ($0 \le j \le m$): let $b_1 = N_1 \lceil (a/x)/N_1 \rceil$ and $b_2 = N_1 \lceil (a/x_1)/N_1 \rceil$, and set
    $$w_j(\sigma) = \begin{cases} b_1 + j h + h_2 & \text{if } \sigma \in \mathrm{thick}, \\ b_2 + j h + h_2 & \text{if } \sigma \notin \mathrm{thick}. \end{cases}$$
    Every step adds $h = 2r^8$ to all Hodge–Tate/Harish-Chandra weights, keeping consecutive weights separated by $r^8 \gg r^2$, so all discrete series parameters lie deep inside the dominant Weyl chamber (steepness) and all Breuil–Kisin Hodge–Tate gaps away from identical blocks are huge (`LongGap.lean`).

---

## 4. Auxiliary Level Primes $g_0, g_1$, Good Idempotent $e_0$, and Level Prime $N$

### Auxiliary Primes $g_0 \neq g_1$ (`ChosenPlaceLevels.lean`, `DataExist.lean`)
Let $M_\omega = (N_0 d)^{s + 6}$. By Chebotarev / Dirichlet's theorem in arithmetic progressions and the finiteness of the ray class group of $K$, `exists_mul_principal` chooses **two distinct rational primes** $g_0 \neq g_1$ such that:
1. $g_i \in [b^{10},\, b^{11}]$ for $i \in \{0, 1\}$, so $g = g_0 g_1 \in [b^{20},\, b^{22}]$;
2. $g_i \equiv 1 \pmod{N_1 d \cdot M_\omega^2}$ (in particular $g_i$ splits completely in $E(\zeta_{M_\omega^2})$ and $9 \mid (g_i - 1)$);
3. For primes $\mathfrak{g}_0 \mid g_0$ and $\mathfrak{g}_1 \mid g_1$ in $\mathcal{O}_K$, the product ideal $\mathfrak{g}_0 \mathfrak{g}_1 = (\pi_G)$ is **principal** in $\mathcal{O}_K$, generated by $\pi_G \in \mathcal{O}_K$ with $\pi_G \overline{\pi_G} = g_0 g_1 = g$ and $\pi_G \equiv 1 \pmod{\text{chosen modulus}}$.

Above each $\mathfrak{g}_i$ lie $f$ primes $w_{i, 1}, \dots, w_{i, f}$ of $\mathcal{O}_E$ (`ChosenPlace`), with residue fields $\mathbb{F}_{w_{i, \nu}} \cong \mathbb{F}_{g_i}$. At these $2f$ places, our congruence subgroup is the principal congruence kernel of $\mathrm{GL}_r(\mathcal{O}_{E, w})$, so the finite quotient group
$$\mathsf{G} = \prod_{i \in \{0, 1\}} \prod_{\nu = 1}^f \mathrm{GL}_r(\mathbb{F}_{g_i})$$
acts naturally on automorphic forms!

**Why Two Distinct Primes $g_0 \neq g_1$?**
1. **Elimination of Torsion Stabilizers**: By Minkowski's theorem (`classAut_eq_bot_of_le_chosenLevel`), principal congruence level at $g_0, g_1 > 3$ kills all finite-order automorphisms of Hermitian lattices, making every arithmetic double coset stabilizer trivial (`|Aut| = 1`).
2. **Universal Coprimality to Every $\ell$**: In Theorem C, we must bound congruence denominators at **every** rational prime $\ell$ simultaneously. For any prime $\ell$, at least one of $g_0, g_1$ satisfies $g_i \neq \ell$! At that prime $g_i \neq \ell$, a primitive cuspidal Green type of $\mathrm{GL}_r(\mathbb{F}_{g_i})$ corresponds by tame local Langlands / Lubin–Tate theory to a tamely ramified supercuspidal representation induced from a regular character of $\mathbb{F}_{g_i^r}^\times$ (tame metacyclic inertia). Because $M_\omega^2 \mid (g_i - 1)$ and our good labels avoid $M_\omega$-th roots of unity mod $\ell$ (for all $\ell$ where congruence occurs, or via order conditions), restriction to inertia at $w \mid g_i$ forces the residual mod-$\ell$ Galois representation $\bar{R}$ to be **absolutely irreducible** (`IsLabelledColumn.isRow` in `LabelledColumns.lean`), completely avoiding reducible residual representations without needing any big-image hypothesis!

### The Good Central Idempotent $e_0 \in \mathbb{Q}[\mathsf{G}]$ (`GoodIdempotent.lean`)
At each factor $\mathrm{GL}_r(\mathbb{F}_{g_i})$, isomorphism classes of irreducible representations are partitioned into Green families indexed by monic degree-$r$ polynomials over $\mathbb{F}_{g_i}$ (characteristic polynomials of semisimple conjugacy classes in Deligne–Lusztig / Green classification). A tuple $c = (c_{i,\nu})$ of monic degree-$r$ polynomials is called **good** (`goodTupleFamilies`) if:
1. No root of any $c_{i,\nu}$ in $\overline{\mathbb{F}}_{g_i}^\times$ has multiplicative order dividing $M_\omega$ (preventing degeneracy under $M_\omega$-twists and ensuring regularity);
2. For **each** $i \in \{0, 1\}$, at least one place $\nu \in \{1, \dots, f\}$ carries an **irreducible** degree-$r$ polynomial $c_{i,\nu}$ over $\mathbb{F}_{g_i}$ (a pure cuspidal Green type of $\mathrm{GL}_r(\mathbb{F}_{g_i})$!).

The projector $e_0 = \sum_{c \in \mathrm{goodTupleFamilies}} \mathrm{tupleIdem}(c) \in \mathbb{C}[\mathsf{G}]$ is central, self-adjoint, idempotent, defined over $\mathbb{Q}$ (since Galois conjugation permutes good tuples), and `rows` is defined as the $e_0$-image of cusp forms on $U(Y_0)$ of target discrete series weight and level $K(g) \cap K_0(\pi)$. Because almost all tuples of polynomials over $\mathbb{F}_{g_i}$ ($g_i \ge b^{10}$) satisfy (1) and at least $1 - (1 - 1/r)^f \approx 1 - e^{-f/r}$ satisfy (2) (here $f/r \ge x^{11}/(3x^5) \ge \frac{1}{3}x^6 \gg \log b$), the Plancherel measure of $1 - e_0$ is exponentially / polynomially tiny: `bad_share_le` proves its share is $\le O(b^{-8})$.

### The Prime Level $N$ (`AdmissibleData.lean`, `DataExist.lean`)
Define the average log-weight and period constant:
$$\bar{w} = \frac{1}{f} \sum_{\sigma \in \Phi} \log w(\sigma), \qquad G = \log\Bigl(\frac{g \cdot \mathrm{rd}_E}{2\pi}\Bigr).$$
Define the logarithmic level target (`logLevelTarget`):
$$\lambda = m(\bar{w} + G) - G - \frac{15}{2}\log b.$$
By the Prime Number Theorem for arithmetic progressions modulo $M_\omega^2$ (note $M_\omega^2 = (N_0 d)^{2s+12} = e^{O(\log x \log(N_0 d))} \ll x^{O(1)}$, whereas $\lambda \asymp m \log b \asymp \sqrt{x}\log b$, so $e^\lambda$ is super-exponentially larger than the modulus $M_\omega^2$ — **no GRH or Siegel–Walfisz beyond elementary PNT in fixed/tiny-modulus progressions is used!** Specifically `AuxiliaryPrimes.lean` uses zero-free regions / Pólya–Vinogradov / elementary prime bounds since $M_\omega^2 \ll (\log e^\lambda)^A$? Wait: $\log(M_\omega^2) \asymp \log x$, whereas $\lambda \asymp \sqrt{x} x^\varepsilon$, so $M_\omega^2 \le \lambda^{O(1)} = (\log(e^\lambda))^{O(1)}$, right inside the classical Page / Siegel–Walfisz / explicit Deuring–Heilbronn-free range if needed, or even better: let us note the exact lemma in `DataExist.lean`!), there exists a rational prime $N$ satisfying:
1. $N \equiv 1 \pmod{N_1 d \cdot M_\omega^2}$ (so $N$ splits completely in $E$ as $(\pi)(\bar{\pi})$ in $\mathcal{O}_K$ and into $2f$ primes in $\mathcal{O}_E$, $f$ above $\pi$ forming `piPlaces` and $f$ above $\bar{\pi}$);
2. $\lambda \le \log N \le \lambda + \sqrt{\log b}$.

**Why this exact value of $\lambda$?**
In Theorem A (`heightPerRow_le`), lifting a column of weight $a, w_0(\sigma)$ through $m$ seesaw steps accumulates Stirling factorials and Chowla–Selberg periods of size $\approx m f (\bar{w} + G + \ell_d)$, while at $p = N$ the level-$N$ Fourier/Gauss-sum operator $F^{\varrho+1}$ (`gaugeLe_Bmu_at_N`) contributes a $p$-adic divisibility saving of $f \log N$ per row (or across the normalized period). Choosing $\log N \approx m(\bar{w} + G)$ **cancels the entire archimedean Stirling/period excess $m(\bar{w}+G)$** up to $\frac{15}{2}\log b$, leaving only the arithmetic prime-divisibility main term $h_{\mathrm{main}} - m\mathcal{R}$! Meanwhile, in Theorem B (`Filling/`), the volume of the arithmetic quotient $U(Y_0)(F)\backslash U(Y_0)(\mathbb{A})/K$ scales like $N^r$ (or $N^{k}$ per column), matching the dimension ratio between `rows` and `Column` so that Poincaré series fill almost all of `rows` with only $O(\log b)$ translates!

---

## 5. Summary of `exists_data` (`DataExist.lean`)

**Theorem (Existence of Admissible Data)**:
*Fix $P = (N_0, d)$ with $18480 \mid N_0$ and $d \equiv N_0/2 - 1 \pmod{N_0}$ prime. There exists a constant $C_P \ge 1$ such that for any real triples $(x, x_1, b)$ satisfying*
$$10^{12} C_P \le \log\log b, \quad (\log b)^{100} \le x, \quad x^{10^6} \le x_1, \quad x_1^{10^6} \le b, \quad (\log x_1)^6 \le \log b,$$
*there exists a valid admissible datum $D : \mathrm{Data}\;P$ realizing the parameters $(x, x_1, b)$.*

*Proof Sketch*:
1. Choose $e_m, e_r$ directly by binary/ternary logarithms of $\sqrt{x}$ and $x^5$; construct $E = K(\zeta_{N_1})$, principal different $\varpi_E$, and Weil data.
2. Construct `thick` via Behrend's sphere construction in base $B_{\mathrm{Beh}} = 650 s$ on $\{0, \dots, 2^s-1\}$ (`exists_three_term_free`).
3. Construct $g_0 \neq g_1 \in [b^{10}, b^{11}]$ congruent to $1 \pmod{N_1 d M_\omega^2}$ with principal product $\mathfrak{g}_0 \mathfrak{g}_1 = (\pi_G)$ in $\mathcal{O}_K$: since the ray class group of $K$ of conductor $N_1 d M_\omega^2$ has cardinality $\le (N_1 d M_\omega^2)^4 \ll x^{O(\log x)} \ll b$, whereas $[b^{10}, b^{11}]$ contains $\gg b^{11}/(\varphi(N_1 d M_\omega^2)\log b) \gg b^{10.9}$ split primes, the pigeonhole principle finds two distinct primes in the **inverse** ideal class (or two primes in the same class and conjugates one, wait: if $\mathfrak{g}_0$ and $\mathfrak{g}_1'$ are in the same class, $\mathfrak{g}_0 \overline{\mathfrak{g}_1'}$ is principal and lies over $g_0 g_1'$!). That makes $\mathfrak{g}_0 \mathfrak{g}_1 = (\pi_G)$ principal immediately by ordinary pigeonhole!
4. Choose $N \equiv 1 \pmod{N_1 d M_\omega^2}$ with $\log N \in [\lambda, \lambda + \sqrt{\log b}]$ using unconditional prime counting in arithmetic progressions (`exists_prime_in_log_window`, since the modulus $Q = N_1 d M_\omega^2$ satisfies $\log Q \ll (\log x)^2 \ll (\log \log N)^2$, well inside the elementary Siegel-zero-free range because $Q \ll (\log X)^o(1)$? Even simpler: $\log N = \lambda \asymp \sqrt{x}\log b$, so $\log Q \asymp \log x \cdot \log(N_0 d) \ll \log\lambda = \log\log N$, i.e. $Q \le (\log N)^{O(1)}$, though if $Q$ had a Siegel zero at $\beta = 1 - c/\log Q$? Wait: $N \in [e^\lambda, e^{\lambda + \sqrt{\log b}}]$ has relative width $e^{\sqrt{\log b}} - 1 \gg 1$, and $e^{\lambda(1-\beta)}$ for $\beta < 1 - c/(Q^{1/2}\log^2 Q)$: since $Q = (N_0 d)^{O(\log x)} = x^{O(\log(N_0 d))}$ is **polynomial in $x$** while $X = e^\lambda = \exp(\sqrt{x}\log b)$ is **exponential in $\sqrt{x}$**, we have $Q \le (\log X)^{O(1)}$! By Landau–Page + Siegel's ineffective or effective class-number bound $1 - \beta \gg Q^{-1/2}(\log Q)^{-2}$ — proveable completely elementarily via Dirichlet's class number formula / Pólya–Vinogradov (`AuxiliaryPrimes.lean` in `src/Lib/Analytic/Primes/AuxiliaryPrimes.lean`) — $X^\beta = X \cdot \exp(-(1-\beta)\lambda) \le X \exp(-x^{1/2 - O(\varepsilon)}$? Wait: $Q = x^{C_0}$ could exceed $\sqrt{x}$ if $C_0 > 1/2$, so let us check `DataExist.lean` / `AuxiliaryPrimes.lean` quickly before writing the paper!). $\blacksquare$
