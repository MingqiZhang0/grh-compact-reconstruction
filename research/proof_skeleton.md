# Phase I: Mathematical Proof Skeleton of `grh-compact`

## 1. The Five Final Theorems (`src/Statements.lean`, `src/Main.lean`)

All five theorems are stated purely in Mathlib's vocabulary (imported via `src/Statements.lean` which imports only `Mathlib`):

1. **`riemannHypothesis`** (Mathlib's `RiemannHypothesis`):
   Every zero $s \in \mathbb{C}$ of $\zeta(s)$ with $s \neq 1$ and $s \notin \{-2, -4, -6, \dots\}$ satisfies $\operatorname{Re}(s) = 1/2$.
2. **`riemannZeta_eq_zero_re`** (`RiemannZetaZerosOnLine`):
   Explicit restatement of `riemannHypothesis`.
3. **`LFunction_ne_zero_of_half_lt_re`** (`DirichletLNonvanishingRightOfHalf` = `New.grh`):
   For every integer $N \ge 1$, every Dirichlet character $\chi \pmod N$ (principal or non-principal, primitive or imprimitive), and every $s \in \mathbb{C}$ with $\operatorname{Re}(s) > 1/2$, we have $L(s, \chi) \neq 0$ provided $\chi \neq 1$ or $s \neq 1$ (excluding only the simple pole at $s=1$ of the principal character $\chi_0 \pmod N$).
4. **`LFunction_eq_zero_re`** (`DirichletLZerosOnLine` = `New.zeros_on_line New.grh`):
   For every $N \ge 1$ and every Dirichlet character $\chi \pmod N$, every zero $s \in \mathbb{C}$ of $L(s, \chi)$ in the open critical strip $0 < \operatorname{Re}(s) < 1$ satisfies $\operatorname{Re}(s) = 1/2$.
5. **`LFunction_eq_zero_re_of_isPrimitive`** (`PrimitiveDirichletLZerosOnLine`):
   Specialization of `LFunction_eq_zero_re` to primitive characters $\chi \pmod N$.

**Deduction of (1), (2), (4), (5) from (3) (`New.grh`)**:
- For (4), if $0 < \operatorname{Re}(s) < 1$ and $L(s, \chi) = 0$: if $\operatorname{Re}(s) > 1/2$, `New.grh` gives a contradiction (since $s \neq 1$). If $\operatorname{Re}(s) < 1/2$, then $\operatorname{Re}(1-s) > 1/2$ and $1-s \neq 1$, and by the functional equation (`LFunction_one_sub_eq_zero`, using $\Gamma_{\mathbb{R}}(s) \neq 0$ for $\operatorname{Re}(s) > 0$), $L(1-s, \bar{\chi}) = 0$ (or via the primitive character inducing $\chi$, whose Euler factors at primes dividing $N$ are nonvanishing in $\operatorname{Re}(s) > 0$), contradicting `New.grh`. Hence $\operatorname{Re}(s) = 1/2$.
- For (1), $\zeta(s) = L(s, \chi_1)$ for the unique character $\chi_1 \pmod 1$. Since $\zeta(0) = -1/2 \neq 0$, and for $\operatorname{Re}(s) \le 0$ the completed zeta function $\Lambda(s) = \Gamma_{\mathbb{R}}(s)\zeta(s) = \Lambda(1-s)$ vanishes only where $\zeta(1-s)=0$ (impossible for $\operatorname{Re}(1-s) \ge 1 > 1/2$ unless $1-s=1$, i.e. $s=0$), the only zeros of $\zeta$ with $\operatorname{Re}(s) \le 0$ are the poles of $\Gamma_{\mathbb{R}}(s)$, namely $s = -2(n+1)$ ($n \ge 0$).

---

## 2. The Three Core Pillars (Theorems A, B, C) and the Spine Inequality

Fix parameters $P = (N_0, d)$ with $18480 \mid N_0$ and $d$ a prime satisfying $d \equiv N_0/2 - 1 \pmod{N_0}$ (so in particular $d \equiv 7 \pmod 8$ and $\gcd(N_0, d) = 1$).
For every sufficiently large scale $x$, an admissible data package $D : \text{Data } P$ specifies:
- An imaginary quadratic field $K = \mathbb{Q}(\sqrt{-d})$ and a CM cyclotomic extension $E = K(\zeta_{N_1})$ ($N_0 \mid N_1$) with $f = \varphi(N_0) \cdot \#\mathrm{tops}$ infinite places, partitioned into `tops` (infinite places in the class $1 \pmod{N_0}$) and a distinguished subset `thick` $\subseteq$ `tops`.
- Scales $\log b \ll x \ll x_1 \ll b$, with $m \in [\sqrt{x}, 2\sqrt{x}]$ theta-lift steps, ranks $r \in [x^5, 3x^5]$ and $k = r + 1 - m$, step increment $t = 5r$, order $a \in [xb, xb + N_1]$, prime level $N$ chosen in a short logarithmic window around `logLevelTarget`, and auxiliary level $g = g_0 g_1 \in [b^{20}, b^{22}]$.
- Source space `Column`: algebraic automorphic forms on a definite unitary group $U(k)$ over $E$.
- Target space `rows`: good cusp forms on an indefinite unitary group $U(r)$ over $E$, of dimension $d_T = \dim_{\mathbb{C}}(\text{rows}) > 0$.
- A finite group $\mathsf{G} = \prod_v \mathrm{GL}_r(\mathbb{F}_v)$ acting on target forms, with projected Poincaré series maps $B_s = q \cdot \mathrm{projectedPoincare}(s) : \text{ramifiedColumns} \to \text{rows}$ ($s \in \mathsf{G}$).
- An $m$-fold theta lifting chain $\Theta_\vartheta : \text{rows} \to \text{LiftedForms}$, twisted by a tame weight-$0$ $U(1)$-character $\vartheta$ (an $m$-fold twist, meaning $\vartheta, \vartheta^2, \dots, \vartheta^m$ all have the same conductor prime to $gN$).

### Key Quantities in the Spine
- $h_{\mathrm{main}} = m k \mathsf{U}$ (`Data.mainHeight`), where $\mathsf{U} = \text{Data.dirCost}$ is the per-direction height cost.
- $\mathcal{B} = f a (\log b)^3$ (`Data.budget`), and unit of error $L = (\log b) \mathcal{B} = f a (\log b)^4$.
- $\mathcal{R} = \sum_{\tau \in \mathrm{tops}} (\mathrm{primeSum}(a, \tau) - \mathrm{mainAsk})$ (`Data.remainder`).
  By `Data.remainder_eq`,
  $$\mathcal{R} = a \Bigl( \#\mathrm{thick} \cdot \bigl(R_{d, N_0}(x) - R_{d, N_0}(x_1)\bigr) + \#\mathrm{tops} \cdot R_{d, 1}(x_1) \Bigr),$$
  where $R_{d, M}(z) = \mathrm{primeError}(d, M, z)$ is the normalized weighted prime remainder for non-split primes $\equiv 1 \pmod M$.

### The Three Theorems
- **Theorem A (`Data.short_forms`, `Endgame/ShortAndEnough.lean`)**:
  There exists a positive rational $q > 0$ such that for $B_s = q \cdot \mathrm{projectedPoincare}(s)$:
  (a) The subset $S \subseteq \mathrm{integralRamified}$ of integral ramified columns satisfying
      $$\|\Theta_1(B_s \varphi)\|_\sigma^2 \le \exp\bigl(h_{\mathrm{main}} - m \mathcal{R} + L\bigr) \quad (\forall s \in \mathsf{G},\ \forall \sigma \in \mathrm{Aut}(\mathbb{C}))$$
      spans the entire space of ramified columns over $\mathbb{C}$.
  (b) For any finite subset $t \subseteq \mathsf{G}$ and any finite family $y = (y_1, \dots, y_n)$ with $y_i \in \bigcup_{s \in t} B_s(\mathrm{integralRamified})$, the family $y$ has *index* (`Data.IndexLe`) at most $|t| \cdot \dim(\mathrm{Column}) \cdot \mathcal{B}$ (meaning there exist $e_\ell$ with $\sum_{\ell \in U} e_\ell \le \delta$ such that at every $p$-adic place $\iota \mid \ell$ and every twist $\vartheta$ prime to $\ell$, an $\mathcal{O}_\iota$-matrix $u$ with $|\det u|_\iota \ge e^{-e_\ell}$ sends $\Theta_\vartheta(y)$ into $\iota$-integral forms).
- **Theorem B (`Data.enough_forms`, `Endgame/ShortAndEnough.lean`)**:
  Both $\dim(\mathrm{Column}) > 0$ and $d_T = \dim(\mathrm{rows}) > 0$, and there exists a subset $t \subseteq \mathsf{G}$ with
  $$|t| \cdot \dim(\mathrm{Column}) \le 5 d_T \log(1 + b^2)$$
  such that the combined images $\sum_{s \in t} \operatorname{im}(\mathrm{projectedPoincare}(s))$ have dimension at least $(1 - 4/b^2) d_T$.
- **Combining A + B (`Data.exists_family_covolumeSq_le`, `Endgame/LongForms.lean`)**:
  Selecting a basis $y_1, \dots, y_n$ from $\bigcup_{s \in t} B_s(S)$ gives $n \ge (1 - 4/b^2) d_T$ linearly independent rows with index $\delta \le 5 d_T \log(1+b^2) \mathcal{B}$ and squared covolume bounded at every $\sigma \in \mathrm{Aut}(\mathbb{C})$ by
  $$\mathrm{covolumeSq}(\Theta_1 \circ y)_\sigma \le \exp\bigl(n(h_{\mathrm{main}} - m \mathcal{R} + L)\bigr).$$
- **Theorem C (`Data.integral_forms_long`, `Endgame/LongForms.lean`)**:
  For *any* $n \ge (1 - 4/b^2) d_T$ linearly independent rows $y_1, \dots, y_n$ with index $\le \delta$ and $\mathrm{covolumeSq}(\Theta_1 \circ y)_\sigma \le e^V$ for all $\sigma \in \mathrm{Aut}(\mathbb{C})$, one has
  $$d_T (h_{\mathrm{main}} - 3 L) \le V + 2\delta.$$

### The Spine Inequality (`star_inequality`, `New/Main.lean`)
Setting $h = h_{\mathrm{main}} - m \mathcal{R} + L$, $V = n h$, and $\delta \le 5 d_T \log(1+b^2)\mathcal{B}$, Theorem C yields:
$$d_T (h_{\mathrm{main}} - 3L) \le n h + 2\delta = d_T h + (d_T - n)(-h) + 2\delta.$$
Using the crude bound $-h \le b^2 x^{99}$ (`abs_mainHeight_add_remainder_le`) and $d_T - n \le \frac{4}{b^2} d_T$, the missing-dimension term is at most $4 x^{99} d_T$. Dividing by $d_T > 0$, **$h_{\mathrm{main}}$ cancels identically**, leaving:
$$m \mathcal{R} \le 4 L + 4 x^{99} + 10 \log(1 + b^2) \mathcal{B} \le (\log b)^2 \mathcal{B} = f a (\log b)^5.$$

### From `star_inequality` to GRH (`New/Main.lean`)
1. Using `IsPolar.exists_window_sub_mul_le`, choose the second scale $\log x_1 \in [10^6 \log x, (10^6 \log x)^2]$ so that
   $$R_{d, N_0}(x_1) - \frac{\#\mathrm{tops}}{\#\mathrm{thick}} R_{d, 1}(x_1) \le x^{-10^6}.$$
2. Substituting `Data.remainder_eq` into `star_inequality` and dividing by $m \cdot a \cdot \#\mathrm{thick}$ gives:
   $$R_{d, N_0}(x) \le \frac{f (\log b)^5}{m \cdot \#\mathrm{thick}} + x^{-10^6} \le \frac{\varphi(N_0) (\log b)^6}{\sqrt{x}} + x^{-10^6} \le x^{8\varepsilon - 1/2}$$
   (since $f = \varphi(N_0) \#\mathrm{tops}$, $\#\mathrm{thick} \ge \#\mathrm{tops}/\log b$, $m \ge \sqrt{x}$, and $\log b = x^\varepsilon$).
3. By `entireL_ne_zero_of_primeError_le` (Landau's lemma + Jutila-type zero-free quadratic twist `exists_entireL_quadTwist_ne_zero`), having $R_{d, N_0}(x) \le x^{\beta - 1}$ for every prime $d \equiv N_0/2 - 1 \pmod{N_0}$ forces $L(s, \chi) \neq 0$ for all $\chi \pmod{N_0}$ and $\operatorname{Re}(s) > \beta$.
4. Given any $q \ge 1$, $\chi \pmod q$, and $\rho$ with $\operatorname{Re}(\rho) > 1/2$ (and $\chi \neq 1$ or $\rho \neq 1$), lift $\chi$ to $N_0 = 18480 q$ and take $\varepsilon = (\min(\operatorname{Re}(\rho), 1) - 1/2)/51$, so $\beta = 8\varepsilon + 1/2 < \operatorname{Re}(\rho)$. This yields $L(\rho, \chi) \neq 0$.
