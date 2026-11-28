# Phase III: Analytic Reduction to GRH (Reaudited & Reconstructed)

**Status**: `MATHEMATICALLY RECONSTRUCTED` & `SOURCE-CHECKED` (corresponds to Chapter 3, `paper/chapters/ch03_analytic_reduction.tex`).

Source modules:
- `src/New/Endgame/PrimeError.lean`
- `src/New/Endgame/OneSidedCriterion.lean`
- `src/Lib/Analytic/Landau/PolarLandau.lean`
- `src/Lib/Analytic/DirichletTheta/MellinTheta.lean`
- `src/Lib/Analytic/PolyaVinogradov/PolyaVinogradov.lean`
- `src/Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean`
- `src/New/Main.lean` (`eventually_primeError_le_rpow`, `New.grh`, `New.zeros_on_line`, `New.zeta_zeros_on_line`)

---

## 1. The Weighted Non-Split Prime Remainder $R_{d,M}(x)$

Let $M \ge 1$ be an integer and $d$ be an odd prime with $\gcd(M, d) = 1$ and $d \equiv 7 \pmod 8$. Let $\chi_d(n) = \left(\frac{n}{d}\right)$ be the Legendre symbol (`chiK d`), a real primitive odd quadratic character modulo $d$ with $\chi_d(-1) = -1$ and $\chi_d(2) = +1$.

- `entireL ξ` ($\widetilde{L}(s, \xi)$): $L(s, \xi)$ for $\xi \neq \chi_{0,M}$, and $(s-1)L(s, \chi_{0,M})$ (holomorphically extended at $s=1$) for $\xi = \chi_{0,M}$. Entire and nonvanishing on $\operatorname{Re}(s) \ge 1$.
- `quadTwist ξ d` ($\xi \otimes \chi_d$): character modulo $Md$ with $(\xi \otimes \chi_d)(n) = \xi(n)\left(\frac{n}{d}\right)$. Never principal (`quadTwist_ne_one`).
- `lambdaClass d M n`: $\lambda_{d,M}(n) = \mathbf{1}_{n \equiv 1 \pmod M}\Lambda(n)(1 - \chi_d(n)) \in [0, 2n]$.
- `logDerivMean d M s`: $\mathcal{M}_{d,M}(s) = \frac{1}{\varphi(M)}\bigl(\sum_{\xi \pmod M}(\frac{\widetilde{L}'}{\widetilde{L}}(s, \xi \otimes \chi_d) - \frac{\widetilde{L}'}{\widetilde{L}}(s, \xi)) - 1\bigr)$.
- `primeError d M x`: $R_{d,M}(x) = \sum_{1 \le n \le x} \lambda_{d,M}(n)(\frac{1}{n} - \frac{1}{x}) - \frac{\log x}{\varphi(M)} - \operatorname{Re}\mathcal{M}_{d,M}(1)$.
- Exact identities: `primeError_eq_sum` and `re_logDerivMean_one` ($\operatorname{Re}\mathcal{M}_{d,1}(1) = -1 - \ell_d$, where $\ell_d = \gamma - \operatorname{Re}\frac{L'}{L}(1, \chi_d)$).

---

## 2. Polarity and Landau's Lemma (`PolarLandau.lean`, `PrimeError.lean`)

- `isPolar_primeError`: $E(v) = R_{d,M}(e^v)$ is polar (`IsPolar`) with Laplace transform $\Phi(s) = \frac{\mathcal{M}_{d,M}(s)/s - \kappa}{s - 1}$ ($\kappa = \operatorname{Re}\mathcal{M}_{d,M}(1)$), analytic on $\operatorname{Re}(s) \ge 1$ because $R_{d,M}(e^v) \in \mathbb{R}$ forces $\operatorname{Im}\mathcal{M}_{d,M}(1) = 0$, and residues in $\operatorname{Re}(\rho) > 0$:
  $$r(\rho) = \frac{1}{\varphi(M)\rho(1-\rho)}\sum_{\xi \pmod M}\bigl(\operatorname{ord}_\rho \widetilde{L}(\cdot, \xi) - \operatorname{ord}_\rho \widetilde{L}(\cdot, \xi \otimes \chi_d)\bigr).$$
- `IsPolar.landau`: If $E$ is polar with residues $r$, $\beta > 0$, $\operatorname{Re} r(u) \ge 0$ for all real $u > \beta$, and $E(v) \le e^{(\beta - 1)v}$ for large $v$, then $r(\rho) = 0$ for all $\operatorname{Re}(\rho) > \beta$. Proved via positive measure $w(v) = K e^{\beta v} - E(v)e^v \ge 0$, abscissa of convergence $a \in [\beta, \beta+2]$, removable singularity at $a > \beta$ forced by $-r(a) \ge 0$ and $\operatorname{Re} r(a) \ge 0$, and Tonelli contradiction on the Taylor series at $z > a$.

---

## 3. Zero-Free Quadratic Twist (`ZeroFreeTwist.lean`, `MellinTheta.lean`, `PolyaVinogradov.lean`)

**Corrected & Fully Reconstructed** (replacing the earlier defective mollifier/AFE draft in Chapter 3):

1. **Gaussian Theta & Mellin (`MellinTheta.lean`)**: For $j \in \{0, 1\}$, $g_j(x) = x^j e^{-\pi x^2}$, $\theta_j(c, t) = \sum_{n \ge 1} c(n) g_j(nt)$, $\mathcal{I}_j(c, r) = \int_r^\infty |\theta_j(c, t)|\,dt/\sqrt{t}$, and $\Gamma_j(s) = \frac{1}{2}\pi^{-(s+j)/2}\Gamma((s+j)/2)$.
   - Trivial bound (`summable_and_norm_gaussianTheta_le`): $|c(n)| \le 1 \implies |\theta_j(c, t)| \le 3e^{-t}/t$.
   - Functional equation (`norm_gaussianTheta_functional_equation`): for primitive $\chi \neq 1$ mod $q$ with $\chi(-1) = (-1)^j$, $\sqrt{q}t|\theta_j(\chi, t)| = |\theta_j(\chi, (qt)^{-1})|$, hence for $q \le T^2$, $\mathcal{I}_j(\chi, 0) \le 2\mathcal{I}_j(\chi, T^{-1})$ (`thetaTailIntegral_zero_le_two_mul`).
2. **Three-Lines Bound (`three_lines_bound_of_LFunction_eq_zero`)**: For primitive $\chi \neq 1$ mod $q \le T^2$ with $\chi(-1) = (-1)^j$, $L(s, \chi) = 0$, $\frac{1}{2} + 9\eta \le \operatorname{Re}(s) \le 1$, and $\mathcal{I}_j(\chi, T^{-1}) + \mathcal{I}_j(\chi\mu, T^{-1}) \le T^{2\eta}$, apply Hadamard's three-lines theorem on $\frac{1}{2} \le \operatorname{Re}(z) \le 2$ to
   $$F(z) = \Gamma_j(z)^2 - \Gamma_j(z) L(z, \chi)\int_{T^{-1}}^\infty \theta_j(\chi\mu, t) t^{z-1}\,dt.$$
   - At $z = s$: $F(s) = \Gamma_j(s)^2$.
   - On $\operatorname{Re}(z) = 1/2$: $|F(z)| \le G_j^2 + 2\mathcal{I}_j(\chi, T^{-1})\mathcal{I}_j(\chi\mu, T^{-1}) \le (9 + G_j^2) T^{4\eta} =: A$.
   - On $\operatorname{Re}(z) = 2$: $F(z) = \Gamma_j(z)L(z, \chi)\int_0^{T^{-1}} \theta_j(\chi\mu, t) t^{z-1}\,dt$, so $|F(z)| \le 3 \cdot \frac{3}{T} = \frac{9}{T} \le \frac{A}{T}$.
   - Interpolation gives $|\Gamma_j(s)|^2 \le A T^{-\frac{2}{3}(\operatorname{Re}(s)-1/2)} \le (9 + G_j^2) T^{4\eta - 6\eta} = (9 + G_j^2) T^{-2\eta}$.
3. **Jacobi Symbol Pólya–Vinogradov (`norm_sum_jacobiSym_le`)**: If neither $m$ nor $2m$ is a square, $v \mapsto \left(\frac{v}{m}\right)$ is a non-principal Dirichlet character mod $m$, so $|\sum_{v=1}^X (\frac{-v}{m})| \le 2\sqrt{m}(1 + \log m)$.
4. **Smoothed Second Moment (`sum_sq_gaussianTheta_jacobiSym_le`, `sum_thetaTailIntegral_le`)**:
   - Using $g_j(x) \le A x^{-1/2-\eta}$ on pairs $(n,m)$ with $nm$ or $2nm$ a square (parametrized by $(a, p, u)$ with $kn = ap^2, m = au^2$, $k \in \{1, 2\}$) gives $\le C_{\mathrm{diag}} T^2 t^{-1-2\eta}$.
   - Using $g_j(x) \le B x^{-3/2-\eta}$ and Pólya–Vinogradov on non-square/non-twice-square pairs gives $t^{-3-2\eta}(nm)^{-1-\eta/2} \le T^2 t^{-1-2\eta}(nm)^{-1-\eta/2}$ since $t \ge T^{-1} \implies t^{-2} \le T^2$!
   - Cauchy–Schwarz over $1 \le v \le X \le T^2$ and integration over $t \in [T^{-1}, \infty)$ gives $\sum_{v=1}^X \mathcal{I}_j(c(\cdot)(\frac{-v}{\cdot}), T^{-1}) \le \frac{\sqrt{C_1}}{\eta} T^{2+\eta}$.
5. **Zero Density & Selection (`zero_density_quadTwist`, `exists_entireL_quadTwist_ne_zero`)**:
   - For primitive $\psi \pmod{M'}$ inducing $\xi \pmod M$ and $d \equiv 7 \pmod 8$ prime with $\gcd(M, d) = 1$, $\chi = \psi \otimes \chi_d$ is primitive mod $M'd \le T^2 = M'X$ and equals $\psi(n)(\frac{-d}{n})$ by quadratic reciprocity.
   - Markov's inequality bounds the number of bad primes $d \le X$ by $2C_2 (M')^{1-\eta/2} X^{1-\eta/2}$. Summing over all $\varphi(M)$ characters $\xi \pmod M$ gives $O(X^{1-\eta/2})$, so $\sum_{\text{bad } d} \frac{\log d}{d} < \infty$, contradicting Dirichlet's theorem $\sum_{d \equiv a (M)} \frac{\log d}{d} = \infty$.

---

## 4. One-Sided Criterion & Window Lemma (`OneSidedCriterion.lean`)

- `entireL_ne_zero_of_primeError_le`: Requires $R_{d, M}(x) \le x^{\beta - 1}$ eventually (threshold depending on $d$) for **every** prime $d \equiv a \pmod M$. For a fixed $\rho$ with $\operatorname{Re}(\rho) > \beta$, pick $d = d(\rho)$ via `exists_entireL_quadTwist_ne_zero` with $y = |\operatorname{Im}(\rho)|$, apply `IsPolar.landau`, and deduce $\widetilde{L}(\rho, \chi) \neq 0$.
- `IsPolar.eventually_moment_le` & `IsPolar.exists_window_sub_mul_le`: Moment bound $|\int_0^\infty v^k e^{-3v} E(v)\,dv| \le k! t / R^k$ ($R \in (3, 4)$) and positive kernel $W(v)$ with $k = \lceil t^2/9 \rceil$ yield $u \in [t, t^2]$ with $E(u) - X E'(u) \le e^{-t}$ for all $X \in [0, e^t]$.
