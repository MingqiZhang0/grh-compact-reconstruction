# Phase IX (Part 2): Structural Role and Sensitivity Analysis

This document analyzes the role of each major ingredient *within the `grh-compact` proof*. Every entry is explicitly classified to distinguish what is proved about the present construction from open questions about other possible proofs:

- `VERIFIED MATHEMATICAL STATEMENT`: directly verified from the reconstructed mathematics or Lean proof term.
- `SOURCE-SUPPORTED INTERPRETATION`: supported by the Lean dependencies in `grh-compact`, though full conventional reconstruction of some sub-lemmas is still pending.
- `PROOF-SPECIFIC OBSERVATION`: a feature or parameter choice of the present construction (not a universal impossibility theorem).
- `CONJECTURAL EXPLANATION`: heuristic interpretation.
- `OPEN QUESTION`: whether an alternative construction could avoid this ingredient is unproved.

---

## 1. Role of Major Ingredients Within `grh-compact`

| Ingredient | Classification | Lean Modules | Role in `grh-compact` and What Breaks Locally If Removed |
|---|---|---|---|
| **Non-split primes ($\chi_{-d}(p) \neq 1$)** | `VERIFIED MATHEMATICAL STATEMENT` (in formula) / `PROOF-SPECIFIC OBSERVATION` | `FormalParameter`, `LiveSum`, `JetDivisibility` | In `hasSum_live_inv_pow`, $\frac{1}{p-1} - \rho_p = 0$ when $\chi_{-d}(p) = 1$; thus split primes contribute zero extra divisibility in this formal-group mechanism. |
| **Asymmetric weights ($a$ on `tops` vs $w(\sigma)$)** | `VERIFIED MATHEMATICAL STATEMENT` (in formula) | `LiveSum`, `JetDivisibility`, `PrimeError` | In `localAsk`, equal weights $b(\sigma) \equiv w$ give $(w/p^j - w)_+ = 0$ identically, erasing the prime sum. |
| **Two scales ($x \ll x_1 \ll b$)** | `VERIFIED MATHEMATICAL STATEMENT` | `ShortAndEnough` (`remainder_eq`), `OneSidedCriterion` | `remainder_eq` uses $R_{d,N_0}(x) - R_{d,N_0}(x_1)$ to cancel $\operatorname{Re}\mathcal{M}_{d,N_0}(1)$ identically; only modulus $1$ ($\operatorname{Re}\mathcal{M}_{d,1}(1) = -1 - \ell_d$) needs to match the CM period $\ell_d$. |
| **Chain length $m \in [\sqrt{x}, 2\sqrt{x}]$** | `PROOF-SPECIFIC OBSERVATION` | `AdmissibleData`, `Main` (`eventually_primeError_le_rpow`) | Dividing $m\mathcal{R} \le f a (\log b)^5$ by $m a \#\mathrm{thick}$ yields the $1/m \le x^{-1/2}$ factor. See §2 for a careful analysis of why the present construction uses $m \asymp \sqrt{x}$. |
| **Twisted scaled Hecke repair (`markOperator`)** | `SOURCE-SUPPORTED INTERPRETATION` | `LocalStatement`, `JetExponentBound`, `ElementaryDivisors` | Inert primes with $p^e \equiv -1 \pmod{N_0}$ ($e$ odd) cause top-to-top collisions (`IsCollision`). Removing `markOperator` leaves `collisionSum p ∅` un-repaired at served primes, breaking `exists_indexDvd_Bmu_divisible`. |
| **Behrend 3-term-free `thick` set** | `SOURCE-SUPPORTED INTERPRETATION` | `DataExist`, `DepthPairs`, `SparseThickLetters` | Used in two places in `grh-compact`: (i) Frobenius packing for Katz sharpness (`DepthPairs`), and (ii) avoiding three thick hits on short Frobenius arcs in Breuil–Kisin cohomology (`SparseThickLetters`). Whether another combinatorial set could replace it is an `OPEN QUESTION`. |
| **Two distinct auxiliary primes $g_0 \neq g_1$** | `PROOF-SPECIFIC OBSERVATION` | `DataExist`, `LabelledColumns`, `GoodIdempotent` | Ensures for every prime $\ell$ that at least one $g_i \neq \ell$, supplying tame metacyclic inertia in `DenominatorBound.lean`. |
| **Embedding-dependent twists $\theta_\iota$ + `HeightLe`** | `PROOF-SPECIFIC OBSERVATION` + `OPEN QUESTION` | `Heights`, `FitTwistsExist`, `LongForms` | `grh-compact` constructs a family $\theta_\iota$ depending on each $\iota : \mathbb{C} \simeq \overline{\mathbb{Q}}_\ell$, unified via `HeightLe`. **Correction (P0-D)**: `grh-compact` does *not* prove that no single global twist $\theta$ can work; whether a single global twist could suffice remains an `OPEN QUESTION`. |
| **One-sided adelic Poisson sieve** | `SOURCE-SUPPORTED INTERPRETATION` | `GlobalSieve`, `OneSidedPoisson` | Avoids exponential losses $(1+\delta)^f$ in the degree $f \asymp x^{11}$ when bounding off-diagonal terms in Theorem B. |
| **Zero-free quadratic twist + Polar Landau** | `VERIFIED MATHEMATICAL STATEMENT` | `ZeroFreeTwist`, `PolarLandau`, `OneSidedCriterion` | Eliminates pole cancellation at $\rho$ and makes real-axis residues on $(\beta, 1)$ non-negative without assuming the absence of Siegel zeros. |
| **$18480 \mid N_0$ and $d \equiv N_0/2 - 1 \pmod{N_0}$** | `PROOF-SPECIFIC OBSERVATION` | `AdmissibleData` | Bundles $d \equiv 7 \pmod 8$, $\chi_{-d}(p) = 1$ for $p \mid 6N_0$ (forcing $p \ge 13$ for non-split $p$), and $d^n \not\equiv -1 \pmod{N_0}$. |
| **$r = 3^{e_r+1}$ (odd power of $3$)** | `PROOF-SPECIFIC OBSERVATION` | `GoodFormTransfer` | Enables cubic twists of degree-$r$ cuspidal Green characters ($9 \mid g_i - 1$) to kill proper Levi orbital integrals in inner-form transfer. |

---

## 2. Careful Analysis of the $m \asymp \sqrt{x}$ Scale (P0-D Correction)

We strictly distinguish four different statements:
1. **Parameter relationship in `grh-compact` (`VERIFIED MATHEMATICAL STATEMENT`)**: `Data` enforces $m \in [\sqrt{x}, 2\sqrt{x}]$, $r \in [x^5, 3x^5]$, $k = r + 1 - m$, $f \asymp x^{11}$, and $\log b = x^\varepsilon$.
2. **Exponent achieved by `grh-compact` (`VERIFIED MATHEMATICAL STATEMENT`)**: `eventually_primeError_le_rpow` obtains $R_{d, N_0}(x) \le x^{8\varepsilon - 1/2}$ for every admissible $0 < \varepsilon < 1/100$, which is sufficient for `entireL_ne_zero_of_primeError_le` to clear any half-plane $\operatorname{Re}(s) > \frac{1}{2} + 8\varepsilon$.
3. **Where pushing $m$ beyond $\sqrt{x}$ breaks in `grh-compact` (`SOURCE-SUPPORTED INTERPRETATION` / `PROOF-SPECIFIC OBSERVATION`)**:
   - In `SizeEstimates.lean` (`sum_allowedLoss_mul_log_le`), the level-$N$ Fourier index cost is $4 m f b \log N \asymp m^2 f b \log b$. Since $a \asymp x b$, fitting $m^2 f b \log b$ inside $\mathcal{B} = f a (\log b)^3 \asymp x f b (\log b)^3$ requires **$m^2 \le x (\log b)^2$**, i.e., $m \ll \sqrt{x} \log b$! If $m \gg x^{1/2 + \delta}$, then $4 m f b \log N \asymp x^{1 + 2\delta} f b \log b \gg f a (\log b)^3 = \mathcal{B}$, directly violating `sum_allowedLoss_mul_log_le` (line 103 of `SizeEstimates.lean`).
   - Similarly, in `ZeroFreeTwist.lean`, the three-lines argument requires $\beta > 1/2$ because the left boundary of Hadamard's strip is $\operatorname{Re}(z) = 1/2$, so `exists_entireL_quadTwist_ne_zero` does not extend to $\beta \le 1/2$.
4. **Oscillation of $R_{d, N_0}(x)$ and universal barriers (`CONJECTURAL EXPLANATION` / `OPEN QUESTION`)**:
   - Assuming GRH and that $L(s, \xi)$ and $L(s, \xi \otimes \chi_d)$ do not have identical zero multisets on $\operatorname{Re}(s) = 1/2$, the residue formula~\eqref{eq:residue-formula} produces nonzero poles of $\Phi(s)$ on $\operatorname{Re}(s) = 1/2$; by Landau's lemma (Theorem~\ref{thm:polar-landau}), $R_{d, N_0}(x) \le x^{\beta - 1}$ cannot hold for any $\beta < 1/2$ for any prime $d$ where a pole of $\Phi$ survives on $\operatorname{Re}(s) = 1/2$ (and in particular, for any $d$ chosen by `exists_entireL_quadTwist_ne_zero` at a zero $\rho_0$ with $\operatorname{Re}(\rho_0) = 1/2$ if one could extend nonvanishing to $\rho_0$, or by standard oscillation theorems for $\psi(x; N_0, 1)$ when no exact cancellation occurs). However, this reconstruction does **not** prove an unconditional $\Omega_\pm(x^{-1/2})$ theorem for $R_{d, N_0}(x)$ for every individual $d$, nor does it claim a universal barrier for unrelated proof methods.
