# Phase IX (Part 1): Core Mathematical Ideas and Mechanisms of `grh-compact`

Each mechanism below is tagged with its epistemic status:
- `VERIFIED MATHEMATICAL STATEMENT`: rigorously established in this reconstruction or verified directly against the Lean proof term.
- `SOURCE-SUPPORTED INTERPRETATION`: directly reflected in the structure and definitions of `grh-compact`, though some underlying modules remain partially reconstructed.
- `PROOF-SPECIFIC OBSERVATION`: describes a design choice of `grh-compact` (not claimed to be universally necessary for all proofs of GRH).
- `CONJECTURAL EXPLANATION` / `OPEN QUESTION`: explanatory hypothesis or open mathematical question.

---

## Mechanism 1: Size-Versus-Divisibility Duality on Automorphic Theta Jets (`SOURCE-SUPPORTED INTERPRETATION`)

Classical Gelfond–Schnirelman methods compare archimedean $L^2$-norms of integer polynomials against $\operatorname{lcm}(1, \dots, n) = e^{\psi(n)}$. In `grh-compact`, this paradigm is instantiated on an $m$-step chain ($m \in [\sqrt{x}, 2\sqrt{x}]$) of unitary theta lifts over $E = K(\zeta_{N_1})$ ($K = \mathbb{Q}(\sqrt{-d})$):
- On the upper side (Theorem A, `Data.short_forms`), archimedean Fock/Stirling norms of CM theta jets are reduced by a rational factor $q = \prod_p p^{\lfloor \mathrm{allowedLoss}(p) - \mathrm{gain}(p) \rfloor}$ encoding $p$-adic divisibility at non-split primes $p < x_1$ and at the split level prime $N$.
- At primes $p$ not split in $K$ ($\chi_{-d}(p) \neq 1$), the formal group $\widehat{\mathcal{E}}$ of a CM elliptic curve with CM by $\mathcal{O}_K$ has height $2$, and the identity (`hasSum_live_inv_pow`, `VERIFIED MATHEMATICAL STATEMENT`)
  $$\frac{1}{p - 1} - \rho_p = \frac{1 - \chi_{-d}(p)}{2} \sum_{j \in \mathrm{Live}(p)} p^{-j}$$
  is strictly positive at every non-split prime and zero at split primes.

## Mechanism 2: Asymmetric Weights and Frobenius Coupling (`SOURCE-SUPPORTED INTERPRETATION`)

In `FormalParameter.lean` and `JetDivisibility.lean`, the rescaled CM theta series factors as $\theta(\varpi X) = \exp(\kappa \psi(X)) V(X)$ where $\psi$ couples each infinite place $\sigma \in \Phi$ to $(-p^j)\sigma$ ($j \in \mathrm{Live}(p)$). Subtracting the coupling count from the box sum yields terms of the form $\bigl(\frac{b(\tau)}{p^j} - b((-p^j)\tau)\bigr)_+$.
- For constant weights $b(\sigma) \equiv w$, this positive part vanishes identically (`VERIFIED MATHEMATICAL STATEMENT` for the formula in `LiveSum.lean`).
- Placing long weight $a \approx xb$ on `tops` ($\equiv 1 \pmod{N_0}$) and background weights $w(\sigma) = a/x$ on `thick` ($\subseteq \{\equiv -1 \pmod{N_0}\}$) and $a/x_1$ off `thick` exposes the Cesàro prime weights $a(\frac{1}{p^j} - \frac{1}{x})_+$ and $a(\frac{1}{p^j} - \frac{1}{x_1})_+$.

## Mechanism 3: Twisted Scaled Hecke Repair of Top-to-Top Collisions (`SOURCE-SUPPORTED INTERPRETATION`)

When an inert prime satisfies $p^j \equiv -1 \pmod{N_0}$ ($j$ odd), $(-p^j)\tau$ maps `tops` into `tops`, creating collisions (`Data.IsCollision`). For "served" primes (`Data.IsServed`: $\chi_{-d}(p) = -1$, $m \nmid (p \pm 1)$, $o_0(p)$ odd and $\le \lceil \log_p m \rceil$), `LocalStatement.lean` applies Frobenius-twisted scaled split Hecke operators $Y_l = p^{A_l} T_{l, \mathfrak{r}_p}$ once per lift (`Data.IsMarked.markOperator`). For un-served short primes ($p \equiv \pm 1 \pmod m$), the un-repaired collision loss is bounded directly inside `sum_allowedLoss_mul_log_le` (`VERIFIED MATHEMATICAL STATEMENT` via harmonic summation over $p = mc \pm 1 \le x_1$).

## Mechanism 4: Two-Scale Cancellation of $\operatorname{Re}\mathcal{M}_{d, N_0}(1)$ (`VERIFIED MATHEMATICAL STATEMENT`)

By `Data.remainder_eq`,
$$\mathcal{R} = a\Bigl(\#\mathrm{thick}\cdot\bigl(R_{d, N_0}(x) - R_{d, N_0}(x_1)\bigr) + \#\mathrm{tops}\cdot R_{d, 1}(x_1)\Bigr).$$
In $R_{d, N_0}(x) - R_{d, N_0}(x_1)$, the progression constant $\operatorname{Re}\mathcal{M}_{d, N_0}(1)$ (involving $\frac{\widetilde{L}'}{\widetilde{L}}(1, \xi)$ for all $\xi \pmod{N_0}$) cancels identically. At modulus $1$, $\operatorname{Re}\mathcal{M}_{d, 1}(1) = -1 - \ell_d$ (`re_logDerivMean_one`) matches the Chowla–Selberg constant $\ell_d$ in `mainAsk`. The auxiliary scale $x_1$ is then eliminated by the polar moment window inequality `IsPolar.exists_window_sub_mul_le`.

## Mechanism 5: Iterated Seesaw Amplification and Dimension-Weighted Spanning (`SOURCE-SUPPORTED INTERPRETATION`)

Iterating $m \in [\sqrt{x}, 2\sqrt{x}]$ theta lifts multiplies $\mathcal{R}$ by $m$ in `star_inequality` ($m\mathcal{R} \le f a (\log b)^5$), producing the $1/m \le x^{-1/2}$ saving. Theorem B (`Data.enough_forms`) produces a subset $T \subseteq \GG$ with $|T|\dim_{\mathbb{C}}(\mathrm{Column}) \le 5 d_T \log(1 + b^2)$ whose projected Poincaré images span at least $(1 - 4/b^2)d_T$ of `rows`. The exact linear-algebraic covering step (`exists_few_translates` in `OneDeterminant.lean`) is `VERIFIED MATHEMATICAL STATEMENT`; the second-moment input (`ramifiedColumns_fill_rows`) is `SOURCE-SUPPORTED INTERPRETATION` (pending full conventional proof reconstruction).

## Mechanism 6: Embedding-Dependent Twists and Global Family Height (`VERIFIED MATHEMATICAL STATEMENT` for `HeightLe`; `PROOF-SPECIFIC OBSERVATION` for twist choice)

In Theorem C, `grh-compact` chooses an $m$-fold anticyclotomic twist $\theta_\iota$ depending on each prime $\ell$ and isomorphism $\iota : \mathbb{C} \simeq \overline{\mathbb{Q}}_\ell$ (`exists_isFitFamily`). The family height `HeightLe` (`Heights.lean`) requires only a *single* nonzero witness $H \in \mathbb{C}^\times$ independent of $\iota$ (supplied by the untwisted $\vartheta = 1$ Gram determinant / comparison determinant), allowing the rational product formula (`HeightLe.nonneg`) to be applied across $\iota$-varying twists.
- *Caution*: This shows that embedding-dependent twists are sufficient for the present proof; whether a single global twist could achieve the same congruence control is an `OPEN QUESTION` (not proved impossible in `grh-compact`).

## Mechanism 7: Galois Representations, Ribet Congruences, Odd Sha, and Breuil–Kisin Bounds (`SOURCE-SUPPORTED INTERPRETATION`)

To bound projection denominators in Theorem C at every prime $\ell$, `grh-compact` uses: (i) two distinct auxiliary primes $g_0 \neq g_1$ so at least one is coprime to $\ell$, giving tame metacyclic inertia at a degree-$r$ cuspidal Green type; (ii) Galois representations attached via weight congruences (`AvatarCompatibility.lean`); (iii) tied auxiliary primes (`OnePrimeTie.lean`) to exclude impostors; (iv) odd cyclotomic Sha bounds (`OddShaBound.lean`) avoiding the even-part Vandiver obstruction; and (v) integral Breuil–Kisin cup-product bounds (`CrystallineBound.lean`, `SparseThickLetters.lean`, `ExponentTheorems.lean`) using the Behrend 3-term-free `thick` set and weight gap $h_2 = r^8$.

## Mechanism 8: Gaussian-Theta Zero-Free Quadratic Twist and Polar Landau (`VERIFIED MATHEMATICAL STATEMENT`)

By `ZeroFreeTwist.lean`, `PolarLandau.lean`, and `OneSidedCriterion.lean`, establishing $R_{d, N_0}(x) \le x^{\beta - 1}$ (eventually, with threshold depending on $d$) for *every* prime $d \equiv N_0/2 - 1 \pmod{N_0}$ implies $\widetilde{L}(\rho, \chi) \neq 0$ for all $\chi \pmod{N_0}$ and $\operatorname{Re}(\rho) > \beta$. For a fixed $\rho$, `exists_entireL_quadTwist_ne_zero` selects a prime $d = d(\rho)$ whose twists $\widetilde{L}(s, \xi \otimes \chi_d)$ are nonvanishing on $\{\operatorname{Re}(s) \ge \beta, |\operatorname{Im}(s)| \le |\operatorname{Im}(\rho)|\}$, rendering real-axis residues of $R_{d, N_0}(e^v)$ non-negative on $(\beta, 1)$ so `IsPolar.landau` applies without assuming the absence of Siegel zeros.
