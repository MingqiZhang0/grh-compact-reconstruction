# Verification Ledger 2: Complete Error Budget Audit (`error_budget.md`)

**Verified directly against**: `src/New/Main.lean` (lines 108–168), `src/New/Columns/SizeEstimates.lean` (lines 83–100), `src/New/Endgame/ShortAndEnough.lean` (lines 48–71, 138–178), `src/New/Endgame/LongForms.lean` (lines 19–92), `src/New/Selmer/FitTwistsExist.lean`, `src/New/Rows/LiftVolumeHeight.lean`.

Let $\mathcal{B} = f a (\log b)^3$ (`Data.budget`) and $L = (\log b)\mathcal{B} = f a (\log b)^4$. Recall the standing scale relations:
$$10^{12} C_P \le \log\log b, \quad (\log b)^{100} \le x, \quad x^{10^6} \le x_1, \quad x_1^{10^6} \le b, \quad (\log x_1)^6 \le \log b.$$

---

## 1. Itemized Error Terms Entering the Spine Inequality (`star_inequality`)

Every error term below is normalized **per unit of target dimension $d_T = \dim_{\mathbb{C}}(\mathrm{rows}) > 0$** so that all terms add directly in
$$m \mathcal{R} \le 4 L + 4 x^{99} + 10 \log(1 + b^2) \mathcal{B} \le (\log b)^2 \mathcal{B} = f a (\log b)^5.$$

| # | Error Source | Lean Declaration | Bound per Dimension $d_T$ | Sub-components Absorbed Inside This Bound | Why Sub-components Fit With Massive Slack |
|---|---|---|---|---|---|
| **1** | **Archimedean Length Excess in Theorem A(a)** | `Data.short_forms`, `weylNormSq_Bmu_le`, `heightPerRow_le` | **$1 \cdot L = f a (\log b)^4$** | • Short basis of `ramifiedColumns`: $O(\mathcal{B})$<br>• Seesaw class count $\le \exp(x^{30})$ (`card_stdClasses_le_exp`)<br>• Weight gap shifts $(n_m+2)h \le h_2^2 \asymp x^{80}$ across $m$ lifts<br>• Level-$N$ window slack $\#\mathrm{tops}\cdot a(G + \frac{15}{2}\log b) \ll f a \log b$<br>• Rational rounding $2\sum_p \mathrm{allowedLoss}(p)\log p \le 2\mathcal{B}$ | $x^{80} \ll b \ll f a$; $f a \log b \ll f a (\log b)^3 = \mathcal{B}$; and $4\mathcal{B} \ll (\log b)\mathcal{B} = L$ since $\log b \ge \exp(10^{12})$. |
| **2** | **Missing-Dimension Defect in Theorem B** | `Data.enough_forms`, `abs_mainHeight_add_remainder_le`, `star_inequality` | **$\frac{4}{b^2} \cdot (b^2 x^{99}) = 4 x^{99}$** | •Uncovered subspace codimension $d_T - n \le \frac{4}{b^2} d_T$ (from second-moment variance $\eta \asymp b^{-4}$ + bad share $\le b^{-8}$ + ramified-column codimension $\le f/(N-1)$)<br>• Crude lower bound $-h \le |h_{\mathrm{main}}| + m|\mathcal{R}| \le b^2 x^{99}$ | The dangerous factor $b^2$ in $|h_{\mathrm{main}}| \ll b^2 x^{98}$ is **divided by $b^2$** from the $4/b^2$ Poincaré filling defect! Residual $4x^{99} \ll b \ll f a (\log b)^4$. |
| **3** | **$\ell$-adic Lattice Index Cost in Theorems A(b) & B** | `Data.short_forms` (`IndexLe`), `sum_allowedLoss_mul_log_le`, `one_determinant` | **$2 \cdot 5\log(1 + b^2)\mathcal{B}$** | • Factor of **$2$**: Hermitian conjugation $\iota$ vs $\iota \circ \mathrm{conj}$ in Gram matrix $M_\iota G M_{\iota^*}^T$ (`one_determinant`)<br>• Number of $\mathsf{G}$-translates: $|t| d_C / d_T \le 5\log(1+b^2)$ (Wolsey greedy cover)<br>• Non-split prime losses $\sum_{p < x_1} 3\,\mathrm{loss}(p)\log p$: includes twisted Hecke elementary divisors $\le 128 A_l \frac{\log b}{mp}$ and un-served short primes $p = mc \pm 1$<br>• Level-$N$ Fourier index $4mfb\log N \ll m^2 f b \log b$ | Harmonic sum $\sum_{c \le x_1} \frac{\log x_1}{c} \ll (\log x_1)^2 \le (\log b)^{1/3}$, so $\sum_{p < x_1} 3\,\mathrm{loss}(p)\log p \ll f a (\log b)^2 (\log x_1)^2 \le f a (\log b)^{7/3} \ll \mathcal{B}$; at $p=N$, $m^2 f b \log b \asymp x f b \log b \approx f a \log b \ll \mathcal{B}$! And $10\log(1+b^2)\mathcal{B} \approx 20(\log b)\mathcal{B} = 20 L \ll (\log b)^2 \mathcal{B}$. |
| **4** | **Upper-Side Crude Basis Completion in Theorem C** | `heightLe_volume_rows`, `crude_rows` | **$\le b \ll L$** (absorbed in $3L$) | • $d_T - n \le \frac{4}{b^2} d_T$ crude rows constructed via $m \times m$ seesaw grid climb (`Exchange/CrudeRows.lean`), each having norm/index exponent $\ll b^3 / 16$? Wait: $(4/b^2) \cdot \frac{1}{4} b^3 = b$ (`line 55 of LongForms.lean`)! | $b \le a / x \ll f a (\log b)^4 = L$. |
| **5** | **Chain Factorization Character-Square Cost in Theorem C** | `volume_iota_eq_prod_liftVolume`, `heightLe_volume_ratio_sq` | **$1 \cdot L$** (part of $3L$) | • $m^2$ squares of CM/character periods (`CostsSquares (m * m)`) across $m$-triangle exchange: total height $\le 2 m^2 t x^{999} \ll x^{1006} \ll L$! | Every pure power $x^{1006} \le x_1 \ll b \ll f a (\log b)^4 = L$. |
| **6** | **Congruence, Selmer, Odd-Sha, & Breuil–Kisin Denominators in Theorem C** | `heightLe_liftVolume_ratio`, `denominatorLe_rowBudget`, `CrystallineBound` | **$1 \cdot L$** (part of $3L$) | Summed over $j = 1, \dots, m$ and $k$ comparison directions ($mk$ terms, each bounded by $(\log b) B_0$ with $m k B_0 = \mathcal{B}$):<br>• Auxiliary tied-prime Ribet trace deformation (`OnePrimeTie`)<br>• Odd cyclotomic Sha (`OddShaBound` via Stickelberger + Kolyvagin)<br>• Unramified/tame local Selmer defects at $g_0, g_1, N, \operatorname{cond}(\theta_\iota)$<br>• Breuil–Kisin crystalline cup-product losses: Behrend 2-hit bound on short Frobenius arcs for small $\ell$ (`SparseThickLetters`) + `few_low_jumps` ($\sum_{\ell} \frac{a/x}{\ell}\log\ell$ on colliding jumps) + `tame_types_exponent` for large $\ell$ | Behrend limits `thick` hits per short arc to $\le 2$, while large-$\ell$ jump collisions sum over $\ell$ with $(\log b)$ weights inside $B_0 = \frac{f a (\log b)^3}{m k} \asymp \frac{f b (\log b)^3}{x^{4.5}}$!Wait: check $B_0$! $f a (\log b)^3 / (m k) \asymp \frac{x^{11} \cdot x b (\log b)^3}{x^{0.5} \cdot x^5} = x^{6.5} b (\log b)^3 \gg b (\log b)^3$! Because $f \asymp x^{11} \gg m k \asymp x^{5.5}$, $B_0$ is **$x^{6.5}$ times larger than $b$**, giving enormous room for single-direction Selmer/crystalline bounds! |

---

## 2. Final Scale Normalization to $R_{d, N_0}(x)$ (`eventually_primeError_le_rpow`)

Dividing $m \mathcal{R} \le f a (\log b)^5$ by $m \cdot a \cdot \#\mathrm{thick}$:
1. $a > 0$ cancels $a$ on both sides identically.
2. $\frac{f}{\#\mathrm{thick}} = \frac{\varphi(N_0) \cdot D_{\mathrm{tow}}(s)}{\#\mathrm{thick}} \le \varphi(N_0) \log b$ (by `exists_data`, $\#\mathrm{thick} \ge D_{\mathrm{tow}}(s)/\log b$).
3. $\frac{1}{m} \le \frac{1}{\sqrt{x}}$ (since $m \in [\sqrt{x}, 2\sqrt{x}]$).
4. Second-scale term: $R_{d, N_0}(x_1) - \frac{\#\mathrm{tops}}{\#\mathrm{thick}} R_{d, 1}(x_1) \le e^{-10^6 \log x} = x^{-10^6}$ (by `IsPolar.exists_window_sub_mul_le` on $\log x_1 \in [10^6\log x, (10^6\log x)^2]$).
5. Setting $\log b = x^\varepsilon$ ($0 < \varepsilon < 1/100$):
   $$R_{d, N_0}(x) \le \frac{\varphi(N_0) (\log b)^6}{\sqrt{x}} + x^{-10^6} = \varphi(N_0) x^{6\varepsilon - 1/2} + x^{-10^6} \le x^{8\varepsilon - 1/2}$$
   for all sufficiently large $x$. Every quantifier and constant dependency ($C_P$ depending only on $N_0, d$, with $x \to \infty$ for fixed $N_0, d, \varepsilon$) is completely uniform and non-circular.
