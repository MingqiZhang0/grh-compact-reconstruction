# Phase X: Literature Audit and Separation of Classical Background, Bespoke Weakened Theorems, and Novel Proof Architecture

**Verified directly against**: `grh-compact/REFERENCES.md` (196 listed citations + 76 module headers), `grh-compact/ATTRIBUTION.md`, and source module headers in `src/Lib/` and `src/New/`.

Per Section X of the project charter, we strictly classify the mathematical content of `grh-compact` into four disjoint strata so that the reconstructed paper neither reinvents standard textbook material as novel nor handwaves away non-standard weakened variants or genuinely new theorems as "well known".

---

## Category 1: Classical Mathematical Theorems (Used in Standard Form)

These results match established literature and are proved from scratch in `src/Lib/` (or Mathlib) only because Mathlib at commit `56a00585` lacked them:

| Area | Mathematical Theorem | `grh-compact` Location | Verified Literature Citation |
|---|---|---|---|
| **Analytic Number Theory** | Functional equation & Euler product of Dirichlet $L$-functions and $\zeta(s)$ | Mathlib + `Lib/General/NumberTheory/ZeroSymmetry.lean` | Davenport, *Multiplicative Number Theory*, Chs. 4, 9; Montgomery–Vaughan (2007), Ch. 10. |
| **Analytic Number Theory** | Pólya–Vinogradov character sum inequality | `Lib/Analytic/PolyaVinogradov/PolyaVinogradov.lean` | Pólya (1918); Vinogradov (1918); Montgomery–Vaughan (2007), Thm. 9.18. |
| **Additive Combinatorics** | Multi-equation Behrend sphere construction avoiding linear progressions | `New/Data/DataExist.lean` (`exists_three_term_free`) | Behrend, *Proc. Nat. Acad. Sci. USA* **32** (1946), 331–332; Shapira, *Acta Arith.* **122** (2006), Thm. 1. |
| **Combinatorial Optimization** | Greedy logarithmic approximation for monotone submodular set cover | `New/Heights/OneDeterminant.lean` (`exists_few_translates`) | Wolsey, *Combinatorica* **2** (1982), 385–393. |
| **Class Field Theory** | Local & global Artin reciprocity, Albert–Brauer–Hasse–Noether, Chebotarev density | `Lib/ClassField/{Local,Global,Chebotarev}/` | Serre, *Local Fields* (1979); Milne, *Class Field Theory*; Neukirch, *Algebraic Number Theory* (1999). |
| **CM & Elliptic Curves** | Chowla–Selberg period formula for CM elliptic curves & Kronecker limit formula | `Lib/CM/FormalGroup/FormalHeight.lean`, `Lib/CM/KroneckerLimit/LogTheta.lean` | Selberg–Chowla, *J. Reine Angew. Math.* **227** (1967), 86–110; Gross, *Invent. Math.* **45** (1978). |
| **CM Theta & $p$-adic Sigma** | Convergence radius of $p$-adic Weierstrass $\sigma$ / algebraic theta & Katz $p$-adic Kronecker limit divisibility | `Lib/CM/Sigma/`, `New/Curve/{FormalParameter,KatzDivisibility}.lean` | Katz, *Amer. J. Math.* **103** (1981); Bannai–Kobayashi, *Algebra & Number Theory* **4** (2010); Bannai–Kobayashi–Yasuda, *Math. Res. Lett.* **24** (2017). |
| **Automorphic & Weil Theory** | Oscillator/Fock representation, metaplectic splitting over CM fields, Kudla seesaw identity, Rallis inner product in convergent range | `Lib/Weil/`, `Lib/SiegelWeil/`, `Lib/ClassField/HeckeCharacter/SplittingCharExists.lean` | Weil, *Acta Math.* **111** (1964) & **113** (1965); Kudla, *Progr. Math.* **46** (1984); Rallis, *Compositio Math.* **51** (1984); Harris–Kudla–Sweet, *JAMS* **9** (1996); Li, *J. Reine Angew. Math.* **428** (1992). |
| **Finite & $p$-adic $\mathrm{GL}_n$** | Green's classification & inner product of characters of $\mathrm{GL}_n(\mathbb{F}_q)$; Tadić's chain lemma on $\mathrm{GL}_n(F)$ | `Lib/LocalGL/Green/`, `Lib/LocalGL/Tadic/ChainLemma.lean` | Green, *Trans. AMS* **80** (1955), 402–447; Carter (1985); Bernstein, *LNM* **1041** (1984); Tadić, *Ann. Sci. ÉNS* **19** (1986). |
| **Cyclotomic Euler Systems** | Stickelberger's theorem and Kolyvagin's Gauss-sum Euler system bounding odd cyclotomic class / Sha components | `Lib/Cyclotomic/{Stickelberger,Voronoi,Kolyvagin,OddSha}/` | Coates–Sinnott, *Invent. Math.* **24** (1974); Mazur–Wiles, *Invent. Math.* **76** (1984); Greither, *Math. Z.* **210** (1992); Rubin, *Euler Systems* (2000). |
| **Galois Cohomology & $p$-adic Hodge** | Greenberg–Wiles Poitou–Tate Selmer bound; Fontaine $B_{\mathrm{dR}}$, crystalline comparison, Wach / Breuil–Kisin modules | `Lib/ClassField/GreenbergWiles/`, `Lib/Cohomology/`, `Lib/PadicComparison/`, `Lib/PadicHodge/` | Milne, *Arithmetic Duality Theorems*; Neukirch–Schmidt–Wingberg (2008); Faltings, *JAMS* **1** (1988); Kisin, *Progr. Math.* **253** (2006) & *JAMS* **21** (2008); Bhatt–Scholze (2023). |

---

## Category 2: Bespoke Weakened or Quantitative Variants Proved in `src/Lib/`

These results correspond to famous theorems in the literature, **but `grh-compact` deliberately proves cleaner, weaker, or patching-free versions** tailored to keep the proof unconditional, effective, and ~76k lines:

1. **Prime in a Long Logarithmic Window (`AuxiliaryPrimes.lean`: `exists_prime_modEq_one_log_mem`)**:
   - *Classical Literature*: Siegel–Walfisz theorem (Montgomery–Vaughan 2007, Cor. 11.19), which gives an asymptotic count $\psi(x; q, a) \sim x/\varphi(q)$ using Siegel's ineffective theorem.
   - *Bespoke Variant in `grh-compact`*: For $4 \mid M$ and $q = M^k$ ($k \ge 2$), **every real quadratic character modulo $M^k$ factors through $M^2$**! Thus all possible Siegel zeros modulo $M^k$ already live at the **fixed modulus $M^2$**, giving an **effective** zero-free disc $|s - 1| \le \eta$ uniformly for all $M^k \le \eta^{-A}$, from which Cauchy's derivative bound produces **at least one prime** $p \equiv 1 \pmod{M^k}$ with $\log p \in [U, U + W]$ — completely free of Siegel's ineffective theorem!
2. **Polar Landau Lemma Allowing Real Poles of Non-Negative Residue (`PolarLandau.lean`: `IsPolar.landau`)**:
   - *Classical Literature*: Landau's theorem on Laplace transforms of non-negative functions (1905; Montgomery–Vaughan §15.1).
   - *Bespoke Variant*: Allows potential real poles on $(\beta, 1]$ provided their residues satisfy $\operatorname{Re} r(x) \ge 0$ (which have the *opposite* sign from the Laplace integral $(s - a)\Psi(s) \ge 0$ of $K e^{\beta v} - E(v)e^v$), bypassing real/Siegel zeros of $L(s, \xi)$ once combined with Jutila's twist!
3. **Simultaneous Zero-Free Quadratic Twist in a Residue Class (`ZeroFreeTwist.lean`: `exists_entireL_quadTwist_ne_zero`)**:
   - *Classical Literature*: Jutila, *On mean values of Dirichlet polynomials with real characters*, Acta Arith. **27** (1975), 191–198.
   - *Bespoke Variant*: Proves existence of a prime $d \equiv a \pmod M$ such that $\tilde{L}(s, \xi \otimes \chi_{-d}) \neq 0$ simultaneously for all $\varphi(M)$ characters $\xi \pmod M$ on $\{\operatorname{Re}(s) \ge \beta,\ |\operatorname{Im}(s)| \le Y\} \cup (\beta, \infty)$ for any $\beta > 1/2$.
4. **Patching-Free Galois Representations for Definite Unitary Eigenforms with a Cuspidal Type (`AvatarCompatibility.lean`: `sphericalCompat_of_odd`)**:
   - *Classical Literature*: Shin (2011), Chenevier–Harris (2013), Clozel–Harris–Taylor (2008), Barnet-Lamb–Gee–Geraghty–Taylor (2014).
   - *Bespoke Variant*: Uses Kaplansky/Dieudonné $p$-adic Weierstrass weight congruences (`WeightCongruence.lean`) to PEL unitary Shimura varieties (`Lib/Shimura/`) plus a single quadratic CM base-change step (`BaseChange/`) and Conrad's global lifting of characters (`AvatarCompatibility.lean`), constructing compatible $\ell$-adic Galois representations **without eigenvarieties, without Arthur's full endoscopic classification, and without Taylor–Wiles–Kisin patching**!
5. **Inner-Form Trace Comparison via Cubic Green Twists (`GoodFormTransfer.lean`: `trace_heckeOnGood_eq`)**:
   - *Classical Literature*: Arthur–Clozel (1989), Harris–Labesse (2004), Labesse (2011).
   - *Bespoke Variant*: Exploits $r = 3^{e_r+1}$ and $9 \mid (g_i - 1)$ to twist degree-$r$ cuspidal Green idempotents by order-$3$ characters (`CuspidalInnerProduct.lean`, citing Krasula 2024 & Carter 1985), annihilating all proper Levi orbital integrals so inner-form transfer between $U(Y_0)$ and definite $U(W_j)$ holds without endoscopic stabilization!

---

## Category 3: Genuinely New Mathematical Constructions in `src/New/` (Core Innovations of Alpöge–Claude & the Compact Edition)

1. **Three-Term Formal-Group Log-Theta Normal Form & Asymmetric Schur-Jet Divisibility** (`Curve/FormalParameter.lean`, `Curve/JetDivisibility.lean`): Exact extraction of $\mathrm{localAsk}_p(a, \tau) = \frac{1-\chi_d(p)}{2}\sum_{j \in \mathrm{Live}(p)} (\frac{a}{p^j} - w((-p^j)\tau))_+$ via null-coupling tilted frames (`exists_null_coupling_frames`).
2. **Frobenius-Twisted Scaled Hecke Repair & Schur–Weyl Elementary-Divisor Bounds** (`Columns/LocalStatement.lean`, `Columns/MarkedPrimeType.lean`, `TwistedHecke/ElementaryDivisors.lean`): Repairing top-to-top collisions $p^e \equiv -1 \pmod{N_0}$ across an $m$-step seesaw chain with index loss bounded by $3\,\mathrm{loss}(p)\dim(\mathrm{Column})$.
3. **Uniform High-Rank Second-Moment Poincaré Filling with Constant $1 + O(b^{-4})$** (`RealPlace/LocalTheorem.lean`, `DiscreteSeries/BesselExistence.lean`, `Filling/GlobalSieve.lean`, `Filling/Moments.lean`): Combining Lagrange-weighted cut-off discrete series Bessel kernels, floor-by-floor tower bounds, and one-sided adelic Poisson summation so rank $r \asymp x^5$ and degree $2f \asymp x^{11}$ incur zero exponential constants.
4. **Global Family Height (`HeightLe`) Across $\iota$-Varying Anticyclotomic Twists** (`Heights/Heights.lean`, `Heights/OneDeterminant.lean`, `Endgame/LongForms.lean`): Using untwisted Gram determinants as global algebraic witnesses to run the rational product formula across $\iota$-specific twists $\theta_\iota$.
5. **Out-of-Range Chain Volume Factorization via Seesaw Triangles** (`Exchange/TriangleArrows.lean`, `Exchange/ExchangeTheorem.lean`, `Rows/RowVolume.lean`) & **$m \times m$ Grid Climb for Crude Completion** (`Exchange/CrudeRows.lean`).
6. **Sharpness of Katz $p$-adic Divisibility via Behrend Frobenius Packing** (`Curve/DepthPairs.lean`, `Rows/GluedFormTheta.lean`, `Rows/HeckeValueHeight.lean`): Proving `depth_indicator_jet` is no more divisible than $\mathrm{forcedPart}(p)$ so $k$ comparison Hecke $L$-ratios per lift repay $-d_T h_{\mathrm{main}}$ identically.
7. **Simultaneous $\iota$-Fit Anticyclotomic Twist Pencils, Tied-Prime Impostor Elimination, Vandiver-Free Ribet Bounds, and Breuil–Kisin Short-Arc Cup-Product Killing** (`Selmer/TwistTheorem.lean`, `Selmer/DenominatorBound.lean`, `Patching/OnePrimeTie.lean`, `Lift/SparseThickLetters.lean`, `Selmer/CrystallineBound.lean`).
8. **Two-Scale Cancellation of $\operatorname{Re}\mathcal{M}_{d, N_0}(1)$ and Polar Moment Window Selection** (`Endgame/ShortAndEnough.lean`, `Endgame/OneSidedCriterion.lean`, `New/Main.lean`).
