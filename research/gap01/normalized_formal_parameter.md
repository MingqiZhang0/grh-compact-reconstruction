# GAP-1 (A1.1): Normalized Formal Parameter (`CMLattice.exists_formal_parameter`, Lines 132–211)

**Source File**: `grh-lean/grh-compact/src/New/Curve/FormalParameter.lean` (commit `72fead102f663d5c7a407964a13dc0cf9d977207`)  
**Target Declaration**: `CMLattice.exists_formal_parameter`, foundational conjunct (Lines 132–135, proof at Lines 141–211).  
**Status**: `MATHEMATICALLY_RECONSTRUCTED` (Blocks A–G complete and independently cross-audited against commit `72fead102f663d5c7a407964a13dc0cf9d977207`).

---

## 0. Exact Mathematical Statement of the Foundational Theorem

**Source**: `FormalParameter.lean`, Lines 132–135.

Let $d$ be a prime with $d \equiv 7 \pmod 8$ (`[PrimeSevenModEight d]`), let $C$ be a CM lattice for $K = \mathbb{Q}(\sqrt{-d})$ (`C : CMLattice d`), and let $p$ be any rational prime (`[Fact p.Prime]`) equipped with a $p$-adic place (`[PadicPlace p]`, providing a ring embedding $\iota_p : \overline{\mathbb{Q}} \to \mathbb{C}_p$ or $\mathbb{C} \to \mathbb{C}_p$ on the relevant subring; exact domain verified in Block A). Let
$$\mathcal{O}_p := \{z \in \mathbb{C}_p : |z|_p \le 1\} \qquad (\text{Lean: } \texttt{valRingCp p})$$
be the valuation ring of $\mathbb{C}_p$, and let $\mathrm{seriesToCp} : \mathcal{O}_p[[X]] \hookrightarrow \mathbb{C}_p[[X]]$ denote the canonical inclusion of formal power series.

**Theorem (Foundational Part of `CMLattice.exists_formal_parameter`).**
*For every prime $p$ (with no non-split restriction and no lower bound $p \ge 13$), there exist:*
- *an integer $e \in \mathbb{N}$ with $e \neq 0$,*
- *a scaling element $\varpi \in \mathbb{C}_p$,*
- *an element $\pi \in \mathcal{O}_p$,*
- *integral formal power series $S, E \in \mathcal{O}_p[[X]]$,*

*such that:*
1. *$|\varpi|_p = p^{-\operatorname{nonsplitWeight}(d, p)}$,*
2. *$p^{-1} \le |\pi|_p < 1$,*
3. *$S(0) = 0$ (i.e. the constant coefficient of $\mathrm{seriesToCp}(S)$ is $0$),*
4. *$S - S^{p^e} = X + \pi \cdot E$ in $\mathcal{O}_p[[X]]$,*
5. *there exists $T \in C.\mathrm{phiSeriesRing} \subseteq \mathbb{C}_p[[X]]$ such that*
   $$T(\varpi X) = \varpi \cdot \mathrm{seriesToCp}(S)(X)$$
   *(in Lean: `rescale ϖ T = ϖ • seriesToCp S`).*

> **Scope Note**: The second conjunct of `CMLattice.exists_formal_parameter` (Lines 136–140, proved at Lines 212–248), which assumes $\chi_K(p) \neq 1$ and $p \ge 13$ and constructs the three-term theta normal form $\psi \equiv u_0 X^2 + u_1 S^{p+1} + u_2 S^{p+p^e} \pmod{\pi}$, belongs to GAP-1 (A1.2) and is not reconstructed here.

---

## Block A — Arithmetic Classification of the Prime

**Source**: `FormalParameter.lean`, Lines 141–149; `QuadFieldSplitting.lean`, Lines 63–71; `LogTheta.lean`, Lines 97, 102.  
**Status**: `MATHEMATICALLY_RECONSTRUCTED` (self-contained modulo standard quadratic-character properties `chiK_cases` and `QuadField.chiK_two`).

### Source Definitions
Let $d$ be a prime with $d \equiv 7 \pmod 8$ (`PrimeSevenModEight d`), $K = \mathbb{Q}(\sqrt{-d})$, and $\mathcal{O}_K = \mathbb{Z}\bigl[\frac{1 + i\sqrt{d}}{2}\bigr] \subset \mathbb{C}$ (`quadInt d`). Let $\chi_K : \mathbb{Z} \to \{-1, 0, 1\}$ be the quadratic Dirichlet character modulo $d$ (`chiK d`). Because $d \equiv 7 \pmod 8$, quadratic reciprocity gives $\chi_K(2) = \left(\frac{2}{d}\right) = 1$ (`QuadField.chiK_two`).

For any rational prime $p$, define:
$$\operatorname{primeNorm}(d, p) := \begin{cases} p^2 & \text{if } \chi_K(p) = -1, \\ p & \text{otherwise,} \end{cases}$$
$$\operatorname{nonsplitWeight}(d, p) := \frac{1 + \chi_K(p)^2}{2\bigl(\operatorname{primeNorm}(d, p) - 1\bigr)} \in \mathbb{R}.$$
Fix a $p$-adic place (`PadicPlace p`), which provides a ring homomorphism $\iota_p : \mathbb{C} \to \mathbb{C}_p$ extending the natural embedding of $\mathbb{Q}$ (so $|\iota_p(p)|_p = p^{-1}$). Define the CM isogeny element $a \in \mathbb{C}$ by
$$a := \begin{cases} i\sqrt{d} & \text{if } p = d, \\ p & \text{if } p \neq d. \end{cases}$$

### Proposition A (Prime Classification and Arithmetic Parameters)
There exist positive integers $e, s \in \{1, 2\}$ such that:
1. $a \in \mathcal{O}_K$ (`ha`);
2. $\operatorname{primeNorm}(d, p) = p^e$ (`hq`);
3. $|\iota_p(a)|_p^2 = p^{-s}$ (`hs`);
4. $\operatorname{nonsplitWeight}(d, p) = \dfrac{s / 2}{\operatorname{primeNorm}(d, p) - 1}$ (`hρ`);
5. $\chi_K(p) = 1 + s - 2e$ (`h'`);
6. $p > 1$, $e \neq 0$, and $|\iota_p(a)|_p < 1$ (`t`, `he`, `hπ`);
7. The dichotomy (`K`) holds:
   - **Split case**: $(e, a, s) = (1, p, 2)$ (occurs iff $\chi_K(p) = 1$); or
   - **Nonsplit case**: $a\bar{a} = \operatorname{primeNorm}(d, p) = p^e$, $p$ is odd, $p > 2$, $e = s$, and either $(e = 1 \text{ and } p = d)$ or $e = 2$.

### Proof
By `chiK_cases` (`QuadFieldSplitting.lean`, Lines 69–71), since $p$ and $d$ are primes, exactly one of three cases holds:

| Case | Condition | $(e, s)$ | $a$ | $p^e = \operatorname{primeNorm}(d,p)$ | $|\iota_p(a)|_p^2$ | $\operatorname{nonsplitWeight}(d,p)$ | $1 + s - 2e$ |
|---|---|---|---|---|---|---|---|
| **Ramified** | $p = d,\; \chi_K(p) = 0$ | $(1, 1)$ | $i\sqrt{d}$ | $p$ | $p^{-1}$ | $\frac{1}{2(p-1)}$ | $0 = \chi_K(p)$ |
| **Split** | $p \neq d,\; \chi_K(p) = 1$ | $(1, 2)$ | $p$ | $p$ | $p^{-2}$ | $\frac{1}{p-1}$ | $1 = \chi_K(p)$ |
| **Inert** | $p \neq d,\; \chi_K(p) = -1$ | $(2, 2)$ | $p$ | $p^2$ | $p^{-2}$ | $\frac{1}{p^2-1}$ | $-1 = \chi_K(p)$ |

- **Ramified ($p = d$, $\chi_K(p) = 0$)**: Set $(e, s) = (1, 1)$. Then $a = i\sqrt{d} = 2\bigl(\frac{1 + i\sqrt{d}}{2}\bigr) - 1 \in \mathcal{O}_K$. Since $\iota_p(a)^2 = \iota_p(-d) = -p$, we have $|\iota_p(a)|_p^2 = |-p|_p = p^{-1} = p^{-s}$. Also $a\bar{a} = (i\sqrt{d})(-i\sqrt{d}) = d = p = \operatorname{primeNorm}(d,p)$, and since $d \equiv 7 \pmod 8$, $p = d$ is odd with $p > 2$. All identities (1)–(7) hold (with the second disjunct of (7)).
- **Split ($p \neq d$, $\chi_K(p) = 1$)**: Set $(e, s) = (1, 2)$. Then $a = p \in \mathbb{Z} \subseteq \mathcal{O}_K$, $|\iota_p(a)|_p^2 = |p|_p^2 = p^{-2} = p^{-s}$, and $\operatorname{nonsplitWeight}(d,p) = \frac{1 + 1}{2(p-1)} = \frac{2/2}{p-1}$. The first disjunct of (7) holds. Note that $p = 2$ falls into this case because $\chi_K(2) = 1$.
- **Inert ($p \neq d$, $\chi_K(p) = -1$)**: Set $(e, s) = (2, 2)$. Then $a = p \in \mathcal{O}_K$, $\operatorname{primeNorm}(d,p) = p^2 = p^e$, $|\iota_p(a)|_p^2 = p^{-2} = p^{-s}$, $a\bar{a} = p^2 = \operatorname{primeNorm}(d,p)$, and $\operatorname{nonsplitWeight}(d,p) = \frac{1 + 1}{2(p^2-1)} = \frac{2/2}{p^2-1}$. Since $\chi_K(2) = 1 \neq -1$, we have $p \neq 2$, so $p$ is odd and $p > 2$. The second disjunct of (7) holds.

In all three cases, $s \ge 1$ and $p > 1$ imply $|\iota_p(a)|_p^2 = p^{-s} < 1$, hence $|\iota_p(a)|_p < 1$. $\square$

---

## Block B — Roots-of-Unity Averaging and the Formal Generator $T$

**Source**: `FormalParameter.lean`, Lines 150–162; `IsogenyIntegrality.lean`, Lines 122–129; `IntegralParameter.lean`, Lines 222–291; `LogTheta.lean`, Lines 99–149.  
**Status**: `RECONSTRUCTED_WITH_SOURCE_LEMMAS` (uses source-supported Lemmas **B1** `CMLattice.exists_log_theta`, **B2** `mem_normPairClosure_of_pow_eq`, **B3** `CMLattice.isSeriesGenerator_translatedWpDeriv`, and **B4** `IsSeriesGenerator` properties).

### Setup and Definitions
Set
$$m := p^e - 1 \ge 1 \qquad (\text{so } p^e = m + 1 \text{ and } p \le p^e = m + 1).$$
Since $\gcd(p, m) = \gcd(p, p^e - 1) = 1$, we have $|m|_p = 1$ in $\mathbb{C}_p$. Since $\mathbb{C}_p$ is algebraically closed of characteristic $0$, choose a primitive $m$-th root of unity $\zeta \in \mathbb{C}_p$ (`HasEnoughRootsOfUnity.prim`). From $\zeta^m = 1$ we obtain $|\zeta|_p^m = 1$, hence $|\zeta|_p = 1$.

For any $f(X) = \sum_{n \ge 0} a_n X^n \in \mathbb{C}_p[[X]]$ and $r \in \mathbb{N}$, define the congruence-class projection (`congruencePart m r f`):
$$\operatorname{Proj}_{r \bmod m}(f)(X) := \sum_{\substack{n \ge 0 \\ n \equiv r \pmod m}} a_n X^n.$$

### Lemma B.0 (Roots-of-Unity Filter Formula; `congruencePart_eq_sum`)
For any primitive $m$-th root of unity $\zeta \in \mathbb{C}_p$, any $r \in \mathbb{N}$, and any $f \in \mathbb{C}_p[[X]]$,
$$\operatorname{Proj}_{r \bmod m}(f)(X) = \frac{1}{m} \sum_{j = 0}^{m - 1} \zeta^{-rj} f(\zeta^j X).$$

*Proof.* Extracting the coefficient of $X^n$ from the right-hand side gives
$$[X^n]\!\left(\frac{1}{m} \sum_{j = 0}^{m - 1} \zeta^{-rj} f(\zeta^j X)\right) = \frac{[X^n]f}{m} \sum_{j = 0}^{m - 1} \bigl(\zeta^{n - r}\bigr)^j.$$
Because $\zeta$ has exact multiplicative order $m$, we have $\zeta^{n - r} = 1 \iff m \mid (n - r) \iff n \equiv r \pmod m$.
- If $n \equiv r \pmod m$, the inner sum equals $\sum_{j=0}^{m-1} 1 = m$, giving $[X^n]f$.
- If $n \not\equiv r \pmod m$, then $\zeta^{n - r} \neq 1$, so the geometric sum equals $\frac{(\zeta^{n - r})^m - 1}{\zeta^{n - r} - 1} = \frac{(\zeta^m)^{n - r} - 1}{\zeta^{n - r} - 1} = 0$.

Thus both sides have identical coefficients for every $n \ge 0$. $\square$

### Formal Series Generators and Construction of $T$
Recall (`IntegralParameter.lean`, Line 222) that a series $F \in \mathbb{C}_p[[X]]$ is a *series generator* of a subring $A \subseteq \mathbb{C}_p[[X]]$ (`IsSeriesGenerator A F`) if $F(0) = 0$, $[X^1]F = 1$, and
$$A = \{ g(F) : g \in \mathcal{O}_p[[X]] \}.$$
In particular, $X$ is a series generator of $\mathcal{O}_p[[X]]$ (identified with `seriesToCp.range`), and by Lemma **B3** (`CMLattice.isSeriesGenerator_translatedWpDeriv`), the Taylor series $\varphi := \operatorname{taylorVia}_{\iota_p}(C.\mathrm{translatedWpDeriv}) \in \mathbb{C}_p[[X]]$ is a series generator of the subring $C.\mathrm{phiSeriesRing} := \mathcal{O}_p[[\varphi]] \subseteq \mathbb{C}_p[[X]]$.

Define the averaged formal parameter:
$$T(X) := \operatorname{Proj}_{1 \bmod m}(\varphi)(X) = \frac{1}{m} \sum_{j = 0}^{m - 1} \zeta^{-j} \varphi(\zeta^j X).$$

### Proposition B (Generator Property of $T$)
$T \in C.\mathrm{phiSeriesRing}$, $T(0) = 0$, $[X^1]T = 1$, and $T$ is a series generator of $C.\mathrm{phiSeriesRing}$ (so $C.\mathrm{phiSeriesRing} = \mathcal{O}_p[[T]]$).

### Proof
1. **Rescaled membership via `normPairClosure`**: For every $i \in \mathbb{Z}$, we have $|\zeta^i|_p = |\zeta|_p^i = 1$ and
   $$(\zeta^i)^{\operatorname{primeNorm}(d,p)} = (\zeta^i)^{p^e} = (\zeta^i)^{m + 1} = \zeta^i \cdot (\zeta^m)^i = \zeta^i.$$
   By Lemma **B2** (`mem_normPairClosure_of_pow_eq`), $(\zeta^i, (\zeta^i)^{p+1}) \in \operatorname{normPairClosure}(d) := \overline{\{(\iota_p(\alpha), \iota_p(\alpha\bar{\alpha})) : \alpha \in \mathcal{O}_K\}} \subseteq \mathbb{C}_p \times \mathbb{C}_p$.
   By Lemma **B1** (`CMLattice.exists_log_theta`), for every $(x_1, x_2) \in \operatorname{normPairClosure}(d)$, the rescaled generator $\varphi(x_1 X)$ belongs to $C.\mathrm{phiSeriesRing}$. Hence $\varphi(\zeta^j X) \in C.\mathrm{phiSeriesRing}$ for all $j \in \{0, \dots, m - 1\}$.
2. **Closure under $\mathcal{O}_p$-linear combinations**: Since $|\zeta^{-j}|_p = 1 \le 1$ and $|m^{-1}|_p = |m|_p^{-1} = 1 \le 1$, and $C.\mathrm{phiSeriesRing}$ is closed under addition and scalar multiplication by elements of $\mathcal{O}_p$ (`IsSeriesGenerator.smul_mem`, Lemma **B4**), Lemma B.0 implies $T \in C.\mathrm{phiSeriesRing}$.
3. **Low-order coefficients**:
   - $[X^0]T$: if $m > 1$, then $0 \not\equiv 1 \pmod m$, so $[X^0]T = 0$; if $m = 1$, then $0 \equiv 1 \pmod 1$, so $[X^0]T = [X^0]\varphi = 0$. In either case, $T(0) = 0$.
   - $[X^1]T$: since $1 \equiv 1 \pmod m$ always holds, $[X^1]T = [X^1]\varphi = 1$.
4. **Generator property**: By `IsSeriesGenerator.of_mem` (Lemma **B4**), any element $T \in C.\mathrm{phiSeriesRing}$ with $T(0) = 0$ and $[X^1]T = 1$ is itself a series generator of $C.\mathrm{phiSeriesRing}$. $\square$

---

## Block C — Construction of the Compositional Inverse $Z$ and Low-Order Vanishing

**Source**: `FormalParameter.lean`, Lines 163–171; `IntegralParameter.lean`, Lines 253–256.  
**Status**: `RECONSTRUCTED_WITH_SOURCE_LEMMAS` (uses source-supported Lemma **C1** `IsSeriesGenerator.exists_subst_inverse`, which is standard formal power-series inversion over $\mathcal{O}_p$).

### Proposition C (Compositional Inverse $Z$ and Congruence Support)
There exists $Z \in \mathbb{C}_p[[X]]$ such that:
1. $Z(0) = 0$, $[X^1]Z = 1$, $T(Z(X)) = X$, and $Z(T(X)) = X$;
2. For all $f \in \mathbb{C}_p[[X]]$, $f \in C.\mathrm{phiSeriesRing} \iff f(Z(X)) \in \mathcal{O}_p[[X]]$;
3. $Z(\zeta^i X) = \zeta^i Z(X)$ for all $i \in \mathbb{N}$;
4. For all $n \in \mathbb{N}$, if $m \nmid n$, then $[X^{n+1}]Z = 0$;
5. $[X^k](Z - X) = 0$ for all $k < m + 1$, i.e., $X^{m+1} \mid (Z - X)$ in $\mathbb{C}_p[[X]]$.

### Proof
1. **Existence of $Z$**: Since $T$ is a series generator of $C.\mathrm{phiSeriesRing}$ (Proposition B), Lemma **C1** (`IsSeriesGenerator.exists_subst_inverse`) provides $Z \in \mathbb{C}_p[[X]]$ with $Z(0) = 0$, $T(Z(X)) = X$, $Z(T(X)) = X$, and $f \in C.\mathrm{phiSeriesRing} \iff f(Z(X)) \in \mathcal{O}_p[[X]]$. Since $Z(0) = 0$, formal substitution $g \mapsto g(Z)$ is well-defined (`HasSubst Z`). Extracting $[X^1]$ from $T(Z(X)) = X$ gives
   $$1 = [X^1](T(Z)) = [X^1]T \cdot [X^1]Z = 1 \cdot [X^1]Z = [X^1]Z.$$
2. **Equivariance of $T$**: For any $i \in \mathbb{N}$ and any $n \in \mathbb{N}$:
   - if $n \equiv 1 \pmod m$, then $\zeta^{in} = \zeta^i$ (as $\zeta^m = 1$), so $[X^n](T(\zeta^i X)) = \zeta^{in}[X^n]T = \zeta^i [X^n]T$;
   - if $n \not\equiv 1 \pmod m$, then $[X^n]T = 0$, so both $[X^n](T(\zeta^i X))$ and $\zeta^i [X^n]T$ vanish.
   Hence $T(\zeta^i X) = \zeta^i T(X)$ as formal power series in $\mathbb{C}_p[[X]]$.
3. **Equivariance of $Z$**: Substituting $Z(X)$ for $X$ in $\zeta^i T(X) = T(\zeta^i X)$ yields $\zeta^i T(Z(X)) = T(\zeta^i Z(X))$, i.e., $\zeta^i X = T(\zeta^i Z(X))$. Applying $Z(\,\cdot\,)$ to both sides and using $Z(T(Y)) = Y$ (valid for $Y = \zeta^i Z(X)$ since $Y(0) = 0$) gives
   $$Z(\zeta^i X) = Z\bigl(T(\zeta^i Z(X))\bigr) = \zeta^i Z(X).$$
4. **Congruence support**: Taking $i = 1$ and extracting $[X^{n+1}]$ from $Z(\zeta X) = \zeta Z(X)$ gives
   $$\zeta^{n+1} [X^{n+1}]Z = \zeta [X^{n+1}]Z \implies \zeta(\zeta^n - 1)[X^{n+1}]Z = 0.$$
   Since $\zeta \neq 0$ and $\zeta^n = 1 \iff m \mid n$ (as $\zeta$ is a primitive $m$-th root of unity), $m \nmid n$ implies $[X^{n+1}]Z = 0$.
5. **Low-order vanishing**: For $k < m + 1$:
   - if $k = 0$, $[X^0](Z - X) = Z(0) - 0 = 0$;
   - if $k = 1$, $[X^1](Z - X) = [X^1]Z - 1 = 0$;
   - if $2 \le k \le m$, write $k = n + 1$ with $1 \le n \le m - 1$. Then $m \nmid n$, so $[X^k](Z - X) = [X^{n+1}]Z = 0$.

Hence $X^{m+1} \mid (Z - X)$ in $\mathbb{C}_p[[X]]$. $\square$


---

## Block D — First-Order Substitution, Derivative Integrality, and the Split-Prime Helper

**Source**: `FormalParameter.lean`, Lines 119–123 and 172–180; `IntegralParameter.lean`, Lines 139–141, 272–278, 302–306; `FormalHeight.lean`, Lines 135–161.  
**Status**: `RECONSTRUCTED_WITH_SOURCE_LEMMAS` (uses direct proofs of `coeff_subst_tangent` and `norm_lt_one_of_eq_mul_add_mul`, plus source-supported Lemmas **B1**, **B4**, **D1** `CMLattice.deriv_mem_phiSeriesRing`, and **D2** `CMLattice.one_le_norm_coeff_translatedWp_nonsplit`).

### Lemma D.0 (First-Order Formal Taylor Identity; `coeff_subst_tangent`, Lines 119–123)
Let $Z \in \mathbb{C}_p[[X]]$ satisfy $X^{m+1} \mid (Z - X)$. Then for every $k \le m + 1$ and every $g \in \mathbb{C}_p[[X]]$,
$$[X^k]\bigl(g(Z(X))\bigr) = [X^k]g(X) + ([X^1]g) \cdot [X^k](Z(X) - X).$$

*Proof (direct).* Write $Z(X) = X + X^{m+1} W(X)$ with $W \in \mathbb{C}_p[[X]]$ (note $Z(0) = 0$ since $m + 1 \ge 1$). We proceed by induction on $k$, universally quantified over $g \in \mathbb{C}_p[[X]]$.
- **Base case ($k = 0$)**: $[X^0](g(Z)) = g(Z(0)) = g(0) = [X^0]g + ([X^1]g) \cdot 0$.
- **Inductive step ($k + 1 \le m + 1$)**: Decompose $g(X) = g(0) + X \cdot \tilde{g}(X)$ where $[X^j]\tilde{g} = [X^{j+1}]g$ for all $j \ge 0$ (in particular $\tilde{g}(0) = [X^1]g$). Then
  $$g(Z) = g(0) + X \cdot \tilde{g}(Z) + X^{m+1} W \cdot \tilde{g}(Z).$$
  Extracting $[X^{k+1}]$:
  - Since $k < m + 1$, $[X^k](Z - X) = 0$, so by the induction hypothesis applied to $\tilde{g}$ at index $k \le m + 1$,
    $$[X^{k+1}]\bigl(X \tilde{g}(Z)\bigr) = [X^k]\bigl(\tilde{g}(Z)\bigr) = [X^k]\tilde{g} + ([X^1]\tilde{g})[X^k](Z - X) = [X^{k+1}]g.$$
  - For the third term:
    - if $k + 1 < m + 1$, then $[X^{k+1}](X^{m+1} W \tilde{g}(Z)) = 0$ and $[X^{k+1}](Z - X) = 0$;
    - if $k + 1 = m + 1$, then $[X^{m+1}](X^{m+1} W \tilde{g}(Z)) = [X^0](W \tilde{g}(Z)) = W(0)\tilde{g}(0) = [X^{m+1}](Z - X) \cdot [X^1]g$.

  Adding the contributions yields $[X^{k+1}](g(Z)) = [X^{k+1}]g + ([X^1]g)[X^{k+1}](Z - X)$ in both cases. $\square$

**Immediate Corollary (`cZ`, Line 177)**: Since $[X^k](Z - X) = 0$ for all $k < m + 1$ (Proposition C(5)),
$$\forall k < m + 1,\;\forall f \in \mathbb{C}_p[[X]], \qquad [X^k]\bigl(f(Z(X))\bigr) = [X^k]f(X).$$

### Proposition D (Rescaled Integrality, Derivative Integrality, and Split-Prime Obstruction)
Let $g(X) := (\operatorname{rescale}_{\iota_p(a)} T)(Z(X)) = T(\iota_p(a) Z(X)) \in \mathbb{C}_p[[X]]$. Then:
1. **Integrality of $g$ (`hg`)**: $g \in \mathcal{O}_p[[X]]$;
2. **Integrality of $Z'$ (`wi`)**: $Z'(X) = \frac{d}{dX} Z(X) \in \mathcal{O}_p[[X]]$ (equivalently, $|(k+1)[X^{k+1}]Z|_p \le 1$ for all $k \ge 0$);
3. **Split-prime obstruction (`U`)**: If $|p \cdot [X^p](Z - X)|_p < 1$, then
   $$1 \le \bigl|[X^{p-1}]\bigl(\operatorname{taylorVia}_{\iota_p} C.\mathrm{translatedWp}\bigr)\bigr|_p \qquad \text{and} \qquad \chi_K(p) \neq 1.$$

### Proof
1. **Integrality of $g$**: Since $a \in \mathcal{O}_K$ (Proposition A(1)), $(\iota_p(a), \iota_p(a\bar{a})) \in \operatorname{normPairClosure}(d)$. By Lemma **B1** (`CMLattice.exists_log_theta`), $\varphi(\iota_p(a) X) \in C.\mathrm{phiSeriesRing}$. Since $\varphi$ is a series generator of $C.\mathrm{phiSeriesRing}$ and $T \in C.\mathrm{phiSeriesRing}$, `IsSeriesGenerator.rescale_mem` (Lemma **B4**) implies $\operatorname{rescale}_{\iota_p(a)} T \in C.\mathrm{phiSeriesRing}$. By Proposition C(2), substituting $Z$ gives $g = (\operatorname{rescale}_{\iota_p(a)} T)(Z) \in \mathcal{O}_p[[X]]$.
2. **Integrality of $Z'$**: Since $T \in C.\mathrm{phiSeriesRing}$, Lemma **D1** (`CMLattice.deriv_mem_phiSeriesRing`) implies $T' \in C.\mathrm{phiSeriesRing}$, and Proposition C(2) gives $T'(Z) \in \mathcal{O}_p[[X]]$. Because $Z(0) = 0$ and $[X^1]T = 1$, its constant term is
   $$(T'(Z))(0) = T'(0) = [X^1]T = 1,$$
   which has norm $1$. By `IsSeriesGenerator.exists_mul_eq_one` (Lemma **B4**) applied to the generator $X$ of $\mathcal{O}_p[[X]]$, there exists $v \in \mathcal{O}_p[[X]]$ such that $T'(Z) \cdot v = 1$. On the other hand, differentiating $T(Z(X)) = X$ via the formal chain rule gives $T'(Z(X)) \cdot Z'(X) = 1$. By uniqueness of multiplicative inverses in $\mathbb{C}_p[[X]]$, $Z' = v \in \mathcal{O}_p[[X]]$.
3. **Split-prime obstruction**: Assume $|p \cdot [X^p](Z - X)|_p < 1$, and let $f \in C.\mathrm{phiSeriesRing}$ be arbitrary. Set $h(X) := f(Z(X)) \in \mathcal{O}_p[[X]]$ (Proposition C(2)), so $|[X^n]h|_p \le 1$ for all $n \ge 0$. Since $p \le p^e = m + 1$, Lemma D.0 at $k = p$ yields
   $$[X^p]h = [X^p]f + ([X^1]f)[X^p](Z - X).$$
   Moreover, $[X^1]h = [X^1]f$ (as $Z(0) = 0$ and $[X^1]Z = 1$). Multiplying by $p$ and rearranging gives
   $$[X^{p-1}]f' = p \cdot [X^p]f = ([X^p]h) \cdot p + ([X^1]h) \cdot \bigl(-[X^p](Z - X) \cdot p\bigr).$$
   Since $|[X^p]h|_p \le 1$, $|[X^1]h|_p \le 1$, $|p|_p = p^{-1} < 1$, and $|-p[X^p](Z-X)|_p < 1$, the ultrametric inequality (`norm_lt_one_of_eq_mul_add_mul`) implies $|[X^{p-1}]f'|_p < 1$. Because $f \in C.\mathrm{phiSeriesRing}$ was arbitrary, Lemma **D2** (`CMLattice.one_le_norm_coeff_translatedWp_nonsplit`) yields $1 \le |[X^{p-1}](\operatorname{taylorVia}_{\iota_p} C.\mathrm{translatedWp})|_p$ and $\chi_K(p) \neq 1$. $\square$

---

## Block E — Unit Coefficients and the Scaling Factor $\varpi$

**Source**: `FormalParameter.lean`, Lines 173, 181–192; `FormalHeight.lean`, Lines 172–204; `AdicRingHomExt.lean`, Line 38.  
**Status**: `RECONSTRUCTED_WITH_SOURCE_LEMMAS` (uses source-supported Lemma **E1** `CMLattice.exists_unit_coeff_degree_le` and algebraic closure of $\mathbb{C}_p$).

### Proposition E (Exact Norm of $[X^{m+1}]Z$ and Construction of $\varpi$)
1. With $g(X) = T(\iota_p(a) Z(X)) \in \mathcal{O}_p[[X]]$ as in Block D,
   $$[X^{m+1}]g = \iota_p(a)\bigl(1 - \iota_p(a)^m\bigr)[X^{m+1}]Z, \qquad |[X^{m+1}]g|_p = |\iota_p(a)|_p \cdot |[X^{m+1}]Z|_p.$$
2. $|[X^{m+1}]g|_p = 1$, hence $[X^{m+1}]Z \neq 0$ and $|[X^{m+1}]Z|_p = |\iota_p(a)|_p^{-1}$.
3. There exists $\varpi \in \mathbb{C}_p^\times$ such that
   $$[X^{m+1}]Z = -(\varpi^m)^{-1}, \qquad |\varpi^m|_p = |\iota_p(a)|_p < 1, \qquad |\varpi^m|_p^2 = p^{-s}.$$

### Proof
1. **Coefficient formula for $[X^{m+1}]g$**:
   Applying Lemma D.0 at $k = m + 1$ to $T$ itself (using $T(Z) = X$, $[X^1]T = 1$, and $m + 1 \ge 2$ so $[X^{m+1}]X = 0$ and $[X^{m+1}](Z - X) = [X^{m+1}]Z$) gives
   $$0 = [X^{m+1}]T + [X^{m+1}]Z \implies [X^{m+1}]T = -[X^{m+1}]Z.$$
   Applying Lemma D.0 at $k = m + 1$ to $\operatorname{rescale}_{\iota_p(a)} T$ gives
   $$\begin{aligned}
   [X^{m+1}]g &= [X^{m+1}](\operatorname{rescale}_{\iota_p(a)} T) + \bigl([X^1](\operatorname{rescale}_{\iota_p(a)} T)\bigr)[X^{m+1}](Z - X) \\
   &= \iota_p(a)^{m+1}[X^{m+1}]T + \iota_p(a)[X^{m+1}]Z \\
   &= \iota_p(a)\bigl(1 - \iota_p(a)^m\bigr)[X^{m+1}]Z.
   \end{aligned}$$
   Since $|\iota_p(a)|_p < 1$ (Proposition A(6)) and $m \ge 1$, we have $|\iota_p(a)^m|_p = |\iota_p(a)|_p^m < 1 = |1|_p$, so by the ultrametric triangle inequality $|1 - \iota_p(a)^m|_p = 1$. Taking $p$-adic norms gives $|[X^{m+1}]g|_p = |\iota_p(a)|_p \cdot |[X^{m+1}]Z|_p$.

2. **Proof that $|[X^{m+1}]g|_p = 1$**:
   Since $g \in \mathcal{O}_p[[X]]$ (Proposition D(1)), we have $|[X^{m+1}]g|_p \le 1$. Suppose for contradiction that $|[X^{m+1}]g|_p < 1$. We split according to the dichotomy of Proposition A(7):
   - **Split case ($\chi_K(p) = 1$, $e = 1$, $a = p$, $s = 2$, $m = p - 1$, $m + 1 = p$)**:
     By part (1), $|p \cdot [X^p](Z - X)|_p = |\iota_p(p)|_p \cdot |[X^p]Z|_p = |[X^p]g|_p < 1$ (since $p \ge 2$). By Proposition D(3), this implies $\chi_K(p) \neq 1$, contradicting $\chi_K(p) = 1$.
   - **Nonsplit case ($\chi_K(p) \neq 1$, $a\bar{a} = p^e = m + 1$, $p$ odd, $e = s$)**:
     We verify the hypotheses of Lemma **E1** (`CMLattice.exists_unit_coeff_degree_le`) with $q := p^e = m + 1$:
     - $Z(0) = 0$, $[X^1]Z = 1$, and $\forall f \in C.\mathrm{phiSeriesRing},\; f(Z) \in \mathcal{O}_p[[X]]$ (Proposition C);
     - $a \in \mathcal{O}_K$ satisfies $a C.\Lambda \subseteq C.\Lambda$ with $a\bar{a} = p^e = q$, so multiplication by $a$ is an endomorphism isogeny of degree $q$ (`C.IsIsogeny C.1 a q`);
     - $q = p^e$ is odd because $p$ is odd;
     - $g \in \mathcal{O}_p[[X]]$ (Proposition D(1)) and $g(0) = T(\iota_p(a) Z(0)) = T(0) = 0$;
     - $Z(g(X)) = Z(T(\iota_p(a) Z(X))) = \iota_p(a) Z(X)$ (using $Z \circ T = \mathrm{id}$).

     By Lemma **E1**, there exists $n \le q = m + 1$ with $|[X^n]g|_p = 1$. However:
     - For $n = m + 1$: $|[X^{m+1}]g|_p < 1$ by assumption.
     - For $n < m + 1$: by Corollary `cZ` (Block D), $[X^n]g = [X^n](\operatorname{rescale}_{\iota_p(a)} T) = \iota_p(a)^n [X^n]T$.
       - If $n = 0$, $[X^0]g = T(0) = 0$.
       - If $n = 1$, $[X^1]g = \iota_p(a)[X^1]T = \iota_p(a)$, which has norm $|\iota_p(a)|_p < 1$.
       - If $2 \le n \le m$, then $n \not\equiv 1 \pmod m$, so $[X^n]T = 0$ by definition of $T = \operatorname{Proj}_{1 \bmod m}(\varphi)$, hence $[X^n]g = 0$.

     Thus $|[X^n]g|_p \neq 1$ for every $n \le m + 1$, contradicting Lemma **E1**.

   Therefore $|[X^{m+1}]g|_p = 1$, which implies $[X^{m+1}]Z \neq 0$ and $|[X^{m+1}]Z|_p = |\iota_p(a)|_p^{-1}$.

3. **Construction and norm of $\varpi$**:
   Since $\mathbb{C}_p$ is algebraically closed (`IsAIC.exists_pow_eq`) and $m \ge 1$, choose $\varpi \in \mathbb{C}_p$ satisfying $\varpi^m = -([X^{m+1}]Z)^{-1}$. Then $[X^{m+1}]Z = -(\varpi^m)^{-1}$, and
   $$|\varpi^m|_p = |[X^{m+1}]Z|_p^{-1} = |\iota_p(a)|_p < 1, \qquad |\varpi^m|_p^2 = |\iota_p(a)|_p^2 = p^{-s} > 0,$$
   so in particular $\varpi \neq 0$. $\square$


---

## Block F — Integrality of the Intermediate Error Series

**Source**: `FormalParameter.lean`, Lines 59–66 and 193–201.  
**Status**: `MATHEMATICALLY_RECONSTRUCTED` (completely self-contained, including the direct proof of `exists_norm_eq_inv_pow_bounds`).

### Lemma F.0 (Arithmetic Valuation Bounds; `exists_norm_eq_inv_pow_bounds`, Lines 59–66)
Let $p$ be prime, $e \ge 1$, $Q := p^e - 1$ (so $p^e = Q + 1$), and let $x, t, \varepsilon, J, k \in \mathbb{N}$ satisfy $\varepsilon \le 1$ and
$$x + 1 + Q \cdot J = p \cdot t + \varepsilon + Q \cdot k.$$
Then with $a := v_p(x + 1) \in \mathbb{N}$:
1. $|x + 1|_p = p^{-a}$;
2. $a > 1 \implies p < x + 1$;
3. Either $a = 0$ or $k \equiv \varepsilon + J \pmod p$;
4. For every $n \in \mathbb{N}$ with $n \le p$, $n \cdot \max(0, a - e) \le k + t$.

*Proof (direct).*
1. Immediate from the definition of the $p$-adic valuation $a = v_p(x + 1)$ of the positive integer $x + 1$.
2. Since $p^a \mid (x + 1)$ and $x + 1 > 0$, we have $p^a \le x + 1$; if $a > 1$, then $p < p^a \le x + 1$.
3. If $a \neq 0$, then $p \mid (x + 1)$. Since $e \ge 1$, $Q = p^e - 1 \equiv -1 \pmod p$. Reducing $x + 1 + QJ = pt + \varepsilon + Qk$ modulo $p$ gives $-J \equiv \varepsilon - k \pmod p$, i.e., $k \equiv \varepsilon + J \pmod p$.
4. If $a \le e$, then $\max(0, a - e) = 0 \le k + t$. Assume $a > e$ and write $r := a - e \ge 1$. For any $p \ge 2$ and $r \ge 1$, induction on $r$ gives $p \cdot r \le p^r$ (base $r = 1$: $p = p$; step: $p(r+1) = pr + p \le p^r + p^r \le p^{r+1}$). Hence for $n \le p$,
   $$n \cdot r \le p \cdot r \le p^r = \frac{p^a}{p^e}.$$
   On the other hand, since $p^a \mid (x + 1)$ and $x + 1 > 0$,
   $$p^a \le x + 1 \le x + 1 + QJ = pt + \varepsilon + (p^e - 1)k = p^e k + pt + (\varepsilon - k).$$
   If $k \ge 1$, then $\varepsilon - k \le 1 - 1 = 0$, so $p^a \le p^e k + pt \le p^e(k + t)$ (as $p \le p^e$). If $k = 0$, then $p^a \le pt + \varepsilon \le pt + 1$; since $p \mid p^a$ and $p \ge 2$, $p^a$ cannot equal $pt + 1$, whence $p^a \le pt \le p^e t = p^e(k + t)$. Thus in all cases $p^e \cdot n r \le p^e p^r = p^a \le p^e(k + t)$, and cancelling $p^e > 0$ gives $nr \le k + t$. $\square$

### Proposition F (Integrality of the Intermediate Error Series $E_0$)
Define the intermediate error series
$$E_0(X) := (\varpi^m)^{-1} \Bigl( X - X^{m+1} - \varpi^{-1} Z(\varpi X) \Bigr) \in \mathbb{C}_p[[X]].$$
Then $E_0 \in \mathcal{O}_p[[X]]$, i.e., $|[X^n]E_0|_p \le 1$ for all $n \in \mathbb{N}$.

### Proof
We check $|[X^n]E_0|_p \le 1$ for every $n \in \mathbb{N}$:
- **$n = 0$**: $[X^0]X = 0$, $[X^0]X^{m+1} = 0$ (since $m + 1 \ge 2$), and $[X^0](\varpi^{-1} Z(\varpi X)) = \varpi^{-1} Z(0) = 0$. Hence $[X^0]E_0 = 0$.
- **$n = k + 1$ with $m \nmid k$**: Since $m \nmid k$, we have $k \neq 0$ (so $n \neq 1$) and $k \neq m$ (so $n \neq m + 1$). Moreover, by Proposition C(4), $[X^{k+1}]Z = 0$. Hence all three terms vanish at degree $n$, and $[X^n]E_0 = 0$.
- **$n = 1$ ($k = 0 = m \cdot 0$)**: $[X^1]X = 1$, $[X^1]X^{m+1} = 0$, and $[X^1](\varpi^{-1}Z(\varpi X)) = \varpi^{-1} \cdot \varpi \cdot [X^1]Z = 1$. Hence $[X^1]E_0 = (\varpi^m)^{-1}(1 - 0 - 1) = 0$.
- **$n = m + 1$ ($k = m = m \cdot 1$)**: $[X^{m+1}]X = 0$, $[X^{m+1}]X^{m+1} = 1$, and by Proposition E(3),
  $$[X^{m+1}]\bigl(\varpi^{-1}Z(\varpi X)\bigr) = \varpi^{-1}\varpi^{m+1}[X^{m+1}]Z = \varpi^m\bigl(-(\varpi^m)^{-1}\bigr) = -1.$$
  Hence $[X^{m+1}]E_0 = (\varpi^m)^{-1}(0 - 1 - (-1)) = 0$.
- **$n = m(j + 2) + 1$ ($j \in \mathbb{N}$)**: Here $n \ge 2m + 1 > m + 1 > 1$, so $[X^n]X = [X^n]X^{m+1} = 0$, and
  $$[X^n]E_0 = -(\varpi^m)^{-1} \varpi^{-1} \varpi^{m(j+2)+1} [X^n]Z = -\varpi^{m(j+1)} [X^n]Z.$$
  By Proposition D(2), $Z' \in \mathcal{O}_p[[X]]$, so $|n \cdot [X^n]Z|_p = |[X^{n-1}]Z'|_p \le 1$. Writing $b := v_p(n) = v_p(m(j+2) + 1)$, we have $|n|_p = p^{-b}$ and hence $|[X^n]Z|_p \le p^b$. Therefore
  $$|[X^n]E_0|_p = |\varpi^m|_p^{j+1} \cdot |[X^n]Z|_p \le |\varpi^m|_p^{j+1} \cdot p^b.$$
  Squaring both sides and using $|\varpi^m|_p^2 = p^{-s}$ (Proposition E(3)),
  $$|[X^n]E_0|_p^2 \le p^{-s(j+1) + 2b}.$$
  It therefore suffices to prove $2b \le s(j + 1)$.

  Apply Lemma F.0 with $x = m(j+2)$, $t = 0$, $\varepsilon = 1$, $J = 0$, $k = j + 2$, $Q = m$. We obtain:
  (i) $b = 0$ or $j + 2 \equiv 1 \pmod p$ (i.e., $p \mid (j + 1)$);
  (ii) for every $r \le p$, $r \cdot \max(0, b - e) \le j + 2$.

  If $b = 0$, then $2b = 0 \le s(j + 1)$ trivially. Assume now $b \ge 1$. Then (i) gives $p \mid (j + 1)$, and since $j + 1 \ge 1$, we have $j + 1 \ge p$. We verify $2b \le s(j + 1)$ in each of the three arithmetic cases from Block A:
  1. **Split case ($(e, s) = (1, 2)$, $p \ge 2$)**: We need $b \le j + 1$. Since $j + 1 \ge p \ge 2$, taking $r = 2 \le p$ in (ii) gives $2(b - 1) \le j + 2$, so $2b \le j + 4$. If $j + 1 \ge 3$ (i.e. $j \ge 2$), then $2b \le j + 4 \le 2j + 2 = 2(j + 1)$. If $j + 1 = 2$ (i.e. $j = 1$), then $2(b - 1) \le 3 \implies b - 1 \le 1 \implies b \le 2 = j + 1$.
  2. **Inert case ($(e, s) = (2, 2)$, $p \ge 3$ odd)**: We need $b \le j + 1$. Since $j + 1 \ge p \ge 3$: if $b \le 2$, then $b \le 2 < 3 \le j + 1$. If $b \ge 3$, taking $r = 3 \le p$ in (ii) gives $3(b - 2) \le j + 2$, so $3b \le j + 8$. If $j \ge 3$, then $3b \le j + 8 \le 3j + 3 = 3(j + 1)$. If $j = 2$ ($j + 1 = 3$), then $3(b - 2) \le 4 \implies b - 2 \le 1 \implies b \le 3 = j + 1$.
  3. **Ramified case ($(e, s) = (1, 1)$, $p = d \equiv 7 \pmod 8$, hence $p \ge 7$)**: We need $2b \le j + 1$. Since $j + 1 \ge p \ge 7$ (so $j \ge 6$), taking $r = 4 \le 7 \le p$ in (ii) gives $4(b - 1) \le j + 2$, hence $4b \le j + 6 \le 2j + 2 = 2(j + 1)$ (as $j \ge 6 \ge 4$), so $2b \le j + 1$.

Thus $2b \le s(j + 1)$ in all cases, whence $|[X^n]E_0|_p \le 1$ for all $n \in \mathbb{N}$ and $E_0 \in \mathcal{O}_p[[X]]$. $\square$

---

## Block G — Construction of the Final Integral Parameter $S$ and Assembly

**Source**: `FormalParameter.lean`, Lines 202–211.  
**Status**: `RECONSTRUCTED_WITH_SOURCE_LEMMAS` (uses Lemma **B4/C1** `IsSeriesGenerator.of_mem` and `.exists_subst_inverse` applied to $\mathcal{O}_p[[X]]$).

### Proposition G (Final Normalized Formal Parameter)
Set $\pi := \varpi^m \in \mathcal{O}_p$ (valid since $|\varpi^m|_p = |\iota_p(a)|_p < 1$ by Proposition E(3)). Then there exist integral formal power series $S, E_{\mathrm{final}} \in \mathcal{O}_p[[X]]$ such that:
1. $e \neq 0$;
2. $|\varpi|_p = p^{-\operatorname{nonsplitWeight}(d, p)}$;
3. $p^{-1} \le |\pi|_p < 1$;
4. $(\mathrm{seriesToCp}(S))(0) = 0$;
5. $S - S^{p^e} = X + \pi \cdot E_{\mathrm{final}}$ in $\mathcal{O}_p[[X]]$;
6. $T \in C.\mathrm{phiSeriesRing}$ and $T(\varpi X) = \varpi \cdot \mathrm{seriesToCp}(S)(X)$.

### Proof
1. **The rescaled inverse $U(X) := \varpi^{-1} Z(\varpi X)$ generates $\mathcal{O}_p[[X]]$**:
   By definition of $E_0$ in Proposition F,
   $$U(X) := \varpi^{-1} Z(\varpi X) = X - X^{m+1} - \pi \cdot E_0(X).$$
   Since $X, X^{m+1}, E_0 \in \mathcal{O}_p[[X]]$ and $|\pi|_p < 1 \le 1$, we have $U \in \mathcal{O}_p[[X]]$. Furthermore, $U(0) = \varpi^{-1} Z(0) = 0$ and $[X^1]U = \varpi^{-1} \cdot \varpi \cdot [X^1]Z = 1$. By `IsSeriesGenerator.of_mem` (Lemma **B4**) applied to the generator $X$ of $\mathcal{O}_p[[X]]$, $U$ is a series generator of $\mathcal{O}_p[[X]]$.
2. **Inversion of $U$**:
   By `IsSeriesGenerator.exists_subst_inverse` (Lemma **C1**), there exists $S_{\mathbb{C}_p} \in \mathbb{C}_p[[X]]$ such that:
   - $S_{\mathbb{C}_p}(0) = 0$;
   - $U(S_{\mathbb{C}_p}(X)) = X$, i.e., $\varpi^{-1} Z(\varpi S_{\mathbb{C}_p}(X)) = X$, or equivalently $Z(\varpi S_{\mathbb{C}_p}(X)) = \varpi X$;
   - for every $f \in \mathbb{C}_p[[X]]$, $f \in \mathcal{O}_p[[X]] \iff f(S_{\mathbb{C}_p}(X)) \in \mathcal{O}_p[[X]]$.

   Applying the third property to $f = X \in \mathcal{O}_p[[X]]$ and $f = E_0 \in \mathcal{O}_p[[X]]$ yields unique integral series $S, E_{\mathrm{final}} \in \mathcal{O}_p[[X]]$ satisfying
   $$\mathrm{seriesToCp}(S) = S_{\mathbb{C}_p}, \qquad \mathrm{seriesToCp}(E_{\mathrm{final}}) = E_0(S_{\mathbb{C}_p}(X)).$$
3. **Verification of conclusions (1)–(6)**:
   - **(1)**: $e \neq 0$ holds by Proposition A(6).
   - **(2)**: Both $|\varpi|_p$ and $p^{-\operatorname{nonsplitWeight}(d,p)}$ are nonnegative real numbers. Raising both to the positive integer power $2m = 2(p^e - 1)$ gives
     $$|\varpi|_p^{2m} = \bigl(|\varpi^m|_p\bigr)^2 = p^{-s}, \qquad \bigl(p^{-\operatorname{nonsplitWeight}(d,p)}\bigr)^{2m} = p^{-2m \cdot \frac{s}{2m}} = p^{-s}$$
     by Propositions E(3) and A(4). Hence $|\varpi|_p = p^{-\operatorname{nonsplitWeight}(d,p)}$.
   - **(3)**: $|\pi|_p = |\varpi^m|_p = |\iota_p(a)|_p < 1$. Moreover, since $s \in \{1, 2\}$ and $p > 1$, $(p^{-1})^2 = p^{-2} \le p^{-s} = |\pi|_p^2$, so $p^{-1} \le |\pi|_p$.
   - **(4)**: $(\mathrm{seriesToCp}(S))(0) = S_{\mathbb{C}_p}(0) = 0$.
   - **(5)**: Substituting $X \mapsto S_{\mathbb{C}_p}(X)$ into $U(X) = X - X^{m+1} - \pi E_0(X)$ gives
     $$X = U(S_{\mathbb{C}_p}(X)) = S_{\mathbb{C}_p}(X) - S_{\mathbb{C}_p}(X)^{m+1} - \pi \cdot E_0(S_{\mathbb{C}_p}(X)).$$
     Since $m + 1 = p^e$ and $E_0(S_{\mathbb{C}_p}) = \mathrm{seriesToCp}(E_{\mathrm{final}})$, rearranging gives
     $$\mathrm{seriesToCp}(S) - \mathrm{seriesToCp}(S)^{p^e} = X + \pi \cdot \mathrm{seriesToCp}(E_{\mathrm{final}})$$
     in $\mathbb{C}_p[[X]]$. Because $\mathrm{seriesToCp} : \mathcal{O}_p[[X]] \hookrightarrow \mathbb{C}_p[[X]]$ is an injective ring homomorphism, $S - S^{p^e} = X + \pi \cdot E_{\mathrm{final}}$ in $\mathcal{O}_p[[X]]$.
   - **(6)**: $T \in C.\mathrm{phiSeriesRing}$ by Proposition B. From $Z(\varpi S_{\mathbb{C}_p}(X)) = \varpi X$, applying $T(\,\cdot\,)$ to both sides and using $T(Z(Y)) = Y$ (valid for $Y = \varpi S_{\mathbb{C}_p}(X)$ since $Y(0) = 0$) yields
     $$T(\varpi X) = T\bigl(Z(\varpi S_{\mathbb{C}_p}(X))\bigr) = \varpi \cdot S_{\mathbb{C}_p}(X) = \varpi \cdot \mathrm{seriesToCp}(S)(X). \qquad \square$$
