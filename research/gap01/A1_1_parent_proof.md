# GAP-1 (A1.1) — Reconstructed Parent Proof of `CMLattice.exists_formal_parameter` (Foundational Part)

**Status**: `PARENT_PROOF_RECONSTRUCTED_WITH_SOURCE_LEMMAS`  
**Source File**: `grh-lean/grh-compact/src/New/Curve/FormalParameter.lean`, Lines 132–135 (statement), Lines 141–211 (proof)  
**Baseline Commit**: `72fead102f663d5c7a407964a13dc0cf9d977207`

---

## 1. Mathematical Setup and Definitions

Let $d$ be a prime with $d \equiv 7 \pmod 8$, let $K = \mathbb{Q}(\sqrt{-d})$ with ring of integers $\mathcal{O}_K = \mathbb{Z}\bigl[\frac{1 + i\sqrt{d}}{2}\bigr] \subset \mathbb{C}$, and let $\chi_K : \mathbb{Z} \to \{-1, 0, 1\}$ be the quadratic Dirichlet character modulo $d$ (extended by $0$ on $d\mathbb{Z}$). Because $d \equiv 7 \pmod 8$, quadratic reciprocity gives $\chi_K(2) = 1$.

Let $C$ be a CM lattice for $K$ (`C : CMLattice d`), and let $p$ be any rational prime equipped with a $p$-adic place (`PadicPlace p`), i.e., a ring homomorphism $\iota_p : \mathbb{C} \to \mathbb{C}_p$ restricting to the canonical embedding $\mathbb{Q} \hookrightarrow \mathbb{C}_p$ (so $|\iota_p(p)|_p = p^{-1}$). Let
$$\mathcal{O}_p := \{z \in \mathbb{C}_p : |z|_p \le 1\} \qquad (\texttt{valRingCp p})$$
be the valuation ring of $\mathbb{C}_p$, and let $\mathrm{seriesToCp} : \mathcal{O}_p[[X]] \hookrightarrow \mathbb{C}_p[[X]]$ denote the canonical inclusion of formal power series.

Define the arithmetic functions (`QuadFieldSplitting.lean`, Lines 63–67):
$$\operatorname{primeNorm}(d, p) := \begin{cases} p^2 & \text{if } \chi_K(p) = -1, \\ p & \text{otherwise,} \end{cases} \qquad \operatorname{nonsplitWeight}(d, p) := \frac{1 + \chi_K(p)^2}{2\bigl(\operatorname{primeNorm}(d, p) - 1\bigr)}.$$

For $c \in \mathbb{C}_p$ and $f(X) = \sum_{n \ge 0} a_n X^n \in \mathbb{C}_p[[X]]$, write $(\operatorname{rescale}_c f)(X) := f(cX) = \sum_{n \ge 0} a_n c^n X^n$. For $m \ge 1$ and $r \in \mathbb{N}$, define the congruence-class projection
$$\operatorname{Proj}_{r \bmod m}(f)(X) := \sum_{\substack{n \ge 0 \\ n \equiv r \pmod m}} a_n X^n \qquad (\texttt{congruencePart m r f}).$$

A formal power series $F \in \mathbb{C}_p[[X]]$ is called a *series generator* of a subring $B \subseteq \mathbb{C}_p[[X]]$ (`IsSeriesGenerator B F`) if $F(0) = 0$, $[X^1]F = 1$, and $B = \{g(F) : g \in \mathcal{O}_p[[X]]\}$. Let $\varphi := \operatorname{taylorVia}_{\iota_p}(C.\mathrm{translatedWpDeriv}) \in \mathbb{C}_p[[X]]$, and define the subring
$$C.\mathrm{phiSeriesRing} := \mathcal{O}_p[[\varphi]] = \{g(\varphi) : g \in \mathcal{O}_p[[X]]\} \subseteq \mathbb{C}_p[[X]].$$
Finally, let $\operatorname{normPairClosure}(d) \subseteq \mathbb{C}_p \times \mathbb{C}_p$ be the topological closure of $\{(\iota_p(\alpha), \iota_p(\alpha\bar{\alpha})) : \alpha \in \mathcal{O}_K\}$.

---

## 2. Exact Statement of the Foundational Theorem

**Theorem (`CMLattice.exists_formal_parameter`, foundational conjunct; `FormalParameter.lean`, Lines 132–135).**
*For every rational prime $p$ (without any non-split hypothesis or lower bound on $p$), there exist a positive integer $e \in \mathbb{N}$, a scaling element $\varpi \in \mathbb{C}_p$, an element $\pi \in \mathcal{O}_p$, and integral formal power series $S, E \in \mathcal{O}_p[[X]]$ such that:*
1. *$e \neq 0$;*
2. *$|\varpi|_p = p^{-\operatorname{nonsplitWeight}(d, p)}$;*
3. *$p^{-1} \le |\pi|_p < 1$;*
4. *$(\mathrm{seriesToCp}(S))(0) = 0$;*
5. *$S - S^{p^e} = X + \pi \cdot E$ in $\mathcal{O}_p[[X]]$;*
6. *there exists $T \in C.\mathrm{phiSeriesRing}$ such that $T(\varpi X) = \varpi \cdot \mathrm{seriesToCp}(S)(X)$.*

---

## 3. Source-Supported Auxiliary Lemmas Used

The parent proof below is completely rigorous relative to the following explicitly stated source-supported auxiliary lemmas (all formally proved in `grh-compact/src/`):

- **Lemma S1 (`CMLattice.isSeriesGenerator_translatedWpDeriv`, `IntegralParameter.lean`, L290)**: $\varphi$ is a series generator of $C.\mathrm{phiSeriesRing}$.
- **Lemma S2 (`IsSeriesGenerator` algebra, `IntegralParameter.lean`, L253–278)**: If $F$ is a series generator of $B \subseteq \mathbb{C}_p[[X]]$, then: (a) $B$ is closed under scalar multiplication by $\mathcal{O}_p$; (b) any $f \in B$ with $f(0) = 0$ and $[X^1]f = 1$ is also a series generator of $B$; (c) there exists $Z \in \mathbb{C}_p[[X]]$ with $Z(0) = 0$, $F(Z) = X$, $Z(F) = X$, and $f \in B \iff f(Z) \in \mathcal{O}_p[[X]]$; (d) if $f \in B$ has $|f(0)|_p = 1$, there exists $v \in B$ with $f v = 1$; (e) if $F(cX) \in B$, then $f(cX) \in B$ for all $f \in B$.
- **Lemma S3 (`mem_normPairClosure_of_pow_eq`, `LogTheta.lean`, L115)**: If $\zeta \in \mathbb{C}_p$ satisfies $|\zeta|_p = 1$ and $\zeta^{\operatorname{primeNorm}(d,p)} = \zeta$, then $(\zeta, \zeta^{p+1}) \in \operatorname{normPairClosure}(d)$.
- **Lemma S4 (`CMLattice.exists_log_theta`, part 1, `LogTheta.lean`, L144)**: For every $(x_1, x_2) \in \operatorname{normPairClosure}(d)$, $\varphi(x_1 X) \in C.\mathrm{phiSeriesRing}$.
- **Lemma S5 (`CMLattice.deriv_mem_phiSeriesRing`, `IntegralParameter.lean`, L302)**: If $f \in C.\mathrm{phiSeriesRing}$, then $f' = \frac{d}{dX} f \in C.\mathrm{phiSeriesRing}$.
- **Lemma S6 (`CMLattice.one_le_norm_coeff_translatedWp_nonsplit`, `FormalHeight.lean`, L135)**: If $|[X^{p-1}]f'|_p < 1$ for every $f \in C.\mathrm{phiSeriesRing}$, then $1 \le |[X^{p-1}](\operatorname{taylorVia}_{\iota_p} C.\mathrm{translatedWp})|_p$ and $\chi_K(p) \neq 1$.
- **Lemma S7 (`CMLattice.exists_unit_coeff_degree_le`, `FormalHeight.lean`, L172)**: Let $Z, g \in \mathbb{C}_p[[X]]$, $a \in \mathbb{C}$, $q \in \mathbb{N}$ satisfy $Z(0) = 0$, $[X^1]Z = 1$, $\forall f \in C.\mathrm{phiSeriesRing},\; f(Z) \in \mathcal{O}_p[[X]]$, $a$ induces an endomorphism isogeny of $C$ of odd degree $q$, $g \in \mathcal{O}_p[[X]]$, $g(0) = 0$, and $Z(g) = \iota_p(a) Z$. Then there exists $n \le q$ with $|[X^n]g|_p = 1$.

---

## 4. Complete Conventional Proof (Blocks A–G)

### Step 1 (Block A, Lines 141–149): Arithmetic Classification of $p$
Define $a := i\sqrt{d}$ if $p = d$, and $a := p$ if $p \neq d$. Since $p$ and $d$ are primes, $\chi_K(p)$ takes one of three values:
- **Ramified ($p = d$, $\chi_K(p) = 0$)**: Set $(e, s) = (1, 1)$. Then $a = i\sqrt{d} \in \mathcal{O}_K$, $\operatorname{primeNorm}(d,p) = p = p^e$, $|\iota_p(a)|_p^2 = |-p|_p = p^{-1} = p^{-s}$, $\operatorname{nonsplitWeight}(d,p) = \frac{1}{2(p-1)} = \frac{s/2}{p^e - 1}$, $a\bar{a} = d = p^e$, and $p = d \equiv 7 \pmod 8$ is odd with $p \ge 7$.
- **Split ($p \neq d$, $\chi_K(p) = 1$)**: Set $(e, s) = (1, 2)$. Then $a = p \in \mathcal{O}_K$, $\operatorname{primeNorm}(d,p) = p = p^e$, $|\iota_p(a)|_p^2 = p^{-2} = p^{-s}$, and $\operatorname{nonsplitWeight}(d,p) = \frac{1}{p-1} = \frac{s/2}{p^e - 1}$. (This includes $p = 2$, since $\chi_K(2) = 1$.)
- **Inert ($p \neq d$, $\chi_K(p) = -1$)**: Set $(e, s) = (2, 2)$. Then $a = p \in \mathcal{O}_K$, $\operatorname{primeNorm}(d,p) = p^2 = p^e$, $|\iota_p(a)|_p^2 = p^{-2} = p^{-s}$, $\operatorname{nonsplitWeight}(d,p) = \frac{1}{p^2-1} = \frac{s/2}{p^e - 1}$, $a\bar{a} = p^2 = p^e$, and since $\chi_K(2) = 1 \neq -1$, $p$ is odd with $p \ge 3$.

In all three cases: $a \in \mathcal{O}_K$, $e \in \{1, 2\}$ (so $e \neq 0$), $s \in \{1, 2\}$, $\operatorname{primeNorm}(d,p) = p^e$, $|\iota_p(a)|_p^2 = p^{-s}$, $|\iota_p(a)|_p < 1$, $\operatorname{nonsplitWeight}(d,p) = \frac{s}{2(p^e - 1)}$, and $\chi_K(p) = 1 + s - 2e$.

### Step 2 (Block B, Lines 150–162): Roots-of-Unity Averaging and Generator $T$
Set $m := p^e - 1 \ge 1$ (so $p^e = m + 1$ and $p \le m + 1$). Since $\gcd(p, m) = 1$, $|m|_p = 1$. Since $\mathbb{C}_p$ is algebraically closed of characteristic $0$, choose a primitive $m$-th root of unity $\zeta \in \mathbb{C}_p$; then $|\zeta|_p = 1$.

For any $f \in \mathbb{C}_p[[X]]$ and $r \in \mathbb{N}$, comparing coefficients of $X^n$ via the geometric sum $\sum_{j=0}^{m-1} (\zeta^{n-r})^j = m \cdot \mathbf{1}_{n \equiv r \pmod m}$ yields
$$\operatorname{Proj}_{r \bmod m}(f)(X) = \frac{1}{m} \sum_{j=0}^{m-1} \zeta^{-rj} f(\zeta^j X).$$
Define
$$T(X) := \operatorname{Proj}_{1 \bmod m}(\varphi)(X) = \frac{1}{m} \sum_{j=0}^{m-1} \zeta^{-j} \varphi(\zeta^j X).$$
For every $j \in \mathbb{Z}$, $|\zeta^j|_p = 1$ and $(\zeta^j)^{\operatorname{primeNorm}(d,p)} = (\zeta^j)^{m+1} = \zeta^j$, so $(\zeta^j, (\zeta^j)^{p+1}) \in \operatorname{normPairClosure}(d)$ by Lemma S3, whence $\varphi(\zeta^j X) \in C.\mathrm{phiSeriesRing}$ by Lemma S4. Since $|m^{-1}|_p = |\zeta^{-j}|_p = 1$, Lemma S2(a) implies $T \in C.\mathrm{phiSeriesRing}$. Moreover, $[X^0]T = 0$ (either $m > 1$ so $0 \not\equiv 1 \pmod m$, or $m = 1$ and $[X^0]\varphi = 0$) and $[X^1]T = [X^1]\varphi = 1$. By Lemmas S1 and S2(b), $T$ is a series generator of $C.\mathrm{phiSeriesRing}$.

### Step 3 (Block C, Lines 163–171): Compositional Inverse $Z$ and Low-Order Vanishing
By Lemma S2(c) applied to the generator $T$ of $C.\mathrm{phiSeriesRing}$, there exists $Z \in \mathbb{C}_p[[X]]$ with $Z(0) = 0$, $T(Z(X)) = X$, $Z(T(X)) = X$, and $f \in C.\mathrm{phiSeriesRing} \iff f(Z) \in \mathcal{O}_p[[X]]$. Extracting $[X^1]$ from $T(Z) = X$ gives $[X^1]Z = 1$.

Because $T$ is supported on degrees $n \equiv 1 \pmod m$, we have $T(\zeta^i X) = \zeta^i T(X)$ for all $i \in \mathbb{N}$. Substituting $Z(X)$ for $X$ gives $T(\zeta^i Z(X)) = \zeta^i X$; applying $Z$ to both sides yields $Z(\zeta^i X) = \zeta^i Z(X)$. Taking $i = 1$ and extracting $[X^{n+1}]$ gives $\zeta(\zeta^n - 1)[X^{n+1}]Z = 0$. Since $\zeta$ has exact order $m$, we obtain
$$\forall n \in \mathbb{N}, \qquad m \nmid n \implies [X^{n+1}]Z = 0.$$
In particular, $[X^0](Z - X) = 0$, $[X^1](Z - X) = 0$, and for $2 \le k \le m$, $m \nmid (k - 1)$ so $[X^k](Z - X) = [X^k]Z = 0$. Hence $X^{m+1} \mid (Z - X)$ in $\mathbb{C}_p[[X]]$.

### Step 4 (Block D, Lines 119–123, 172–180): First-Order Substitution and Derivative Integrality
**Claim 4.1 (`coeff_subst_tangent`)**: *For any $k \le m + 1$ and any $f \in \mathbb{C}_p[[X]]$, $[X^k](f(Z)) = [X^k]f + ([X^1]f)[X^k](Z - X)$.*  
*Proof.* Write $Z = X + X^{m+1} W$ and induct on $k$ (for all $f$). The base $k = 0$ is $f(0) = f(0)$. For $k + 1 \le m + 1$, writing $f = f(0) + X\tilde{f}$ gives $f(Z) = f(0) + X\tilde{f}(Z) + X^{m+1}W\tilde{f}(Z)$. Since $k < m + 1$, $[X^k](Z - X) = 0$, so by the induction hypothesis $[X^{k+1}](X\tilde{f}(Z)) = [X^k](\tilde{f}(Z)) = [X^k]\tilde{f} = [X^{k+1}]f$. The term $X^{m+1}W\tilde{f}(Z)$ has $(k+1)$-th coefficient $0$ if $k + 1 < m + 1$, and $W(0)\tilde{f}(0) = [X^{m+1}](Z - X)[X^1]f$ if $k + 1 = m + 1$. $\square$

In particular, $[X^k](f(Z)) = [X^k]f$ for all $k < m + 1$.

Now set $g(X) := (\operatorname{rescale}_{\iota_p(a)} T)(Z(X)) = T(\iota_p(a) Z(X))$.
- **Integrality of $g$**: Since $a \in \mathcal{O}_K$, $(\iota_p(a), \iota_p(a\bar{a})) \in \operatorname{normPairClosure}(d)$, so $\varphi(\iota_p(a) X) \in C.\mathrm{phiSeriesRing}$ by Lemma S4. By Lemma S2(e), $\operatorname{rescale}_{\iota_p(a)} T \in C.\mathrm{phiSeriesRing}$, hence $g \in \mathcal{O}_p[[X]]$ by Step 3.
- **Integrality of $Z'$**: By Lemma S5, $T' \in C.\mathrm{phiSeriesRing}$, so $T'(Z) \in \mathcal{O}_p[[X]]$. Its constant term is $T'(Z(0)) = T'(0) = [X^1]T = 1$, which has norm $1$. By Lemma S2(d) (for $\mathcal{O}_p[[X]]$), $T'(Z)$ has a multiplicative inverse $v \in \mathcal{O}_p[[X]]$. Differentiating $T(Z) = X$ yields $T'(Z) Z' = 1$, so $Z' = v \in \mathcal{O}_p[[X]]$.
- **Split-prime obstruction**: If $|p[X^p](Z - X)|_p < 1$, then for any $f \in C.\mathrm{phiSeriesRing}$, setting $h := f(Z) \in \mathcal{O}_p[[X]]$ and applying Claim 4.1 at $k = p \le m + 1$ gives
  $$[X^{p-1}]f' = p[X^p]f = ([X^p]h)\cdot p + ([X^1]h)\cdot\bigl(-p[X^p](Z - X)\bigr).$$
  Since $|[X^p]h|_p, |[X^1]h|_p \le 1$ and $|p|_p, |-p[X^p](Z-X)|_p < 1$, the ultrametric inequality yields $|[X^{p-1}]f'|_p < 1$ for all $f \in C.\mathrm{phiSeriesRing}$, whence $\chi_K(p) \neq 1$ by Lemma S6.

### Step 5 (Block E, Lines 173, 181–192): Unit Coefficient and Scaling Factor $\varpi$
Applying Claim 4.1 at $k = m + 1 \ge 2$ to $T$ (with $T(Z) = X$) gives $0 = [X^{m+1}]T + [X^{m+1}]Z$, so $[X^{m+1}]T = -[X^{m+1}]Z$. Applying Claim 4.1 at $k = m + 1$ to $\operatorname{rescale}_{\iota_p(a)} T$ then gives
$$[X^{m+1}]g = \iota_p(a)^{m+1}[X^{m+1}]T + \iota_p(a)[X^{m+1}]Z = \iota_p(a)\bigl(1 - \iota_p(a)^m\bigr)[X^{m+1}]Z.$$
Since $|\iota_p(a)|_p < 1$ and $m \ge 1$, $|1 - \iota_p(a)^m|_p = 1$, so $|[X^{m+1}]g|_p = |\iota_p(a)|_p |[X^{m+1}]Z|_p$.

We claim $|[X^{m+1}]g|_p = 1$. Since $g \in \mathcal{O}_p[[X]]$, $|[X^{m+1}]g|_p \le 1$; suppose for contradiction $|[X^{m+1}]g|_p < 1$:
- If $\chi_K(p) = 1$ (split: $e = 1$, $a = p$, $m + 1 = p$), then $|p[X^p](Z - X)|_p = |[X^p]g|_p < 1$, contradicting the split-prime obstruction in Step 4.
- If $\chi_K(p) \neq 1$ (nonsplit: $a\bar{a} = p^e = m + 1$ odd), we apply Lemma S7 with $q = p^e = m + 1$ (verifying $Z(g) = Z(T(\iota_p(a)Z)) = \iota_p(a)Z$, $g \in \mathcal{O}_p[[X]]$, $g(0) = 0$) to obtain some $n \le m + 1$ with $|[X^n]g|_p = 1$. Yet for $n = m + 1$ we assumed $|[X^{m+1}]g|_p < 1$; for $n < m + 1$, Claim 4.1 gives $[X^n]g = \iota_p(a)^n[X^n]T$, which is $0$ for $n = 0$ and $2 \le n \le m$ (since $T$ is supported on $n \equiv 1 \pmod m$), and has norm $|\iota_p(a)|_p < 1$ for $n = 1$ — contradiction.

Hence $|[X^{m+1}]g|_p = 1$, so $[X^{m+1}]Z \neq 0$ and $|[X^{m+1}]Z|_p = |\iota_p(a)|_p^{-1}$. Since $\mathbb{C}_p$ is algebraically closed, choose $\varpi \in \mathbb{C}_p^\times$ such that $\varpi^m = -([X^{m+1}]Z)^{-1}$. Then
$$[X^{m+1}]Z = -(\varpi^m)^{-1}, \qquad |\varpi^m|_p = |\iota_p(a)|_p < 1, \qquad |\varpi^m|_p^2 = p^{-s}.$$

### Step 6 (Block F, Lines 59–66, 193–201): Integrality of the Intermediate Error Series
Define
$$E_0(X) := (\varpi^m)^{-1}\Bigl(X - X^{m+1} - \varpi^{-1}Z(\varpi X)\Bigr) \in \mathbb{C}_p[[X]].$$
We prove $|[X^n]E_0|_p \le 1$ for all $n \in \mathbb{N}$:
- For $n = 0$, $n = 1$, $n = m + 1$, and $n = k + 1$ with $m \nmid k$, direct evaluation using $Z(0) = 0$, $[X^1]Z = 1$, $[X^{m+1}]Z = -(\varpi^m)^{-1}$, and Step 3 ($m \nmid k \implies [X^{k+1}]Z = 0$) shows $[X^n]E_0 = 0$.
- For $n = m(j + 2) + 1$ ($j \in \mathbb{N}$), we have $n > m + 1 > 1$, so $[X^n]E_0 = -\varpi^{m(j+1)}[X^n]Z$. Let $b := v_p(n)$. Since $Z' \in \mathcal{O}_p[[X]]$ (Step 4), $|n[X^n]Z|_p \le 1$, so $|[X^n]Z|_p \le p^b$ and
  $$|[X^n]E_0|_p^2 \le \bigl(|\varpi^m|_p^2\bigr)^{j+1} p^{2b} = p^{-s(j+1) + 2b}.$$
  It suffices to show $2b \le s(j + 1)$. If $b = 0$, this is trivial. If $b \ge 1$, then:
  1. $p \mid n = (p^e - 1)(j + 2) + 1 \equiv -(j + 2) + 1 \pmod p$, so $p \mid (j + 1)$, hence $j + 1 \ge p$.
  2. For any $r \le p$, $r \cdot \max(0, b - e) \le j + 2$: if $b \le e$ this is trivial; if $b > e$, using $p(b - e) \le p^{b - e}$ gives
     $$p^e \cdot r(b - e) \le p^e \cdot p(b - e) \le p^b \le n = (p^e - 1)(j + 2) + 1 \le p^e(j + 2),$$
     and dividing by $p^e$ yields $r(b - e) \le j + 2$.
  Checking the three cases from Step 1:
  - **Split ($(e, s) = (1, 2)$, $p \ge 2$)**: $j + 1 \ge 2$; taking $r = 2 \le p$ gives $2(b - 1) \le j + 2$, whence $b \le j + 1$ (for $j = 1$, $2(b-1) \le 3 \implies b \le 2$; for $j \ge 2$, $2b \le j + 4 \le 2j + 2$).
  - **Inert ($(e, s) = (2, 2)$, $p \ge 3$)**: $j + 1 \ge 3$; if $b \le 2$ then $b < j + 1$, and if $b \ge 3$ taking $r = 3 \le p$ gives $3(b - 2) \le j + 2$, whence $b \le j + 1$ (for $j = 2$, $3(b-2) \le 4 \implies b \le 3$; for $j \ge 3$, $3b \le j + 8 \le 3j + 3$).
  - **Ramified ($(e, s) = (1, 1)$, $p = d \ge 7$)**: $j + 1 \ge 7$ (so $j \ge 6$); taking $r = 4 \le p$ gives $4(b - 1) \le j + 2 \implies 4b \le j + 6 \le 2(j + 1)$, hence $2b \le j + 1$.

Thus $E_0 \in \mathcal{O}_p[[X]]$.

### Step 7 (Block G, Lines 202–211): Final Integral Parameter $S$ and Assembly
Set $\pi := \varpi^m \in \mathcal{O}_p$. Then
$$U(X) := \varpi^{-1} Z(\varpi X) = X - X^{m+1} - \pi E_0(X) \in \mathcal{O}_p[[X]],$$
with $U(0) = 0$ and $[X^1]U = 1$. By Lemma S2(b), $U$ is a series generator of $\mathcal{O}_p[[X]]$. By Lemma S2(c), there exists $S_{\mathbb{C}_p} \in \mathbb{C}_p[[X]]$ with $S_{\mathbb{C}_p}(0) = 0$, $U(S_{\mathbb{C}_p}(X)) = X$, and $f \in \mathcal{O}_p[[X]] \iff f(S_{\mathbb{C}_p}) \in \mathcal{O}_p[[X]]$.

Applying the last equivalence to $f = X$ and $f = E_0$ yields unique integral series $S, E \in \mathcal{O}_p[[X]]$ such that $\mathrm{seriesToCp}(S) = S_{\mathbb{C}_p}$ and $\mathrm{seriesToCp}(E) = E_0(S_{\mathbb{C}_p})$. We verify all conclusions:
1. $e \neq 0$ (Step 1).
2. $|\varpi|_p^{2m} = |\varpi^m|_p^2 = p^{-s} = \bigl(p^{-s/(2m)}\bigr)^{2m} = \bigl(p^{-\operatorname{nonsplitWeight}(d,p)}\bigr)^{2m}$, so $|\varpi|_p = p^{-\operatorname{nonsplitWeight}(d,p)}$.
3. $|\pi|_p = |\varpi^m|_p < 1$, and $|\pi|_p^2 = p^{-s} \ge p^{-2} = (p^{-1})^2$ (since $s \le 2$), so $p^{-1} \le |\pi|_p < 1$.
4. $(\mathrm{seriesToCp}(S))(0) = S_{\mathbb{C}_p}(0) = 0$.
5. Substituting $S_{\mathbb{C}_p}$ into $U(X) = X - X^{m+1} - \pi E_0(X)$ gives $X = S_{\mathbb{C}_p} - S_{\mathbb{C}_p}^{p^e} - \pi E_0(S_{\mathbb{C}_p})$, i.e. $S - S^{p^e} = X + \pi E$ in $\mathcal{O}_p[[X]]$ (by injectivity of $\mathrm{seriesToCp}$).
6. $T \in C.\mathrm{phiSeriesRing}$ (Step 2), and from $U(S_{\mathbb{C}_p}) = X$ we have $Z(\varpi S_{\mathbb{C}_p}(X)) = \varpi X$; applying $T$ and using $T \circ Z = \mathrm{id}$ gives $T(\varpi X) = \varpi S_{\mathbb{C}_p}(X) = \varpi \cdot \mathrm{seriesToCp}(S)(X)$. $\square$

---

## 5. Summary of Unreconstructed Auxiliary Proofs (Pre-Pass 2)

At the completion of Pass 1, the following auxiliary lemmas are used as `SOURCE_SUPPORTED_LEMMA` (exact statements verified against upstream Lean; conventional proofs deferred to Pass 2 or CM background):
- **Priority 1 (Essential mechanisms — targeted for Pass 2)**:
  - Lemma S7 (`CMLattice.exists_unit_coeff_degree_le`, `FormalHeight.lean`, L172–204)
  - Lemma S6 (`CMLattice.one_le_norm_coeff_translatedWp_nonsplit`, `FormalHeight.lean`, L135–161)
- **Priority 2 (Short technical support — targeted for Pass 2)**:
  - Lemma S2 (`IsSeriesGenerator` algebra, `IntegralParameter.lean`, L253–278)
  - Lemma S3 (`mem_normPairClosure_of_pow_eq`, `LogTheta.lean`, L115–130)
  - Lemma S5 (`CMLattice.deriv_mem_phiSeriesRing`, `IntegralParameter.lean`, L302–306)
  - Lemma S4 (`CMLattice.exists_log_theta`, part 1, `LogTheta.lean`, L144–178)
- **Priority 3 (Definitional / standard)**:
  - Lemma S1 (`CMLattice.isSeriesGenerator_translatedWpDeriv`, `IntegralParameter.lean`, L290)
