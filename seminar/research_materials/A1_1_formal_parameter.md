# Seminar Research Material — GAP-1 (A1.1): The Normalized Formal Parameter

**Target**: Foundational part of `CMLattice.exists_formal_parameter` (`FormalParameter.lean`, Lines 132–211)  
**Purpose**: Conceptual mathematical exposition accompanying the reconstructed proof in `research/gap01/A1_1_parent_proof.md` and `research/gap01/formal_group_foundations.md`.

---

## 1. Why the Arithmetic Classification of $p$ Matters

For $K = \mathbb{Q}(\sqrt{-d})$ ($d \equiv 7 \pmod 8$ prime), the formal group of the CM elliptic curve at a prime $p$ behaves in three distinct ways governed by $\chi_K(p) \in \{+1, -1, 0\}$:
- **Split ($\chi_K(p) = +1$, $(e,s) = (1,2)$, $a = p$)**: The formal group has height $1$ (ordinary reduction), with endomorphism norm $|p|_p = p^{-1}$ and first nonlinear term at degree $p^1 = p$.
- **Inert ($\chi_K(p) = -1$, $(e,s) = (2,2)$, $a = p$)**: The formal group has height $2$ (supersingular reduction), with endomorphism $[p]$ of degree $p^2$, norm $|p|_p = p^{-1}$, and first unit coefficient at degree $p^2$.
- **Ramified ($\chi_K(p) = 0$, $p = d$, $(e,s) = (1,1)$, $a = i\sqrt{d}$)**: The CM endomorphism $a = i\sqrt{d}$ has degree $p$ and norm $|i\sqrt{d}|_p = p^{-1/2}$, so the uniformizer scale is $\pi = \varpi^{p-1}$ with $|\pi|_p = p^{-1/2}$ rather than $p^{-1}$.

The unified parameters $(e, s) \in \{(1,2), (2,2), (1,1)\}$ encode all three regimes in a single formula:
$$\operatorname{primeNorm}(d, p) = p^e, \qquad |\iota_p(a)|_p^2 = p^{-s}, \qquad \operatorname{nonsplitWeight}(d, p) = \frac{s}{2(p^e - 1)}, \qquad \chi_K(p) = 1 + s - 2e.$$

## 2. Why Roots-of-Unity Averaging Is Introduced

The initial formal coordinate $\varphi = \operatorname{taylorVia}_{\iota_p}(C.\mathrm{translatedWpDeriv})$ generates the integral series ring $\mathcal{O}_p[[\varphi]]$, but its Taylor expansion has arbitrary intermediate terms in degrees $2, 3, \dots, m$ ($m = p^e - 1$). Because the $m$-th roots of unity $\zeta^j \in \mathbb{C}_p^\times$ satisfy $(\zeta^j)^{p^e} = \zeta^j$, they lift via Teichmüller limits (`mem_normPairClosure_of_pow_eq`) into the closure of CM endomorphism pairs $\operatorname{normPairClosure}(d)$, so $\varphi(\zeta^j X) \in \mathcal{O}_p[[\varphi]]$. Averaging with the character $\zeta^{-j}$ produces
$$T(X) = \frac{1}{m}\sum_{j=0}^{m-1} \zeta^{-j}\varphi(\zeta^j X) = \sum_{n \equiv 1 \pmod m} ([X^n]\varphi) X^n,$$
which kills all degrees $n \not\equiv 1 \pmod m$ while remaining a generator of $\mathcal{O}_p[[\varphi]]$.

## 3. Why the Formal Generator Is Normalized

Keeping $T(0) = 0$ and $[X^1]T = 1$ ensures that $T$ generates the exact same ring $\mathcal{O}_p[[T]] = \mathcal{O}_p[[\varphi]]$ (`IsSeriesGenerator.of_mem`), so no integrality information is lost when switching from $\varphi$ to $T$.

## 4. Why a Compositional Inverse $Z$ Is Useful

The compositional inverse $Z$ of $T$ ($T(Z(X)) = X$, $Z(T(X)) = X$) converts membership in the geometric ring $C.\mathrm{phiSeriesRing} = \mathcal{O}_p[[T]]$ into plain coefficient integrality: $f \in C.\mathrm{phiSeriesRing} \iff f(Z) \in \mathcal{O}_p[[X]]$. Moreover, $Z$ inherits the roots-of-unity equivariance $Z(\zeta X) = \zeta Z(X)$, which forces $Z(X) = X + c_{m+1} X^{m+1} + c_{2m+1} X^{2m+1} + \cdots$ (every coefficient between degree $2$ and degree $m$ vanishes identically).

## 5. Why a Unit Coefficient Determines the Scaling Factor $\varpi$

Consider the integral endomorphism series $g(X) = T(\iota_p(a) Z(X)) \in \mathcal{O}_p[[X]]$, which conjugates $Z$ via $Z(g) = \iota_p(a) Z$. Because $Z \equiv X \pmod{X^{m+1}}$, the tangent Taylor identity (`coeff_subst_tangent`) isolates the leading nonlinear coefficient:
$$[X^{m+1}]g = \iota_p(a)\bigl(1 - \iota_p(a)^m\bigr)[X^{m+1}]Z \implies |[X^{m+1}]g|_p = |\iota_p(a)|_p |[X^{m+1}]Z|_p.$$
All lower coefficients of $g$ are non-units ($0$ for $n = 0$ and $2 \le n \le m$; $\iota_p(a)$ for $n = 1$). The formal-height theorems (`one_le_norm_coeff_translatedWp_nonsplit` for split primes; `exists_unit_coeff_degree_le` for nonsplit primes) forbid all coefficients of $g$ in degrees $\le m + 1$ from being non-units, forcing $|[X^{m+1}]g|_p = 1$, i.e.,
$$|[X^{m+1}]Z|_p = |\iota_p(a)|_p^{-1}.$$
Choosing $\varpi \in \mathbb{C}_p^\times$ with $\varpi^m = -([X^{m+1}]Z)^{-1}$ simultaneously normalizes the leading nonlinear term of $\varpi^{-1} Z(\varpi X)$ to $-X^{m+1}$ and pins $|\varpi|_p = |\iota_p(a)|_p^{1/m} = p^{-\operatorname{nonsplitWeight}(d,p)}$.

## 6. Why Derivative Integrality Controls the Remaining Coefficients

Because $C.\mathrm{phiSeriesRing}$ is closed under $\frac{d}{dX}$, $T'(Z)$ is an integral unit in $\mathcal{O}_p[[X]]$, so $Z' = (T'(Z))^{-1} \in \mathcal{O}_p[[X]]$. Hence $|[X^n]Z|_p \le |n|_p^{-1} = p^{v_p(n)}$. For the higher nonzero terms $n = m(j + 2) + 1$ ($j \ge 0$), the rescaled error coefficient is $-\varpi^{m(j+1)}[X^n]Z$, whose squared norm is bounded by $p^{-s(j+1) + 2v_p(n)}$. Because $p \mid n \implies p \mid (j + 1)$, the $p$-adic valuation $v_p(n)$ grows at most logarithmically in $j + 2$, whereas the decay exponent $s(j + 1)$ grows linearly, ensuring $2v_p(n) \le s(j + 1)$ for all $j \ge 0$. Thus
$$\varpi^{-1} Z(\varpi X) = X - X^{m+1} - \pi E_0(X) \qquad (\pi = \varpi^m, \; E_0 \in \mathcal{O}_p[[X]]).$$

## 7. Why the Final Relation Resembles an Artin–Schreier Equation (With Caveat)

Inverting the integral series $U(X) = \varpi^{-1} Z(\varpi X) = X - X^{p^e} - \pi E_0(X)$ yields an integral series $S \in \mathcal{O}_p[[X]]$ with $U(S) = X$, i.e.,
$$S - S^{p^e} = X + \pi E \qquad (E = E_0 \circ S \in \mathcal{O}_p[[X]]).$$
Reducing modulo $\pi$ gives $\overline{S} - \overline{S}^{p^e} = X$ in $(\mathcal{O}_p/\pi\mathcal{O}_p)[[X]]$, whose formal solution is the lacunary Frobenius series $\overline{S} = \sum_{l \ge 0} X^{p^{el}}$ (used in `eq_sum_pow_of_sub_pow_eq` in GAP-1 (A1.2)).

> **Important Mathematical Caveat**: Although $\overline{S} - \overline{S}^{p^e} = X$ has the algebraic shape of an Artin–Schreier equation after reduction modulo $\pi$, the construction itself lives entirely in the characteristic-zero formal power-series ring $\mathcal{O}_p[[X]] \subset \mathbb{C}_p[[X]]$ and does *not* pass through characteristic-$p$ Artin–Schreier field extensions.
