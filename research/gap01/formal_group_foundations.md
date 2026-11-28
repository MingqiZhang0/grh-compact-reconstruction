# GAP-1 (A1.1) — Pass 2: Reconstructed Essential Auxiliary Proofs (`formal_group_foundations.md`)

**Primary Sources**:
- `grh-lean/grh-compact/src/Lib/CM/FormalGroup/FormalHeight.lean` (Lines 135–204)
- `grh-lean/grh-compact/src/Lib/CM/LocalHeight/IntegralParameter.lean` (Lines 222–278)
- `grh-lean/grh-compact/src/Lib/CM/KroneckerLimit/LogTheta.lean` (Lines 115–130)

Baseline commit: `72fead102f663d5c7a407964a13dc0cf9d977207`.

---

## 1. Unit-Coefficient Existence Theorem (`CMLattice.exists_unit_coeff_degree_le`)

**Source**: `src/Lib/CM/FormalGroup/FormalHeight.lean`, Lines 172–204.  
**Status**: `RECONSTRUCTED_WITH_SOURCE_LEMMAS` (reconstructed in full relative to the CM theta-section integrality inputs `taylorVia_translatedWp_mem_phiSeriesRing`, `rescale_translatedWpDeriv_mem`, `exists_eq_theta_pow_mul_of_norm_le`, `norm_translate_le_naiveHeight_pow`, and `taylorVia_curve_eq`).

### Statement
Let $d \equiv 7 \pmod 8$ be prime, $E : \mathrm{CMLattice}\,d$, $p$ a prime with a $p$-adic place $\iota_p$, and let $Z, g \in \mathbb{C}_p[[X]]$, $a \in \mathbb{C}$, $q \in \mathbb{N}$ satisfy:
1. $Z(0) = 0$ and $[X^1]Z = 1$;
2. $\forall f \in E.\mathrm{phiSeriesRing},\; f(Z) \in \mathcal{O}_p[[X]]$;
3. multiplication by $a$ is an endomorphism isogeny of $E$ of **odd** degree $q$ (`E.IsIsogeny E.1 a q`, `Odd q`);
4. $g \in \mathcal{O}_p[[X]]$ and $g(0) = 0$;
5. $Z(g(X)) = \iota_p(a) Z(X)$.

Then there exists $n \le q$ such that $|[X^n]g|_p = 1$.

### Proof
Let $k := \mathcal{O}_p / \mathfrak{m}_p$ be the residue field of $\mathbb{C}_p$, and for $F \in \mathcal{O}_p[[X]]$ write $\overline{F} \in k[[X]]$ for its coefficientwise reduction modulo $\mathfrak{m}_p$.

**Step 1 (Residue divisibility lemma).** *If $F \in \mathcal{O}_p[[X]]$ satisfies $|[X^j]F|_p = 1$, then $\overline{F} \mid X^j$ in $k[[X]]$.*  
*Proof.* Since $k[[X]]$ is a discrete valuation ring with uniformizer $X$, either $\overline{F} \mid X^j$ or $X^j \mid \overline{F}$. If $X^j \mid \overline{F}$, write $\overline{F} = X^j \overline{u}$ with $\overline{u} \in k[[X]]$; then $\overline{u}(0) = \overline{[X^j]F} \in k^\times$, so $\overline{u} \in k[[X]]^\times$ and hence $\overline{F} \mid X^j$ as well. $\square$

**Step 2 (Contradiction hypothesis).** Assume for contradiction that $|[X^n]g|_p \neq 1$ for all $n \le q$. Since $g \in \mathcal{O}_p[[X]]$, we have $|[X^n]g|_p < 1$ for all $n \le q$, so $\overline{g} \in X^{q+1} k[[X]]$, i.e.,
$$X^{q+1} \mid \overline{g} \quad \text{in } k[[X]].$$

**Step 3 (The coordinate $x = \xi(Z)$ and its valuation).** Set $\xi := \operatorname{taylorVia}_{\iota_p}(E.\mathrm{translatedWp})$ and $\varphi := \operatorname{taylorVia}_{\iota_p}(E.\mathrm{translatedWpDeriv})$. Since $\xi \in E.\mathrm{phiSeriesRing}$ (`taylorVia_translatedWp_mem_phiSeriesRing`), hypothesis (2) yields $x := \xi(Z) \in \mathcal{O}_p[[X]]$.
- Because $\xi(0) = 0$ and $[X^1]\xi = 0$, we have $x(0) = 0$ and $[X^1]x = 0$, so $X^2 \mid x$ in $\mathcal{O}_p[[X]]$ and hence **$X^2 \mid \overline{x}$ in $k[[X]]$**.
- Substituting $Z$ into the Weierstrass curve equation $\varphi^2 + \iota_p(a_1)\xi\varphi = \xi^3 + \xi$ (`taylorVia_curve_eq`) and extracting $[X^2]$: since $\varphi(Z) = X + O(X^2)$ and $\xi(Z) = O(X^2)$, we have $[X^2](\varphi(Z)^2) = 1$ while $[X^2](\xi(Z)\varphi(Z)) = [X^2](\xi(Z)^3) = 0$. Hence $[X^2]x = 1$, which has norm $1$, so Step 1 gives **$\overline{x} \mid X^2$ in $k[[X]]$**.

**Step 4 (Theta-section integrality and the polynomial $R$).**
- By `E.rescale_translatedWpDeriv_mem` applied to the degree-$q$ isogeny $a$, there exists $u \in E.\mathrm{phiSeriesRing}$ such that
  $$\operatorname{rescale}_{\iota_p(a)}(\operatorname{taylorVia}_{\iota_p} E.\theta) = (\operatorname{taylorVia}_{\iota_p} E.\theta)^q \cdot u.$$
  Set $v := u(Z) \in \mathcal{O}_p[[X]]$.
- Consider the even theta section $f(z) := E.\mathrm{monomialSection}(0, 1, 0)(az) = E.\sigma(az)^2 \in E.\mathrm{sections}(2q)$. By `norm_monomialSection_le` and Tate's trick (`norm_translate_le_naiveHeight_pow`), $|\iota_p(f(z))|_p \le E.\mathrm{naiveHeight}(z)^{2q}$ for all $z \in \mathbb{C}$.
- By `E.exists_eq_theta_pow_mul_of_norm_le` (`IsogenyIntegrality.lean`, Line 85) applied to this even section of even degree $2q$, there exists a polynomial $Q \in \mathbb{C}[X]$ such that:
  1. $R := Q^{\iota_p} \in \mathcal{O}_p[X] \subset \mathcal{O}_p[[X]]$ (every coefficient of $\iota_p(Q)$ has norm $\le 1$);
  2. $\operatorname{taylorVia}_{\iota_p}(f) = (\operatorname{taylorVia}_{\iota_p} E.\theta)^{2q} \cdot R(\xi)$;
  3. $f(E.t) = Q_q \cdot E.\sigma(E.t)^{2q}$, where $Q_q = [X^q]Q$.
- **Unit top coefficient ($Q_q^2 = 1$)**: Evaluating the quasi-periodicity of $E.\theta(az)$ and $E.\theta(z)^q$ at the $2$-torsion point $E.t$ (using $2E.t \in E.\Lambda$, $E.\theta(-E.t) = 0$, and the **oddness of $q$**, $(-1)^q = -1$) gives $f(E.t)^2 = (E.\sigma(E.t)^{2q})^2$, whence $Q_q^2 = 1$ (since $E.\sigma(E.t) \neq 0$). Taking $\iota_p$ and norms gives $|[X^q]R|_p = |\iota_p(Q_q)|_p = \sqrt{|\iota_p(Q_q^2)|_p} = 1$. By Step 1, **$\overline{R} \mid X^q$ in $k[[X]]$**.

**Step 5 (Residue-field divisibility contradiction).** Since $E.\mathrm{monomialSection}(0, 1, 0) = E.\theta^2 \cdot E.\mathrm{translatedWp}$, comparing the two expressions for $\operatorname{taylorVia}_{\iota_p}(f)$ and cancelling the unit $(\operatorname{taylorVia}_{\iota_p} E.\theta)^{2q}$ yields
$$u^2 \cdot \operatorname{rescale}_{\iota_p(a)}(\xi) = R(\xi) \quad \text{in } \mathbb{C}_p[[X]].$$
Substituting $X \mapsto Z(X)$ and using $\iota_p(a) Z(X) = Z(g(X))$ (hypothesis (5)), we have $(\operatorname{rescale}_{\iota_p(a)}\xi)(Z(X)) = \xi(Z(g(X))) = x(g(X))$, so
$$v^2 \cdot x(g(X)) = R(x(X)) \quad \text{in } \mathcal{O}_p[[X]].$$
Reducing modulo $\mathfrak{m}_p$ gives $\overline{x}(\overline{g}) \mid \overline{R}(\overline{x})$ in $k[[X]]$. Chaining the divisibilities from Steps 2–4:
- $X^{q+1} \mid \overline{g}$ and $X^2 \mid \overline{x}$ imply $X^{2q+2} \mid \overline{x}(\overline{g})$;
- $\overline{R} \mid X^q$ and $\overline{x} \mid X^2$ imply $\overline{R}(\overline{x}) \mid \overline{x}^q \mid X^{2q}$.

Combining these yields $X^{2q+2} \mid X^{2q}$ in $k[[X]]$, a contradiction. $\square$

---

## 2. Vanishing Hasse-Invariant Obstruction (`CMLattice.one_le_norm_coeff_translatedWp_nonsplit`)

**Source**: `src/Lib/CM/FormalGroup/FormalHeight.lean`, Lines 135–161.  
**Status**: `RECONSTRUCTED_WITH_SOURCE_LEMMAS` (reconstructed in full relative to `taylorVia_curve_eq`, `norm_disc_eq_one`, `norm_a₁_le_one`, `deriv_mem_phiSeriesRing`, `taylorVia_translatedWp_mem_phiSeriesRing`, and `exists_log_theta`).

### Statement
Let $d \equiv 7 \pmod 8$ be prime, $C : \mathrm{CMLattice}\,d$, and $p$ a prime with a $p$-adic place $\iota_p$. Suppose that for every $f \in C.\mathrm{phiSeriesRing}$, $|[X^{p-1}]f'|_p < 1$. Then:
1. $1 \le |[X^{p-1}]\xi|_p$ (where $\xi := \operatorname{taylorVia}_{\iota_p}(C.\mathrm{translatedWp})$), and
2. $\chi_K(p) \neq 1$.

### Proof
**Step 1 ($p$ is odd).** Suppose $p = 2$. Applying the hypothesis to $-\varphi \in C.\mathrm{phiSeriesRing}$ gives $|[X^1]\varphi'|_2 < 1$. From the differential equation $\varphi' = 1 + 3\xi^2 - \iota_p(a_1)\varphi$ (`IntegralParameter.lean`, Line 91) and $\xi = O(X^2)$, $\varphi = X + O(X^2)$, we have $[X^1]\varphi' = -\iota_p(a_1)$, so $|\iota_p(a_1)|_2 < 1$. Since $|\iota_p(a_1)|_2 \le 1$ (`norm_a₁_le_one`) and $|2|_2 < 1$,
$$|\iota_p(a_1)^4 - 64|_2 = |\iota_p(a_1)^3 \cdot \iota_p(a_1) + (-32) \cdot 2|_2 < 1,$$
contradicting `C.norm_disc_eq_one` ($|\iota_p(a_1)^4 - 64|_2 = 1$). Hence $p$ is odd; write $p = 2m + 1$ with $m \ge 1$.

**Step 2 (Proof of (1): $1 \le |[X^{p-1}]\xi|_p$).** Assume for contradiction that $|[X^{p-1}]\xi|_p < 1$. From $\varphi^2 + \iota_p(a_1)\xi\varphi = \xi^3 + \xi$, $\xi' = 2\varphi + \iota_p(a_1)\xi$, and $\varphi' = 1 + 3\xi^2 - \iota_p(a_1)\varphi$, we compute $\xi'^2 = 4\xi^3 + \iota_p(a_1)^2\xi^2 + 4\xi$ and $\xi'' = 6\xi^2 + \iota_p(a_1)^2\xi + 2$. Hence for every $n \in \mathbb{N}$,
$$(\xi^n\xi')' - (n + 1)\iota_p(a_1)^2 \xi^{n+1} - (4n + 2)\xi^n = (4n + 6)\xi^{n+2}.$$
We prove by two-step induction on $n \le m$ that $|[X^{p-1}](\xi^n)|_p < 1$:
- $n = 0$: $[X^{p-1}](1) = 0$ (since $p - 1 = 2m \ge 2$).
- $n = 1$: $|[X^{p-1}]\xi|_p < 1$ by assumption.
- $n + 2 \le m$: Since $p$ is odd and $0 < 2n + 3 \le 2(m - 2) + 3 = p - 2 < p$, we have $p \nmid (4n + 6)$, so $|4n + 6|_p = 1$. Since $\xi^n\xi' \in C.\mathrm{phiSeriesRing}$ (`taylorVia_translatedWp_mem_phiSeriesRing`, `deriv_mem_phiSeriesRing`), the hypothesis gives $|[X^{p-1}](\xi^n\xi')'|_p < 1$. Combining this with the induction hypothesis for $n$ and $n + 1$ and $|\iota_p(a_1)|_p \le 1$, the ultrametric inequality yields $|[X^{p-1}](\xi^{n+2})|_p < 1$.

However, evaluating the identity at $n = 0$ and $X = 0$ gives $\xi''(0) = 2$, so $[X^2]\xi = 1$ and $\xi = X^2 u$ with $u(0) = 1$. Thus $[X^{p-1}](\xi^m) = [X^{2m}](X^{2m} u^m) = u(0)^m = 1$, contradicting $|[X^{p-1}](\xi^m)|_p < 1$.

**Step 3 (Proof of (2): $\chi_K(p) \neq 1$).** Set $y := \iota_p(i\sqrt{d}) \in \mathcal{O}_p$ (so $y^2 = -d$). Assume for contradiction that $\chi_K(p) = 1$. By `C.exists_log_theta` applied to $(y, d) = (\iota_p(i\sqrt{d}), \iota_p(i\sqrt{d}\overline{i\sqrt{d}})) \in \operatorname{normPairClosure}(d)$, the series
$$f(X) := \frac{d}{dX}\bigl(d \cdot L(X) - L(y X)\bigr)$$
lies in $C.\mathrm{phiSeriesRing}$, where $L'' = L_2 + \xi$. Differentiating once more and using $d = -y^2$:
$$f'(X) = d L''(X) - y^2 L''(y X) = -y^2\bigl(L''(X) + L''(y X)\bigr).$$
Since $p - 1 \ge 2 > 0$, the constant $L_2$ does not contribute to $[X^{p-1}]f'$, giving
$$[X^{p-1}]f' = y^2\bigl(-1 - y^{p-1}\bigr)[X^{p-1}]\xi.$$
In the residue field $k = \mathcal{O}_p / \mathfrak{m}_p$ (of odd characteristic $p$): since $\chi_K(p) = 1$, $p \neq d$ so $\overline{y}^2 = -d \neq 0$, and by Euler's criterion $\overline{y}^{p-1} = (-d)^{(p-1)/2} = \chi_K(p) = 1$. Hence $\overline{y^2(-1 - y^{p-1})} = (-d)(-2) \neq 0$ in $k$, so $|y^2(-1 - y^{p-1})|_p = 1$. By Step 2, $|[X^{p-1}]f'|_p = |[X^{p-1}]\xi|_p \ge 1$, contradicting the hypothesis $|[X^{p-1}]f'|_p < 1$. $\square$

---

## 3. Short Priority 2 Supporting Lemmas

### 3.1 `IsSeriesGenerator` Algebra (`IntegralParameter.lean`, Lines 222–278)
**Status**: `MATHEMATICALLY_RECONSTRUCTED` (completely self-contained).

Let $B \subseteq \mathbb{C}_p[[X]]$ be a subring and $T \in \mathbb{C}_p[[X]]$ a series generator of $B$ ($T(0) = 0$, $[X^1]T = 1$, $B = \{g(T) : g \in \mathcal{O}_p[[X]]\}$).
1. **(`exists_subst_inverse`)**: Since $T(0) = 0$ and $[X^1]T = 1 \in \mathbb{C}_p^\times$, $T$ has a unique formal compositional inverse $Z \in \mathbb{C}_p[[X]]$ with $Z(0) = 0$, $T(Z) = X$, $Z(T) = X$. Then $f \in B \iff \exists g \in \mathcal{O}_p[[X]],\; f = g(T) \iff f(Z) \in \mathcal{O}_p[[X]]$ (substituting $Z$ into $f = g(T)$ gives $f(Z) = g$, and conversely substituting $T$ into $f(Z) = g$ gives $f = g(T)$).
2. **(`smul_mem`)**: If $|c|_p \le 1$ and $f \in B$, then $c \in \mathcal{O}_p$ and $f(Z) \in \mathcal{O}_p[[X]]$, so $(cf)(Z) = c \cdot f(Z) \in \mathcal{O}_p[[X]]$, hence $cf \in B$.
3. **(`of_mem`)**: If $f \in B$ has $f(0) = 0$ and $[X^1]f = 1$, then $f = u(T)$ for $u \in \mathcal{O}_p[[X]]$ with $u(0) = 0$ and $[X^1]u = 1 \in \mathcal{O}_p^\times$. Thus $u$ has a compositional inverse $u^{-1} \in \mathcal{O}_p[[X]]$, so substitution $g \mapsto g(u)$ is a bijection on $\mathcal{O}_p[[X]]$. Hence $\{g(f) : g \in \mathcal{O}_p[[X]]\} = \{g(u(T)) : g \in \mathcal{O}_p[[X]]\} = \{h(T) : h \in \mathcal{O}_p[[X]]\} = B$.
4. **(`exists_mul_eq_one`)**: If $f = g(T) \in B$ has $|f(0)|_p = 1$, then $|g(0)|_p = |f(0)|_p = 1$, so $g(0) \in \mathcal{O}_p^\times$, whence $g$ is a unit in $\mathcal{O}_p[[X]]$ with inverse $g^{-1} \in \mathcal{O}_p[[X]]$, and $v := g^{-1}(T) \in B$ satisfies $fv = 1$.
5. **(`rescale_mem`)**: If $T(aX) = u(T) \in B$ ($u \in \mathcal{O}_p[[X]]$, $u(0) = T(0) = 0$) and $f = g(T) \in B$, then $f(aX) = g(T(aX)) = g(u(T)) = (g \circ u)(T) \in B$ since $g \circ u \in \mathcal{O}_p[[X]]$. $\square$

### 3.2 Teichmüller Lift into `normPairClosure` (`mem_normPairClosure_of_pow_eq`, `LogTheta.lean`, Lines 115–130)
**Status**: `RECONSTRUCTED_WITH_SOURCE_LEMMAS` (uses `QuadField.exists_map_eq_and_map_star_eq_pow`, `LogTheta.lean`, L105–113).

**Statement**: If $\zeta \in \mathbb{C}_p$ satisfies $|\zeta|_p = 1$ and $\zeta^q = \zeta$ where $q := \operatorname{primeNorm}(d, p)$, then $(\zeta, \zeta^{p+1}) \in \operatorname{normPairClosure}(d)$.

**Proof**: Let $\varphi : \mathcal{O}_K \to k = \mathcal{O}_p / \mathfrak{m}_p$ be the composition $\mathcal{O}_K \xrightarrow{\iota_p} \mathcal{O}_p \to k$. Since $\overline{\zeta}^q = \overline{\zeta}$ in $k$, `QuadField.exists_map_eq_and_map_star_eq_pow` supplies $\alpha \in \mathcal{O}_K$ such that $\varphi(\alpha) = \overline{\zeta}$ and $\varphi(\bar{\alpha}) = \overline{\zeta}^p$.

Now observe the standard Teichmüller limit lemma: if $x, y \in \mathcal{O}_p$ satisfy $\overline{x} = \overline{y}$ and $|y|_p = 1$, then $x = y(1 + \delta)$ with $|\delta|_p < 1$; since $|q|_p < 1$ (as $q \in \{p, p^2\}$), $(1 + \delta)^{q^n} \to 1$ as $n \to \infty$ in $\mathbb{C}_p$. Applying this to $x = \iota_p(\alpha), y = \zeta$ and to $x = \iota_p(\bar{\alpha}), y = \zeta^p$, and using $\zeta^{q^n} = \zeta$ for all $n \ge 0$, we obtain
$$\iota_p(\alpha^{q^n}) = \iota_p(\alpha)^{q^n} \to \zeta, \qquad \iota_p(\alpha^{q^n} \overline{\alpha^{q^n}}) = \iota_p(\alpha)^{q^n} \iota_p(\bar{\alpha})^{q^n} \to \zeta \cdot \zeta^p = \zeta^{p+1}$$
as $n \to \infty$ in $\mathbb{C}_p$. Since $\alpha^{q^n} \in \mathcal{O}_K$, $(\zeta, \zeta^{p+1})$ lies in the closure $\operatorname{normPairClosure}(d)$. $\square$


## GAP-1 closure pass: the integral coordinate ring

Use the compact model's \(\xi=\operatorname{Taylor}_{\iota_p}(\mathrm{translatedWp})\) and \(\phi=\operatorname{Taylor}_{\iota_p}(\mathrm{translatedWpDeriv})\). The formula for \(\phi\) and the differential equation give \(\phi(0)=0,\ \phi'(0)=1\), while \(\xi(0)=0\). Write \(a_1\) for the embedded model coefficient, integral by the source's norm bound.

Substitution into \(\phi\) is injective since its linear coefficient is one, and formal reversion gives its inverse over the field. The integral parameter ring is defined to be its image on \(O[[U]]\). The model equation gives
\[
\xi^3+(1-a_1\phi)\xi-\phi^2=0.
\]
There is a unique \(F\in UO[[U]]\) with \(F^3+(1-a_1 U)F-U^2=0\): at each positive degree the unknown coefficient occurs with coefficient one and the remaining terms involve only previous coefficients. Over the field this same uniqueness shows \(\xi=F(\phi)\), proving the translated \(\wp\) belongs to the parameter ring. Finally \(\phi'=1+3\xi^2-a_1\phi\) lies in the ring, and for \(G\in O[[U]]\), \(G'(\phi)\phi'\) does as well. This proves stability under differentiation. These are the coordinate-ring assertions in IntegralParameter.lean, retaining the model coefficient bound as an input.

### Discriminant unit reduction in the compact model

For norm_disc_eq_one in IntegralParameter.lean, put \(V(C)=240G_4(\Lambda_C)/S_4(t-c_0t)-16\), where \(S_4\) is the translated reciprocal-power lattice sum sumInvPow and \(G_4\) its unshifted Eisenstein sum. The proof uses \(D\) with lattice homothetic to \((1+(c_0/-2)\mathcal O_K)\Lambda_C\), and the two identities
\[
V(D)=-B_C V(C),\qquad -(48+V(C)+B_C)V(D)=4096,\quad B_C=a_1(C)^4-64.
\]
Transport along this ideal class can be iterated and returns to a lattice homothetic to \(\Lambda_C\), while \(V\) need not be assumed invariant among arbitrary model choices on homothetic lattices. In the source, the comparison is applied to every pair of models related by this ideal, and the finite-order iteration extends the comparison to the identity ideal class. In particular one can choose a cycle starting and ending at the very same model \(C\), by taking the last model to be \(C\) when the class returns to the identity.

Here is the numerical argument along such a cycle. Write \(x=|\iota V(C)|,\ y=|\iota V(D)|,\ q=|\iota4096|\), all positive. Then \(|B_C|=y/x\) and \(q=y|48+V(C)+B_C|\), with the embedded norms understood. If \(y>1\) and \(x\le1\), then \(B_C\) dominates the sum and \(q=y^2/x>1\). If \(y>1\) and \(x\ge y\), then \(V(C)\) dominates and \(q=xy>1\). Thus \(y>1\) forces \(1<x<y\), impossible around the cycle. Once \(x,y\le1\), the inequality \(y>x\) again makes \(B_C\) dominate, giving \(q=y^2/x>y\). This last inequality alone is possible for \(y<q\), but it contradicts \(q\le1\) only with another bound. Instead use \(q=y^2/x\) to see \(y<q\) implies \(x=y^2/q<y<q\), and if \(x\ge y\) then the sum is at most one so \(y\ge q\). Consequently \(y<q\) forces \(x<y<q\), impossible around the cycle. Thus all \(y\ge q\), and \(y>x\) is impossible. Every adjacent pair has equal norms, proving \(|B_C|=1\), then \(|a_1|\le1\) by \(a_1^4=B_C+64\).

The source gets the algebraic identities from the two cosets \(\Lambda_C\) and \(\Lambda_C+c_0 t\) of the rescaled target lattice, using the half-period identities and the differentiated Weierstrass equation. The lattice-sum splitting itself is \(u^4 S_{4,D}(uy)=S_{4,C}(y)+S_{4,C}(y+c_0t)\) when the target lattice is \(u(\Lambda_C\cup(\Lambda_C+c_0t))\). The derivation from this splitting is given below.

The two algebraic identities above can be verified explicitly. The image of multiplication by \(c_0\) on \(\Lambda_C/2\Lambda_C\) has order two: the split ring \(\mathcal O_K/2\simeq\mathbb F_2\times\mathbb F_2\) acts on this rank-one ideal quotient, and \(c_0\) is a nontrivial idempotent. Its nonzero image on two-torsion is \(T=c_0t\). This gives the two cosets of the enlarged lattice. In the target, \(ut\) is a nonzero two-torsion point killed by \(c_0\). Hence it equals \(\bar c_0t_D\), the unique nonzero point in that kernel, modulo the target lattice. Therefore the shift for the target reciprocal-power sum is represented by \(u(t-T)\).

Let \(e=\wp(t)\) and write the other half-period values as \(e+r\) at \(t-T\) and \(e+r^{-1}\) at \(T\). Indeed the Weierstrass cubic in \(\xi=\wp-e\) has roots \(0,r,r^{-1}\) by its linear coefficient \(4\), and \(3e=-(r+r^{-1})\) by the vanishing sum of the unshifted roots. None of \(r,r^2-1\) is zero by nonsingularity. From \(S_4(z)=\wp(z)^2-g_2/12\) and \(60G_4=g_2=12e^2-4\), one gets
\[
 S_4(t)=1/3,\quad S_4(t-T)=(r^2-1)/3,\quad S_4(T)=(r^{-2}-1)/3,
 \quad 240G_4=\tfrac{16}{3}(r^2+r^{-2}-1).
\]
The coset decomposition gives \(u^4G_{4,D}=G_{4,C}+S_{4,C}(T)\) and the target shifted sum times \(u^4\) equals \(r^2/3\). Setting \(z=r^2\) gives
\[
 V(C)=16/[z(z-1)],\quad V(D)=-256(z-1)/z^2,\quad B_C=16(z-1)^2/z.
\]
These formulas yield \(V(D)=-B_C V(C)\) and \(48+V(C)+B_C=16z^2/(z-1)\). Together with the preceding cycle argument this proves the compact discriminant-unit input. The source nontriviality of \(c_0t\) and \(\bar c_0t\) is part of the compact CM model, and the half-period and reciprocal-power formulas here use that normalization.
