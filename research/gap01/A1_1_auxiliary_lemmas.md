# GAP-1 (A1.1) — Auxiliary Lemmas Register

This register tracks every substantive auxiliary lemma invoked by the foundational proof of `CMLattice.exists_formal_parameter` (`FormalParameter.lean`, Lines 141–211).

---

## Lemma A1 — `chiK_cases` and `QuadField.chiK_two`
- **Lean declarations**: `chiK_cases`, `QuadField.chiK_two`
- **Source file and lines**: `src/Lib/General/NumberTheory/QuadFieldSplitting.lean`, Lines 69–71; `src/Lib/General/NumberTheory/QuadField.lean`
- **Exact mathematical statement**: For primes $p, d$ with $d \equiv 7 \pmod 8$, either ($p = d$ and $\chi_K(p) = 0$), or ($p \neq d$ and $\chi_K(p) \in \{1, -1\}$); moreover $\chi_K(2) = 1$.
- **Required hypotheses**: $p, d$ prime, $d \equiv 7 \pmod 8$.
- **Application in the parent proof**: Block A (Lines 146–149) — partitions primes into ramified, split, and inert cases and shows $p = 2$ is split.
- **Upstream formal proof availability**: `SOURCE_PROOF_PRESENT`.
- **Conventional proof reconstruction status**: Standard elementary number theory (Legendre symbol $\left(\frac{2}{d}\right) = (-1)^{(d^2-1)/8} = 1$ for $d \equiv 7 \pmod 8$).
- **Reason for deferral**: Standard background mathematics.
- **Priority for later reconstruction**: Priority 3 (Standard background).

---

## Lemma B1 — `CMLattice.exists_log_theta`
- **Lean declaration**: `CMLattice.exists_log_theta`
- **Source file and lines**: `src/Lib/CM/KroneckerLimit/LogTheta.lean`, Lines 144–178
- **Exact mathematical statement**: Let $C$ be a CM lattice for $K = \mathbb{Q}(\sqrt{-d})$ ($d \equiv 7 \pmod 8$ prime) and $p$ a prime with a $p$-adic place $\iota_p$. Then there exist $L \in \mathbb{C}_p[[X]]$ and $L_2 \in \mathbb{C}_p$ such that $L(0) = 0$, $[X^1]L = 0$, $\operatorname{taylorVia}_{\iota_p}(C.\theta) = \exp(-L)$, $L'' = L_2 + \operatorname{taylorVia}_{\iota_p}(C.\mathrm{translatedWp})$, $|\iota_p(i\sqrt{d}) L_2|_p \le 1$, and for every $(x_1, x_2) \in \operatorname{normPairClosure}(d) := \overline{\{(\iota_p(\alpha), \iota_p(\alpha\bar{\alpha})) : \alpha \in \mathcal{O}_K\}} \subseteq \mathbb{C}_p \times \mathbb{C}_p$:
  1. $\varphi(x_1 X) \in C.\mathrm{phiSeriesRing}$ (where $\varphi = \operatorname{taylorVia}_{\iota_p}(C.\mathrm{translatedWpDeriv})$),
  2. $\exp(x_2 L) \cdot \operatorname{taylorVia}_{\iota_p}(C.\theta)(x_1 X) \in C.\mathrm{phiSeriesRing}$,
  3. $\frac{d}{dX}(x_2 L - L(x_1 X)) \in C.\mathrm{phiSeriesRing}$.
- **Required hypotheses**: $d \equiv 7 \pmod 8$ prime, $C : \mathrm{CMLattice}\,d$, $p$ prime, `PadicPlace p`.
- **Application in the parent proof**:
  - Block B (Lines 152, 158–161): part (1) gives $\varphi(\zeta^i X) \in C.\mathrm{phiSeriesRing}$ for $i \in \mathbb{Z}$.
  - Block D (Line 172–173): part (1) applied to $(\iota_p(a), \iota_p(a\bar{a})) \in \operatorname{normPairClosure}(d)$ gives $\varphi(\iota_p(a) X) \in C.\mathrm{phiSeriesRing}$.
- **Upstream formal proof availability**: `SOURCE_PROOF_PRESENT`.
- **Conventional proof reconstruction status**: `EXACT_STATEMENT_RECOVERED` (proof deferred to Pass 2 / CM background).
- **Reason for deferral**: Relies on isogeny integrality (`rescale_translatedWpDeriv_mem`) and closure in $\mathbb{C}_p \times \mathbb{C}_p$.
- **Priority for later reconstruction**: Priority 2 (Technical support — part (1) is a direct topological closure of isogeny integrality).

---

## Lemma B2 — `mem_normPairClosure_of_pow_eq`
- **Lean declaration**: `mem_normPairClosure_of_pow_eq`
- **Source file and lines**: `src/Lib/CM/KroneckerLimit/LogTheta.lean`, Lines 115–130
- **Exact mathematical statement**: Let $\zeta \in \mathbb{C}_p$ satisfy $|\zeta|_p = 1$ and $\zeta^{\operatorname{primeNorm}(d, p)} = \zeta$. Then $(\zeta, \zeta^{p+1}) \in \operatorname{normPairClosure}(d)$.
- **Required hypotheses**: $d \equiv 7 \pmod 8$ prime, $p$ prime, `PadicPlace p`, $|\zeta|_p = 1$, $\zeta^{\operatorname{primeNorm}(d,p)} = \zeta$.
- **Application in the parent proof**: Block B (Lines 158–159) — shows $(\zeta^i, (\zeta^i)^{p+1}) \in \operatorname{normPairClosure}(d)$ for every $i \in \mathbb{Z}$, enabling Lemma B1 to give $\varphi(\zeta^i X) \in C.\mathrm{phiSeriesRing}$.
- **Upstream formal proof availability**: `SOURCE_PROOF_PRESENT`.
- **Conventional proof reconstruction status**: `RECONSTRUCTED_WITH_SOURCE_LEMMAS` (reconstructed in `formal_group_foundations.md`, Section 3.2; depends only on `QuadField.exists_map_eq_and_map_star_eq_pow`).
- **Priority for later reconstruction**: Priority 2 (short, clean Teichmüller-lift argument).

---

## Lemma B3 — `CMLattice.isSeriesGenerator_translatedWpDeriv`
- **Lean declaration**: `CMLattice.isSeriesGenerator_translatedWpDeriv`
- **Source file and lines**: `src/Lib/CM/LocalHeight/IntegralParameter.lean`, Lines 284–291
- **Exact mathematical statement**: $\varphi := \operatorname{taylorVia}_{\iota_p}(C.\mathrm{translatedWpDeriv})$ is a series generator of $C.\mathrm{phiSeriesRing}$: $\varphi(0) = 0$, $[X^1]\varphi = 1$, and $C.\mathrm{phiSeriesRing} = \{g(\varphi) : g \in \mathcal{O}_p[[X]]\}$.
- **Required hypotheses**: $C : \mathrm{CMLattice}\,d$, $p$ prime, `PadicPlace p`.
- **Application in the parent proof**: Block B (Lines 156, 160), Block D (Line 173).
- **Upstream formal proof availability**: `SOURCE_PROOF_PRESENT`.
- **Conventional proof reconstruction status**: `EXACT_STATEMENT_RECOVERED` (true essentially by definition of `phiSeriesRing` plus $\varphi(0)=0, [X^1]\varphi=1$).
- **Reason for deferral**: Definitional + low-order Taylor coefficients of `translatedWpDeriv`.
- **Priority for later reconstruction**: Priority 3 (Definitional / standard).

---

## Lemma B4 & C1 — `IsSeriesGenerator` Algebra (`of_mem`, `smul_mem`, `exists_subst_inverse`, `exists_mul_eq_one`, `rescale_mem`)
- **Lean declarations**: `IsSeriesGenerator.of_mem`, `IsSeriesGenerator.smul_mem`, `IsSeriesGenerator.exists_subst_inverse`, `IsSeriesGenerator.exists_mul_eq_one`, `IsSeriesGenerator.rescale_mem`
- **Source file and lines**: `src/Lib/CM/LocalHeight/IntegralParameter.lean`, Lines 222–278
- **Exact mathematical statement**: If $T \in \mathbb{C}_p[[X]]$ is a series generator of a subring $B \subseteq \mathbb{C}_p[[X]]$ (meaning $T(0) = 0$, $[X^1]T = 1$, and $B = \{g(T) : g \in \mathcal{O}_p[[X]]\}$), then:
  1. (`generator_mem`) $T \in B$;
  2. (`smul_mem`) if $|c|_p \le 1$ and $f \in B$, then $c \cdot f \in B$;
  3. (`of_mem`) if $f \in B$, $f(0) = 0$, and $[X^1]f = 1$, then $f$ is also a series generator of $B$;
  4. (`exists_subst_inverse`) there exists $Z \in \mathbb{C}_p[[X]]$ with $Z(0) = 0$, $T(Z) = X$, $Z(T) = X$, and $\forall f \in \mathbb{C}_p[[X]],\; f \in B \iff f(Z) \in \mathcal{O}_p[[X]]$;
  5. (`exists_mul_eq_one`) if $f \in B$ and $|f(0)|_p = 1$, then there exists $v \in B$ with $f \cdot v = 1$;
  6. (`rescale_mem`) if $T(aX) \in B$ and $f \in B$, then $f(aX) \in B$.
- **Required hypotheses**: `IsSeriesGenerator B T`.
- **Application in the parent proof**: Used throughout Blocks B, C, D, G.
- **Upstream formal proof availability**: `SOURCE_PROOF_PRESENT`.
- **Conventional proof reconstruction status**: `MATHEMATICALLY_RECONSTRUCTED` (complete self-contained proofs in `formal_group_foundations.md`, Section 3.1).
- **Priority for later reconstruction**: Priority 2 (very short, worth including in Pass 2 for self-containedness).


---

## Lemma D1 — `CMLattice.deriv_mem_phiSeriesRing`
- **Lean declaration**: `CMLattice.deriv_mem_phiSeriesRing`
- **Source file and lines**: `src/Lib/CM/LocalHeight/IntegralParameter.lean`, Lines 302–306
- **Exact mathematical statement**: If $f \in C.\mathrm{phiSeriesRing}$, then $\frac{d}{dX} f \in C.\mathrm{phiSeriesRing}$.
- **Required hypotheses**: $d \equiv 7 \pmod 8$ prime, $C : \mathrm{CMLattice}\,d$, $p$ prime, `PadicPlace p`, $f \in C.\mathrm{phiSeriesRing}$.
- **Application in the parent proof**: Block D (Line 174) — applied to $T \in C.\mathrm{phiSeriesRing}$ to show $T' \in C.\mathrm{phiSeriesRing}$, hence $T'(Z) \in \mathcal{O}_p[[X]]$ and $Z' = (T'(Z))^{-1} \in \mathcal{O}_p[[X]]$.
- **Upstream formal proof availability**: `SOURCE_PROOF_PRESENT`.
- **Conventional proof reconstruction status**: `EXACT_STATEMENT_RECOVERED` (the 4-line Lean proof uses the chain rule $(g(\varphi))' = g'(\varphi)\varphi'$ together with the Weierstrass differential equation expressing $\varphi' = \wp''$ as a polynomial in $\varphi, \wp$ over $\mathcal{O}_p$, where $\wp \in C.\mathrm{phiSeriesRing}$ by Hensel's lemma).
- **Reason for deferral**: First-pass parent-proof priority.
- **Priority for later reconstruction**: Priority 2 (Technical support — short proof).

---

## Lemma D2 — `CMLattice.one_le_norm_coeff_translatedWp_nonsplit`
- **Lean declaration**: `CMLattice.one_le_norm_coeff_translatedWp_nonsplit`
- **Source file and lines**: `src/Lib/CM/FormalGroup/FormalHeight.lean`, Lines 135–161
- **Exact mathematical statement**: Let $C : \mathrm{CMLattice}\,d$ ($d \equiv 7 \pmod 8$ prime) and $p$ a prime with a $p$-adic place $\iota_p$. If for every $f \in C.\mathrm{phiSeriesRing}$ one has $|[X^{p-1}] f'|_p < 1$, then:
  1. $1 \le |[X^{p-1}](\operatorname{taylorVia}_{\iota_p} C.\mathrm{translatedWp})|_p$, and
  2. $\chi_K(p) \neq 1$.
- **Required hypotheses**: $d \equiv 7 \pmod 8$ prime, $C : \mathrm{CMLattice}\,d$, $p$ prime, `PadicPlace p`, $\forall f \in C.\mathrm{phiSeriesRing},\; |[X^{p-1}]f'|_p < 1$.
- **Application in the parent proof**: Block D (Line 178) & Block E (Line 190) — eliminates the possibility $|[X^p]g|_p < 1$ in the split-prime case $\chi_K(p) = 1$.
- **Upstream formal proof availability**: `SOURCE_PROOF_PRESENT`.
- **Conventional proof reconstruction status**: `RECONSTRUCTED_WITH_SOURCE_LEMMAS` (complete conventional proof in `formal_group_foundations.md`, Section 2; relative to CM curve/theta foundations `taylorVia_curve_eq`, `norm_disc_eq_one`, `norm_a₁_le_one`, `deriv_mem_phiSeriesRing`, `exists_log_theta`).
- **Priority for later reconstruction**: Priority 1 (Essential mathematical mechanism — explains why split primes have height 1 / non-vanishing Hasse invariant).

---

## Lemma E1 — `CMLattice.exists_unit_coeff_degree_le`
- **Lean declaration**: `CMLattice.exists_unit_coeff_degree_le`
- **Source file and lines**: `src/Lib/CM/FormalGroup/FormalHeight.lean`, Lines 172–204
- **Exact mathematical statement**: Let $C : \mathrm{CMLattice}\,d$ ($d \equiv 7 \pmod 8$ prime) and $p$ a prime with a $p$-adic place $\iota_p$. Let $Z, g \in \mathbb{C}_p[[X]]$ and $a \in \mathbb{C}$, $q \in \mathbb{N}$ satisfy:
  1. $Z(0) = 0$ and $[X^1]Z = 1$;
  2. $\forall f \in C.\mathrm{phiSeriesRing},\; f(Z) \in \mathcal{O}_p[[X]]$;
  3. multiplication by $a$ is an endomorphism isogeny of $C$ of degree $q$ (`C.IsIsogeny C.1 a q`);
  4. $q$ is odd;
  5. $g \in \mathcal{O}_p[[X]]$ and $g(0) = 0$;
  6. $Z(g(X)) = \iota_p(a) Z(X)$.

  Then it is NOT the case that $|[X^n]g|_p \neq 1$ for all $n \le q$; i.e., there exists $n \le q$ such that $|[X^n]g|_p = 1$ (a $p$-adic unit coefficient in degree $\le q$).
- **Required hypotheses**: (1)–(6) above.
- **Application in the parent proof**: Block E (Lines 183–185) — in the nonsplit case ($q = p^e = m + 1$ odd), combined with $|[X^n]g|_p < 1$ for $n \le m$, forces $|[X^{m+1}]g|_p = 1$.
- **Upstream formal proof availability**: `SOURCE_PROOF_PRESENT`.
- **Conventional proof reconstruction status**: `RECONSTRUCTED_WITH_SOURCE_LEMMAS` (complete conventional proof in `formal_group_foundations.md`, Section 1; relative to CM theta-section integrality inputs `taylorVia_translatedWp_mem_phiSeriesRing`, `rescale_translatedWpDeriv_mem`, `exists_eq_theta_pow_mul_of_norm_le`, `norm_translate_le_naiveHeight_pow`, `taylorVia_curve_eq`).
- **Priority for later reconstruction**: Priority 1 (Essential mathematical mechanism — formal height upper bound at nonsplit primes).
