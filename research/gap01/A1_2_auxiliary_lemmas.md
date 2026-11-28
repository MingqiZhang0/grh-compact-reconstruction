# GAP-1 (A1.2) — Auxiliary Lemmas Register

This register tracks every substantive auxiliary lemma invoked by the nonsplit-prime three-term theta normal form in `CMLattice.exists_formal_parameter` (`FormalParameter.lean`, Lines 212–248) and its core helper `norm_coeff_le_of_deriv` (Lines 72–95).

Lemmas already registered in `research/gap01/A1_1_auxiliary_lemmas.md` are cross-referenced and their new A1.2 applications are recorded explicitly.

---

## Lemma C1 (A1.2 Core) — `exists_norm_eq_inv_pow_bounds`
- **Lean declaration**: `exists_norm_eq_inv_pow_bounds`
- **Source file and lines**: `src/New/Curve/FormalParameter.lean`, Lines 59–66
- **Exact mathematical statement**: Let $p$ be prime, $e, Q, x, t, \varepsilon, J, k \in \mathbb{N}$ with $p^e = Q + 1$, $e \neq 0$, $\varepsilon \le 1$, and $x + 1 + Q J = p t + \varepsilon + Q k$. Then there exists $a \in \mathbb{N}$ (namely $a = v_p(x + 1)$) such that:
  1. $|x + 1|_p = p^{-a}$;
  2. $1 < a \implies p < x + 1$;
  3. $a = 0 \lor k \equiv \varepsilon + J \pmod p$;
  4. $\forall n \le p,\; n(a - e) \le k + t$.
- **Application in A1.2**: Invoked twice inside `norm_coeff_le_of_deriv` (Lines 84 and 89) to bound $v_p(p + 1 + Q I)$ and $v_p(i + 1)$ in the Leibniz expansion of $(m(Z))' = n(Z) Z'$.
- **Conventional proof status**: `MATHEMATICALLY_RECONSTRUCTED` (already proved in full in A1.1, `normalized_formal_parameter.md`, Block F).

---

## Lemma C2 (A1.2 Core) — `norm_coeff_le_of_deriv`
- **Lean declaration**: `norm_coeff_le_of_deriv`
- **Source file and lines**: `src/New/Curve/FormalParameter.lean`, Lines 72–95
- **Exact mathematical statement**: Let $p \ge 13$ be prime, $e \in \{1, 2\}$, $p^e = Q + 1$, $\varpi \in \mathbb{C}_p^\times$ with $|\varpi^Q|_p^2 = p^{-e}$, and $m, n, Z \in \mathbb{C}_p[[X]]$ with $n', Z' \in \mathcal{O}_p[[X]]$, $[X^0]n = 0$, $Q \nmid j \implies [X^{j+1}]Z = 0$, $[X^{Q+1}]Z = -(\varpi^Q)^{-1}$, $\forall k \le 2,\; [X^k]m = 0$, and $m' = n Z'$. Then $\mu := (\varpi^{p+1}/p)^{-1} \operatorname{rescale}_\varpi(\operatorname{congruencePart}_Q(p+1, m))$ satisfies $|[X^{p+1}]\mu|_p \le 1$, $|[X^{p+p^e}]\mu|_p \le 1$, and $(\varpi^Q)^{-1}(\mu - ([X^{p+1}]\mu)X^{p+1} - ([X^{p+p^e}]\mu)X^{p+p^e}) \in \mathcal{O}_p[[X]]$.
- **Upstream formal proof availability**: `SOURCE_PROOF_PRESENT`.
- **Conventional proof status**: `MATHEMATICALLY_RECONSTRUCTED` (complete self-contained proof in `research/gap01/theta_normal_form.md`, Block C).

---

## Lemma B1 (Inherited, New Usage) — `CMLattice.exists_log_theta`
- **Lean declaration**: `CMLattice.exists_log_theta`
- **Source file and lines**: `src/Lib/CM/KroneckerLimit/LogTheta.lean`, Lines 144–178
- **New A1.2 applications**:
  - $L'' = L_2 + \operatorname{taylorVia}_{\iota_p}(C.\mathrm{translatedWp})$ and $|\iota_p(i\sqrt{d}) L_2|_p \le 1$ (Blocks B, E — determines $u_0 = [X^2]\psi$ in the ramified case $p = d$);
  - $\operatorname{taylorVia}_{\iota_p}(C.\theta) = \exp(-L)$ (Block G);
  - Part (2): for $(x_1, x_2) \in \operatorname{normPairClosure}(d)$, $\exp(x_2 L) \cdot \operatorname{taylorVia}_{\iota_p}(C.\theta)(x_1 X) \in C.\mathrm{phiSeriesRing}$ (Block G — applied to $(\zeta^{-i}, (\zeta^{-i})^{p+1})$ and composed with $\zeta^i$ to absorb the averaged $\exp$-factors into $C.\mathrm{phiSeriesRing}$).
- **Status**: `SOURCE_SUPPORTED_LEMMA` (exact statement verified against `LogTheta.lean`, L144–178).

---

## Lemma B2 (Inherited, New Usage) — `CMLattice.taylorVia_translatedWp_mem_phiSeriesRing`
- **Lean declaration**: `CMLattice.taylorVia_translatedWp_mem_phiSeriesRing`
- **Source file and lines**: `src/Lib/CM/LocalHeight/IntegralParameter.lean`, Lines 293–298
- **Exact mathematical statement**: $\operatorname{taylorVia}_{\iota_p}(C.\mathrm{translatedWp}) \in C.\mathrm{phiSeriesRing}$.
- **New A1.2 application**: Block B/D (Line 218) — shows $L_1''(Z) \in \mathcal{O}_p[[X]]$, hence $(L_1'(Z))' = L_1''(Z) Z' \in \mathcal{O}_p[[X]]$, supplying the derivative-integrality hypothesis `hn` of `norm_coeff_le_of_deriv`.
- **Status**: `SOURCE_SUPPORTED_LEMMA` (registered in A1.1).

---

## Lemma E2 (Inherited, New Usage) — `CMLattice.one_le_norm_coeff_translatedWp_nonsplit`
- **Lean declaration**: `CMLattice.one_le_norm_coeff_translatedWp_nonsplit`
- **Source file and lines**: `src/Lib/CM/FormalGroup/FormalHeight.lean`, Lines 135–161
- **New A1.2 application**: Block E (Line 245) — in the inert case ($e = 2$, so $p < m = p^2 - 1$), since $X^{m+1} \mid (Z - X)$, $[X^p](Z - X) = 0$, so `U` applies immediately and yields $1 \le |[X^{p-1}]\operatorname{taylorVia}_{\iota_p}(C.\mathrm{translatedWp})|_p$, forcing $|u_1|_p = 1$.
- **Status**: `RECONSTRUCTED_WITH_SOURCE_LEMMAS` (reconstructed in A1.1 Pass 2, `formal_group_foundations.md`, Section 2).

---

## Lemma G1 (New in A1.2) — `CMLattice.rescale_translate_eq_theta_pow_mul`
- **Lean declaration**: `CMLattice.rescale_translate_eq_theta_pow_mul`
- **Source file and lines**: `src/Lib/CM/LocalHeight/IsogenyIntegrality.lean`, Lines 140–145
- **Exact mathematical statement**: Let $0 \neq \delta \in \mathcal{O}_K$ satisfy `C.IsIsogeny C.1 (conj δ) N` (i.e. $\bar{\delta} C.\Lambda \subseteq C.\Lambda$ and $\delta\bar{\delta} = N \in \mathbb{N}_{>0}$) and $\delta y \in C.\Lambda$. Then there exists $u \in C.\mathrm{phiSeriesRing}$ such that
  $$\operatorname{rescale}_{\iota_p(\bar{\delta})}\!\bigl(\operatorname{taylorVia}_{\iota_p}(C.\mathrm{twistedTranslate}(1, y, C.\theta))\bigr) = \operatorname{taylorVia}_{\iota_p}(C.\theta)^N \cdot u.$$
- **Application in A1.2**: Block G (Lines 229–231) — applied with $\delta = n m \in \mathbb{N} \subseteq \mathcal{O}_K$ ($n$ coprime to $p$, $m = p^e - 1$, $N_{\mathrm{deg}} = (nm)^2$) and $n y \in C.\Lambda \implies (nm)y \in C.\Lambda$, yielding $\operatorname{rescale}_{nm}(\theta_y) = \theta^{(nm)^2} \cdot u$ with $u \in C.\mathrm{phiSeriesRing}$.
- **Upstream formal proof availability**: `SOURCE_PROOF_PRESENT`.
- **Conventional proof reconstruction status**: `SOURCE_SUPPORTED_LEMMA` (relies on `exists_eq_theta_pow_mul_of_norm_le` and Tate's trick `norm_translate_le_naiveHeight_pow`).
- **Priority for later reconstruction**: Priority 3 (CM local-height / theta-section background).
