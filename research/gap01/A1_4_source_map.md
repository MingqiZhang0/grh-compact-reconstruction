# GAP-1 (A1.4) — Exact Source Map (`A1_4_source_map.md`)

**Baseline Commit**: `72fead102f663d5c7a407964a13dc0cf9d977207` (`grh-compact/` only)

---

## Part I — CM Tight Frames

| Declaration | Source File | Lines | Role in A1.4 |
|---|---|---|---|
| `finiteImage` | `src/Lib/Weil/Construction/ConjugateJetDefs.lean` | L17 | Finite adelic scaling $w \mapsto \alpha^{-1} w \in (\mathbb{A}_E^f)^I$ |
| `IsTightFrame` | `src/Lib/Weil/Construction/ConjugateJetDefs.lean` | L21–22 | Arithmetic tight frame definition: $\alpha^{-1} w_i \in \widehat{\mathcal{O}}_E$ and $\sum m_i \Phi_\sigma(w_i) \overline{\Phi_\tau(w_i)} = M \delta_{\sigma,\tau}$ |
| `IsTightFrame.repeat_vectors` | `src/Lib/Weil/Construction/ConjugateJetDefs.lean` | L24–25 | Unfolding multiplicities $m_i$ into a multiplicity-1 frame |
| `quadInt` | `src/Lib/CM/Sigma/CurveTheta.lean` | L79 | Image of $\mathcal{O}_K$ in $\mathbb{C}$ |
| `Parameters.relDifferentGen` | `src/New/Data/Different.lean` | L317 | $\Phi_{N_1}'(\zeta) \in \mathcal{O}_E$, generator of $\mathfrak{D}_{E/K}$ |
| `Parameters.relDifferent_spec` | `src/New/Data/Different.lean` | L299–313 | $\Phi_{N_1}'(\zeta) \mid N_1$, $(\Phi_{N_1}'(\zeta)) = \mathfrak{D}_{E/K}$, $\mathcal{O}_K[\zeta] = \mathcal{O}_E$ |
| `Parameters.c₀InE`, `c₀InE_mul_one_sub` | `src/New/Data/Different.lean` | L268, L288–289 | $c_0 = (1+\sqrt{-d})/2 \in \mathcal{O}_E$, $c_0(1-c_0) = (d+1)/4$ |
| `Parameters.dvd_norm_c₀` | `src/New/Data/Different.lean` | L47–50 | $p \mid N_1 \implies p \mid (d+1)/4$ |
| `Parameters.α` | `src/New/Data/WeilDataOfE.lean` | L200–202 | Finite idele: $\Phi_{N_1}'(\zeta)^{-1}$ at $w \mid c_0$, and $1$ elsewhere |
| `Parameters.inv_α_mem` | `src/New/Data/WeilDataOfE.lean` | L207 | $\alpha^{-1} \in \widehat{\mathcal{O}}_E$ |
| `Parameters.v_alpha_mul_relDifferentGen` | `src/New/Data/WeilDataOfE.lean` | L211–217 | $|\alpha \bar{\alpha} \Phi_{N_1}'(\zeta)|_w = 1$ for all finite places $w$ |
| `Parameters.valuation_map_relDifferentGen` | `src/New/Data/WeilDataOfE.lean` | L192–196 | $v_w(f(\Phi_{N_1}'(\zeta))) = v_w(\Phi_{N_1}'(\zeta))$ for injective $f : \mathcal{O}_E \to \mathcal{O}_E$ |
| `adeleExtension`, `norm_adeleExtension_le_one` | `src/Lib/ClassField/Places/UnramifiedCharacters.lean` | L79, L91–92 | Continuous extension of $\sigma : E \to \mathbb{C}_p$ to $\mathbb{A}_E^f \to \mathbb{C}_p$ |
| `weightEmbedding` | `src/Lib/ClassField/Places/UnramifiedCharacters.lean` | L109–110 | $x \mapsto \iota_p(\Phi_v(\bar{x})) : E \to \mathbb{C}_p$ |
| `Parameters.vacuumRoot`, `periodFactor` | `src/New/Curve/PeriodDefs.lean` | L13, L46–47 | $s_0 = \chi_{\mathrm{fin}}(\alpha)^{-1/f}$, $s_1 = s_0 / u_0$ |
| `CMLattice.chowla_selberg` | `src/Lib/CM/FormalGroup/FormalHeight.lean` | L82–84 | Source-supported: existence of $u_0 \in \mathbb{C}$ with $|\iota_p(u_0)|_p = 1$ for all $p, \iota_p$ |
| `WeilData.norm_map_chiFin` | `src/Lib/ClassField/HeckeCharacter/SplittingCharOnU1.lean` | L79–82 | Source-supported: $|\iota_p(\chi_{\mathrm{fin}}(x))|_p = \prod_v |\mathrm{adeleExtension}(\mathrm{weightEmbedding}\,\iota_p\,v)(x)|_p$ |
| `Parameters.coe_trace_eq_sum` | `src/New/Curve/TightFrameExists.lean` | L12–13 | $\operatorname{Tr}_{E/K}(z) = \sum_\tau \Phi_\tau(z)$ |
| `Parameters.herm_mem_quadInt` | `src/New/Curve/TightFrameExists.lean` | L15–23 | $\alpha^{-1} x, \alpha^{-1} y \in \widehat{\mathcal{O}}_E \implies \sum_\tau \Phi_\tau(x)\overline{\Phi_\tau(y)} \in \mathcal{O}_K$ |
| `Parameters.adeleExtension_alpha` | `src/New/Curve/TightFrameExists.lean` | L29–31 | Value of `adeleExtension` $\varphi$ on $\alpha$ |
| `Parameters.norm_iota_periodFactor` | `src/New/Curve/TightFrameExists.lean` | L36–43 | $|\iota_p(s_1)|_p = |\mathrm{adeleExtension}(\mathrm{weightEmbedding}\,\iota_p\,\tau)(\alpha)|_p^{-1}$ |
| `Parameters.norm_periodFactor_mul_conj_le_one` | `src/New/Curve/TightFrameExists.lean` | L45–48 | $\alpha^{-1} y \in \widehat{\mathcal{O}}_E \implies |\iota_p(s_1 \overline{\Phi_\tau(y)})|_p \le 1$ |
| `Parameters.norm_iota_periodFactor_eq_one` | `src/New/Curve/TightFrameExists.lean` | L52–55 | $p \nmid N_1 \implies |\iota_p(s_1)|_p = 1$ |
| `Parameters.isTightFrame_zeta_pow` | `src/New/Curve/TightFrameExists.lean` | L59–66 | Powers $\zeta^i$ ($0 \le i < N_1$), multiplicity $k$, form tight frame of length $k N_1$ |
| `Parameters.exists_cyclotomic_different_factor` | `src/New/Curve/TightFrameExists.lean` | L71–85 | For $\ell \mid N$: $N = \ell r$, $M \le N$, $\Phi_N'(\zeta)(\zeta^r - 1)M = N V$, $V \mid M$ |
| `Parameters.exists_isTightFrame` | `src/New/Curve/TightFrameExists.lean` | L90–148 | For $(d N_1)^6 (R+1) \le m$, tight frame of length $m$, mult $\ge R$, with $p$-adic unit vector |

---

## Part II — Null-Coupling Frames

| Declaration | Source File | Lines | Role in A1.4 |
|---|---|---|---|
| `IndexDvd` | `src/New/Core/ModuleIndex.lean` | L20 | Submodule index divisibility via square matrices of determinant dividing $z$ |
| `IndexDvd.of_det_dvd` | `src/New/Core/ModuleIndex.lean` | L68–73 | Over a valuation domain $O$, $\det A \mid z$ and $\operatorname{im}(A) \subseteq N \implies \mathrm{IndexDvd}(\top, N, z)$ |
| `isValuationPair_top` | `src/Lib/Adelic/Witt/FrameAction.lean` | L50–51 | Any valuation domain $(A, \top)$ satisfies `IsValuationPair` |
| `IsValuationPair.hermite` | `src/Lib/Adelic/Witt/FrameAction.lean` | L58–69 | Block-upper-triangular Hermite factorization $y = U_\iota D$ over valuation pairs |
| `couplingCount` | `src/New/Curve/LiveSum.lean` | L69–73 | $C(\sigma,\sigma',e) = \min(t_\sigma/p^e, r_{\sigma'}+t_{\sigma'}) + r_\sigma/p^e + \min(B_\sigma/p^e, B_{\sigma'})$ |
| `exists_null_coupling_frames` | `src/New/Curve/JetDivisibility.lean` | L24–53 | Principal Part II theorem: tilting matrices $M_{\sigma,h}$ killing Frobenius pairings with determinant bound |
| `norm_schurJet_le` (interface only) | `src/New/Curve/JetDivisibility.lean` | L65–71 | Downstream consumer of `exists_null_coupling_frames` (A1.5 scope) |
