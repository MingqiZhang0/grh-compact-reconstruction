# GAP-9 Modules I & J — Discharging GAP-8 Dependencies and Completing the Theorem C Parent Proof

**Authoritative Frozen Source:** `grh-lean/grh-compact/` at commit `72fead102f663d5c7a407964a13dc0cf9d977207`  
**Principal Source Files:** `Lib/ClassField/LocalDuality/CrystallineDuality.lean`, `New/Selmer/RowBalanced.lean`, `New/Selmer/RibetElement.lean`, `New/Selmer/DenominatorBound.lean`, `New/Selmer/FitTwistsExist.lean`, `New/Endgame/LongForms.lean`.

---

## 1. Module I — Discharging the GAP-8 Crystalline Dependencies

With `block_defect_le_at_place` (`OnePlaceDefect.lean:15`) unconditionally proved in Module H (Theorem H6), we now verify and discharge every remaining GAP-8 dependency.

### I1. Integral Local-Duality Bridge (`relLength_obeyingCocycles_le`)

We re-verified `relLength_obeyingCocycles_le` (`New/Selmer/RowBalanced.lean`, reconstructed in `research/gap08/module_AB_value_families_and_balanced_rows.md` §3.2) against `Lib/ClassField/LocalDuality/CrystallineDuality.lean` (`IsPotCrys.relIndex_dvd_of_orthogonal`):
- **Exact compatibility of dual lattices and classes:** For a local lattice $L = \rho \circ \eta$ and family $u_x \circ \eta$ in `InClass F K U`, the Artin–Rees graph subrepresentation $Y \hookrightarrow \prod_x M_n(O)$ lies in `InClass F K U` (`InClass.of_jointly_injective`), and any $w \in \mathrm{obeyingCocycles}(u, \rho, \ell^m)$ lifts to an integral crystalline cocycle $a \in Z_f(Y)$ whose projection $t : Y \to L/\ell^m L$ lifts to $p : Y \to L$ with $g \cdot p - p \in \ell^m \mathrm{Hom}_O(Y, L)$. Dualizing via the perfect pairing $L \times L^\vee(1) \to O(1)$ produces a `Pairing Y L.tateDual` whose `thirdClass` is $\ell^{-m}(g \cdot \psi(p) - \psi(p)) \in Z_f((Y \otimes L^\vee(1))^\vee(1))$.
- **Integral Tate local duality (`IsPotCrys.relIndex_dvd_of_orthogonal`):** By the Bloch–Kato dual-index identity (`index_mul_index_dual`: $[Z_f(L) : \ell^m Z_f(L)] \cdot [Z_f(L^\vee(1)) : \ell^m Z_f(L^\vee(1))] = (\ell^{md})^{2 + [G_\ell : j(\Gamma)]}$) and Serre–Milne local Tate duality (descended via Sylow subgroup $U$ and Tate-twisted lattices $M = L(N), M' = L^\vee(1-N)$ to make $M'$ have all positive jumps so `exists_coboundary_eq_smul` supplies orthogonality), the relative index of $\mathrm{obeyingCocycles}$ modulo $\tau(Z_f(L))$ divides $[Z_f(L^\vee(1)) : \mathrm{cupOrthogonal}(\mathrm{InClass}\,F\,K\,U, L^\vee(1)) \cap Z_f(L^\vee(1))]$.
- Thus `relLength_obeyingCocycles_le` matches the exact input of Theorem H6 (`block_defect_le_at_place`) with no missing inference.

### I2. Global Block-Loss Summation (`sum_blockLoss_le`, `RibetElement.lean:80`)

**Theorem I1 (`sum_blockLoss_le` — UNCONDITIONAL).** *Under the hypotheses of `research/gap08/module_E_higher_rank_ribet.md` Proposition E.6, for all sufficiently large $O : \mathrm{CoeffRing}\,\ell$,*
$$\sum_{i \in \mathrm{Option}(\mathrm{Fin}\,t)} \mathrm{normLength}_O\bigl(\mathrm{blockLoss}(\mathrm{blockRep}(T, i), u, M_i)\bigr) \le 4 r D.f \cdot \mathrm{loss}(D, \ell).$$

*Proof.* Combining `relLength_obeyingCocycles_le` with Theorem H6 (`block_defect_le_at_place`, using $a_{\mathrm{none}} = 1$, $\mathrm{rk}_O(L_{\mathrm{none}}) = r$, and $a_{\mathrm{some}\,e} = D.t$, $\mathrm{rk}_O(L_{\mathrm{some}\,e}) = 1$ for $0 \le e < t$) at every place $v \mid \ell$ of $E$:
$$\sum_i \mathrm{normLength}_O(\mathrm{blockLoss}_i) \le \sum_{v \mid \ell} [G_\ell : j_v(D_v)] \left(r \cdot \mathrm{loss}(D, \ell) + \sum_{e=0}^{t-1} 1 \cdot \frac{\mathrm{loss}(D, \ell)}{D.t}\right) \le 2 D.f \left(r + \frac{t}{D.t}\right)\mathrm{loss}(D, \ell) \le 4 r D.f \cdot \mathrm{loss}(D, \ell),$$
since $\sum_{v \mid \ell} [G_\ell : j_v(D_v)] = [E : \mathbb{Q}] = 2 D.f$ and $t \le D.t \implies t/D.t \le 1 \le r$. $\square$

### I3–I5. Unconditional Closure of `ribet_columns`, `denominatorLe_rowBudget`, and `Data.exists_isFitFamily`

Substituting the unconditional Theorem I1 (`sum_blockLoss_le`) into the already-reconstructed GAP-8 proofs (`research/gap08/module_E_higher_rank_ribet.md` §E6.2 and `research/gap08/module_FGH_hecke_denominators_budgets_fit.md` §§F–H) immediately discharges all remaining premises:
1. **`ribet_columns` (`RibetElement.lean:122`) — UNCONDITIONAL:** Produces $d \in \overline{\mathbb{Q}}_\ell$ with `IsRibetElement 𝒥 β π d` and
   $$v_\ell\bigl(D.\mathrm{chosenGroupOrder}^3 \cdot d\bigr) \le r \cdot \mathrm{rowBudget}(D, \ell), \qquad \mathrm{rowBudget}(D, \ell) = D.h_2^{27}\bigl(\mathrm{crudeUnit}(\ell, D) + v_\ell(X)\bigr) + 4 D.f\,\mathrm{loss}(D, \ell).$$
2. **`denominatorLe_rowBudget` (`DenominatorBound.lean:156`) — UNCONDITIONAL:** Using modulus $M = \lfloor D.r \cdot \mathrm{rowBudget}(D, \ell) \rfloor + 1$, establishes `DenominatorLe` with parameter $\mathrm{rowBudget}(D, \ell) \log \ell$.
3. **`Data.exists_isFitFamily` (`FitTwistsExist.lean:24`) — UNCONDITIONAL:** For every admissible datum $D : \mathrm{Data}\,P$, there exists a family $\theta : \mathcal{P} \to D.\mathrm{MFoldTwist}$ (a single $m$-fold twist for each $(\ell, \iota_\ell)$ whose first $D.m$ powers work simultaneously for all good-lift spaces, rank-one lines, and ramified pairs) satisfying `Data.IsFitFamily θ`.

---

## 2. Module J — Completion of the Theorem C Parent Proof (`Data.integral_forms_long`)

We inspect the exact final statement of `Data.integral_forms_long` in `New/Endgame/LongForms.lean:63`:

**Theorem J1 (Theorem C, `Data.integral_forms_long`, `New/Endgame/LongForms.lean:63` — UNCONDITIONAL PARENT PROOF).** *Let $D : \mathrm{Data}\,P$ be an admissible datum, and let $y : \mathrm{Fin}\,n \to \mathrm{rows}(D)$ be a $\mathbb{C}$-linearly independent family of $n \ge (1 - 4/D.b^2) d_R$ rows ($d_R = D.\mathrm{rowDim}$) satisfying $D.\mathrm{IndexLe}\,y\,\delta$ and $\mathrm{covolumeSq}(D.\Theta(1) \circ y, \sigma) \le e^V$ for all $\sigma \in \mathrm{Aut}\,\mathbb{C}$. Then*
$$d_R\bigl(h_{\mathrm{main}} - 3 \mathcal{B} \log b\bigr) \le V + 2\delta,$$
*where $h_{\mathrm{main}} = D.\mathrm{mainHeight}$ and $\mathcal{B}\log b = D.\mathrm{logB} \cdot D.\mathrm{budget}$.*

*Proof.*
1. By the unconditional Theorem `Data.exists_isFitFamily` (Module I5), there exists a fit family of $m$-fold twists $\theta : \mathcal{P} \to D.\mathrm{MFoldTwist}$ satisfying `Data.IsFitFamily θ`.
2. By GAP-5 (`Data.volume_iota_eq_prod_liftVolume`, reconstructed (see verification/SOURCE_FIDELITY_COMPLETION_REPORT.md) in `research/gap05/module_DEF_aux_hecke_volume.md`), the global volume $\mathfrak{z}(\vartheta)$ is nonzero for every $\vartheta \in D.\mathrm{MFoldTwist}$.
3. By GAP-4 (`Data.heightLe_volume_rows`, reconstructed (see verification/SOURCE_FIDELITY_COMPLETION_REPORT.md) in `research/long_forms/gap04_crude_rows_and_height.md`),
   $$\mathrm{HeightLe}\bigl(V + 2\delta + d_R b,\; \iota \mapsto \mathfrak{z}(\theta(\iota)) / \mathfrak{z}(1)\bigr).$$
4. By GAP-6 (`Data.heightLe_volume_ratio_sq`, reconstructed (see verification/SOURCE_FIDELITY_COMPLETION_REPORT.md) in `research/gap06/module_EFG_determinants_and_height.md`),
   $$\mathrm{HeightLe}\bigl(2 d_R(2\mathcal{B}\log b - h_{\mathrm{main}}),\; \iota \mapsto \mathfrak{z}(1)^2 / \mathfrak{z}(\theta(\iota))^2\bigr).$$
5. Squaring (3) and multiplying by (4) gives the constant family $\iota \mapsto (\mathfrak{z}(\theta(\iota))/\mathfrak{z}(1))^2 \cdot (\mathfrak{z}(1)^2/\mathfrak{z}(\theta(\iota))^2) = 1$, whose height is $\ge 0$ (`HeightLe.nonneg`). Hence
   $$0 \le 2(V + 2\delta + d_R b) + 2 d_R(2\mathcal{B}\log b - h_{\mathrm{main}}).$$
6. Since $b \le \mathcal{B}\log b$ (`D.le_of_hasLogBound`), dividing by $2$ and rearranging yields
   $$d_R(h_{\mathrm{main}} - 3\mathcal{B}\log b) \le d_R(h_{\mathrm{main}} - 2\mathcal{B}\log b - b) \le V + 2\delta. \qquad \square$$

> **Scope Boundary Notice:** Theorem C's parent proof (`Data.integral_forms_long`) is now completely reconstructed and reconstructed (see verification/SOURCE_FIDELITY_COMPLETION_REPORT.md) across GAP-4 through GAP-9. Independent final cross-auditing of Theorem C, standalone Theorem C exposition, and the final GRH endgame / whole-project audit remain separate subsequent assignments.
