# GAP-1 (A1.1) — Mathematical Correctness Audit (Parent Proof)

**Audited Document**: `research/gap01/A1_1_parent_proof.md` & `research/gap01/normalized_formal_parameter.md`  
**Authoritative Source**: `grh-lean/grh-compact/src/New/Curve/FormalParameter.lean`, Lines 59–66, 119–123, 132–135, 141–211  
**Audit Date**: 2026-11-27

---

## 1. Statement Fidelity
- **All hypotheses checked**: `PrimeSevenModEight d`, `C : CMLattice d`, `[Fact p.Prime]`, `[PadicPlace p]`. Crucially, the foundational conjunct holds for **all** primes $p$ (including $p = 2$, split primes, and primes $< 13$), matching Lines 132–135 verbatim. (Previously, `ch05_cm_theta_divisibility.tex` had conflated the non-split $p \ge 13$ restriction of the second conjunct with the entire theorem; A1.1 corrects this.)
- **Quantifier order**: $\exists e, \varpi, \pi \in \mathcal{O}_p, S, E \in \mathcal{O}_p[[X]]$ with $\exists T \in C.\mathrm{phiSeriesRing}$ inside the foundational conjunct — exact match.
- **Coefficient domains & embeddings**: Distinguished $\mathcal{O}_p[[X]]$ (`(valRingCp p)⟦X⟧`) from $\mathbb{C}_p[[X]]$ (`ℂ_[p]⟦X⟧`) and $\mathrm{seriesToCp} : \mathcal{O}_p[[X]] \hookrightarrow \mathbb{C}_p[[X]]$ throughout.
- **Valuation conventions**: $|\cdot|_p$ on $\mathbb{C}_p$ normalized by $|p|_p = p^{-1}$, $\mathcal{O}_p = \{z : |z|_p \le 1\}$, $|\varpi|_p = p^{-\operatorname{nonsplitWeight}(d,p)}$. Exact match.

## 2. Formal-Series Identities
- **Constant terms & linear coefficients**: Checked $T(0) = 0$ even when $m = 1$ ($p = 2, e = 1$), where $0 \equiv 1 \pmod 1$ uses $\varphi(0) = 0$. Checked $[X^1]T = 1$, $Z(0) = 0$, $[X^1]Z = 1$, $U(0) = 0$, $[X^1]U = 1$, $S(0) = 0$.
- **Composition conditions**: All formal substitutions $f(Z)$, $Z(T)$, $T(Z)$, $Z(g)$, $U(S)$, $E_0(S)$ substitute a series with zero constant term (`HasSubst`).
- **Tangent substitution (`coeff_subst_tangent`)**: Verified induction on $k \le m + 1$; verified exact application at $k = p \le m + 1$ (Block D) and $k = m + 1$ (Block E).
- **Signs and intermediate vs final error series**:
  - Intermediate: $E_0 = (\varpi^m)^{-1}(X - X^{m+1} - \varpi^{-1} Z(\varpi X))$.
  - Rescaled inverse: $U = \varpi^{-1} Z(\varpi X) = X - X^{m+1} - \pi E_0$.
  - Final: $E = E_0 \circ S$, yielding $X = U(S) = S - S^{p^e} - \pi E \iff S - S^{p^e} = X + \pi E$.
  - Verified sign of $[X^{m+1}]Z = -(\varpi^m)^{-1}$ cancels $X^{m+1}$ in $X - X^{m+1} - \varpi^{-1} Z(\varpi X)$: $-1 - \varpi^m(-(\varpi^m)^{-1}) = -1 + 1 = 0$.
- **Rescaling identity**: $U(S) = X \iff Z(\varpi S) = \varpi X \implies T(\varpi X) = T(Z(\varpi S)) = \varpi S$. Exact match.

## 3. Arithmetic Estimates
- **Unit vs nonzero**: Correctly distinguished $|[X^n]g|_p = 1$ (unit) from $[X^n]g \neq 0$ in Block E (`exists_unit_coeff_degree_le`).
- **Split-prime obstruction hypothesis**: Caught and verified the exact condition $|p[X^p](Z - X)|_p < 1$ (NOT $|[X^p](Z - X)|_p < 1$) in `U` (Lines 178–180, 190).
- **Case-by-case valuation bound $2b \le s(j + 1)$ (Block F)**:
  - Split ($e=1, s=2, p \ge 2$): $r = 2 \le p$ gives $2(b-1) \le j+2$; checked $j=1$ ($b \le 2 = j+1$) and $j \ge 2$ ($2b \le j+4 \le 2j+2$).
  - Inert ($e=2, s=2, p \ge 3$): $r = 3 \le p$ gives $3(b-2) \le j+2$; checked $b \le 2 < 3 \le j+1$, $j=2$ ($b \le 3 = j+1$), and $j \ge 3$ ($3b \le j+8 \le 3j+3$).
  - Ramified ($e=1, s=1, p = d \equiv 7 \pmod 8 \implies p \ge 7$): $r = 4 \le 7 \le p$ gives $4(b-1) \le j+2 \implies 4b \le j+6 \le 2(j+1)$ since $j+1 \ge 7 \implies j \ge 6 \ge 4$.
  - Every inequality verified with zero edge-case gaps.
- **Bounds on $\pi$**: $|\pi|_p^2 = p^{-s}$ with $s \in \{1, 2\} \implies p^{-2} \le |\pi|_p^2 < 1 \implies p^{-1} \le |\pi|_p < 1$. Exact match.

## 4. Dependency Fidelity
Every one of Lemmas S1–S7 has had its exact Lean declaration located, its statement checked verbatim, its hypotheses verified in the parent proof, and its reconstruction status explicitly recorded in `A1_1_auxiliary_lemmas.md`. No stronger unproved statement was substituted.

## 5. Proof Closure Assessment
- **Parent-proof status**: `RECONSTRUCTED_AND_AUDITED` relative to Lemmas S1–S7 (`PARENT_PROOF_RECONSTRUCTED_WITH_SOURCE_LEMMAS`).
- **Remaining work for Pass 2**: Reconstruct the conventional proofs of Priority 1 auxiliary lemmas S7 (`exists_unit_coeff_degree_le`) and S6 (`one_le_norm_coeff_translatedWp_nonsplit`), plus short Priority 2 lemmas S2 (`IsSeriesGenerator`) and S3 (`mem_normPairClosure_of_pow_eq`).
