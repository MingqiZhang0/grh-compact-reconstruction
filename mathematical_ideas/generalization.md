# Phase XIII (Part 2): Scope of the Proof and Analysis of Potential Generalizations

Every item below is classified into one of five statuses:
- **`PROVED`** (upstream in `grh-compact`, or immediate classical corollary of `New.grh` — subject to the overall conjectural reconstruction disclaimer of this project);
- **`CONDITIONAL`**: would follow from the framework under explicitly stated unproved hypotheses;
- **`CONJECTURAL`**: plausible extension requiring substantial new local/global theorems;
- **`OPEN`**: unknown whether an analogue exists;
- **`BLOCKED`**: directly obstructed by a structural mismatch with the present mechanism.

Note: In assessing originality, we do not treat placement in `src/New/` or source comments alone as proof of mathematical novelty; see `verification/literature_verification.md` for the audit of cited literature.

---

## 1. Epistemic Classification Across $L$-Function Families

| Target $L$-Function / Problem | Status | Scope / Obstruction |
|---|---|---|
| **Riemann zeta function $\zeta(s)$** | **`PROVED`** (upstream) | `riemannHypothesis`, `riemannZeta_eq_zero_re`. |
| **All Dirichlet $L$-functions $L(s, \chi)$ ($q \ge 1$, primitive or imprimitive)** | **`PROVED`** (upstream) | `LFunction_ne_zero_of_half_lt_re`, `LFunction_eq_zero_re`. |
| **Dedekind zeta functions $\zeta_F(s)$ of abelian extensions $F/\mathbb{Q}$** | **`PROVED`** (classical corollary of GRH for Dirichlet $L$-functions) | By Kronecker–Weber and Artin factorization, $\zeta_F(s) = \prod_\chi L(s, \chi)$ is a finite product of Dirichlet $L$-functions. |
| **Abelian Artin $L$-functions over $\mathbb{Q}$** | **`PROVED`** (classical corollary) | Immediate from GRH for Dirichlet $L$-functions. |
| **Hecke $L$-functions of finite-order ray class characters of imaginary quadratic fields $K_0$** | **`CONJECTURAL` / `BLOCKED`** (for non-CM ray class fields) | A general ray class field $K_0(\mathfrak{f})$ is not a CM field unless $\overline{\mathfrak{f}} = \mathfrak{f}$ and complex conjugation is central; without a CM extension $E/E^+$, the unitary groups $U(n)_{E/E^+}$ of `grh-compact` do not exist. Even for dihedral/ring-class CM fields, `OddShaBound` (cyclotomic Stickelberger/Kolyvagin) and `ZeroFreeTwist` do not directly apply. |
| **Dedekind zeta functions $\zeta_F(s)$ of totally real fields $F$** | **`CONJECTURAL` / `OPEN`** | Would require replacing the CM elliptic curve $\mathcal{E}$ by a CM abelian variety of dimension $[F:\mathbb{Q}]$, establishing a higher-dimensional formal-group normal form, proving unconditional odd-Sha bounds over totally real fields (Gross–Stark / Rubin–Stark), and extending the quadratic-twist zero-density estimate. |
| **Non-abelian Artin $L$-functions / Dedekind $\zeta_F(s)$ for general non-CM number fields** | **`BLOCKED`** (for this mechanism) | Brauer induction produces intermediate fields that are neither totally real nor CM, where unitary PEL Shimura varieties and CM theta functions are unavailable. |
| **Holomorphic modular form $L$-functions $L(s, f)$ ($\mathrm{GL}_2/\mathbb{Q}$) and general $\mathrm{GL}_n$ automorphic $L$-functions ($n \ge 2$)** | **`BLOCKED`** (for this mechanism) | In `grh-compact`, $\chi \pmod{N_0}$ enters only through the permutation action $\tau \mapsto (-p^j)\tau$ on $\Phi \cong \operatorname{Gal}(E/K) \cong (\mathbb{Z}/N_1\mathbb{Z})^\times$, producing a non-negative prime weight $\lambda_{d, N_0}(n) \ge 0$. Non-abelian Satake parameters $a_p$ are not indicators of finite Galois conjugacy classes and do not yield a non-negative weight directly compatible with `IsPolar.landau`. |

---

## 2. Candidate Abstract Frameworks (`CONJECTURAL EXPLANATION` / `OPEN QUESTION`)

Two self-contained mathematical tools extracted from `grh-compact` are already general theorems (proved in full in Chapters 7 and 8):
1. **Family Height and Product Formula (`HeightLe`, Chapter 8, `VERIFIED MATHEMATICAL STATEMENT`)**: A general product-formula inequality for families $(y_\iota)_{\iota}$ indexed by $(\ell, \iota : \mathbb{C} \simeq \overline{\mathbb{Q}}_\ell)$ whenever there exists a single global witness $H \in \mathbb{C}^\times$ controlling $|\sigma(H)|$ and $|\iota(H y_\iota)|_\ell$.
2. **Spread-to-Covering Lemma (`exists_few_translates`, Chapter 7, `VERIFIED MATHEMATICAL STATEMENT`)**: Any family of linear maps $B_s : V \to W$ satisfying the subspace-spread condition $\dim B_s^{-1}(F) \le (\frac{1+\varphi}{2} + \eta)\dim V$ admits a subset $T$ with $|T|\dim V \le 5\dim W \log(1 + \eta^{-1})$ and $\dim(\sum_{s \in T} \im B_s) \ge (1 - 4\eta)\dim W$.

Broader abstractions (such as a general axiomatic "multiscale height-duality machine" for $L$-functions) remain **explanatory frameworks** rather than proved general theorems.
