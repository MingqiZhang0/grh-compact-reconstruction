# Erratum — GRH-Compact v0.1.2

**Release:** `v0.1.2` (Arithmetic Erratum to `v0.1.1`, commit `9868f105aef5beedef1a8b3df788238b17e39b4e`)  
**Date:** 2026-11-28  
**Frozen Upstream Source:** `lsernau/grh-lean` (`grh-compact/`), commit `72fead102f663d5c7a407964a13dc0cf9d977207` (unchanged)

---

## 1. Summary of the Confirmed Arithmetic Error

In `v0.1.1`, the base-parameter integer $18480$ was factored incorrectly in four exposition files, leading to an over-strong congruence modulo $16$:

- **Incorrect statements in `v0.1.1`:**
  - $18480 = 2^5 \cdot 3 \cdot 5 \cdot 7 \cdot 11$ (incorrect; $2^5 \cdot 3 \cdot 5 \cdot 7 \cdot 11 = 36960$).
  - From $18480 \mid N_0$ and $d \equiv N_0/2 - 1 \pmod{N_0}$, the texts asserted $32 \mid N_0$ and $d \equiv 15 \pmod{16}$, and in one proof used $d \ge 15 > 4$ from that congruence.
- **Corrected statements in `v0.1.2`:**
  - The correct prime factorization is
    $$18480 = 2^4 \cdot 3 \cdot 5 \cdot 7 \cdot 11.$$
  - Since $16 \mid N_0$, we have $8 \mid (N_0/2)$, and the universally valid congruence is
    $$d \equiv \frac{N_0}{2} - 1 \equiv 7 \pmod 8.$$
    (The residue modulo $16$ is $7$ when $N_0/16$ is odd and $15$ when $N_0/16$ is even; for example, $N_0 = 18480$ and the prime $d = 9239$ give $d \equiv 7 \pmod{16}$.)
  - Where a lower bound on $d$ is needed, the valid bound is
    $$d \ge \frac{N_0}{2} - 1 \ge 9239 > 64.$$

---

## 2. Corrected Source Files and Rebuilt Artifacts

### Modified Source Files
- [`paper/Theorem_A.tex`](paper/Theorem_A.tex) (Definition 1.1, Lemma 1.2(a), and its proof)
- [`paper/chapters/ch02_overview.tex`](paper/chapters/ch02_overview.tex) (Section 2.1, equation for $N_0 = 18480\,q$)
- [`paper/chapters/ch04_arithmetic_setup.tex`](paper/chapters/ch04_arithmetic_setup.tex) (Definition 4.1, Lemma 4.2(a), and proofs of parts (a) and (b))
- [`research/arithmetic_data/arithmetic_data.md`](research/arithmetic_data/arithmetic_data.md) (Section 1, factorization and immediate arithmetic consequences)

### Rebuilt PDF Artifacts
- [`paper/main.pdf`](paper/main.pdf) (67 pages)
- [`paper/Theorem_A.pdf`](paper/Theorem_A.pdf) (24 pages)

Unaffected PDFs (`paper/Theorem_B.pdf`, `paper/Theorem_C.pdf`, and `teaching/lecture_notes.pdf`) are preserved byte-for-byte from `v0.1.1`. Updated SHA-256 checksums are recorded in [`RELEASE_SHA256.txt`](RELEASE_SHA256.txt).

---

## 3. Verified Scope of Mathematical Consequences

All downstream mathematical consequences of the base-parameter setup remain valid under $16 \mid N_0$ and $d \equiv 7 \pmod 8$:

- **Fundamental discriminant and unit group:** $-d \equiv 1 \pmod 8$ is an odd fundamental discriminant, $\mathcal{O}_K = \mathbb{Z}\bigl[\frac{1+\sqrt{-d}}{2}\bigr]$, and $d \ge 9239 > 64$ gives $\mathcal{O}_K^\times = \{\pm 1\}$.
- **Splitting of $2$:** $d \equiv 7 \pmod 8$ implies $\chi_d(2) = +1$, so $2$ splits in $K = \mathbb{Q}(\sqrt{-d})$.
- **Coprimality:** $d$ is odd and any odd common divisor of $N_0$ and $d$ would divide $N_0/2 - d \equiv 1 \pmod{N_0/2}$, so $\gcd(N_0, d) = 1$.
- **Splitting at odd primes dividing $6N_0$:** Since $N_0 \mid 2(d+1)$ and $6 \mid N_0$, every odd prime $p \mid 6N_0$ divides $(d+1)/4$, giving $\chi_d(p) = +1$.
- **Lower bound on non-split primes:** Because $2, 3, 5, 7, 11$ all divide $18480 \mid N_0$, every prime $p$ with $\chi_d(p) \neq 1$ satisfies $p \ge 13$.
- **Auxiliary residue-class identity:** $(N_0/2 - 1)^2 \equiv 1 \pmod{N_0}$ requires only $4 \mid N_0$, so $d^n \not\equiv -1 \pmod{N_0}$ for all $n \ge 0$.

No downstream argument in the reconstruction depends on the incorrect stronger congruence $d \equiv 15 \pmod{16}$.

---

## 4. Unchanged Verification Boundary

This erratum corrects a localized exposition error only. It does **not** alter the governing verification boundary recorded in [`RESEARCH_STATUS.md`](RESEARCH_STATUS.md) and [`verification/SOURCE_FIDELITY_COMPLETION_REPORT.md`](verification/SOURCE_FIDELITY_COMPLETION_REPORT.md):

> **Outcome C — Working conventional reconstruction; mathematical completeness undetermined at specified interfaces.**

The status of Theorems A–C and all unresolved interfaces remains unchanged, and this erratum does not establish independent unconditional verification.
