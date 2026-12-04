# Erdős Problem #727 — Lean 4 Formal Proofs of the Solved Variants

[![Lean 4 Verification CI](https://github.com/acikgozibrahim032-hub/erdos727-lean4-proof/actions/workflows/ci.yml/badge.svg)](https://github.com/acikgozibrahim032-hub/erdos727-lean4-proof/actions/workflows/ci.yml)

Unconditional, completely elementary, zero-`sorry` Lean 4 formalizations of both `research solved` variants from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/727.lean) (`FormalConjectures/ErdosProblems/727.lean`).

## Main Theorems Proved (`Erdos727.lean`)

Both theorem statements match `FormalConjectures/ErdosProblems/727.lean` verbatim:

1. **Balakram's Theorem (1929) — `Erdos727.erdos_727.variants.k_1`:**
   ```lean
   theorem erdos_727.variants.k_1 :
       letI k := 1;
       Set.Infinite {n : ℕ | (n + k)! ^ 2 ∣ (2 * n)!}
   ```
   Equivalently, `(n + 1)^2 ∣ C(2n, n)` (or `(n + 1) ∣ C_n`, the `n`-th Catalan number) for infinitely many `n`.

2. **Erdős–Graham–Ruzsa–Straus Extension (1975) — `Erdos727.erdos_727.variants.k_1_2`:**
   ```lean
   theorem erdos_727.variants.k_1_2 (k : ℕ) (hk : 2 ≤ k) :
       Set.Infinite {n : ℕ | (Nat.factorial (n + k)) * (Nat.factorial (n + 1)) ∣ Nat.factorial (2 * n)}
   ```

## Infinite Family & Proof Architecture

The proof in [`Erdos727.lean`](./Erdos727.lean) (2,047 lines, strictly standard axioms `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `axiom`, zero `native_decide`) is completely self-contained — requiring neither the Prime Number Theorem nor Dirichlet's theorem on primes in arithmetic progressions:

- **Explicit Infinite Family:** Balakram semiprimes `n = p * q - 1` where `p < q` are primes satisfying
  `X < p ≤ 5 * X / 4` and `(3 * p + 2 * k + 2) / 2 < q ≤ 2 * p - k - 2`,
  filtered to exclude the sparse set of integers failing at small primes `r ≤ 2 * k`.
- **Section 1 (Legendre's Formula):** Self-contained proof of Legendre's valuation formula for `(n !).factorization p` and reduction of `(n + k)! * (n + 1)! ∣ (2 * n)!` to primewise floor sums.
- **Section 2 (Termwise Carry Analysis):** Exact inequalities for `⌊2n/d⌋ - ⌊(n+k)/d⌋ - ⌊(n+1)/d⌋` when `d > 2 * k` and uniform deficit bounds for small `d`.
- **Section 3 (Large Primes & `p, q`):** For `n = p * q - 1`, every prime `r > 2 * k` (including `r = p` and `r = q`, via carries at `p^2` and `q^2`) satisfies the Legendre inequality automatically.
- **Section 4 (Small-Prime Base-`r²` Digit Counting):** For each fixed prime `r ≤ 2 * k`, any `n < (r^2)^M` with `r ∤ n + 1` that fails at `r` has at most `D = 2(2k+1)(k+2) + (2k+1)` occurrences of the base-`r^2` digit `u_r = (r^2 + 1) / 2`. Elementary binomial decay bounds the total bad set below `4 * X^2` by `O(X^2 / (log X)^3)`.
- **Section 5 (Elementary Chebyshev-30 Prime Density):** Self-contained proof of
  `C₃₀ * n - O(log n) ≤ ψ(n) ≤ (6 / 5) * C₃₀ * n + O((log n)^2)`
  via Chebyshev's `T(n) - T(n/2) - T(n/3) - T(n/5) + T(n/30)` identity (`C₃₀ = (14 log 2 + 9 log 3 + 5 log 5) / 30`), yielding `Ω(X^2 / (log X)^2)` distinct Balakram semiprimes `n = p * q - 1 < 4 * X^2`.
- **Section 6 (Pigeonhole & Infinitude):** Comparing `Ω(X^2 / (log X)^2)` candidates against `O(X^2 / (log X)^3)` bad integers proves `exists_gt_factorial_dvd` for every `k ≥ 1` and every `N₀ : ℕ`, establishing `erdos_727.variants.k_1_2` directly and `erdos_727.variants.k_1` as an immediate corollary.

## Verification

Pinned toolchain: `leanprover/lean4:v4.33.1` (Mathlib `v4.33.1`; also verified cleanly on `v4.36.0`).

```bash
lake exe cache get
lake build
```
