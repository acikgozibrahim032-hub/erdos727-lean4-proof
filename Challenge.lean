module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Set.Finite.Basic

/-!
# Erdős Problem #727 (Solved Variants) — Palomar Challenge

States two solved variants of Erdős Problem #727 matching Google DeepMind's
`FormalConjectures/ErdosProblems/727.lean`:
1. `Erdos727.erdos_727.variants.k_1` (Balakram, 1929)
2. `Erdos727.erdos_727.variants.k_1_2` (Erdős–Graham–Ruzsa–Straus, 1975)
-/

@[expose] public section

open scoped Nat

namespace Erdos727

/-- Erdős–Graham–Ruzsa–Straus, 1975): for all `k ≥ 2`, `(n + k)! * (n + 1)! ∣ (2 * n)!` for infinitely many `n`. -/
theorem erdos_727.variants.k_1_2 (k : ℕ) (hk : 2 ≤ k) :
    Set.Infinite {n : ℕ | (Nat.factorial (n + k)) * (Nat.factorial (n + 1)) ∣ Nat.factorial (2 * n)} := by
  sorry

/-- Balakram (1929): `(n + 1)! ^ 2 ∣ (2 * n)!` for infinitely many `n`. -/
theorem erdos_727.variants.k_1 :
    letI k := 1;
    Set.Infinite {n : ℕ | (n + k)! ^ 2 ∣ (2 * n)!} := by
  sorry

end Erdos727
