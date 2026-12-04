module

/-
Copyright (c) 2026 Erdos727 Lean 4 Proof Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Erdős Problem #727 — Solved Variants (`k = 1` and Mixed Factorial Divisibility)

This file formalizes unconditional, completely elementary Lean 4 proofs of the two
`research solved` variants from `google-deepmind/formal-conjectures`
(`FormalConjectures/ErdosProblems/727.lean`):

1. `Erdos727.erdos_727.variants.k_1`:
   `Set.Infinite {n : ℕ | (n + 1)! ^ 2 ∣ (2 * n)!}` (Balakram, 1929).
2. `Erdos727.erdos_727.variants.k_1_2`:
   For every `k ≥ 2`,
   `Set.Infinite {n : ℕ | (n + k)! * (n + 1)! ∣ (2 * n)!}`
   (Erdős–Graham–Ruzsa–Straus, 1975).

## Proof Overview

We consider the explicit Balakram semiprime family `n = p * q - 1` where `p < q` are
primes satisfying `2 * k + 2 < p`, `3 * p + 2 * k + 2 < 2 * q`, and `q + k + 1 < 2 * p`:

- **Section 1 (Legendre's Formula):** Self-contained proof of Legendre's formula for
  `(n !).factorization p` and the exact prime-valuation criterion for
  `(n + k)! * (n + 1)! ∣ (2 * n)!`.
- **Section 2 (Termwise Carry Analysis):** Exact inequalities for
  `⌊2n/d⌋ - ⌊(n+k)/d⌋ - ⌊(n+1)/d⌋` when `d > 2 * k` and for small `d`.
- **Section 3 (Large Primes & `p, q`):** Every prime `r > 2 * k` (including `r = p` and
  `r = q`) satisfies the valuation inequality automatically for `n = p * q - 1`.
- **Section 4 (Small-Prime Digit Counting):** For each fixed prime `r ≤ 2 * k`, any
  `n < (r^2)^M` with `r ∤ n + 1` that fails at `r` can have at most `D_r` occurrences of
  the base-`r^2` digit `u_r = (r^2 + 1) / 2`. Counting these yields `O(X^2 / (log X)^3)`
  bad integers below `4 * X^2`.
- **Section 5 (Chebyshev-30 Prime Density):** Completely elementary derivation of
  `C₃₀ * n - O(log n) ≤ ψ(n) ≤ (6/5) * C₃₀ * n + O((log n)^2)` via Chebyshev's
  `T(n) - T(n/2) - T(n/3) - T(n/5) + T(n/30)` identity, yielding `Ω(X^2 / (log X)^2)`
  distinct candidates `n = p * q - 1 < 4 * X^2`.
- **Section 6 (Pigeonhole & Main Theorems):** Comparing `Ω(X^2 / (log X)^2)` against
  `O(X^2 / (log X)^3)` yields arbitrarily large solutions `n = p * q - 1`, proving
  `erdos_727.variants.k_1_2` and deriving `erdos_727.variants.k_1` as an immediate
  corollary.
-/

open scoped Nat

@[expose] public section

namespace Erdos727

/-! ### Section 1: Self-Contained Legendre's Formula -/

section Legendre

private lemma pow_gt_of_prime {p : ℕ} (hp : p.Prime) (m : ℕ) : m < p ^ m := by
  have hp2 : 2 ≤ p := hp.two_le
  exact lt_of_lt_of_le (Nat.lt_two_pow_self (n := m)) (Nat.pow_le_pow_left hp2 m)

private lemma succ_div_eq_add_ite (n d : ℕ) (hd : 0 < d) :
    (n + 1) / d = n / d + if d ∣ n + 1 then 1 else 0 := by
  by_cases h : d ∣ n + 1
  · simp only [h, ite_true]
    rcases h with ⟨q, hq⟩
    have hq_pos : 0 < q := by
      rcases q with _ | q
      · simp at hq
      · exact Nat.succ_pos q
    have h1 : (n + 1) / d = q := by
      rw [hq, Nat.mul_div_cancel_left _ hd]
    have h2 : n = d * (q - 1) + (d - 1) := by
      have : d * q = d * (q - 1) + d := by
        conv_lhs => rw [← Nat.sub_add_cancel hq_pos, Nat.mul_add, Nat.mul_one]
      omega
    have h3 : n / d = q - 1 := by
      rw [h2, Nat.mul_add_div hd, Nat.div_eq_of_lt (by omega : d - 1 < d), add_zero]
    omega
  · simp only [h, ite_false, add_zero]
    have hmod : (n + 1) % d ≠ 0 := by
      intro hm
      exact h (Nat.dvd_of_mod_eq_zero hm)
    have hlt : n % d + 1 < d := by
      have h1 : n % d < d := Nat.mod_lt n hd
      have h2 : (n + 1) % d = (n % d + 1) % d := by
        conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      by_contra hge
      have hge' : d ≤ n % d + 1 := Nat.le_of_not_lt hge
      have heq : n % d + 1 = d := by omega
      rw [heq, Nat.mod_self] at h2
      exact hmod h2
    have hdecomp : n + 1 = d * (n / d) + (n % d + 1) := by
      have := Nat.div_add_mod n d
      omega
    rw [hdecomp, Nat.mul_add_div hd, Nat.div_eq_of_lt hlt, add_zero]

private lemma card_pow_dvd_Ico {p : ℕ} (hp : p.Prime) {m M : ℕ} (hm : 0 < m) (hM : m < p ^ M) :
    ((Finset.Ico 1 M).filter (fun j => p ^ j ∣ m)).card = m.factorization p := by
  have hle : m.factorization p < M := by
    by_contra hge
    have hge' : M ≤ m.factorization p := Nat.le_of_not_lt hge
    have hdvd : p ^ M ∣ m :=
      (hp.pow_dvd_iff_le_factorization hm.ne').mpr hge'
    have hle2 : p ^ M ≤ m := Nat.le_of_dvd hm hdvd
    omega
  have hset :
      (Finset.Ico 1 M).filter (fun j => p ^ j ∣ m) = Finset.Icc 1 (m.factorization p) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hj1, _⟩, hdvd⟩
      exact ⟨hj1, (hp.pow_dvd_iff_le_factorization hm.ne').mp hdvd⟩
    · rintro ⟨hj1, hj2⟩
      exact ⟨⟨hj1, lt_of_le_of_lt hj2 hle⟩,
        (hp.pow_dvd_iff_le_factorization hm.ne').mpr hj2⟩
  rw [hset, Nat.card_Icc]
  omega

/-- Self-contained Legendre's formula for `(n !).factorization p`. -/
lemma factorization_factorial_eq_sum {p : ℕ} (hp : p.Prime) :
    ∀ n M : ℕ, n < p ^ M → (n !).factorization p = ∑ j ∈ Finset.Ico 1 M, n / p ^ j := by
  intro n
  induction n with
  | zero =>
    intro M _
    simp
  | succ n ih =>
    intro M hM
    have hlt : n < p ^ M := Nat.lt_of_succ_lt hM
    have hfac : ((n + 1)!).factorization p = (n + 1).factorization p + (n !).factorization p := by
      rw [Nat.factorial_succ, Nat.factorization_mul (Nat.succ_ne_zero n) (Nat.factorial_ne_zero n)]
      simp
    rw [hfac, ih M hlt]
    have hstep :
        ∑ j ∈ Finset.Ico 1 M, (n + 1) / p ^ j =
          ∑ j ∈ Finset.Ico 1 M, (n / p ^ j + if p ^ j ∣ n + 1 then 1 else 0) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      exact succ_div_eq_add_ite n (p ^ j) (pow_pos hp.pos j)
    rw [hstep, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]
    rw [card_pow_dvd_Ico hp (Nat.succ_pos n) hM, add_comm]

/-- Equivalence between factorial divisibility and primewise Legendre sums. -/
lemma factorial_dvd_of_legendre {k n : ℕ}
    (h : ∀ p : ℕ, p.Prime →
      ∑ j ∈ Finset.Ico 1 (2 * n + k + 2), ((n + k) / p ^ j + (n + 1) / p ^ j) ≤
        ∑ j ∈ Finset.Ico 1 (2 * n + k + 2), (2 * n) / p ^ j) :
    (n + k)! * (n + 1)! ∣ (2 * n)! := by
  have hne1 : (n + k)! * (n + 1)! ≠ 0 :=
    mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)
  have hne2 : (2 * n)! ≠ 0 := Nat.factorial_ne_zero _
  rw [← Nat.factorization_le_iff_dvd hne1 hne2]
  intro p
  by_cases hp : p.Prime
  · set M := 2 * n + k + 2
    have h1 : n + k < p ^ M := lt_of_le_of_lt (by omega) (pow_gt_of_prime hp M)
    have h2 : n + 1 < p ^ M := lt_of_le_of_lt (by omega) (pow_gt_of_prime hp M)
    have h3 : 2 * n < p ^ M := lt_of_le_of_lt (by omega) (pow_gt_of_prime hp M)
    rw [Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)]
    simp only [Finsupp.coe_add, Pi.add_apply]
    rw [factorization_factorial_eq_sum hp (n + k) M h1,
        factorization_factorial_eq_sum hp (n + 1) M h2,
        factorization_factorial_eq_sum hp (2 * n) M h3,
        ← Finset.sum_add_distrib]
    exact h p hp
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

end Legendre

/-! ### Section 2: Termwise Carry Analysis -/

section CarryAnalysis

private lemma term_ge_of_not_dvd {n k d : ℕ} (hk : 1 ≤ k) (hd : 2 * k < d)
    (hnd : ¬ d ∣ n + 1) :
    (n + k) / d + (n + 1) / d ≤ (2 * n) / d := by
  have hd_pos : 0 < d := by omega
  set q := n / d
  set a := n % d
  have ha : a < d := Nat.mod_lt n hd_pos
  have hn : n = d * q + a := (Nat.div_add_mod n d).symm
  have ha_ne : a + 1 ≠ d := by
    intro heq
    apply hnd
    refine ⟨q + 1, ?_⟩
    nlinarith
  have ha1 : a + 1 < d := by omega
  have hdiv1 : (n + 1) / d = q := by
    have : n + 1 = d * q + (a + 1) := by omega
    rw [this, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt ha1, add_zero]
  by_cases hak : a + k < d
  · have hdivk : (n + k) / d = q := by
      have : n + k = d * q + (a + k) := by omega
      rw [this, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt hak, add_zero]
    have hdiv2 : 2 * q ≤ (2 * n) / d := by
      have : 2 * n = d * (2 * q) + 2 * a := by nlinarith
      rw [this, Nat.mul_add_div hd_pos]
      exact Nat.le_add_right _ _
    omega
  · have hdivk : (n + k) / d = q + 1 := by
      have : n + k = d * (q + 1) + (a + k - d) := by
        have hmul : d * (q + 1) = d * q + d := by ring
        omega
      rw [this, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt (by omega : a + k - d < d), add_zero]
    have hdiv2 : 2 * q + 1 ≤ (2 * n) / d := by
      have : 2 * n = d * (2 * q + 1) + (2 * a - d) := by
        have hmul : d * (2 * q + 1) = 2 * (d * q) + d := by ring
        omega
      rw [this, Nat.mul_add_div hd_pos]
      exact Nat.le_add_right _ _
    omega

private lemma term_eq_add_one_of_dvd {n k d : ℕ} (hk : 1 ≤ k) (hd : 2 * k < d)
    (hdvd : d ∣ n + 1) :
    (n + k) / d + (n + 1) / d = (2 * n) / d + 1 := by
  have hd_pos : 0 < d := by omega
  rcases hdvd with ⟨q, hq⟩
  have hq_pos : 0 < q := by
    rcases q with _ | q
    · simp at hq
    · exact Nat.succ_pos q
  have hdiv1 : (n + 1) / d = q := by
    rw [hq, Nat.mul_div_cancel_left _ hd_pos]
  have hdivk : (n + k) / d = q := by
    have : n + k = d * q + (k - 1) := by omega
    rw [this, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt (by omega : k - 1 < d), add_zero]
  have hdiv2 : (2 * n) / d = 2 * q - 1 := by
    have h1 : 2 * n = d * (2 * q - 1) + (d - 2) := by
      have h2 : d * (2 * q) = d * (2 * q - 1) + d := by
        have h2q : 1 ≤ 2 * q := by omega
        conv_lhs => rw [← Nat.sub_add_cancel h2q, Nat.mul_add, Nat.mul_one]
      have h3 : 2 * (d * q) = d * (2 * q) := by ring
      omega
    rw [h1, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt (by omega : d - 2 < d), add_zero]
  omega

private lemma term_ge_add_one {n k d : ℕ} (hk : 1 ≤ k) (hd : 0 < d)
    (hlo : d ≤ 2 * (n % d)) (hhi : n % d + k < d) :
    (n + k) / d + (n + 1) / d + 1 ≤ (2 * n) / d := by
  set q := n / d
  set a := n % d
  have hn : n = d * q + a := (Nat.div_add_mod n d).symm
  have hdiv1 : (n + 1) / d = q := by
    have : n + 1 = d * q + (a + 1) := by omega
    rw [this, Nat.mul_add_div hd, Nat.div_eq_of_lt (by omega : a + 1 < d), add_zero]
  have hdivk : (n + k) / d = q := by
    have : n + k = d * q + (a + k) := by omega
    rw [this, Nat.mul_add_div hd, Nat.div_eq_of_lt hhi, add_zero]
  have hdiv2 : 2 * q + 1 ≤ (2 * n) / d := by
    have : 2 * n = d * (2 * q + 1) + (2 * a - d) := by
      have hmul : d * (2 * q + 1) = 2 * (d * q) + d := by ring
      omega
    rw [this, Nat.mul_add_div hd]
    exact Nat.le_add_right _ _
  omega

private lemma term_deficit_le (n k d : ℕ) (hd : 0 < d) :
    (n + k) / d + (n + 1) / d ≤ (2 * n) / d + (k + 2) := by
  have h1 : d * ((n + k) / d) ≤ n + k := Nat.mul_div_le (n + k) d
  have h2 : d * ((n + 1) / d) ≤ n + 1 := Nat.mul_div_le (n + 1) d
  have h3 : 2 * n < d * ((2 * n) / d + 1) := by
    have := Nat.div_add_mod (2 * n) d
    have := Nat.mod_lt (2 * n) hd
    nlinarith
  have h4 : d * ((n + k) / d + (n + 1) / d) < d * ((2 * n) / d + k + 3) := by
    nlinarith
  have h5 : (n + k) / d + (n + 1) / d < (2 * n) / d + k + 3 :=
    Nat.lt_of_mul_lt_mul_left h4
  omega

end CarryAnalysis

/-! ### Section 3: Large Prime & `p, q` Verification for `n = p * q - 1` -/

section LargePrimes

private lemma legendre_ok_of_gt_two_mul_k {k p q r M : ℕ}
    (hk : 1 ≤ k) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp_gt : 2 * k + 2 < p)
    (hlo : 3 * p + 2 * k + 2 < 2 * q)
    (hhi : q + k + 1 < 2 * p)
    (hr_gt : 2 * k < r)
    (hM : 3 ≤ M) :
    let n := p * q - 1
    ∑ j ∈ Finset.Ico 1 M, ((n + k) / r ^ j + (n + 1) / r ^ j) ≤
      ∑ j ∈ Finset.Ico 1 M, (2 * n) / r ^ j := by
  intro n
  have hpq_pos : 1 ≤ p * q := Nat.mul_pos hp.pos hq.pos
  have hn1 : n + 1 = p * q := Nat.sub_add_cancel hpq_pos
  have hp_lt_q : p < q := by omega
  have hr_pow_gt : ∀ j ≥ 1, 2 * k < r ^ j := by
    intro j hj
    exact lt_of_lt_of_le hr_gt (le_self_pow₀ hr.one_le (by omega))
  by_cases hrp : r = p
  · subst hrp
    have hsplit : Finset.Ico 1 M = {1, 2} ∪ Finset.Ico 3 M := by
      ext j
      simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      omega
    have hdisj : Disjoint ({1, 2} : Finset ℕ) (Finset.Ico 3 M) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj1
      simp only [Finset.mem_Ico] at hj2
      omega
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_union hdisj]
    have htail :
        ∑ j ∈ Finset.Ico 3 M, ((n + k) / r ^ j + (n + 1) / r ^ j) ≤
          ∑ j ∈ Finset.Ico 3 M, (2 * n) / r ^ j := by
      refine Finset.sum_le_sum fun j hj => ?_
      simp only [Finset.mem_Ico] at hj
      refine term_ge_of_not_dvd hk (hr_pow_gt j (by omega)) ?_
      intro hdvd
      rw [hn1] at hdvd
      have hdvd2 : r ^ 2 ∣ r * q := dvd_trans (pow_dvd_pow r (by omega : 2 ≤ j)) hdvd
      have hr_dvd_q : r ∣ q := by
        rw [sq] at hdvd2
        exact (mul_dvd_mul_iff_left hp.ne_zero).mp hdvd2
      have heq := (Nat.prime_dvd_prime_iff_eq hp hq).mp hr_dvd_q
      omega
    have h12 :
        ∑ j ∈ ({1, 2} : Finset ℕ), ((n + k) / r ^ j + (n + 1) / r ^ j) ≤
          ∑ j ∈ ({1, 2} : Finset ℕ), (2 * n) / r ^ j := by
      rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
      have ht1 : (n + k) / r ^ 1 + (n + 1) / r ^ 1 = (2 * n) / r ^ 1 + 1 := by
        refine term_eq_add_one_of_dvd hk (hr_pow_gt 1 le_rfl) ?_
        rw [hn1, pow_one]
        exact dvd_mul_right r q
      have hmod2 : n % r ^ 2 = r * q - 1 - r ^ 2 := by
        have hdecomp : n = r ^ 2 * 1 + (r * q - 1 - r ^ 2) := by
          have h1 : r ^ 2 < r * q := by nlinarith
          have h2 : r * q ≤ 2 * r ^ 2 := by nlinarith
          omega
        have hlt : r * q - 1 - r ^ 2 < r ^ 2 := by nlinarith
        conv_lhs => rw [hdecomp]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      have ht2 : (n + k) / r ^ 2 + (n + 1) / r ^ 2 + 1 ≤ (2 * n) / r ^ 2 := by
        refine term_ge_add_one hk (pow_pos hp.pos 2) ?_ ?_
        · rw [hmod2]
          have h1 : r ^ 2 < r * q := by nlinarith
          have h2 : 3 * r ^ 2 + 2 ≤ 2 * (r * q) := by nlinarith
          omega
        · rw [hmod2]
          have h1 : r ^ 2 < r * q := by nlinarith
          have h2 : r * q + k ≤ 2 * r ^ 2 := by nlinarith
          omega
      omega
    exact add_le_add h12 htail
  · by_cases hrq : r = q
    · subst hrq
      have hsplit : Finset.Ico 1 M = {1, 2} ∪ Finset.Ico 3 M := by
        ext j
        simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        omega
      have hdisj : Disjoint ({1, 2} : Finset ℕ) (Finset.Ico 3 M) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj1
        simp only [Finset.mem_Ico] at hj2
        omega
      rw [hsplit, Finset.sum_union hdisj, Finset.sum_union hdisj]
      have htail :
          ∑ j ∈ Finset.Ico 3 M, ((n + k) / r ^ j + (n + 1) / r ^ j) ≤
            ∑ j ∈ Finset.Ico 3 M, (2 * n) / r ^ j := by
        refine Finset.sum_le_sum fun j hj => ?_
        simp only [Finset.mem_Ico] at hj
        refine term_ge_of_not_dvd hk (hr_pow_gt j (by omega)) ?_
        intro hdvd
        rw [hn1] at hdvd
        have hdvd2 : r ^ 2 ∣ p * r := dvd_trans (pow_dvd_pow r (by omega : 2 ≤ j)) hdvd
        have hr_dvd_p : r ∣ p := by
          rw [sq] at hdvd2
          exact (mul_dvd_mul_iff_right hq.ne_zero).mp hdvd2
        have heq := (Nat.prime_dvd_prime_iff_eq hq hp).mp hr_dvd_p
        omega
      have h12 :
          ∑ j ∈ ({1, 2} : Finset ℕ), ((n + k) / r ^ j + (n + 1) / r ^ j) ≤
            ∑ j ∈ ({1, 2} : Finset ℕ), (2 * n) / r ^ j := by
        rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
        have ht1 : (n + k) / r ^ 1 + (n + 1) / r ^ 1 = (2 * n) / r ^ 1 + 1 := by
          refine term_eq_add_one_of_dvd hk (hr_pow_gt 1 le_rfl) ?_
          rw [hn1, pow_one]
          exact dvd_mul_left r p
        have hmod2 : n % r ^ 2 = n := by
          apply Nat.mod_eq_of_lt
          have : p * r < r ^ 2 := by nlinarith
          omega
        have ht2 : (n + k) / r ^ 2 + (n + 1) / r ^ 2 + 1 ≤ (2 * n) / r ^ 2 := by
          refine term_ge_add_one hk (pow_pos hq.pos 2) ?_ ?_
          · rw [hmod2]
            have : r ^ 2 + 2 ≤ 2 * (p * r) := by nlinarith
            omega
          · rw [hmod2]
            have : p * r + k ≤ r ^ 2 := by nlinarith
            omega
        omega
      exact add_le_add h12 htail
    · refine Finset.sum_le_sum fun j hj => ?_
      simp only [Finset.mem_Ico] at hj
      refine term_ge_of_not_dvd hk (hr_pow_gt j hj.1) ?_
      intro hdvd
      rw [hn1] at hdvd
      have hr_dvd : r ∣ p * q := dvd_trans (dvd_pow_self r (by omega)) hdvd
      rcases hr.dvd_mul.mp hr_dvd with h1 | h2
      · exact hrp ((Nat.prime_dvd_prime_iff_eq hr hp).mp h1)
      · exact hrq ((Nat.prime_dvd_prime_iff_eq hr hq).mp h2)

end LargePrimes

/-! ### Section 4: Small-Prime Base-`r²` Digit Counting -/

section SmallPrimeCounting

/-- Number of base-`B` digits of `n` in positions `0, ..., M - 1` equal to `u`. -/
def countDigit (B u M n : ℕ) : ℕ :=
  ((Finset.range M).filter (fun i => (n / B ^ i) % B = u)).card

/-- Set of integers `< B ^ M` having at most `D` occurrences of digit `u` in base `B`. -/
def badSet (B u M D : ℕ) : Finset ℕ :=
  (Finset.range (B ^ M)).filter (fun n => countDigit B u M n ≤ D)

private lemma countDigit_succ (B u M n : ℕ) :
    countDigit B u (M + 1) n =
      countDigit B u M (n / B) + if n % B = u then 1 else 0 := by
  unfold countDigit
  have hbij :
      ((Finset.range (M + 1)).filter (fun i => (n / B ^ i) % B = u)).card =
        ((Finset.range M).filter (fun i => ((n / B) / B ^ i) % B = u)).card +
          if n % B = u then 1 else 0 := by
    have hsplit :
        Finset.range (M + 1) = insert 0 ((Finset.range M).image Nat.succ) := by
      ext i
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
      rcases i with _ | i
      · simp
      · simp
    rw [hsplit, Finset.filter_insert]
    have hnotmem : (0 : ℕ) ∉ ((Finset.range M).image Nat.succ).filter
        (fun i => (n / B ^ i) % B = u) := by
      simp
    have himg :
        (((Finset.range M).image Nat.succ).filter (fun i => (n / B ^ i) % B = u)).card =
          ((Finset.range M).filter (fun i => ((n / B) / B ^ i) % B = u)).card := by
      rw [Finset.filter_image]
      rw [Finset.card_image_of_injective _ Nat.succ_injective]
      congr 1
      ext i
      simp only [Finset.mem_filter]
      have hpow : n / B ^ (i + 1) = (n / B) / B ^ i := by
        rw [pow_succ', Nat.div_div_eq_div_mul]
      rw [hpow]
    by_cases h0 : n % B = u
    · simp only [pow_zero, Nat.div_one, h0, ite_true]
      rw [Finset.card_insert_of_notMem hnotmem, himg]
    · simp only [pow_zero, Nat.div_one, h0, ite_false, add_zero]
      exact himg
  exact hbij

private lemma card_badSet_succ (B u M D : ℕ) (hu : u < B) :
    (badSet B u (M + 1) D).card =
      (badSet B u M D).card * (B - 1) +
        if D = 0 then 0 else (badSet B u M (D - 1)).card := by
  have hB : 0 < B := by omega
  have hB1 : 1 ≤ B := by omega
  have hpart :
      badSet B u (M + 1) D =
        ((badSet B u (M + 1) D).filter (fun n => n % B ≠ u)) ∪
          ((badSet B u (M + 1) D).filter (fun n => n % B = u)) := by
    ext n
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisj :
      Disjoint ((badSet B u (M + 1) D).filter (fun n => n % B ≠ u))
        ((badSet B u (M + 1) D).filter (fun n => n % B = u)) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact h1.2 h2.2
  rw [hpart, Finset.card_union_of_disjoint hdisj]
  have hcard_ne :
      ((badSet B u (M + 1) D).filter (fun n => n % B ≠ u)).card =
        (badSet B u M D).card * (B - 1) := by
    let S := badSet B u M D ×ˢ ((Finset.range B).filter (fun d => d ≠ u))
    have hcardS : S.card = (badSet B u M D).card * (B - 1) := by
      rw [Finset.card_product]
      congr 1
      have hfil : ((Finset.range B).filter (fun d => d ≠ u)) = (Finset.range B).erase u := by
        ext d
        simp [and_comm]
      rw [hfil, Finset.card_erase_of_mem (Finset.mem_range.mpr hu), Finset.card_range]
    rw [← hcardS]
    refine Finset.card_bij (fun n _ => (n / B, n % B)) ?_ ?_ ?_
    · intro n hn
      simp only [S, badSet, Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hn ⊢
      rcases hn with ⟨⟨hlt, hcnt⟩, hne⟩
      rw [countDigit_succ B u M n] at hcnt
      simp only [hne, ite_false, add_zero] at hcnt
      refine ⟨⟨?_, hcnt⟩, ⟨Nat.mod_lt n hB, hne⟩⟩
      rw [pow_succ] at hlt
      exact (Nat.div_lt_iff_lt_mul hB).mpr hlt
    · intro n1 _ n2 _ heq
      simp only [Prod.mk.injEq] at heq
      have h1 := (Nat.div_add_mod n1 B).symm
      have h2 := (Nat.div_add_mod n2 B).symm
      rw [h1, h2, heq.1, heq.2]
    · intro p hp
      simp only [S, badSet, Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hp
      rcases hp with ⟨⟨hq, hcnt⟩, ⟨hd, hne⟩⟩
      refine ⟨B * p.1 + p.2, ?_, ?_⟩
      · simp only [badSet, Finset.mem_filter, Finset.mem_range]
        have hdiv : (B * p.1 + p.2) / B = p.1 := by
          rw [Nat.mul_add_div hB, Nat.div_eq_of_lt hd, add_zero]
        have hmod : (B * p.1 + p.2) % B = p.2 := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hd]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [pow_succ]
          nlinarith
        · rw [countDigit_succ B u M _, hdiv, hmod]
          simp only [hne, ite_false, add_zero]
          exact hcnt
        · rw [hmod]
          exact hne
      · exact Prod.ext
          (by rw [Nat.mul_add_div hB, Nat.div_eq_of_lt hd, add_zero])
          (by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hd])
  have hcard_eq :
      ((badSet B u (M + 1) D).filter (fun n => n % B = u)).card =
        if D = 0 then 0 else (badSet B u M (D - 1)).card := by
    by_cases hD : D = 0
    · subst hD
      simp only [ite_true]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro n hn heq
      simp only [badSet, Finset.mem_filter] at hn
      rw [countDigit_succ B u M n] at hn
      simp only [heq, ite_true] at hn
      omega
    · simp only [hD, ite_false]
      refine Finset.card_bij (fun n _ => n / B) ?_ ?_ ?_
      · intro n hn
        simp only [badSet, Finset.mem_filter, Finset.mem_range] at hn ⊢
        rcases hn with ⟨⟨hlt, hcnt⟩, heq⟩
        rw [countDigit_succ B u M n] at hcnt
        simp only [heq, ite_true] at hcnt
        rw [pow_succ] at hlt
        exact ⟨(Nat.div_lt_iff_lt_mul hB).mpr hlt, by omega⟩
      · intro n1 h1 n2 h2 heq
        simp only [Finset.mem_filter] at h1 h2
        have e1 := (Nat.div_add_mod n1 B).symm
        have e2 := (Nat.div_add_mod n2 B).symm
        rw [e1, e2, heq, h1.2, h2.2]
      · intro q hq
        simp only [badSet, Finset.mem_filter, Finset.mem_range] at hq
        refine ⟨B * q + u, ?_, by rw [Nat.mul_add_div hB, Nat.div_eq_of_lt hu, add_zero]⟩
        simp only [badSet, Finset.mem_filter, Finset.mem_range]
        have hdiv : (B * q + u) / B = q := by
          rw [Nat.mul_add_div hB, Nat.div_eq_of_lt hu, add_zero]
        have hmod : (B * q + u) % B = u := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hu]
        refine ⟨⟨?_, ?_⟩, hmod⟩
        · rw [pow_succ]
          nlinarith
        · rw [countDigit_succ B u M _, hdiv, hmod]
          simp only [ite_true]
          omega
  rw [hcard_ne, hcard_eq]

private lemma add_one_pow_ge (a d : ℕ) : a ^ (d + 1) + a ^ d ≤ (a + 1) ^ (d + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : (a + 1) ^ (d + 2) = (a + 1) * (a + 1) ^ (d + 1) := by rw [pow_succ']
    have h2 : a * (a ^ (d + 1) + a ^ d) ≤ (a + 1) * (a + 1) ^ (d + 1) :=
      Nat.mul_le_mul (Nat.le_succ a) ih
    have h3 : a * (a ^ (d + 1) + a ^ d) = a ^ (d + 2) + a ^ (d + 1) := by
      rw [mul_add, ← pow_succ', ← pow_succ']
    rw [h1, ← h3]
    exact h2

/-- Upper bound on `#(badSet B u M D)` with zero binomial coefficients. -/
lemma card_badSet_le (B u M D : ℕ) (hB : 2 ≤ B) (hu : u < B) :
    (badSet B u M D).card ≤ (M + 1) ^ D * (B - 1) ^ M := by
  induction M generalizing D with
  | zero =>
    have hsub : badSet B u 0 D ⊆ Finset.range 1 := Finset.filter_subset _ _
    have hle := Finset.card_le_card hsub
    simp at hle ⊢
    exact hle
  | succ M ih =>
    rw [card_badSet_succ B u M D hu]
    rcases D with _ | D
    · simp only [ite_true, add_zero, pow_zero, one_mul]
      have h0 := ih 0
      simp only [pow_zero, one_mul] at h0
      rw [pow_succ]
      exact Nat.mul_le_mul_right (B - 1) h0
    · simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      have h1 := ih (D + 1)
      have h2 := ih D
      have hB1 : 1 ≤ B - 1 := by omega
      have hstep1 : (badSet B u M (D + 1)).card * (B - 1) ≤
          (M + 1) ^ (D + 1) * (B - 1) ^ (M + 1) := by
        calc (badSet B u M (D + 1)).card * (B - 1)
            ≤ ((M + 1) ^ (D + 1) * (B - 1) ^ M) * (B - 1) := Nat.mul_le_mul_right _ h1
          _ = (M + 1) ^ (D + 1) * (B - 1) ^ (M + 1) := by rw [mul_assoc, ← pow_succ]
      have hstep2 : (badSet B u M D).card ≤ (M + 1) ^ D * (B - 1) ^ (M + 1) := by
        calc (badSet B u M D).card
            ≤ (M + 1) ^ D * (B - 1) ^ M := h2
          _ ≤ (M + 1) ^ D * ((B - 1) ^ M * (B - 1)) :=
              Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hB1)
          _ = (M + 1) ^ D * (B - 1) ^ (M + 1) := by rw [← pow_succ]
      have hpow : (M + 1) ^ (D + 1) + (M + 1) ^ D ≤ (M + 2) ^ (D + 1) :=
        add_one_pow_ge (M + 1) D
      calc (badSet B u M (D + 1)).card * (B - 1) + (badSet B u M D).card
          ≤ (M + 1) ^ (D + 1) * (B - 1) ^ (M + 1) + (M + 1) ^ D * (B - 1) ^ (M + 1) :=
            add_le_add hstep1 hstep2
        _ = ((M + 1) ^ (D + 1) + (M + 1) ^ D) * (B - 1) ^ (M + 1) := by ring
        _ ≤ (M + 2) ^ (D + 1) * (B - 1) ^ (M + 1) := Nat.mul_le_mul_right _ hpow

/-- Pure-ℕ binomial decay bound: `M^t * (B - 1)^M ≤ 2^t * t! * (B - 1)^t * B^M`. -/
lemma pow_mul_pred_pow_le (B t M : ℕ) (hB : 2 ≤ B) (hM : 2 * t ≤ M) :
    M ^ t * (B - 1) ^ M ≤ 2 ^ t * t ! * (B - 1) ^ t * B ^ M := by
  have htM : t ≤ M := by omega
  have hbinom : M.choose t * (B - 1) ^ (M - t) ≤ B ^ M := by
    have hsum : B ^ M = ((B - 1) + 1) ^ M := by
      congr 1
      omega
    rw [hsum, add_pow]
    have hmem2 : M - t ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
    have hle2 := Finset.single_le_sum
      (s := Finset.range (M + 1))
      (f := fun m => (B - 1) ^ m * 1 ^ (M - m) * M.choose m)
      (fun _ _ => Nat.zero_le _) hmem2
    have hterm : (B - 1) ^ (M - t) * 1 ^ (M - (M - t)) * M.choose (M - t) =
        M.choose t * (B - 1) ^ (M - t) := by
      rw [one_pow, mul_one, Nat.choose_symm htM, mul_comm]
    calc M.choose t * (B - 1) ^ (M - t)
        = (B - 1) ^ (M - t) * 1 ^ (M - (M - t)) * M.choose (M - t) := hterm.symm
      _ ≤ ∑ m ∈ Finset.range (M + 1), (B - 1) ^ m * 1 ^ (M - m) * M.choose m := hle2
  have hmul : M.choose t * (B - 1) ^ M ≤ (B - 1) ^ t * B ^ M := by
    calc M.choose t * (B - 1) ^ M
        = M.choose t * ((B - 1) ^ (M - t) * (B - 1) ^ t) := by
          rw [← pow_add, Nat.sub_add_cancel htM]
      _ = (B - 1) ^ t * (M.choose t * (B - 1) ^ (M - t)) := by ring
      _ ≤ (B - 1) ^ t * B ^ M := Nat.mul_le_mul_left _ hbinom
  have hdesc : M ^ t ≤ 2 ^ t * (t ! * M.choose t) := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    have haux : ∀ j ≤ t, M ^ j ≤ 2 ^ j * M.descFactorial j := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Nat.descFactorial_succ, pow_succ, pow_succ]
        have hstep : M ≤ 2 * (M - j) := by omega
        calc M ^ j * M
            ≤ (2 ^ j * M.descFactorial j) * (2 * (M - j)) :=
              Nat.mul_le_mul (ih (by omega)) hstep
          _ = 2 ^ j * 2 * ((M - j) * M.descFactorial j) := by ring
    exact haux t le_rfl
  calc M ^ t * (B - 1) ^ M
      ≤ (2 ^ t * (t ! * M.choose t)) * (B - 1) ^ M := Nat.mul_le_mul_right _ hdesc
    _ = 2 ^ t * t ! * (M.choose t * (B - 1) ^ M) := by ring
    _ ≤ 2 ^ t * t ! * ((B - 1) ^ t * B ^ M) := Nat.mul_le_mul_left _ hmul
    _ = 2 ^ t * t ! * (B - 1) ^ t * B ^ M := by ring

/-- If `n` fails the Legendre inequality at a small prime `r ∤ n + 1`, then `n` lies in `badSet`. -/
lemma mem_badSet_of_small_prime_fail {k r n M : ℕ}
    (hk : 1 ≤ k) (hr : r.Prime) (hnd : ¬ r ∣ n + 1)
    (hn_lt : n < (r ^ 2) ^ M)
    (hfail : ¬ (∑ j ∈ Finset.Ico 1 (2 * n + k + 2), ((n + k) / r ^ j + (n + 1) / r ^ j) ≤
        ∑ j ∈ Finset.Ico 1 (2 * n + k + 2), (2 * n) / r ^ j)) :
    n ∈ badSet (r ^ 2) ((r ^ 2 + 1) / 2) M (2 * (2 * k + 1) * (k + 2) + (2 * k + 1)) := by
  set B := r ^ 2
  set u := (B + 1) / 2
  set m0 := 2 * k + 1
  set C := 2 * m0 * (k + 2)
  have hr2 : 2 ≤ r := hr.two_le
  have hB4 : 4 ≤ B := by
    have : 2 ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left hr2 2
    simpa using this
  have hB_pos : 0 < B := by omega
  have hu_lo : B ≤ 2 * u := by omega
  have hu_hi : u + 2 ≤ B := by omega
  have hBm0 : 2 * k < B ^ m0 := by
    have h1 : 2 * k < 2 ^ m0 := by
      have h2 := Nat.lt_two_pow_self (n := m0)
      omega
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_left (by omega : 2 ≤ B) m0)
  simp only [badSet, Finset.mem_filter, Finset.mem_range]
  refine ⟨hn_lt, ?_⟩
  by_contra hgt
  have hgt' : C + m0 < countDigit B u M n := Nat.lt_of_not_le hgt
  apply hfail
  set L := 2 * n + k + 2
  set goodIdx := (Finset.Ico m0 M).filter (fun i => (n / B ^ i) % B = u)
  have hgood_card : C < goodIdx.card := by
    have hsub :
        (Finset.range M).filter (fun i => (n / B ^ i) % B = u) ⊆
          Finset.range m0 ∪ goodIdx := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, goodIdx,
        Finset.mem_Ico] at hi ⊢
      by_cases h : i < m0
      · left; exact h
      · right; exact ⟨⟨by omega, hi.1⟩, hi.2⟩
    have hle := Finset.card_le_card hsub
    have hunion := Finset.card_union_le (Finset.range m0) goodIdx
    rw [Finset.card_range] at hunion
    unfold countDigit at hgt'
    omega
  -- Map each good index i to j = 2 * (i + 1)
  have hgood_le_L : ∀ i ∈ goodIdx, 2 * (i + 1) ∈ Finset.Ico (2 * m0 + 1) L := by
    intro i hi
    simp only [goodIdx, Finset.mem_filter, Finset.mem_Ico] at hi
    simp only [Finset.mem_Ico]
    refine ⟨by omega, ?_⟩
    have hnz : 0 < (n / B ^ i) % B := by omega
    have hBi_le : B ^ i ≤ n := by
      by_contra hlt
      have hlt' : n < B ^ i := Nat.lt_of_not_le hlt
      rw [Nat.div_eq_of_lt hlt', Nat.zero_mod] at hnz
      omega
    have hpow : 2 * i < B ^ i := by
      have h2i : 2 * i < 2 ^ (2 * i) := Nat.lt_two_pow_self
      have h4i : 2 ^ (2 * i) = 4 ^ i := by rw [pow_mul]; norm_num
      have h4B : 4 ^ i ≤ B ^ i := Nat.pow_le_pow_left hB4 i
      omega
    omega
  -- Split Ico 1 L into low (< 2*m0 + 1) and high (≥ 2*m0 + 1)
  have hL_ge : 2 * m0 + 1 ≤ L := by
    have hne : goodIdx.Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨i0, hi0⟩
    have hmem := hgood_le_L i0 hi0
    simp only [Finset.mem_Ico] at hmem
    omega
  have hsplit : Finset.Ico 1 L = Finset.Ico 1 (2 * m0 + 1) ∪ Finset.Ico (2 * m0 + 1) L := by
    ext j
    simp only [Finset.mem_Ico, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Ico 1 (2 * m0 + 1)) (Finset.Ico (2 * m0 + 1) L) := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    simp only [Finset.mem_Ico] at h1 h2
    omega
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_union hdisj]
  -- Bound low part deficit by C
  have hlow :
      ∑ j ∈ Finset.Ico 1 (2 * m0 + 1), ((n + k) / r ^ j + (n + 1) / r ^ j) ≤
        (∑ j ∈ Finset.Ico 1 (2 * m0 + 1), (2 * n) / r ^ j) + C := by
    calc ∑ j ∈ Finset.Ico 1 (2 * m0 + 1), ((n + k) / r ^ j + (n + 1) / r ^ j)
        ≤ ∑ j ∈ Finset.Ico 1 (2 * m0 + 1), ((2 * n) / r ^ j + (k + 2)) := by
          refine Finset.sum_le_sum fun j _ => term_deficit_le n k (r ^ j) (pow_pos hr.pos j)
      _ = (∑ j ∈ Finset.Ico 1 (2 * m0 + 1), (2 * n) / r ^ j) +
            ∑ _j ∈ Finset.Ico 1 (2 * m0 + 1), (k + 2) := Finset.sum_add_distrib
      _ = (∑ j ∈ Finset.Ico 1 (2 * m0 + 1), (2 * n) / r ^ j) + C := by
          simp [C, Nat.card_Ico]
  -- High part: every term ≥ 0, and every j in goodImg gives +1
  set goodImg := goodIdx.image (fun i => 2 * (i + 1))
  have hsub_hi : goodImg ⊆ Finset.Ico (2 * m0 + 1) L := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
    exact hgood_le_L i hi
  have hcard_img : goodImg.card = goodIdx.card := by
    refine Finset.card_image_of_injective _ fun i1 i2 heq => by omega
  have hhi_term : ∀ j ∈ Finset.Ico (2 * m0 + 1) L,
      (n + k) / r ^ j + (n + 1) / r ^ j + (if j ∈ goodImg then 1 else 0) ≤ (2 * n) / r ^ j := by
    intro j hj
    simp only [Finset.mem_Ico] at hj
    by_cases hmem : j ∈ goodImg
    · simp only [hmem, ite_true]
      rcases Finset.mem_image.mp hmem with ⟨i, hi, rfl⟩
      simp only [goodIdx, Finset.mem_filter, Finset.mem_Ico] at hi
      have hpow_eq : r ^ (2 * (i + 1)) = B ^ (i + 1) := by
        simp only [B, pow_mul]
      rw [hpow_eq]
      have hBi_gt : 2 * k < B ^ i := lt_of_lt_of_le hBm0 (Nat.pow_le_pow_right hB_pos hi.1.1)
      have hmod : n % B ^ (i + 1) = ((n / B ^ i) % B) * B ^ i + n % B ^ i := by
        have h1 : n = B ^ i * (n / B ^ i) + n % B ^ i := (Nat.div_add_mod n (B ^ i)).symm
        have h2 : n / B ^ i = B * ((n / B ^ i) / B) + (n / B ^ i) % B :=
          (Nat.div_add_mod (n / B ^ i) B).symm
        have h3 : n = B ^ (i + 1) * ((n / B ^ i) / B) +
            (((n / B ^ i) % B) * B ^ i + n % B ^ i) := by
          rw [pow_succ']
          calc n = B ^ i * (B * ((n / B ^ i) / B) + (n / B ^ i) % B) + n % B ^ i := by
                conv_lhs => rw [h1, h2]
            _ = B * B ^ i * ((n / B ^ i) / B) + ((n / B ^ i) % B * B ^ i + n % B ^ i) := by
                ring
        have hlt : ((n / B ^ i) % B) * B ^ i + n % B ^ i < B ^ (i + 1) := by
          have hlt1 : (n / B ^ i) % B + 1 ≤ B := Nat.mod_lt _ hB_pos
          have hlt2 : n % B ^ i < B ^ i := Nat.mod_lt _ (pow_pos hB_pos i)
          rw [pow_succ']
          calc ((n / B ^ i) % B) * B ^ i + n % B ^ i
              < ((n / B ^ i) % B) * B ^ i + B ^ i := Nat.add_lt_add_left hlt2 _
            _ = ((n / B ^ i) % B + 1) * B ^ i := by ring
            _ ≤ B * B ^ i := Nat.mul_le_mul_right _ hlt1
        conv_lhs => rw [h3]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      refine term_ge_add_one hk (pow_pos hB_pos (i + 1)) ?_ ?_
      · rw [hmod, hi.2, pow_succ']
        calc B * B ^ i ≤ (2 * u) * B ^ i := Nat.mul_le_mul_right _ hu_lo
          _ = 2 * (u * B ^ i) := by ring
          _ ≤ 2 * (u * B ^ i + n % B ^ i) := Nat.mul_le_mul_left 2 (Nat.le_add_right _ _)
      · rw [hmod, hi.2, pow_succ']
        have hlt2 : n % B ^ i < B ^ i := Nat.mod_lt _ (pow_pos hB_pos i)
        have hlt3 : k < B ^ i := by omega
        calc u * B ^ i + n % B ^ i + k
            < u * B ^ i + B ^ i + B ^ i := by omega
          _ = (u + 2) * B ^ i := by ring
          _ ≤ B * B ^ i := Nat.mul_le_mul_right _ hu_hi
    · simp only [hmem, ite_false, add_zero]
      refine term_ge_of_not_dvd hk ?_ ?_
      · have : B ^ m0 ≤ r ^ j := by
          have : r ^ (2 * m0) ≤ r ^ j := Nat.pow_le_pow_right hr.pos (by omega)
          simpa only [B, pow_mul] using this
        exact lt_of_lt_of_le hBm0 this
      · intro hdvd
        exact hnd (dvd_trans (dvd_pow_self r (by omega)) hdvd)
  have hhi_sum :
      (∑ j ∈ Finset.Ico (2 * m0 + 1) L, ((n + k) / r ^ j + (n + 1) / r ^ j)) + goodImg.card ≤
        ∑ j ∈ Finset.Ico (2 * m0 + 1) L, (2 * n) / r ^ j := by
    have hsum := Finset.sum_le_sum hhi_term
    rw [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id,
        Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub_hi] at hsum
    exact hsum
  omega

end SmallPrimeCounting

/-! ### Section 5: Elementary Chebyshev-30 Prime Density Bounds -/

section Chebyshev30

/-- Log-factorial `T(n) = log(n!)`. -/
noncomputable def T (n : ℕ) : ℝ := Real.log (n ! : ℝ)

/-- Chebyshev's `ψ(n)` defined directly via prime powers up to `n`. -/
noncomputable def psi (n : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (Nat.log p n : ℝ) * Real.log p

/-- Chebyshev's `θ(n) = ∑_{p ≤ n} log p`. -/
noncomputable def theta (n : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log p

/-- Chebyshev's `30`-combination `A(n) = T(n) - T(n/2) - T(n/3) - T(n/5) + T(n/30)`. -/
noncomputable def A30 (n : ℕ) : ℝ :=
  T n - T (n / 2) - T (n / 3) - T (n / 5) + T (n / 30)

/-- Exact Chebyshev-30 constant `C₃₀ = (14 log 2 + 9 log 3 + 5 log 5) / 30`. -/
noncomputable def C30 : ℝ :=
  (14 * Real.log 2 + 9 * Real.log 3 + 5 * Real.log 5) / 30

private lemma log_two_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  rw [one_div, Real.log_inv] at h
  linarith

private lemma log_two_le_one : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

private lemma C30_ge_half : (1 / 2 : ℝ) ≤ C30 := by
  unfold C30
  have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := log_two_ge_half
  have h3 : Real.log 2 ≤ Real.log 3 := Real.log_le_log (by norm_num) (by norm_num)
  have h4 : (2 : ℝ) * Real.log 2 ≤ Real.log 5 := by
    have hle : Real.log (2 ^ 2 : ℝ) ≤ Real.log 5 := Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at hle
    norm_num at hle
    linarith
  linarith

private lemma C30_le_two : C30 ≤ 2 := by
  unfold C30
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
  have h5 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)
  linarith

private lemma T_succ (n : ℕ) : T (n + 1) = T n + Real.log (n + 1 : ℝ) := by
  unfold T
  rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  push_cast
  ring

private lemma T_ge (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * Real.log n - n + 1 ≤ T n := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp [T]
  | succ n hn ih =>
    rw [T_succ]
    have hn_pos : (0 : ℝ) < n := by positivity
    have hstep : (n : ℝ) * (Real.log (n + 1 : ℝ) - Real.log n) ≤ 1 := by
      rw [← Real.log_div (by positivity) (by positivity)]
      have hlog := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < n + 1) hn_pos)
      have hmul := mul_le_mul_of_nonneg_left hlog hn_pos.le
      have hsimp : (n : ℝ) * (((n : ℝ) + 1) / n - 1) = 1 := by field_simp; ring
      linarith
    push_cast
    linarith

private lemma T_le (n : ℕ) (hn : 1 ≤ n) :
    T n ≤ (n : ℝ) * Real.log n - n + 1 + Real.log n := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp [T]
  | succ n hn ih =>
    rw [T_succ]
    have hn_pos : (0 : ℝ) < n := by positivity
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hstep : 1 ≤ ((n : ℝ) + 1) * (Real.log (n + 1 : ℝ) - Real.log n) := by
      have hlog := Real.log_le_sub_one_of_pos (div_pos hn_pos hn1_pos)
      rw [Real.log_div hn_pos.ne' hn1_pos.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hn1_pos.le
      have hsimp : ((n : ℝ) + 1) * ((n : ℝ) / ((n : ℝ) + 1) - 1) = -1 := by field_simp; ring
      linarith
    push_cast
    linarith

private lemma T_mono : Monotone T := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih =>
    rw [T_succ]
    have hlog : 0 ≤ Real.log (m + 1 : ℝ) := Real.log_nonneg (by norm_cast; omega)
    linarith

private lemma T_add_sub_le (a r : ℕ) :
    T (a + r) - T a ≤ (r : ℝ) * Real.log ((a + r : ℕ) : ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 : a + (r + 1) = (a + r) + 1 := by omega
    rw [h1, T_succ]
    have hlog_le : Real.log ((a + r : ℕ) : ℝ) ≤ Real.log (((a + r) + 1 : ℕ) : ℝ) := by
      rcases Nat.eq_zero_or_pos (a + r) with har | har
      · rw [har]
        simp
      · exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ (a + r))
    have hmul : (r : ℝ) * Real.log ((a + r : ℕ) : ℝ) ≤
        (r : ℝ) * Real.log (((a + r) + 1 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg r)
    have hcast : Real.log ((a + r : ℕ) + 1 : ℝ) = Real.log (((a + r) + 1 : ℕ) : ℝ) := by
      push_cast; rfl
    have hr1 : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; rfl
    rw [hcast, hr1]
    linarith

private lemma A30_mul_thirty_bounds (m : ℕ) (hm : 1 ≤ m) :
    30 * (m : ℝ) * C30 - 3 * Real.log (30 * m : ℝ) - 1 ≤ A30 (30 * m) ∧
      A30 (30 * m) ≤ 30 * (m : ℝ) * C30 + 2 * Real.log (30 * m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := by positivity
  have hA : A30 (30 * m) = T (30 * m) - T (15 * m) - T (10 * m) - T (6 * m) + T m := by
    unfold A30
    have e2 : 30 * m / 2 = 15 * m := by omega
    have e3 : 30 * m / 3 = 10 * m := by omega
    have e5 : 30 * m / 5 = 6 * m := by omega
    have e30 : 30 * m / 30 = m := by omega
    rw [e2, e3, e5, e30]
  rw [hA]
  have h30_lo := T_ge (30 * m) (by omega)
  have h30_hi := T_le (30 * m) (by omega)
  have h15_lo := T_ge (15 * m) (by omega)
  have h15_hi := T_le (15 * m) (by omega)
  have h10_lo := T_ge (10 * m) (by omega)
  have h10_hi := T_le (10 * m) (by omega)
  have h6_lo := T_ge (6 * m) (by omega)
  have h6_hi := T_le (6 * m) (by omega)
  have hm_lo := T_ge m hm
  have hm_hi := T_le m hm
  have hlog30 : Real.log ((30 * m : ℕ) : ℝ) =
      Real.log 2 + Real.log 3 + Real.log 5 + Real.log m := by
    have : ((30 * m : ℕ) : ℝ) = 2 * 3 * 5 * (m : ℝ) := by push_cast; ring
    rw [this, Real.log_mul (by positivity) hm_pos.ne',
        Real.log_mul (by positivity) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num)]
  have hlog15 : Real.log ((15 * m : ℕ) : ℝ) = Real.log 3 + Real.log 5 + Real.log m := by
    have : ((15 * m : ℕ) : ℝ) = 3 * 5 * (m : ℝ) := by push_cast; ring
    rw [this, Real.log_mul (by positivity) hm_pos.ne', Real.log_mul (by norm_num) (by norm_num)]
  have hlog10 : Real.log ((10 * m : ℕ) : ℝ) = Real.log 2 + Real.log 5 + Real.log m := by
    have : ((10 * m : ℕ) : ℝ) = 2 * 5 * (m : ℝ) := by push_cast; ring
    rw [this, Real.log_mul (by positivity) hm_pos.ne', Real.log_mul (by norm_num) (by norm_num)]
  have hlog6 : Real.log ((6 * m : ℕ) : ℝ) = Real.log 2 + Real.log 3 + Real.log m := by
    have : ((6 * m : ℕ) : ℝ) = 2 * 3 * (m : ℝ) := by push_cast; ring
    rw [this, Real.log_mul (by positivity) hm_pos.ne', Real.log_mul (by norm_num) (by norm_num)]
  have hmain :
      ((30 * m : ℕ) : ℝ) * Real.log ((30 * m : ℕ) : ℝ) -
        ((15 * m : ℕ) : ℝ) * Real.log ((15 * m : ℕ) : ℝ) -
        ((10 * m : ℕ) : ℝ) * Real.log ((10 * m : ℕ) : ℝ) -
        ((6 * m : ℕ) : ℝ) * Real.log ((6 * m : ℕ) : ℝ) +
        (m : ℝ) * Real.log m = 30 * (m : ℝ) * C30 := by
    rw [hlog30, hlog15, hlog10, hlog6]
    unfold C30
    push_cast
    ring
  have h15_le : Real.log ((15 * m : ℕ) : ℝ) ≤ Real.log (30 * m : ℝ) := by
    refine Real.log_le_log (by positivity) ?_
    push_cast; linarith
  have h10_le : Real.log ((10 * m : ℕ) : ℝ) ≤ Real.log (30 * m : ℝ) := by
    refine Real.log_le_log (by positivity) ?_
    push_cast; linarith
  have h6_le : Real.log ((6 * m : ℕ) : ℝ) ≤ Real.log (30 * m : ℝ) := by
    refine Real.log_le_log (by positivity) ?_
    push_cast; linarith
  have hm_le : Real.log (m : ℝ) ≤ Real.log (30 * m : ℝ) := by
    refine Real.log_le_log (by positivity) ?_
    linarith
  have hcast30 : Real.log ((30 * m : ℕ) : ℝ) = Real.log (30 * m : ℝ) := by push_cast; rfl
  constructor
  · have hlin :
        ((30 * m : ℕ) : ℝ) - ((15 * m : ℕ) : ℝ) - ((10 * m : ℕ) : ℝ) -
          ((6 * m : ℕ) : ℝ) + (m : ℝ) = 0 := by push_cast; ring
    linarith
  · have hlin :
        ((30 * m : ℕ) : ℝ) - ((15 * m : ℕ) : ℝ) - ((10 * m : ℕ) : ℝ) -
          ((6 * m : ℕ) : ℝ) + (m : ℝ) = 0 := by push_cast; ring
    linarith

private lemma A30_bounds (n : ℕ) (hn : 30 ≤ n) :
    C30 * n - 31 * Real.log n - 61 ≤ A30 n ∧ A30 n ≤ C30 * n + 31 * Real.log n := by
  set m := n / 30
  have hm : 1 ≤ m := by omega
  have hmul := A30_mul_thirty_bounds m hm
  have h30m_le : 30 * m ≤ n := by omega
  have hn_lt : n ≤ 30 * m + 29 := by omega
  have hlog_mono : ∀ a : ℕ, 1 ≤ a → a ≤ n → Real.log (a : ℝ) ≤ Real.log (n : ℝ) := fun a ha hle =>
    Real.log_le_log (by positivity) (by exact_mod_cast hle)
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hT_diff : ∀ a b r : ℕ, a ≤ b → b ≤ a + r → b ≤ n →
      0 ≤ T b - T a ∧ T b - T a ≤ (r : ℝ) * Real.log (n : ℝ) := by
    intro a b r hab hbar hbn
    constructor
    · linarith [T_mono hab]
    · have h1 : T b - T a ≤ ((b - a : ℕ) : ℝ) * Real.log (b : ℝ) := by
        have := T_add_sub_le a (b - a)
        rw [Nat.add_sub_cancel' hab] at this
        exact this
      have h2 : Real.log (b : ℝ) ≤ Real.log (n : ℝ) := by
        by_cases hb0 : b = 0
        · simp [hb0, hlog_nonneg]
        · exact hlog_mono b (by omega) hbn
      have h3 : ((b - a : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : b - a ≤ r)
      calc T b - T a ≤ ((b - a : ℕ) : ℝ) * Real.log (b : ℝ) := h1
        _ ≤ ((b - a : ℕ) : ℝ) * Real.log (n : ℝ) := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
        _ ≤ (r : ℝ) * Real.log (n : ℝ) := mul_le_mul_of_nonneg_right h3 hlog_nonneg
  have d0 := hT_diff (30 * m) n 29 (by omega) (by omega) le_rfl
  have d2 := hT_diff (15 * m) (n / 2) 14 (by omega) (by omega) (by omega)
  have d3 := hT_diff (10 * m) (n / 3) 9 (by omega) (by omega) (by omega)
  have d5 := hT_diff (6 * m) (n / 5) 5 (by omega) (by omega) (by omega)
  norm_num at d0 d2 d3 d5
  have hA_eq : A30 n - A30 (30 * m) =
      (T n - T (30 * m)) - (T (n / 2) - T (15 * m)) -
        (T (n / 3) - T (10 * m)) - (T (n / 5) - T (6 * m)) := by
    unfold A30
    have e2 : 30 * m / 2 = 15 * m := by omega
    have e3 : 30 * m / 3 = 10 * m := by omega
    have e5 : 30 * m / 5 = 6 * m := by omega
    have e30 : 30 * m / 30 = m := by omega
    have en30 : n / 30 = m := rfl
    rw [e2, e3, e5, e30, en30]
    ring
  have hlog30m : Real.log (30 * (m : ℝ)) ≤ Real.log (n : ℝ) := by
    have := hlog_mono (30 * m) (by omega) h30m_le
    push_cast at this
    exact this
  have hC30_pos : 0 ≤ C30 := by linarith [C30_ge_half]
  have hC30_hi : C30 ≤ 2 := C30_le_two
  have h30m_real : (30 * (m : ℝ)) ≤ (n : ℝ) := by exact_mod_cast h30m_le
  have hn_real : (n : ℝ) ≤ 30 * (m : ℝ) + 29 := by exact_mod_cast hn_lt
  constructor
  · have h1 : C30 * (n : ℝ) - 30 * (m : ℝ) * C30 ≤ 29 * 2 := by nlinarith
    linarith
  · have h1 : 30 * (m : ℝ) * C30 ≤ C30 * (n : ℝ) := by nlinarith
    linarith

private lemma prime_dvd_factorial_iff {p n : ℕ} (hp : p.Prime) : p ∣ n ! ↔ p ≤ n := by
  induction n with
  | zero =>
    simp only [Nat.factorial_zero, Nat.dvd_one]
    exact ⟨fun h => by have := hp.two_le; omega, fun h => by have := hp.two_le; omega⟩
  | succ n ih =>
    rw [Nat.factorial_succ, hp.dvd_mul, ih]
    constructor
    · rintro (h | h)
      · exact Nat.le_of_dvd (Nat.succ_pos n) h
      · omega
    · intro hle
      by_cases h : p ≤ n
      · exact Or.inr h
      · have heq : p = n + 1 := by omega
        exact Or.inl (heq ▸ dvd_refl _)

private lemma T_eq_sum_factorization (n : ℕ) :
    T n = ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, ((n !).factorization p : ℝ) * Real.log p := by
  unfold T
  have hprod : (n !) = ∏ p ∈ (n !).primeFactors, p ^ (n !).factorization p :=
    Nat.prod_primeFactors_pow_factorization (Nat.factorial_ne_zero n)
  have hsub : (n !).primeFactors ⊆ (Finset.Icc 1 n).filter Nat.Prime := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hp.1.pos, ?_⟩, hp.1⟩
    exact (prime_dvd_factorial_iff hp.1).mp hp.2.1
  have hprod2 : (n !) =
      ∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, p ^ (n !).factorization p := by
    conv_lhs => rw [hprod]
    refine Finset.prod_subset hsub fun p _ hpnot => ?_
    have h0 : (n !).factorization p = 0 := by
      by_contra hne
      exact hpnot (Finsupp.mem_support_iff.mpr hne)
    simp [h0]
  conv_lhs => rw [hprod2]
  rw [Nat.cast_prod, Real.log_prod]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [Nat.cast_pow, Real.log_pow]
  · intro p hp
    simp only [Finset.mem_filter] at hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.2.pos
    rw [Nat.cast_pow]
    exact pow_ne_zero _ hp_pos.ne'

private lemma chebyshev30_f_bounds (q : ℕ) :
    q / 2 + q / 3 + q / 5 ≤ q + q / 30 ∧
      q + q / 30 ≤ q / 2 + q / 3 + q / 5 + 1 ∧
      (1 ≤ q → q ≤ 5 → q + q / 30 = q / 2 + q / 3 + q / 5 + 1) := by
  omega

private lemma A30_le_psi (n : ℕ) : A30 n ≤ psi n := by
  unfold A30 psi
  have hrew : ∀ m ≤ n,
      T m = ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
        ((∑ j ∈ Finset.Ico 1 (n + 1), m / p ^ j : ℕ) : ℝ) * Real.log p := by
    intro m hm
    rw [T_eq_sum_factorization m]
    have hsub : (Finset.Icc 1 m).filter Nat.Prime ⊆ (Finset.Icc 1 n).filter Nat.Prime := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      exact ⟨⟨hp.1.1, le_trans hp.1.2 hm⟩, hp.2⟩
    rw [Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun p hp => ?_
      simp only [Finset.mem_filter] at hp
      have hlt : m < p ^ (n + 1) := lt_of_le_of_lt hm (lt_trans (Nat.lt_succ_self n)
        (pow_gt_of_prime hp.2 (n + 1)))
      rw [factorization_factorial_eq_sum hp.2 m (n + 1) hlt]
    · intro p hp hpnot
      simp only [Finset.mem_filter, Finset.mem_Icc] at hp hpnot
      have hp_prime : p.Prime := hp.2
      have hgt : m < p := by
        by_contra hle
        exact hpnot ⟨⟨hp.1.1, Nat.le_of_not_lt hle⟩, hp_prime⟩
      have hnd : ¬ p ∣ m ! := by
        rw [prime_dvd_factorial_iff hp_prime]
        omega
      have h0 : (m !).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hnd
      simp [h0]
  rw [hrew n le_rfl, hrew (n / 2) (Nat.div_le_self n 2),
      hrew (n / 3) (Nat.div_le_self n 3), hrew (n / 5) (Nat.div_le_self n 5),
      hrew (n / 30) (Nat.div_le_self n 30)]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p hp => ?_
  simp only [Finset.mem_filter, Finset.mem_Icc] at hp
  have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.2.one_le)
  have hcomb :
      (((∑ j ∈ Finset.Ico 1 (n + 1), n / p ^ j : ℕ) : ℝ) * Real.log p -
        ((∑ j ∈ Finset.Ico 1 (n + 1), (n / 2) / p ^ j : ℕ) : ℝ) * Real.log p -
        ((∑ j ∈ Finset.Ico 1 (n + 1), (n / 3) / p ^ j : ℕ) : ℝ) * Real.log p -
        ((∑ j ∈ Finset.Ico 1 (n + 1), (n / 5) / p ^ j : ℕ) : ℝ) * Real.log p +
        ((∑ j ∈ Finset.Ico 1 (n + 1), (n / 30) / p ^ j : ℕ) : ℝ) * Real.log p) =
      (∑ j ∈ Finset.Ico 1 (n + 1),
        (((n / p ^ j : ℕ) : ℝ) - ((n / p ^ j / 2 : ℕ) : ℝ) - ((n / p ^ j / 3 : ℕ) : ℝ) -
          ((n / p ^ j / 5 : ℕ) : ℝ) + ((n / p ^ j / 30 : ℕ) : ℝ))) * Real.log p := by
    have hdiv : ∀ c j : ℕ, (n / c) / p ^ j = (n / p ^ j) / c := fun c j => by
      rw [Nat.div_div_eq_div_mul, mul_comm, ← Nat.div_div_eq_div_mul]
    simp only [hdiv, Nat.cast_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  rw [hcomb]
  refine mul_le_mul_of_nonneg_right ?_ hlogp
  have hterm :
      ∑ j ∈ Finset.Ico 1 (n + 1),
        (((n / p ^ j : ℕ) : ℝ) - ((n / p ^ j / 2 : ℕ) : ℝ) - ((n / p ^ j / 3 : ℕ) : ℝ) -
          ((n / p ^ j / 5 : ℕ) : ℝ) + ((n / p ^ j / 30 : ℕ) : ℝ)) ≤
      ∑ j ∈ Finset.Ico 1 (n + 1), (if j ≤ Nat.log p n then (1 : ℝ) else 0) := by
    refine Finset.sum_le_sum fun j _ => ?_
    set q := n / p ^ j
    by_cases hj : j ≤ Nat.log p n
    · simp only [hj, ite_true]
      have hle := (chebyshev30_f_bounds q).2.1
      have hcast : (q : ℝ) + (q / 30 : ℕ) ≤ (q / 2 : ℕ) + (q / 3 : ℕ) + (q / 5 : ℕ) + 1 := by
        exact_mod_cast hle
      linarith
    · simp only [hj, ite_false]
      have hj' : Nat.log p n < j := Nat.lt_of_not_le hj
      have hq0 : q = 0 := Nat.div_eq_of_lt (Nat.lt_pow_of_log_lt hp.2.one_lt hj')
      simp [hq0]
  have hcnt :
      ∑ j ∈ Finset.Ico 1 (n + 1), (if j ≤ Nat.log p n then (1 : ℝ) else 0) = (Nat.log p n : ℝ) := by
    rw [Finset.sum_boole]
    have hlog_le : Nat.log p n ≤ n := by
      exact le_trans (Nat.log_le_self p n) le_rfl
    have hset : (Finset.Ico 1 (n + 1)).filter (fun j => j ≤ Nat.log p n) =
        Finset.Icc 1 (Nat.log p n) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]
      omega
    rw [hset, Nat.card_Icc]
    have : Nat.log p n + 1 - 1 = Nat.log p n := by omega
    rw [this]
  linarith

private lemma psi_sub_psi_div_six_le_A30 (n : ℕ) : psi n - psi (n / 6) ≤ A30 n := by
  unfold A30 psi
  have hsub6 : (Finset.Icc 1 (n / 6)).filter Nat.Prime ⊆ (Finset.Icc 1 n).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, le_trans hp.1.2 (Nat.div_le_self n 6)⟩, hp.2⟩
  have hpsi6 :
      ∑ p ∈ (Finset.Icc 1 (n / 6)).filter Nat.Prime, (Nat.log p (n / 6) : ℝ) * Real.log p =
      ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (Nat.log p (n / 6) : ℝ) * Real.log p := by
    refine Finset.sum_subset hsub6 fun p hp hpnot => ?_
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp hpnot
    have hp_prime : p.Prime := hp.2
    have hgt : n / 6 < p := by
      by_contra hle
      exact hpnot ⟨⟨hp.1.1, Nat.le_of_not_lt hle⟩, hp_prime⟩
    rw [Nat.log_eq_zero_iff.mpr (Or.inl hgt)]
    simp
  rw [hpsi6, ← Finset.sum_sub_distrib]
  have hrew : ∀ m ≤ n,
      T m = ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
        ((∑ j ∈ Finset.Ico 1 (n + 1), m / p ^ j : ℕ) : ℝ) * Real.log p := by
    intro m hm
    rw [T_eq_sum_factorization m]
    have hsub : (Finset.Icc 1 m).filter Nat.Prime ⊆ (Finset.Icc 1 n).filter Nat.Prime := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      exact ⟨⟨hp.1.1, le_trans hp.1.2 hm⟩, hp.2⟩
    rw [Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun p hp => ?_
      simp only [Finset.mem_filter] at hp
      have hlt : m < p ^ (n + 1) := lt_of_le_of_lt hm (lt_trans (Nat.lt_succ_self n)
        (pow_gt_of_prime hp.2 (n + 1)))
      rw [factorization_factorial_eq_sum hp.2 m (n + 1) hlt]
    · intro p hp hpnot
      simp only [Finset.mem_filter, Finset.mem_Icc] at hp hpnot
      have hp_prime : p.Prime := hp.2
      have hgt : m < p := by
        by_contra hle
        exact hpnot ⟨⟨hp.1.1, Nat.le_of_not_lt hle⟩, hp_prime⟩
      have hnd : ¬ p ∣ m ! := by rw [prime_dvd_factorial_iff hp_prime]; omega
      simp [Nat.factorization_eq_zero_of_not_dvd hnd]
  rw [hrew n le_rfl, hrew (n / 2) (Nat.div_le_self n 2),
      hrew (n / 3) (Nat.div_le_self n 3), hrew (n / 5) (Nat.div_le_self n 5),
      hrew (n / 30) (Nat.div_le_self n 30)]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p hp => ?_
  simp only [Finset.mem_filter, Finset.mem_Icc] at hp
  have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.2.one_le)
  have hcomb :
      (((∑ j ∈ Finset.Ico 1 (n + 1), n / p ^ j : ℕ) : ℝ) * Real.log p -
        ((∑ j ∈ Finset.Ico 1 (n + 1), (n / 2) / p ^ j : ℕ) : ℝ) * Real.log p -
        ((∑ j ∈ Finset.Ico 1 (n + 1), (n / 3) / p ^ j : ℕ) : ℝ) * Real.log p -
        ((∑ j ∈ Finset.Ico 1 (n + 1), (n / 5) / p ^ j : ℕ) : ℝ) * Real.log p +
        ((∑ j ∈ Finset.Ico 1 (n + 1), (n / 30) / p ^ j : ℕ) : ℝ) * Real.log p) =
      (∑ j ∈ Finset.Ico 1 (n + 1),
        (((n / p ^ j : ℕ) : ℝ) - ((n / p ^ j / 2 : ℕ) : ℝ) - ((n / p ^ j / 3 : ℕ) : ℝ) -
          ((n / p ^ j / 5 : ℕ) : ℝ) + ((n / p ^ j / 30 : ℕ) : ℝ))) * Real.log p := by
    have hdiv : ∀ c j : ℕ, (n / c) / p ^ j = (n / p ^ j) / c := fun c j => by
      rw [Nat.div_div_eq_div_mul, mul_comm, ← Nat.div_div_eq_div_mul]
    simp only [hdiv, Nat.cast_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  rw [hcomb, ← sub_mul]
  refine mul_le_mul_of_nonneg_right ?_ hlogp
  have hlog_mono : Nat.log p (n / 6) ≤ Nat.log p n :=
    Nat.log_mono_right (Nat.div_le_self n 6)
  have hlog_le : Nat.log p n ≤ n := Nat.log_le_self p n
  have hcnt :
      (Nat.log p n : ℝ) - (Nat.log p (n / 6) : ℝ) =
        ∑ j ∈ Finset.Ico 1 (n + 1),
          if Nat.log p (n / 6) < j ∧ j ≤ Nat.log p n then (1 : ℝ) else 0 := by
    rw [Finset.sum_boole]
    have hset : (Finset.Ico 1 (n + 1)).filter (fun j => Nat.log p (n / 6) < j ∧ j ≤ Nat.log p n) =
        Finset.Ioc (Nat.log p (n / 6)) (Nat.log p n) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Ioc]
      omega
    rw [hset, Nat.card_Ioc, Nat.cast_sub hlog_mono]
  rw [hcnt]
  refine Finset.sum_le_sum fun j _ => ?_
  set q := n / p ^ j
  by_cases hcond : Nat.log p (n / 6) < j ∧ j ≤ Nat.log p n
  · simp only [hcond, and_self, ite_true]
    have hq1 : 1 ≤ q := by
      have hpj_le : p ^ j ≤ n := Nat.pow_le_of_le_log (by omega) hcond.2
      exact (Nat.le_div_iff_mul_le (pow_pos hp.2.pos j)).mpr (by simpa using hpj_le)
    have hq5 : q ≤ 5 := by
      have hpj_gt : n / 6 < p ^ j := Nat.lt_pow_of_log_lt hp.2.one_lt hcond.1
      have h6 : n < 6 * p ^ j := by omega
      exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (pow_pos hp.2.pos j)).mpr (by linarith))
    have heq := (chebyshev30_f_bounds q).2.2 hq1 hq5
    have hcast : (q : ℝ) + (q / 30 : ℕ) = (q / 2 : ℕ) + (q / 3 : ℕ) + (q / 5 : ℕ) + 1 := by
      exact_mod_cast heq
    linarith
  · simp only [hcond, ite_false]
    have hge := (chebyshev30_f_bounds q).1
    have hcast : (q / 2 : ℕ) + (q / 3 : ℕ) + (q / 5 : ℕ) ≤ (q : ℝ) + (q / 30 : ℕ) := by
      exact_mod_cast hge
    linarith

/-- Chebyshev-30 lower bound: `C₃₀ * n - 31 * log n - 61 ≤ ψ(n)` for `n ≥ 30`. -/
lemma psi_ge_chebyshev30 (n : ℕ) (hn : 30 ≤ n) :
    C30 * n - 31 * Real.log n - 61 ≤ psi n :=
  le_trans (A30_bounds n hn).1 (A30_le_psi n)

/-- Chebyshev-30 upper bound: `ψ(n) ≤ (6/5) * C₃₀ * n + 200 * (log(n+2))^2 + 200`. -/
lemma psi_le_chebyshev30 (n : ℕ) :
    psi n ≤ (6 / 5 : ℝ) * C30 * n + 200 * (Real.log (n + 2 : ℝ)) ^ 2 + 200 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n < 30
    · unfold psi
      have hterm : ∀ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
          (Nat.log p n : ℝ) * Real.log p ≤ 5 := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_Icc] at hp
        have hpow : (p ^ Nat.log p n : ℝ) ≤ (32 : ℝ) := by
          have h1 : p ^ Nat.log p n ≤ n := Nat.pow_log_le_self p (by omega)
          have h2 : p ^ Nat.log p n ≤ 32 := by omega
          exact_mod_cast h2
        have hlog : Real.log ((p : ℝ) ^ Nat.log p n) ≤ Real.log (32 : ℝ) :=
          Real.log_le_log (pow_pos (Nat.cast_pos.mpr hp.2.pos) _) hpow
        rw [Real.log_pow] at hlog
        have h32 : Real.log (32 : ℝ) = 5 * Real.log 2 := by
          have : (32 : ℝ) = 2 ^ 5 := by norm_num
          rw [this, Real.log_pow]
          norm_num
        linarith [log_two_le_one]
      have hsum : ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (Nat.log p n : ℝ) * Real.log p ≤
          ((Finset.Icc 1 n).filter Nat.Prime).card * (5 : ℝ) := by
        calc ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (Nat.log p n : ℝ) * Real.log p
            ≤ ∑ _p ∈ (Finset.Icc 1 n).filter Nat.Prime, (5 : ℝ) := Finset.sum_le_sum hterm
          _ = ((Finset.Icc 1 n).filter Nat.Prime).card * 5 := by simp
      have hcard : (((Finset.Icc 1 n).filter Nat.Prime).card : ℝ) ≤ 30 := by
        have h1 : ((Finset.Icc 1 n).filter Nat.Prime).card ≤ (Finset.Icc 1 n).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        rw [Nat.card_Icc] at h1
        exact_mod_cast (by omega : ((Finset.Icc 1 n).filter Nat.Prime).card ≤ 30)
      have hC30 : 0 ≤ C30 := by linarith [C30_ge_half]
      have hsq : 0 ≤ (Real.log (n + 2 : ℝ)) ^ 2 := sq_nonneg _
      nlinarith
    · have hn' : 30 ≤ n := Nat.le_of_not_lt hn
      set m := n / 6
      have hm_lt : m < n := by omega
      have hih := ih m hm_lt
      have hstep := psi_sub_psi_div_six_le_A30 n
      have hA := (A30_bounds n hn').2
      have hC30 : 0 ≤ C30 := by linarith [C30_ge_half]
      have hm_real : (6 : ℝ) * m ≤ n := by exact_mod_cast (by omega : 6 * m ≤ n)
      have hmain : (6 / 5 : ℝ) * C30 * m + C30 * n ≤ (6 / 5 : ℝ) * C30 * n := by nlinarith
      have hlog_m : Real.log (m + 2 : ℝ) ≤ Real.log (n + 2 : ℝ) - 1 / 2 := by
        have h2m : (2 : ℝ) * (m + 2 : ℝ) ≤ (n + 2 : ℝ) := by
          exact_mod_cast (by omega : 2 * (m + 2) ≤ n + 2)
        have hle := Real.log_le_log (by positivity) h2m
        rw [Real.log_mul (by norm_num) (by positivity)] at hle
        linarith [log_two_ge_half]
      have hlog_m_nn : 0 ≤ Real.log (m + 2 : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m + 2))
      have hsq : (Real.log (m + 2 : ℝ)) ^ 2 ≤ (Real.log (n + 2 : ℝ) - 1 / 2) ^ 2 := by
        nlinarith
      have hlog_n_ge : (5 / 2 : ℝ) ≤ Real.log (n + 2 : ℝ) := by
        have h32 : (32 : ℝ) ≤ (n + 2 : ℝ) := by exact_mod_cast (by omega : 32 ≤ n + 2)
        have hle := Real.log_le_log (by norm_num) h32
        have h32eq : Real.log (32 : ℝ) = 5 * Real.log 2 := by
          have : (32 : ℝ) = 2 ^ 5 := by norm_num
          rw [this, Real.log_pow]; norm_num
        linarith [log_two_ge_half]
      have hlog_n_le : Real.log (n : ℝ) ≤ Real.log (n + 2 : ℝ) :=
        Real.log_le_log (by positivity) (by linarith)
      nlinarith

private lemma theta_le_psi (n : ℕ) : theta n ≤ psi n := by
  unfold theta psi
  refine Finset.sum_le_sum fun p hp => ?_
  simp only [Finset.mem_filter, Finset.mem_Icc] at hp
  have hlog1 : 1 ≤ Nat.log p n := Nat.le_log_of_pow_le hp.2.one_lt (by simpa using hp.1.2)
  have hlog1' : (1 : ℝ) ≤ (Nat.log p n : ℝ) := by exact_mod_cast hlog1
  have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.2.one_le)
  nlinarith

private lemma psi_sub_theta_le (n : ℕ) (hn : 1 ≤ n) :
    psi n - theta n ≤ (Nat.sqrt n : ℝ) * Real.log n := by
  unfold psi theta
  rw [← Finset.sum_sub_distrib]
  have hsplit :
      ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
        ((Nat.log p n : ℝ) * Real.log p - Real.log p) ≤
      ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
        if p ≤ Nat.sqrt n then Real.log (n : ℝ) else 0 := by
    refine Finset.sum_le_sum fun p hp => ?_
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp
    by_cases hsq : p ≤ Nat.sqrt n
    · simp only [hsq, ite_true]
      have hpow : (p ^ Nat.log p n : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self p (by omega)
      have hle := Real.log_le_log (pow_pos (Nat.cast_pos.mpr hp.2.pos) _) hpow
      rw [Real.log_pow] at hle
      have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.2.one_le)
      linarith
    · simp only [hsq, ite_false]
      have hsq' : Nat.sqrt n < p := Nat.lt_of_not_le hsq
      have hlt : n < p ^ 2 := by
        have h1 : Nat.sqrt n + 1 ≤ p := hsq'
        have h2 : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
        nlinarith
      have hlog_eq : Nat.log p n = 1 := by
        have hge : 1 ≤ Nat.log p n := Nat.le_log_of_pow_le hp.2.one_lt (by simpa using hp.1.2)
        have hlt2 : Nat.log p n < 2 := Nat.log_lt_of_lt_pow (by omega) hlt
        omega
      simp [hlog_eq]
  calc ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
          ((Nat.log p n : ℝ) * Real.log p - Real.log p)
      ≤ ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
          if p ≤ Nat.sqrt n then Real.log (n : ℝ) else 0 := hsplit
    _ = (((Finset.Icc 1 n).filter Nat.Prime).filter (fun p => p ≤ Nat.sqrt n)).card *
          Real.log (n : ℝ) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Nat.sqrt n : ℝ) * Real.log (n : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg (by exact_mod_cast hn))
        have hsub : ((Finset.Icc 1 n).filter Nat.Prime).filter (fun p => p ≤ Nat.sqrt n) ⊆
            Finset.Icc 1 (Nat.sqrt n) := by
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
          exact ⟨hp.1.1.1, hp.2⟩
        have hcard := Finset.card_le_card hsub
        rw [Nat.card_Icc] at hcard
        exact_mod_cast (by omega :
          (((Finset.Icc 1 n).filter Nat.Prime).filter (fun p => p ≤ Nat.sqrt n)).card ≤
            Nat.sqrt n)

private lemma log_le_four_sqrt_sqrt (x : ℝ) (hx : 1 ≤ x) :
    Real.log x ≤ 4 * Real.sqrt (Real.sqrt x) := by
  have hx0 : 0 ≤ x := by linarith
  have hs1 : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
  have hs2 : 0 < Real.sqrt (Real.sqrt x) := Real.sqrt_pos.mpr hs1
  have h1 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    conv_lhs => rw [← Real.sq_sqrt hx0, Real.log_pow]
    norm_num
  have h2 : Real.log (Real.sqrt x) = 2 * Real.log (Real.sqrt (Real.sqrt x)) := by
    conv_lhs => rw [← Real.sq_sqrt hs1.le, Real.log_pow]
    norm_num
  have h3 := Real.log_le_sub_one_of_pos hs2
  linarith

/-- Lower bound on `#(primes in (a, b])` via Chebyshev-30 when `b / a > 6 / 5`. -/
private lemma card_primes_Ioc_ge_of_theta {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    {c : ℝ} (hc : c ≤ theta b - theta a) :
    c ≤ (((Finset.Ioc a b).filter Nat.Prime).card : ℝ) * Real.log (b : ℝ) := by
  have hdiff : theta b - theta a =
      ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, Real.log (p : ℝ) := by
    unfold theta
    have hunion : (Finset.Icc 1 b).filter Nat.Prime =
        (Finset.Icc 1 a).filter Nat.Prime ∪ (Finset.Ioc a b).filter Nat.Prime := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]
      constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩
        by_cases hpa : p ≤ a
        · exact Or.inl ⟨⟨h1, hpa⟩, hp⟩
        · exact Or.inr ⟨⟨Nat.lt_of_not_le hpa, h2⟩, hp⟩
      · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
        · exact ⟨⟨h1, le_trans h2 hab⟩, hp⟩
        · exact ⟨⟨le_trans ha (le_of_lt h1), h2⟩, hp⟩
    have hdisj : Disjoint ((Finset.Icc 1 a).filter Nat.Prime)
        ((Finset.Ioc a b).filter Nat.Prime) := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
      omega
    rw [hunion, Finset.sum_union hdisj]
    ring
  have hle : ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, Real.log (p : ℝ) ≤
      (((Finset.Ioc a b).filter Nat.Prime).card : ℝ) * Real.log (b : ℝ) := by
    calc ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, Real.log (p : ℝ)
        ≤ ∑ _p ∈ (Finset.Ioc a b).filter Nat.Prime, Real.log (b : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
          exact Real.log_le_log (Nat.cast_pos.mpr hp.2.pos) (by exact_mod_cast hp.1.2)
      _ = (((Finset.Ioc a b).filter Nat.Prime).card : ℝ) * Real.log (b : ℝ) := by simp
  linarith

private lemma err_le_small_linear (y : ℝ) (hy : (10 ^ 16 : ℝ) ≤ y) :
    (31 * Real.log y + 61 + Real.sqrt y * Real.log y +
      200 * (Real.log (y + 2)) ^ 2 + 200) ≤ y / 1000 := by
  have hy1 : 1 ≤ y := by linarith
  have hy2 : 1 ≤ y + 2 := by linarith
  have hs : (10 ^ 8 : ℝ) ≤ Real.sqrt y := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    norm_num
    linarith
  have hss : (10 ^ 4 : ℝ) ≤ Real.sqrt (Real.sqrt y) := by
    rw [Real.le_sqrt (by norm_num) (Real.sqrt_nonneg y)]
    norm_num at hs ⊢
    linarith
  have hlog1 : Real.log y ≤ 4 * Real.sqrt (Real.sqrt y) := log_le_four_sqrt_sqrt y hy1
  have hlog2 : Real.log (y + 2) ≤ 4 * Real.sqrt (Real.sqrt (y + 2)) :=
    log_le_four_sqrt_sqrt (y + 2) hy2
  have hsq2 : (Real.log (y + 2)) ^ 2 ≤ 16 * Real.sqrt (y + 2) := by
    have hnn : 0 ≤ Real.log (y + 2) := Real.log_nonneg hy2
    have h1 : (Real.log (y + 2)) ^ 2 ≤ (4 * Real.sqrt (Real.sqrt (y + 2))) ^ 2 := by nlinarith
    have h2 : (4 * Real.sqrt (Real.sqrt (y + 2))) ^ 2 = 16 * Real.sqrt (y + 2) := by
      rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
      norm_num
    linarith
  have hsqrt_y2 : Real.sqrt (y + 2) ≤ 2 * Real.sqrt y := by
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have : y + 2 ≤ 4 * y := by linarith
    calc Real.sqrt (y + 2) ≤ Real.sqrt (4 * y) := Real.sqrt_le_sqrt this
      _ = Real.sqrt 4 * Real.sqrt y := Real.sqrt_mul (by norm_num) y
      _ = 2 * Real.sqrt y := by rw [h4]
  have hterm1 : Real.sqrt y * Real.log y ≤ 4 * y / 10 ^ 4 := by
    have hmul1 : Real.sqrt y * Real.log y ≤ Real.sqrt y * (4 * Real.sqrt (Real.sqrt y)) :=
      mul_le_mul_of_nonneg_left hlog1 (Real.sqrt_nonneg y)
    have hmul2 : (10 ^ 4 : ℝ) * (Real.sqrt y * Real.sqrt (Real.sqrt y)) ≤ y := by
      have hss_sq : Real.sqrt (Real.sqrt y) * Real.sqrt (Real.sqrt y) = Real.sqrt y :=
        Real.mul_self_sqrt (Real.sqrt_nonneg y)
      have hs_sq : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt (by linarith)
      nlinarith [Real.sqrt_nonneg y, Real.sqrt_nonneg (Real.sqrt y)]
    linarith
  have hterm2 : Real.sqrt y ≤ y / 10 ^ 8 := by
    have hs_sq : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt (by linarith)
    nlinarith [Real.sqrt_nonneg y]
  have hterm3 : Real.sqrt (Real.sqrt y) ≤ y / 10 ^ 12 := by
    have hss_le_s : Real.sqrt (Real.sqrt y) ≤ Real.sqrt y / 10 ^ 4 := by
      have hss_sq : Real.sqrt (Real.sqrt y) * Real.sqrt (Real.sqrt y) = Real.sqrt y :=
        Real.mul_self_sqrt (Real.sqrt_nonneg y)
      nlinarith [Real.sqrt_nonneg (Real.sqrt y)]
    linarith
  linarith

/-- For `X ≥ 10^16`, there are at least `X / (100 * log (2 * X))` primes in `(X, 5 * X / 4]`. -/
lemma card_primes_p_ge (X : ℕ) (hX : 10 ^ 16 ≤ X) :
    (X : ℝ) / (100 * Real.log (2 * X : ℝ)) ≤
      (((Finset.Ioc X (5 * X / 4)).filter Nat.Prime).card : ℝ) := by
  set b := 5 * X / 4
  have hb30 : 30 ≤ b := by omega
  have hX30 : 30 ≤ X := by omega
  have hb_ge : (5 / 4 : ℝ) * X - 1 ≤ (b : ℝ) := by
    have : 5 * X ≤ 4 * b + 3 := by omega
    have hcast : (5 : ℝ) * X ≤ 4 * b + 3 := by exact_mod_cast this
    linarith
  have hb_le : (b : ℝ) ≤ (5 / 4 : ℝ) * X := by
    have : 4 * b ≤ 5 * X := by omega
    have hcast : (4 : ℝ) * b ≤ 5 * X := by exact_mod_cast this
    linarith
  have hpsi_b := psi_ge_chebyshev30 b hb30
  have hth_b := psi_sub_theta_le b (by omega)
  have hpsi_X := psi_le_chebyshev30 X
  have hth_X := theta_le_psi X
  have hsq_b : (Nat.sqrt b : ℝ) ≤ Real.sqrt (b : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
    exact_mod_cast Nat.sqrt_le b
  have hlog_b_nn : 0 ≤ Real.log (b : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ b))
  have hsq_mul : (Nat.sqrt b : ℝ) * Real.log (b : ℝ) ≤ Real.sqrt (b : ℝ) * Real.log (b : ℝ) :=
    mul_le_mul_of_nonneg_right hsq_b hlog_b_nn
  have herr_b := err_le_small_linear (b : ℝ) (by exact_mod_cast (by omega : 10 ^ 16 ≤ b))
  have hlog_X2 : Real.log ((X : ℝ) + 2) ≤ Real.log ((b : ℝ) + 2) :=
    Real.log_le_log (by positivity) (by exact_mod_cast (by omega : X + 2 ≤ b + 2))
  have hlog_X2_nn : 0 ≤ Real.log ((X : ℝ) + 2) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X + 2))
  have hsq_X2 : (Real.log ((X : ℝ) + 2)) ^ 2 ≤ (Real.log ((b : ℝ) + 2)) ^ 2 := by nlinarith
  have hC30_lo := C30_ge_half
  have hC30_hi := C30_le_two
  have hX_real : (10 ^ 16 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have htheta_diff : (X : ℝ) / 100 ≤ theta b - theta X := by
    have h1 : C30 * (b : ℝ) - (6 / 5 : ℝ) * C30 * (X : ℝ) ≥ (1 / 20 : ℝ) * C30 * X - C30 := by
      nlinarith
    have h2 : (1 / 20 : ℝ) * C30 * X ≥ (1 / 40 : ℝ) * X := by nlinarith
    have h3 : (b : ℝ) / 1000 ≤ (5 / 4000 : ℝ) * X := by linarith
    linarith
  have hcard := card_primes_Ioc_ge_of_theta (by omega : 1 ≤ X) (by omega : X ≤ b) htheta_diff
  have hlog_b_le : Real.log (b : ℝ) ≤ Real.log (2 * (X : ℝ)) :=
    Real.log_le_log (by positivity) (by linarith)
  have hlog2X_pos : 0 < Real.log (2 * (X : ℝ)) :=
    Real.log_pos (by linarith)
  have hcard2 : (X : ℝ) / 100 ≤
      (((Finset.Ioc X b).filter Nat.Prime).card : ℝ) * Real.log (2 * (X : ℝ)) := by
    calc (X : ℝ) / 100
        ≤ (((Finset.Ioc X b).filter Nat.Prime).card : ℝ) * Real.log (b : ℝ) := hcard
      _ ≤ (((Finset.Ioc X b).filter Nat.Prime).card : ℝ) * Real.log (2 * (X : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_b_le (Nat.cast_nonneg _)
  rw [div_le_iff₀ (by positivity : 0 < 100 * Real.log (2 * (X : ℝ)))]
  linarith

/-- For `p ≥ max (10^16) (100 * k + 200)`, there are at least `p / (20 * log (2 * p))`
primes `q` satisfying `3 * p + 2 * k + 2 < 2 * q` and `q + k + 1 < 2 * p`. -/
lemma card_primes_q_ge (k p : ℕ) (hp1 : 10 ^ 16 ≤ p) (hp2 : 100 * k + 200 ≤ p) :
    (p : ℝ) / (20 * Real.log (2 * p : ℝ)) ≤
      (((Finset.Ioc ((3 * p + 2 * k + 2) / 2) (2 * p - k - 2)).filter Nat.Prime).card : ℝ) := by
  set a := (3 * p + 2 * k + 2) / 2
  set b := 2 * p - k - 2
  have ha30 : 30 ≤ a := by omega
  have hb30 : 30 ≤ b := by omega
  have hab : a ≤ b := by omega
  have ha_le : (a : ℝ) ≤ (3 / 2 : ℝ) * p + (k : ℝ) + 1 := by
    have : 2 * a ≤ 3 * p + 2 * k + 2 := by omega
    have hcast : (2 : ℝ) * a ≤ 3 * p + 2 * k + 2 := by exact_mod_cast this
    linarith
  have hb_ge : (2 : ℝ) * p - (k : ℝ) - 2 ≤ (b : ℝ) := by
    have : b + k + 2 = 2 * p := by omega
    have hcast : (b : ℝ) + k + 2 = 2 * p := by exact_mod_cast this
    linarith
  have hb_le : (b : ℝ) ≤ 2 * (p : ℝ) := by exact_mod_cast (by omega : b ≤ 2 * p)
  have hk_le : (k : ℝ) + 2 ≤ (p : ℝ) / 100 := by
    have hcast : (100 : ℝ) * k + 200 ≤ p := by exact_mod_cast hp2
    linarith
  have hpsi_b := psi_ge_chebyshev30 b hb30
  have hth_b := psi_sub_theta_le b (by omega)
  have hpsi_a := psi_le_chebyshev30 a
  have hth_a := theta_le_psi a
  have hsq_b : (Nat.sqrt b : ℝ) ≤ Real.sqrt (b : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
    exact_mod_cast Nat.sqrt_le b
  have hlog_b_nn : 0 ≤ Real.log (b : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ b))
  have hsq_mul : (Nat.sqrt b : ℝ) * Real.log (b : ℝ) ≤ Real.sqrt (b : ℝ) * Real.log (b : ℝ) :=
    mul_le_mul_of_nonneg_right hsq_b hlog_b_nn
  have herr_b := err_le_small_linear (b : ℝ) (by exact_mod_cast (by omega : 10 ^ 16 ≤ b))
  have hlog_a2 : Real.log ((a : ℝ) + 2) ≤ Real.log ((b : ℝ) + 2) :=
    Real.log_le_log (by positivity) (by exact_mod_cast (by omega : a + 2 ≤ b + 2))
  have hlog_a2_nn : 0 ≤ Real.log ((a : ℝ) + 2) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ a + 2))
  have hsq_a2 : (Real.log ((a : ℝ) + 2)) ^ 2 ≤ (Real.log ((b : ℝ) + 2)) ^ 2 := by nlinarith
  have hC30_lo := C30_ge_half
  have hC30_hi := C30_le_two
  have htheta_diff : (p : ℝ) / 20 ≤ theta b - theta a := by
    have h1 : C30 * (b : ℝ) - (6 / 5 : ℝ) * C30 * (a : ℝ) ≥
        (1 / 5 : ℝ) * C30 * p - (11 / 5 : ℝ) * C30 * ((k : ℝ) + 2) := by
      nlinarith
    have h2 : (1 / 5 : ℝ) * C30 * p ≥ (1 / 10 : ℝ) * p := by nlinarith
    have h3 : (11 / 5 : ℝ) * C30 * ((k : ℝ) + 2) ≤ (22 / 5 : ℝ) * ((p : ℝ) / 100) := by nlinarith
    have h4 : (b : ℝ) / 1000 ≤ (2 / 1000 : ℝ) * p := by linarith
    linarith
  have hcard := card_primes_Ioc_ge_of_theta (by omega : 1 ≤ a) hab htheta_diff
  have hlog_b_le : Real.log (b : ℝ) ≤ Real.log (2 * (p : ℝ)) :=
    Real.log_le_log (by positivity) hb_le
  have hp_gt1 : (1 : ℝ) < 2 * (p : ℝ) := by
    have h1 : (1 : ℕ) < 2 * p := by omega
    exact_mod_cast h1
  have hlog2p_pos : 0 < Real.log (2 * (p : ℝ)) := Real.log_pos hp_gt1
  have hcard2 : (p : ℝ) / 20 ≤
      (((Finset.Ioc a b).filter Nat.Prime).card : ℝ) * Real.log (2 * (p : ℝ)) := by
    calc (p : ℝ) / 20
        ≤ (((Finset.Ioc a b).filter Nat.Prime).card : ℝ) * Real.log (b : ℝ) := hcard
      _ ≤ (((Finset.Ioc a b).filter Nat.Prime).card : ℝ) * Real.log (2 * (p : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_b_le (Nat.cast_nonneg _)
  rw [div_le_iff₀ (by positivity : 0 < 20 * Real.log (2 * (p : ℝ)))]
  linarith

end Chebyshev30

/-! ### Section 6: Pigeonhole Existence & Main Infinitude Theorems -/

section MainTheorems

private lemma exists_gt_factorial_dvd_of_params
    (k N₀ D t Bmax K_bad M_min X : ℕ)
    (hk : 1 ≤ k)
    (hD : D = 2 * (2 * k + 1) * (k + 2) + (2 * k + 1))
    (ht : t = D + 3)
    (hBmax : Bmax = (2 * k) ^ 2)
    (hBmax_ge : 4 ≤ Bmax)
    (hK_bad : K_bad = (2 * k) * (2 ^ D * 2 ^ t * t ! * Bmax ^ t * (4 * Bmax)))
    (hM_t : 2 * t ≤ M_min)
    (hM_big : 2000 * K_bad * Bmax * Bmax < M_min)
    (hM_10 : 10 ≤ M_min)
    (hX_eq : X = Bmax ^ M_min)
    (hX16 : 10 ^ 16 ≤ X)
    (hXk : 100 * k + 200 ≤ X)
    (hXN : N₀ < X) :
    ∃ n : ℕ, N₀ < n ∧ (n + k)! * (n + 1)! ∣ (2 * n)! := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by
    have : 0 < X := by omega
    exact_mod_cast this
  have h2X_gt1 : (1 : ℝ) < 2 * (X : ℝ) := by
    have : 1 < 2 * X := by omega
    exact_mod_cast this
  have h4X_gt1 : (1 : ℝ) < 4 * (X : ℝ) := by
    have : 1 < 4 * X := by omega
    exact_mod_cast this
  have hlog2X_pos : 0 < Real.log (2 * (X : ℝ)) := Real.log_pos h2X_gt1
  have hlog4X_pos : 0 < Real.log (4 * (X : ℝ)) := Real.log_pos h4X_gt1
  -- Define candidate semiprimes n = p * q - 1
  set P := (Finset.Ioc X (5 * X / 4)).filter Nat.Prime
  set Q : ℕ → Finset ℕ := fun p =>
    (Finset.Ioc ((3 * p + 2 * k + 2) / 2) (2 * p - k - 2)).filter Nat.Prime
  set Pairs := P.sigma Q
  set Cand := Pairs.image (fun pq => pq.1 * pq.2 - 1)
  -- Injectivity of (p, q) ↦ p * q - 1 on Pairs
  have hinj : Set.InjOn (fun pq : Σ _ : ℕ, ℕ => pq.1 * pq.2 - 1) (Pairs : Set (Σ _ : ℕ, ℕ)) := by
    intro a ha b hb heq
    simp only [Finset.mem_coe, Pairs, Finset.mem_sigma, P, Q, Finset.mem_filter,
      Finset.mem_Ioc] at ha hb
    have hpa : a.1.Prime := ha.1.2
    have hqa : a.2.Prime := ha.2.2
    have hpb : b.1.Prime := hb.1.2
    have hqb : b.2.Prime := hb.2.2
    have hlt_a : a.1 < a.2 := by omega
    have hlt_b : b.1 < b.2 := by omega
    have hpos_a : 1 ≤ a.1 * a.2 := Nat.mul_pos hpa.pos hqa.pos
    have hpos_b : 1 ≤ b.1 * b.2 := Nat.mul_pos hpb.pos hqb.pos
    have hmul : a.1 * a.2 = b.1 * b.2 := by
      have ha1 := Nat.sub_add_cancel hpos_a
      have hb1 := Nat.sub_add_cancel hpos_b
      have heq' : a.1 * a.2 - 1 + 1 = b.1 * b.2 - 1 + 1 := congrArg (· + 1) heq
      rw [ha1, hb1] at heq'
      exact heq'
    have hdvd : a.1 ∣ b.1 * b.2 := ⟨a.2, hmul.symm⟩
    rcases hpa.dvd_mul.mp hdvd with h1 | h2
    · have hp_eq : a.1 = b.1 := (Nat.prime_dvd_prime_iff_eq hpa hpb).mp h1
      have hq_eq : a.2 = b.2 := Nat.eq_of_mul_eq_mul_left hpa.pos (by rw [← hp_eq] at hmul; exact hmul)
      cases a; cases b; simp_all
    · have h12 : a.1 = b.2 := (Nat.prime_dvd_prime_iff_eq hpa hqb).mp h2
      have h21 : a.2 = b.1 := Nat.eq_of_mul_eq_mul_left hpa.pos
        (by rw [mul_comm b.1 b.2, ← h12] at hmul; exact hmul)
      omega
  have hCand_card : Cand.card = Pairs.card := Finset.card_image_of_injOn hinj
  -- Lower bound on #Cand
  have hPairs_lo : (X : ℝ) ^ 2 / (2000 * (Real.log (4 * X : ℝ)) ^ 2) ≤ (Cand.card : ℝ) := by
    rw [hCand_card, Finset.card_sigma, Nat.cast_sum]
    have hP_lo : (X : ℝ) / (100 * Real.log (4 * X : ℝ)) ≤ (P.card : ℝ) := by
      have h1 := card_primes_p_ge X hX16
      have hlog_le : Real.log (2 * (X : ℝ)) ≤ Real.log (4 * (X : ℝ)) :=
        Real.log_le_log (by linarith) (by linarith)
      have h2 : (X : ℝ) / (100 * Real.log (4 * X : ℝ)) ≤
          (X : ℝ) / (100 * Real.log (2 * X : ℝ)) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg X)
          (by linarith : 0 < 100 * Real.log (2 * (X : ℝ)))
          (by linarith)
      exact le_trans h2 h1
    have hQ_lo : ∀ p ∈ P, (X : ℝ) / (20 * Real.log (4 * X : ℝ)) ≤ ((Q p).card : ℝ) := by
      intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_Ioc] at hp
      have h1 := card_primes_q_ge k p (by omega) (by omega)
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.2.pos
      have hp_gt1 : (1 : ℝ) < 2 * (p : ℝ) := by
        have : 1 < 2 * p := by omega
        exact_mod_cast this
      have hlog2p_pos : 0 < Real.log (2 * (p : ℝ)) := Real.log_pos hp_gt1
      have hp_le : 2 * (p : ℝ) ≤ 4 * (X : ℝ) := by
        have : 2 * p ≤ 4 * X := by omega
        exact_mod_cast this
      have hlog_le : Real.log (2 * (p : ℝ)) ≤ Real.log (4 * (X : ℝ)) :=
        Real.log_le_log (by linarith) hp_le
      have hXp : (X : ℝ) ≤ (p : ℝ) := by exact_mod_cast (le_of_lt hp.1.1)
      have h2 : (X : ℝ) / (20 * Real.log (4 * X : ℝ)) ≤
          (p : ℝ) / (20 * Real.log (2 * p : ℝ)) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        have : (X : ℝ) * Real.log (2 * (p : ℝ)) ≤ (p : ℝ) * Real.log (4 * (X : ℝ)) :=
          mul_le_mul hXp hlog_le hlog2p_pos.le hp_pos.le
        linarith
      exact le_trans h2 h1
    calc (X : ℝ) ^ 2 / (2000 * (Real.log (4 * X : ℝ)) ^ 2)
        = ((X : ℝ) / (100 * Real.log (4 * X : ℝ))) *
            ((X : ℝ) / (20 * Real.log (4 * X : ℝ))) := by ring
      _ ≤ (P.card : ℝ) * ((X : ℝ) / (20 * Real.log (4 * X : ℝ))) :=
          mul_le_mul_of_nonneg_right hP_lo (by positivity)
      _ = ∑ _p ∈ P, ((X : ℝ) / (20 * Real.log (4 * X : ℝ))) := by simp
      _ ≤ ∑ p ∈ P, ((Q p).card : ℝ) := Finset.sum_le_sum hQ_lo
  -- Define BadAll covering all primes r ≤ 2*k
  set smallPrimes := (Finset.Icc 1 (2 * k)).filter Nat.Prime
  set Mr : ℕ → ℕ := fun r => Nat.log (r ^ 2) (4 * X ^ 2) + 1
  set BadAll := smallPrimes.biUnion (fun r => badSet (r ^ 2) ((r ^ 2 + 1) / 2) (Mr r) D)
  -- Upper bound on #BadAll
  have hBad_hi : (BadAll.card : ℝ) < (Cand.card : ℝ) := by
    have hBmax_pos : (0 : ℝ) < (Bmax : ℝ) := by
      have : 0 < Bmax := by omega
      exact_mod_cast this
    have hMmin_pos : (0 : ℝ) < (M_min : ℝ) := by
      have : 0 < M_min := by omega
      exact_mod_cast this
    have hlog4X_le : Real.log (4 * (X : ℝ)) ≤ (M_min : ℝ) * Bmax := by
      have h1 : Real.log (4 * (X : ℝ)) = Real.log 4 + (M_min : ℝ) * Real.log (Bmax : ℝ) := by
        rw [hX_eq, Nat.cast_pow, Real.log_mul (by norm_num) (pow_ne_zero _ hBmax_pos.ne'),
            Real.log_pow]
      have hlog4 : Real.log (4 : ℝ) ≤ 4 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4); linarith
      have hlogB : Real.log (Bmax : ℝ) ≤ (Bmax : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos hBmax_pos
      have hM_ge : (10 : ℝ) ≤ M_min := by exact_mod_cast hM_10
      nlinarith
    have hMr_ge : ∀ r ∈ smallPrimes, 2 * t ≤ Mr r ∧ M_min ≤ Mr r := by
      intro r hr
      simp only [smallPrimes, Finset.mem_filter, Finset.mem_Icc] at hr
      have hr2_le : r ^ 2 ≤ Bmax := by
        rw [hBmax]
        exact Nat.pow_le_pow_left hr.1.2 2
      have hpow_le : (r ^ 2) ^ M_min ≤ 4 * X ^ 2 := by
        calc (r ^ 2) ^ M_min ≤ Bmax ^ M_min := Nat.pow_le_pow_left hr2_le M_min
          _ = X := hX_eq.symm
          _ ≤ 4 * X ^ 2 := by
              have hX1 : 1 ≤ X := by omega
              calc X = 1 * X := (one_mul X).symm
                _ ≤ X * X := Nat.mul_le_mul_right X hX1
                _ = X ^ 2 := (sq X).symm
                _ ≤ 4 * X ^ 2 := Nat.le_mul_of_pos_left _ (by decide)
      have hr2_gt1 : 1 < r ^ 2 := by
        have h2 := hr.2.two_le
        have : 2 ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left h2 2
        omega
      have hlog_ge : M_min ≤ Nat.log (r ^ 2) (4 * X ^ 2) :=
        Nat.le_log_of_pow_le hr2_gt1 hpow_le
      exact ⟨by simp only [Mr]; omega, by simp only [Mr]; omega⟩
    have hterm_le : ∀ r ∈ smallPrimes,
        ((badSet (r ^ 2) ((r ^ 2 + 1) / 2) (Mr r) D).card : ℝ) ≤
          ((2 ^ D * 2 ^ t * t ! * Bmax ^ t * (4 * Bmax) : ℕ) : ℝ) * (X : ℝ) ^ 2 / (M_min : ℝ) ^ 3 := by
      intro r hr_mem
      have hr := hr_mem
      simp only [smallPrimes, Finset.mem_filter, Finset.mem_Icc] at hr
      set B := r ^ 2
      set M := Mr r
      have hB4 : 4 ≤ B := by
        have : 2 ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left hr.2.two_le 2
        simpa using this
      have hB_le : B ≤ Bmax := by rw [hBmax]; exact Nat.pow_le_pow_left hr.1.2 2
      have hu_lt : (B + 1) / 2 < B := by omega
      have hM_info := hMr_ge r hr_mem
      have hcard1 : (badSet B ((B + 1) / 2) M D).card ≤ (M + 1) ^ D * (B - 1) ^ M :=
        card_badSet_le B ((B + 1) / 2) M D (by omega) hu_lt
      have hM1 : M + 1 ≤ 2 * M := by omega
      have hBM_le : B ^ M ≤ 4 * B * X ^ 2 := by
        have h4X2_ne : 4 * X ^ 2 ≠ 0 := by
          have : 0 < X := by omega
          positivity
        have h1 : B ^ Nat.log B (4 * X ^ 2) ≤ 4 * X ^ 2 :=
          Nat.pow_log_le_self B h4X2_ne
        have hMeq : M = Nat.log B (4 * X ^ 2) + 1 := rfl
        calc B ^ M = B ^ (Nat.log B (4 * X ^ 2)) * B := by rw [hMeq, pow_succ]
          _ ≤ (4 * X ^ 2) * B := Nat.mul_le_mul_right B h1
          _ = 4 * B * X ^ 2 := by ring
      have hdecay := pow_mul_pred_pow_le B t M (by omega) hM_info.1
      have hnat :
          M ^ 3 * (badSet B ((B + 1) / 2) M D).card ≤
            (2 ^ D * 2 ^ t * t ! * Bmax ^ t * (4 * Bmax)) * X ^ 2 := by
        have hstep1 : M ^ 3 * (badSet B ((B + 1) / 2) M D).card ≤
            2 ^ D * (M ^ t * (B - 1) ^ M) := by
          calc M ^ 3 * (badSet B ((B + 1) / 2) M D).card
              ≤ M ^ 3 * ((M + 1) ^ D * (B - 1) ^ M) := Nat.mul_le_mul_left _ hcard1
            _ ≤ M ^ 3 * ((2 * M) ^ D * (B - 1) ^ M) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hM1 D))
            _ = 2 ^ D * (M ^ (D + 3) * (B - 1) ^ M) := by rw [mul_pow, pow_add]; ring
            _ = 2 ^ D * (M ^ t * (B - 1) ^ M) := by rw [ht]
        have hstep2 : (B - 1) ^ t ≤ Bmax ^ t := Nat.pow_le_pow_left (by omega) t
        have hstep3 : B ^ M ≤ 4 * Bmax * X ^ 2 := le_trans hBM_le (by
          have := Nat.mul_le_mul_left 4 hB_le; exact Nat.mul_le_mul_right (X ^ 2) this)
        calc M ^ 3 * (badSet B ((B + 1) / 2) M D).card
            ≤ 2 ^ D * (M ^ t * (B - 1) ^ M) := hstep1
          _ ≤ 2 ^ D * (2 ^ t * t ! * (B - 1) ^ t * B ^ M) := Nat.mul_le_mul_left _ hdecay
          _ ≤ 2 ^ D * (2 ^ t * t ! * Bmax ^ t * (4 * Bmax * X ^ 2)) := by
              refine Nat.mul_le_mul_left _ (Nat.mul_le_mul ?_ hstep3)
              exact Nat.mul_le_mul_left _ hstep2
          _ = (2 ^ D * 2 ^ t * t ! * Bmax ^ t * (4 * Bmax)) * X ^ 2 := by ring
      have hMmin_le : M_min ^ 3 ≤ M ^ 3 := Nat.pow_le_pow_left hM_info.2 3
      have hnat2 :
          M_min ^ 3 * (badSet B ((B + 1) / 2) M D).card ≤
            (2 ^ D * 2 ^ t * t ! * Bmax ^ t * (4 * Bmax)) * X ^ 2 :=
        le_trans (Nat.mul_le_mul_right _ hMmin_le) hnat
      have hreal :
          (M_min : ℝ) ^ 3 * ((badSet B ((B + 1) / 2) M D).card : ℝ) ≤
            ((2 ^ D * 2 ^ t * t ! * Bmax ^ t * (4 * Bmax) : ℕ) : ℝ) * (X : ℝ) ^ 2 := by
        exact_mod_cast hnat2
      rw [le_div_iff₀ (pow_pos hMmin_pos 3)]
      linarith
    have hBad_sum : (BadAll.card : ℝ) ≤ (K_bad : ℝ) * (X : ℝ) ^ 2 / (M_min : ℝ) ^ 3 := by
      have h1 : (BadAll.card : ℝ) ≤
          ∑ r ∈ smallPrimes, ((badSet (r ^ 2) ((r ^ 2 + 1) / 2) (Mr r) D).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      have h2 := Finset.sum_le_sum hterm_le
      rw [Finset.sum_const, nsmul_eq_mul] at h2
      have hcard_sp : (smallPrimes.card : ℝ) ≤ (2 * k : ℝ) := by
        have hle : smallPrimes.card ≤ (Finset.Icc 1 (2 * k)).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        rw [Nat.card_Icc] at hle
        exact_mod_cast (by omega : smallPrimes.card ≤ 2 * k)
      have hK_eq : (K_bad : ℝ) =
          (2 * k : ℝ) * ((2 ^ D * 2 ^ t * t ! * Bmax ^ t * (4 * Bmax) : ℕ) : ℝ) := by
        rw [hK_bad]
        push_cast
        ring
      have hnonneg :
          0 ≤ ((2 ^ D * 2 ^ t * t ! * Bmax ^ t * (4 * Bmax) : ℕ) : ℝ) * (X : ℝ) ^ 2 /
                (M_min : ℝ) ^ 3 := by positivity
      calc (BadAll.card : ℝ)
          ≤ (smallPrimes.card : ℝ) *
              (((2 ^ D * 2 ^ t * t ! * Bmax ^ t * (4 * Bmax) : ℕ) : ℝ) * (X : ℝ) ^ 2 /
                (M_min : ℝ) ^ 3) := le_trans h1 h2
        _ ≤ (2 * k : ℝ) *
              (((2 ^ D * 2 ^ t * t ! * Bmax ^ t * (4 * Bmax) : ℕ) : ℝ) * (X : ℝ) ^ 2 /
                (M_min : ℝ) ^ 3) := mul_le_mul_of_nonneg_right hcard_sp hnonneg
        _ = (K_bad : ℝ) * (X : ℝ) ^ 2 / (M_min : ℝ) ^ 3 := by rw [hK_eq]; ring
    -- Compare K_bad * X^2 / M_min^3 < X^2 / (2000 * (log (4*X))^2)
    have hlt_cmp : (K_bad : ℝ) * (X : ℝ) ^ 2 / (M_min : ℝ) ^ 3 <
        (X : ℝ) ^ 2 / (2000 * (Real.log (4 * X : ℝ)) ^ 2) := by
      have hX2_pos : (0 : ℝ) < (X : ℝ) ^ 2 := pow_pos hX_pos 2
      have hM3_pos : (0 : ℝ) < (M_min : ℝ) ^ 3 := pow_pos hMmin_pos 3
      rw [div_lt_div_iff₀ hM3_pos (by positivity)]
      have hsq : (Real.log (4 * (X : ℝ))) ^ 2 ≤ (M_min : ℝ) ^ 2 * (Bmax : ℝ) ^ 2 := by
        have h1 : (Real.log (4 * (X : ℝ))) ^ 2 ≤ ((M_min : ℝ) * Bmax) ^ 2 := by nlinarith
        linarith [mul_pow (M_min : ℝ) (Bmax : ℝ) 2]
      have hM_big_real : (2000 : ℝ) * K_bad * (Bmax : ℝ) ^ 2 < (M_min : ℝ) := by
        have hcast : ((2000 * K_bad * Bmax * Bmax : ℕ) : ℝ) < (M_min : ℝ) := by
          exact_mod_cast hM_big
        push_cast at hcast
        linarith
      have h1 : (K_bad : ℝ) * (2000 * (Real.log (4 * (X : ℝ))) ^ 2) ≤
          (2000 : ℝ) * K_bad * (Bmax : ℝ) ^ 2 * (M_min : ℝ) ^ 2 := by nlinarith
      have h2 : (2000 : ℝ) * K_bad * (Bmax : ℝ) ^ 2 * (M_min : ℝ) ^ 2 < (M_min : ℝ) ^ 3 := by
        have hM2_pos : (0 : ℝ) < (M_min : ℝ) ^ 2 := pow_pos hMmin_pos 2
        nlinarith
      nlinarith
    exact lt_of_le_of_lt hBad_sum (lt_of_lt_of_le hlt_cmp hPairs_lo)
  -- Extract a witness n ∈ Cand \ BadAll
  have hBad_lt : BadAll.card < Cand.card := by exact_mod_cast hBad_hi
  have hnonempty : (Cand \ BadAll).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : Cand ⊆ BadAll := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle := Finset.card_le_card hsub
    omega
  rcases hnonempty with ⟨n, hn⟩
  rw [Finset.mem_sdiff] at hn
  rcases hn with ⟨hn_cand, hn_not_bad⟩
  rcases Finset.mem_image.mp hn_cand with ⟨⟨p, q⟩, hpq, rfl⟩
  simp only [Pairs, Finset.mem_sigma, P, Q, Finset.mem_filter, Finset.mem_Ioc] at hpq
  rcases hpq with ⟨⟨⟨hp_gt, hp_le⟩, hp_prime⟩, ⟨⟨hq_gt, hq_le⟩, hq_prime⟩⟩
  refine ⟨p * q - 1, ?_, ?_⟩
  · have hpq_gt : X + 1 < p * q := by
      have h2 : 2 ≤ q := hq_prime.two_le
      calc X + 1 < X * 2 := by omega
        _ ≤ p * q := Nat.mul_le_mul (le_of_lt hp_gt) h2
    omega
  · refine factorial_dvd_of_legendre fun r hr => ?_
    by_cases hr_big : 2 * k < r
    · have hpq_ge4 : 4 ≤ p * q := by
        calc 4 = 2 * 2 := by decide
          _ ≤ p * q := Nat.mul_le_mul hp_prime.two_le hq_prime.two_le
      exact legendre_ok_of_gt_two_mul_k hk hp_prime hq_prime hr
        (by omega) (by omega) (by omega) hr_big (by omega)
    · have hr_big' : r ≤ 2 * k := Nat.le_of_not_lt hr_big
      by_contra hfail
      apply hn_not_bad
      rw [Finset.mem_biUnion]
      refine ⟨r, ?_, ?_⟩
      · simp only [smallPrimes, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hr.pos, hr_big'⟩, hr⟩
      · rw [hD]
        refine mem_badSet_of_small_prime_fail hk hr ?_ ?_ hfail
        · intro hdvd
          have hn1 : p * q - 1 + 1 = p * q := Nat.sub_add_cancel (Nat.mul_pos hp_prime.pos hq_prime.pos)
          rw [hn1] at hdvd
          rcases hr.dvd_mul.mp hdvd with h1 | h2
          · have := (Nat.prime_dvd_prime_iff_eq hr hp_prime).mp h1; omega
          · have := (Nat.prime_dvd_prime_iff_eq hr hq_prime).mp h2; omega
        · have hlt_4X2 : p * q - 1 < 4 * X ^ 2 := by
            have h1 : 4 * p ≤ 5 * X := by omega
            have h2 : q ≤ 2 * p := by omega
            have h3 : 16 * (p * q) ≤ 50 * X ^ 2 := by
              calc 16 * (p * q) = (4 * p) * (4 * q) := by ring
                _ ≤ (5 * X) * (2 * (5 * X)) := Nat.mul_le_mul h1 (by omega)
                _ = 50 * X ^ 2 := by ring
            have hX2_pos : 0 < X ^ 2 := by
              have : 0 < X := by omega
              positivity
            omega
          have hr2_gt1 : 1 < r ^ 2 := by
            have h2 := hr.two_le
            have : 2 ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left h2 2
            omega
          exact lt_trans hlt_4X2 (Nat.lt_pow_succ_log_self hr2_gt1 (4 * X ^ 2))

/-- For every `k ≥ 1` and every `N₀ : ℕ`, there exists a Balakram semiprime `n = p * q - 1 > N₀`
satisfying `(n + k)! * (n + 1)! ∣ (2 * n)!`. -/
lemma exists_gt_factorial_dvd (k : ℕ) (hk : 1 ≤ k) (N₀ : ℕ) :
    ∃ n : ℕ, N₀ < n ∧ (n + k)! * (n + 1)! ∣ (2 * n)! := by
  let D := 2 * (2 * k + 1) * (k + 2) + (2 * k + 1)
  let t := D + 3
  let Bmax := (2 * k) ^ 2
  have hBmax_ge : 4 ≤ Bmax := by
    have : 2 ^ 2 ≤ (2 * k) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    simpa [Bmax] using this
  let K_bad : ℕ := (2 * k) * (2 ^ D * 2 ^ t * t ! * Bmax ^ t * (4 * Bmax))
  let M_min : ℕ := max (max (2 * t + 2 * k + 10) (N₀ + 10 ^ 16 + 100 * k + 200))
    (2000 * K_bad * Bmax * Bmax + 1000)
  let X : ℕ := Bmax ^ M_min
  have hX_ge_Mmin : M_min ≤ X := le_of_lt (lt_of_lt_of_le (Nat.lt_two_pow_self)
    (Nat.pow_le_pow_left (by omega : 2 ≤ Bmax) M_min))
  refine exists_gt_factorial_dvd_of_params k N₀ D t Bmax K_bad M_min X hk
    rfl rfl rfl hBmax_ge rfl ?_ ?_ ?_ rfl ?_ ?_ ?_
  · exact le_trans (by omega : 2 * t ≤ 2 * t + 2 * k + 10)
      (le_trans (le_max_left _ _) (le_max_left _ _))
  · exact lt_of_lt_of_le (by omega : 2000 * K_bad * Bmax * Bmax < 2000 * K_bad * Bmax * Bmax + 1000)
      (le_max_right _ _)
  · exact le_trans (by omega : 10 ≤ 2 * t + 2 * k + 10)
      (le_trans (le_max_left _ _) (le_max_left _ _))
  · exact le_trans (by omega : 10 ^ 16 ≤ N₀ + 10 ^ 16 + 100 * k + 200)
      (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX_ge_Mmin)
  · exact le_trans (by omega : 100 * k + 200 ≤ N₀ + 10 ^ 16 + 100 * k + 200)
      (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX_ge_Mmin)
  · exact lt_of_lt_of_le (by omega : N₀ < N₀ + 10 ^ 16 + 100 * k + 200)
      (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX_ge_Mmin)

/--
Erdős, Graham, Ruzsa, and Straus observe that the method of Balakram can be further used to prove
that there are infinitely many `n` such that `(n + k)! * (n + 1)! ∣ (2 * n)!`.
-/
theorem erdos_727.variants.k_1_2 (k : ℕ) (hk : 2 ≤ k) :
    Set.Infinite {n : ℕ | (Nat.factorial (n + k)) * (Nat.factorial (n + 1)) ∣ Nat.factorial (2 * n)} :=
  Set.infinite_of_forall_exists_gt fun N₀ =>
    let ⟨n, hgt, hdvd⟩ := exists_gt_factorial_dvd k (by omega) N₀
    ⟨n, hdvd, hgt⟩

/--
Balakram (1929) proved that `(n + 1)! ^ 2 ∣ (2 * n)!` for infinitely many `n`.
-/
theorem erdos_727.variants.k_1 :
    letI k := 1;
    Set.Infinite {n : ℕ | (n + k)! ^ 2 ∣ (2 * n)!} := by
  refine (erdos_727.variants.k_1_2 2 le_rfl).mono fun n hn => ?_
  change (n + 2)! * (n + 1)! ∣ (2 * n)! at hn
  change (n + 1)! ^ 2 ∣ (2 * n)!
  have hdvd : (n + 1)! ∣ (n + 2)! := Nat.factorial_dvd_factorial (by omega)
  rw [sq]
  exact dvd_trans (Nat.mul_dvd_mul_right hdvd (n + 1)!) hn

end MainTheorems

end Erdos727
