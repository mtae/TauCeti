/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.RingTheory.FormalGroup.Height.ValuationGap
import Mathlib.Tactic.FieldSimp

/-!
# The valuation gap at degrees divisible by `p + 1`: examples

* The exceptional monomial `T^(p+1)/p` has `v = -1` and `d = p + 1`. For `p > 1` the hypothesis
  `-ρ_LT(p) d = -1 / (p - 1) < v` fails, and so does the conclusion `v ≥ 0`; at `p = 2` both are
  checked numerically.
* At `p = 3`, `d = 4`, `v = 0` the gap gives `1/2 - 1/2 ≤ 0`, and at `p = 2`, `d = 6`, `v = -1`
  it gives `1 - 2 ≤ -1`, an equality: the gap is sharp.
* The norm form applies to every nonzero `p`-adic number, whose norm is `p ^ (-v_p(c))`.
* At `n = 2`, `p = 3`, the letters `0, 1 : ZMod 2` have torus weights `1` and `-3`. The exponents
  `(3, 1)` give total weight `0`, divisible by `3² - 1 = 8`, and total degree `4`, divisible by
  `p + 1 = 4`.
* The evenness of `n` is needed: at `n = 1`, `p = 2`, the number `2¹ - 1 = 1` divides every total
  weight, while the total degree `1` is not divisible by `3`.
-/

public section

open Finset

namespace TauCeti.ValuationGapExamples

/-- The exceptional monomial `T^(p+1)/p`, with `v = -1` and `d = p + 1`, fails the hypothesis of
the gap for every `p > 1`: `-(p + 1) / (p² - 1) = -1 / (p - 1) ≥ -1`. -/
example {p : ℕ} (hp : 1 < p) :
    ¬ -(((p + 1 : ℕ) : ℝ)) / ((p : ℝ) ^ 2 - 1) < ((-1 : ℤ) : ℝ) := by
  have hp1 : (1 : ℝ) ≤ p - 1 := by
    rw [le_sub_iff_add_le]
    exact_mod_cast hp
  have : ((p + 1 : ℕ) : ℝ) / ((p : ℝ) ^ 2 - 1) = 1 / (p - 1) := by
    rw [show (p : ℝ) ^ 2 - 1 = (p - 1) * (p + 1) by ring]
    push_cast
    field_simp
  rw [neg_div, this, not_lt, Int.cast_neg, Int.cast_one, neg_le_neg_iff]
  exact (div_le_one (by linarith)).mpr hp1

/-- The exceptional monomial also fails the conclusion: `v = -1` is below
`1 / (p - 1) - ρ_LT(p) (p + 1) = 0`, here at `p = 2`. -/
example : ¬ 1 / ((2 : ℝ) - 1) - ((3 : ℕ) : ℝ) / ((2 : ℝ) ^ 2 - 1) ≤ ((-1 : ℤ) : ℝ) := by
  norm_num

/-- The exceptional monomial at `p = 2`: the hypothesis `-3 / 3 < -1` is false. -/
example : ¬ -((3 : ℕ) : ℝ) / ((2 : ℝ) ^ 2 - 1) < ((-1 : ℤ) : ℝ) := by
  norm_num

/-- The gap at `p = 3`, `d = 4`, `v = 0`: `1/2 - 4/8 ≤ 0`. -/
example : 1 / ((3 : ℕ) - 1 : ℝ) - ((4 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) ^ 2 - 1) ≤ ((0 : ℤ) : ℝ) :=
  one_div_sub_one_sub_div_le_of_dvd (by norm_num) (by norm_num)

/-- The gap at `p = 2`, `d = 6`, `v = -1` is an equality: `1 - 6/3 = -1`. -/
example : 1 / ((2 : ℕ) - 1 : ℝ) - ((6 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) ^ 2 - 1) = ((-1 : ℤ) : ℝ) ∧
    -((6 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) ^ 2 - 1) < ((-1 : ℤ) : ℝ) := by
  norm_num

/-- The norm form for a `p`-adic number `c`: its norm is `0` or `p ^ (-v_p(c))`. -/
example {p d : ℕ} [Fact p.Prime] (hd : p + 1 ∣ d) (c : ℚ_[p])
    (h : ‖c‖ < (p : ℝ) ^ ((d : ℝ) / ((p : ℝ) ^ 2 - 1))) :
    ‖c‖ ≤ (p : ℝ) ^ ((d : ℝ) / ((p : ℝ) ^ 2 - 1) - 1 / ((p : ℝ) - 1)) := by
  refine norm_le_of_norm_lt_of_dvd hd ?_ h
  obtain rfl | hc := eq_or_ne c 0
  · exact Or.inl norm_zero
  · exact Or.inr ⟨_, Padic.norm_eq_zpow_neg_valuation hc⟩

/-- The torus weights at `n = 2`, `p = 3`: the letters `0, 1 : ZMod 2` with exponents `3, 1` have
total weight `3 · 1 + 1 · (-3) = 0`, divisible by `8`, so the total degree `4` is divisible by
`4`. -/
example : 3 + 1 ∣ ∑ i : Fin 2, ![3, 1] i := by
  refine add_one_dvd_sum_of_dvd_sum_mul_neg_pow (n := 2) (a := fun i ↦ (![0, 1] i : ZMod 2).val)
    even_two ?_
  simp [Fin.sum_univ_two, ZMod.val_one]

/-- The evenness of `n` is needed: at `n = 1`, `p = 2`, the number `2¹ - 1 = 1` divides the total
weight of a single letter, but the total degree `1` is not divisible by `3`. -/
example : ((2 : ℕ) : ℤ) ^ 1 - 1 ∣ ∑ i : Fin 1, ((![1] i : ℕ) : ℤ) * (-((2 : ℕ) : ℤ)) ^ 0 ∧
    ¬ 2 + 1 ∣ ∑ i : Fin 1, ![1] i := by
  norm_num

end TauCeti.ValuationGapExamples
