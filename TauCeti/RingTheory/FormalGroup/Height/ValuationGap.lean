/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
# A valuation gap at degrees divisible by `p + 1`

Write `ρ_LT(p) = 1 / (p² - 1)` for the Taylor rate of the Lubin–Tate formal group of height two,
as in the bound `TauCeti.le_flowProgramme` on the flow programme. If the total degree `d` of a
monomial is divisible by `p + 1`, say `d = (p + 1) m`, then `ρ_LT(p) d = m / (p - 1)`. So for an
integer `v`, the bound `v > -ρ_LT(p) d` says that the integer `(p - 1) v + m` is positive. It is
then at least `1`, and `v ≥ 1 / (p - 1) - ρ_LT(p) d`. Read for the valuation `v = v_p(c)` of a
coefficient `c` of a field with `|p| = p⁻¹`, this is a gap: a coefficient of integer valuation that
beats `-ρ_LT(p) d` beats it by at least `1 / (p - 1)`.

The degree hypothesis comes from the torus weights of the letters. On the cycle `ZMod n` with
`n` even, the letter `s` has weight `(-p) ^ s.val`. A monomial whose total weight is divisible by
`pⁿ - 1` has total degree divisible by `p + 1`, because `p + 1` divides `pⁿ - 1` and `-p ≡ 1` modulo
`p + 1`.

## Main results

* `TauCeti.one_div_sub_one_sub_div_le_of_dvd`: for an integer `v` and `p + 1 ∣ d`,
  `-d / (p² - 1) < v` implies `1 / (p - 1) - d / (p² - 1) ≤ v`.
* `TauCeti.norm_le_of_norm_lt_of_dvd`: the same in norm form. If `‖c‖` is `0` or an integer power
  of `p` and `p + 1 ∣ d`, then `‖c‖ < p ^ (d / (p² - 1))` implies
  `‖c‖ ≤ p ^ (d / (p² - 1) - 1 / (p - 1))`.
* `TauCeti.add_one_dvd_sum_of_dvd_sum_mul_neg_pow`: for `n` even, if `pⁿ - 1` divides
  `∑ᵢ eᵢ (-p) ^ aᵢ`, then `p + 1` divides `∑ᵢ eᵢ`.

All three hold for every natural number `p`: at `p = 1` the divisions by `p - 1 = 0` and
`p² - 1 = 0` give `0`, and at `p = 0` the statements reduce to integer arithmetic.

## References

* L. Alpöge's Lean formalization of the Riemann hypothesis for Dirichlet `L`-functions,
  <https://github.com/leanprover-community/riemann-hypothesis>, states this gap as `Quant` in
  `Formalism/GaussJetBounds/GenLogInverse.lean` and proves it as `weightQuantization` in
  `Formalism/GaussJetBounds/GaussJetProofs/OneLetterRadiusIdentity.lean`. That is the case of the
  corollary for coefficients of a subfield with integer valuations, under the hypothesis
  `v_p(c) ≥ ρ_LT(p) - ρ_LT(p) d`, stronger than `v_p(c) > -ρ_LT(p) d`. The general form and the
  proofs here are written anew.
-/

public section

open Finset

namespace TauCeti

/-- The valuation gap at degrees divisible by `p + 1`: for an integer `v` and `p + 1 ∣ d`, if
`v > -ρ_LT(p) d` then `v ≥ 1 / (p - 1) - ρ_LT(p) d`, where `ρ_LT(p) = 1 / (p² - 1)`. Writing
`d = (p + 1) m`, the hypothesis says that the integer `(p - 1) v + m` is positive. -/
theorem one_div_sub_one_sub_div_le_of_dvd {p d : ℕ} (hd : p + 1 ∣ d) {v : ℤ}
    (h : -(d : ℝ) / ((p : ℝ) ^ 2 - 1) < v) :
    1 / ((p : ℝ) - 1) - d / ((p : ℝ) ^ 2 - 1) ≤ v := by
  obtain hp | hp := Nat.lt_or_ge p 2
  · interval_cases p
    · have : (d : ℤ) < v := by exact_mod_cast (by simpa using h : (d : ℝ) < v)
      have : (d : ℝ) + 1 ≤ v := by exact_mod_cast this
      norm_num
      linarith
    · norm_num at h ⊢
      exact_mod_cast h.le
  obtain ⟨m, rfl⟩ := hd
  have hp1 : (0 : ℝ) < p - 1 := by
    rw [sub_pos]
    exact_mod_cast hp
  have hm : (((p + 1) * m : ℕ) : ℝ) / ((p : ℝ) ^ 2 - 1) = m / (p - 1) := by
    rw [show (p : ℝ) ^ 2 - 1 = (p - 1) * (p + 1) by ring]
    push_cast
    field_simp
  rw [neg_div, hm] at h
  have h2 := mul_lt_mul_of_pos_left h hp1
  rw [mul_neg, mul_div_cancel₀ _ hp1.ne'] at h2
  have : (0 : ℤ) < (p - 1) * v + m := by exact_mod_cast (by linarith : (0 : ℝ) < (p - 1) * v + m)
  have : (1 : ℝ) ≤ (p - 1) * v + m := by exact_mod_cast this
  rw [hm, div_sub_div_same, div_le_iff₀ hp1]
  linarith

/-- The valuation gap in norm form: if `‖c‖` is `0` or an integer power `p ^ (-k)` of `p`, that is
`v_p(c) ∈ ℤ ∪ {∞}`, and `p + 1 ∣ d`, then `‖c‖ < p ^ (ρ_LT(p) d)` implies
`‖c‖ ≤ p ^ (ρ_LT(p) d - 1 / (p - 1))`, where `ρ_LT(p) = 1 / (p² - 1)`. -/
theorem norm_le_of_norm_lt_of_dvd {E : Type*} [Norm E] {c : E} {p d : ℕ} (hd : p + 1 ∣ d)
    (hc : ‖c‖ = 0 ∨ ∃ k : ℤ, ‖c‖ = (p : ℝ) ^ (-k))
    (h : ‖c‖ < (p : ℝ) ^ ((d : ℝ) / ((p : ℝ) ^ 2 - 1))) :
    ‖c‖ ≤ (p : ℝ) ^ ((d : ℝ) / ((p : ℝ) ^ 2 - 1) - 1 / ((p : ℝ) - 1)) := by
  obtain hc | ⟨k, hk⟩ := hc
  · exact hc ▸ Real.rpow_nonneg (Nat.cast_nonneg p) _
  obtain hp | hp := Nat.lt_or_ge p 2
  · interval_cases p
    · obtain rfl | hd0 := eq_or_ne d 0
      · obtain rfl | hk0 := eq_or_ne k 0 <;> simp_all [zero_zpow]
      · have : (0 : ℝ) ≤ ‖c‖ := hk ▸ zpow_nonneg (Nat.cast_nonneg _) _
        exact absurd (by simpa [Real.zero_rpow, hd0] using h : ‖c‖ < 0) this.not_gt
    · simpa using h.le
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  rw [hk, ← Real.rpow_intCast] at h ⊢
  rw [Real.rpow_lt_rpow_left_iff hp1] at h
  refine Real.rpow_le_rpow_of_exponent_le hp1.le ?_
  push_cast at h ⊢
  have := one_div_sub_one_sub_div_le_of_dvd hd (v := k) (by rw [neg_div]; linarith)
  linarith

/-- The torus weights force the degree: for `n` even, if `pⁿ - 1` divides
`∑ᵢ eᵢ (-p) ^ aᵢ`, then `p + 1` divides `∑ᵢ eᵢ`. With `aᵢ = (sᵢ).val` for letters
`sᵢ : ZMod n`, the sum `∑ᵢ eᵢ (-p) ^ (sᵢ).val` is the total torus weight of the monomial with
exponent `eᵢ` on a variable of letter `sᵢ`, and `∑ᵢ eᵢ` is its total degree. -/
theorem add_one_dvd_sum_of_dvd_sum_mul_neg_pow {ι : Type*} {n p : ℕ} (hn : Even n)
    {t : Finset ι} {e a : ι → ℕ}
    (h : (p : ℤ) ^ n - 1 ∣ ∑ i ∈ t, (e i : ℤ) * (-(p : ℤ)) ^ a i) :
    p + 1 ∣ ∑ i ∈ t, e i := by
  have hp : (-(p : ZMod (p + 1))) = 1 := by
    have := ZMod.natCast_self (p + 1)
    push_cast at this
    linear_combination -this
  have hdvd : ((p + 1 : ℕ) : ℤ) ∣ (p : ℤ) ^ n - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [← hn.neg_pow, hp, one_pow, sub_self]
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hdvd.trans h)
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast [hp] at this ⊢
  simpa using this

end TauCeti
