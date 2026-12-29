/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.LowScalar
public import InverseConstants.SquareHom

/-!
# The integral over one direction for the lower end

The integral of `|r| ^ (e - 1)` against the weights of the two coordinates is a power of the product of the two coefficients
times a function of the logarithm of their ratio.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace InverseConstants

lemma lowProf_eq (e v : ℝ) : lowProf e v =
    Real.exp (-(e / 2 * v)) * (1 / (e * (e + 1)) - Real.exp (-v) / ((e + 1) * (e + 2))) := by
  rw [lowProf, show -((1 + e / 2) * v) = -(e / 2 * v) + -v by ring, Real.exp_add]; ring

/-- The integral over a segment. -/
lemma lintegral_low_seg {e P Q : ℝ} (he : 0 < e) (hP : 0 < P) (hPQ : P ≤ Q) :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (e - 1)) * (ENNReal.ofReal (2 - P * r) * ENNReal.ofReal (2 - Q * r)) =
      ENNReal.ofReal (4 * (2 / Q) ^ e * (1 / (e * (e + 1)) - P / Q / ((e + 1) * (e + 2)))) := by
  have hQ := hP.trans_le hPQ
  set R := 2 / Q with hR
  have hR0 : 0 < R := by positivity
  have hRQ : R * Q = 2 := by rw [hR]; field_simp
  have z : ∀ r ∈ Ioi R, ENNReal.ofReal (r ^ (e - 1)) * (ENNReal.ofReal (2 - P * r) * ENNReal.ofReal (2 - Q * r)) = 0 := fun r hr => by
    have hr' : R < r := hr
    rw [ENNReal.ofReal_of_nonpos (by nlinarith : 2 - Q * r ≤ 0), mul_zero, mul_zero]
  rw [(Ioc_union_Ioi_eq_Ioi hR0.le).symm, lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl),
    setLIntegral_congr_fun measurableSet_Ioi z, lintegral_zero, add_zero]
  set f : ℝ → ℝ := fun r => 4 * r ^ (e - 1) - 2 * (P + Q) * r ^ e + P * Q * r ^ (e + 1) with hf
  have i1 : ∀ s : ℝ, -1 < s → IntervalIntegrable (fun r : ℝ => r ^ s) volume 0 R := fun s hs =>
    intervalIntegral.intervalIntegrable_rpow' hs
  have fi : IntervalIntegrable f volume 0 R :=
    (((i1 (e - 1) (by linarith)).const_mul 4).sub ((i1 e (by linarith)).const_mul (2 * (P + Q)))).add ((i1 (e + 1) (by linarith)).const_mul (P * Q))
  have v1 : ∀ s : ℝ, 0 < s → ∫ r in (0 : ℝ)..R, r ^ (s - 1) = R ^ s / s := fun s hs => by
    rw [integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hs.ne', sub_zero]
  have v2 := v1 (e + 1) (by linarith)
  have v3 := v1 (e + 2) (by linarith)
  rw [add_sub_cancel_right] at v2
  rw [show e + 2 - 1 = e + 1 by ring] at v3
  have val : ∫ r in Ioc 0 R, f r = 4 * R ^ e * (1 / (e * (e + 1)) - P / Q / ((e + 1) * (e + 2))) := by
    rw [← intervalIntegral.integral_of_le hR0.le]
    simp only [hf]
    rw [intervalIntegral.integral_add (((i1 (e - 1) (by linarith)).const_mul 4).sub ((i1 e (by linarith)).const_mul (2 * (P + Q))))
        ((i1 (e + 1) (by linarith)).const_mul (P * Q)),
      intervalIntegral.integral_sub ((i1 (e - 1) (by linarith)).const_mul 4) ((i1 e (by linarith)).const_mul (2 * (P + Q))),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      v1 e he, v2, v3, Real.rpow_add hR0, Real.rpow_add hR0, Real.rpow_one, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show Q = 2 / R by rw [hR]; field_simp]
    push_cast
    field_simp; ring
  have nn : ∀ r ∈ Ioc 0 R, 0 ≤ r ^ (e - 1) ∧ 0 ≤ 2 - P * r ∧ 0 ≤ 2 - Q * r := fun r hr =>
    ⟨Real.rpow_nonneg hr.1.le _, by nlinarith [hr.1, hr.2], by nlinarith [hr.1, hr.2]⟩
  have fe : ∀ r ∈ Ioc 0 R, f r = r ^ (e - 1) * ((2 - P * r) * (2 - Q * r)) := fun r hr => by
    have h1 : r ^ e = r ^ (e - 1) * r := by
      rw [← Real.rpow_add_one hr.1.ne', sub_add_cancel]
    simp only [hf]
    rw [Real.rpow_add_one hr.1.ne', h1]; ring
  rw [← val, ofReal_integral_eq_lintegral_ofReal fi.1]
  · refine setLIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
    obtain ⟨h1, h2, h3⟩ := nn r hr
    rw [fe r hr, ENNReal.ofReal_mul h1, ENNReal.ofReal_mul h2]
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    obtain ⟨h1, h2, h3⟩ := nn r hr
    rw [fe r hr]
    exact mul_nonneg h1 (mul_nonneg h2 h3)

/-- **The integral over one direction.** -/
theorem lintegral_low_dir {e P Q : ℝ} (he : 0 < e) (hP : 0 < P) (hQ : 0 < Q) :
    ∫⁻ r : ℝ, ENNReal.ofReal |r| * (ENNReal.ofReal (|r| ^ (e - 2)) * (ENNReal.ofReal (2 - P * |r|) * ENNReal.ofReal (2 - Q * |r|))) =
      ENNReal.ofReal (8 * (4 / (P * Q)) ^ (e / 2) * lowProf e |Real.log (Q / P)|) := by
  have key : ∀ P Q : ℝ, 0 < P → P ≤ Q →
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (e - 1)) * (ENNReal.ofReal (2 - P * r) * ENNReal.ofReal (2 - Q * r)) =
        ENNReal.ofReal (4 * (4 / (P * Q)) ^ (e / 2) * lowProf e |Real.log (Q / P)|) := fun P Q hP hPQ => by
    have hQ := hP.trans_le hPQ
    have h1 : 0 ≤ Real.log (Q / P) := Real.log_nonneg (by rw [le_div_iff₀ hP]; linarith)
    rw [lintegral_low_seg he hP hPQ, abs_of_nonneg h1, lowProf_eq, Real.exp_neg (Real.log (Q / P)), Real.exp_log (div_pos hQ hP), inv_div]
    congr 1
    have h2 : Real.exp (-(e / 2 * Real.log (Q / P))) = (P / Q) ^ (e / 2) := by
      rw [Real.rpow_def_of_pos (div_pos hP hQ), show P / Q = (Q / P)⁻¹ by rw [inv_div], Real.log_inv]; congr 1; ring
    have h3 : (4 / (P * Q)) ^ (e / 2) * (P / Q) ^ (e / 2) = (2 / Q) ^ e := by
      rw [← Real.mul_rpow (by positivity) (by positivity), show 4 / (P * Q) * (P / Q) = (2 / Q) ^ (2 : ℝ) by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; push_cast; field_simp; norm_num,
        ← Real.rpow_mul (by positivity)]
      congr 1; ring
    rw [h2, ← h3]; ring
  have key2 : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (e - 1)) * (ENNReal.ofReal (2 - P * r) * ENNReal.ofReal (2 - Q * r)) =
        ENNReal.ofReal (4 * (4 / (P * Q)) ^ (e / 2) * lowProf e |Real.log (Q / P)|) := by
    rcases le_total P Q with h | h
    · exact key P Q hP h
    · rw [show Q / P = (P / Q)⁻¹ by rw [inv_div], Real.log_inv, abs_neg, mul_comm P Q, ← key Q P hQ h]
      refine lintegral_congr fun r => ?_
      rw [mul_comm (ENNReal.ofReal (2 - P * r))]
  rw [lintegral_even fun r => by rw [abs_neg]]
  have c : ∀ r ∈ Ioi (0 : ℝ), ENNReal.ofReal |r| * (ENNReal.ofReal (|r| ^ (e - 2)) * (ENNReal.ofReal (2 - P * |r|) * ENNReal.ofReal (2 - Q * |r|))) =
      ENNReal.ofReal (r ^ (e - 1)) * (ENNReal.ofReal (2 - P * r) * ENNReal.ofReal (2 - Q * r)) := fun r hr => by
    have hr' : (0 : ℝ) < r := hr
    rw [abs_of_pos hr', ← mul_assoc, ← ENNReal.ofReal_mul hr'.le, show e - 1 = (e - 2) + 1 by ring, Real.rpow_add_one hr'.ne', mul_comm r]
  rw [setLIntegral_congr_fun measurableSet_Ioi c, key2, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

end InverseConstants
