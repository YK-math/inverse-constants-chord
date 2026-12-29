/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.OneExponentUpper

@[expose] public section

/-!
# The chords of a rectangle

In a fixed direction the chord length of a rectangle is a trapezoid function of the position, so that the integral of its powers is
elementary.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace InverseConstants

variable {q r m M k t : ℝ}

/-- The rectangle with half sides `exp t` and `exp (-t)`. -/
def box (t : ℝ) : Set Plane := {x | |x 0| ≤ Real.exp t ∧ |x 1| ≤ Real.exp (-t)}

lemma box_eq (t : ℝ) : box t = stretched t (cutSquare 2) := by
  ext x
  refine ⟨fun h => ?_, stretched_cutSquare_coord⟩
  have e : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  have h1 : |stretch (-t) x 0| ≤ 1 := by
    rw [stretch_zero_apply, abs_mul, abs_of_pos (Real.exp_pos _), ← e]
    exact mul_le_mul_of_nonneg_left h.1 (Real.exp_pos _).le
  have h2 : |stretch (-t) x 1| ≤ 1 := by
    rw [stretch_one_apply, neg_neg, abs_mul, abs_of_pos (Real.exp_pos _), ← e, mul_comm (Real.exp (-t))]
    exact mul_le_mul_of_nonneg_left h.2 (Real.exp_pos _).le
  exact ⟨h1, h2, (abs_add_le _ _).trans (by linarith), (abs_sub _ _).trans (by linarith)⟩

lemma isBody_box (t : ℝ) : IsBody (box t) := by
  rw [box_eq]; exact isBody_stretched (isBody_cutSquare (by norm_num)) t

/-- The length of the intersection of two intervals. -/
lemma min_sub_max (x y : ℝ) {a b : ℝ} :
    min (x + a) (y + b) - max (x - a) (y - b) = min (2 * min a b) (a + b - |x - y|) := by
  rcases le_total a b with h | h <;> rcases abs_cases (x - y) with ⟨e, h'⟩ | ⟨e, h'⟩ <;> rw [e] <;>
    simp only [min_def, max_def] <;> split_ifs <;> linarith

/-- The trapezoid function. -/
noncomputable def trap (m M s : ℝ) : ℝ := max (min (2 * m) (m + M - |s|)) 0

lemma chord_box {θ : ℝ} (hS : 0 < Real.sin θ) (hc : 0 < Real.cos θ) (t s : ℝ) :
    chord (box t) θ s = trap (min (Real.exp t / Real.sin θ) (Real.exp (-t) / Real.cos θ))
      (max (Real.exp t / Real.sin θ) (Real.exp (-t) / Real.cos θ)) ((Real.cos θ * Real.sin θ)⁻¹ * s) := by
  set S := Real.sin θ with hS'
  set c := Real.cos θ with hc'
  have h1 : {τ | linePt θ s τ ∈ box t} =
      Icc (s * c / S - Real.exp t / S) (s * c / S + Real.exp t / S) ∩
        Icc (-(s * S / c) - Real.exp (-t) / c) (-(s * S / c) + Real.exp (-t) / c) := by
    ext τ
    simp only [box, mem_ofPred_eq, linePt_zero, linePt_one, mem_inter_iff, mem_Icc, abs_le, ← hS', ← hc']
    rw [← sub_div, ← add_div, ← neg_div, ← sub_div, ← add_div, div_le_iff₀ hS, le_div_iff₀ hS, div_le_iff₀ hc, le_div_iff₀ hc]
    constructor <;> rintro ⟨⟨a, b⟩, d, e⟩ <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  rw [chord, h1, Icc_inter_Icc, Real.volume_Icc, ENNReal.toReal_ofReal', trap]
  have h2 := min_sub_max (s * c / S) (-(s * S / c)) (a := Real.exp t / S) (b := Real.exp (-t) / c)
  have h3 : s * c / S - -(s * S / c) = (c * S)⁻¹ * s := by
    have := Real.sin_sq_add_cos_sq θ
    rw [← hS', ← hc'] at this
    field_simp
    linear_combination s * this
  rw [min_add_max, ← h3, ← h2]

lemma continuous_trap (m M : ℝ) : Continuous (trap m M) := by unfold trap; fun_prop

lemma trap_eq_of_nonneg (m M s : ℝ) : trap m M s = trap m M |s| := by unfold trap; rw [abs_abs]

lemma integral_trap (hm : 0 < m) (hM : m ≤ M) (hq : 0 < q) :
    ∫ s, trap m M s ^ q = 2 * ((2 * m) ^ q * (M - m) + (2 * m) ^ (q + 1) / (q + 1)) := by
  have e1 : ∫ s, trap m M s ^ q = ∫ s, (fun s => trap m M s ^ q) |s| := by
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    simp only [← trap_eq_of_nonneg]
  refine e1.trans ((integral_comp_abs (f := fun s => trap m M s ^ q)).trans ?_)
  congr 1
  have e2 : ∫ s in Ioi (0 : ℝ), trap m M s ^ q = ∫ s in Ioc 0 (m + M), trap m M s ^ q := by
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self fun s hs => ?_)
    have h0 : (0 : ℝ) < s := hs.1
    have h1 : m + M < s := by
      by_contra h
      exact hs.2 ⟨h0, not_lt.1 h⟩
    have : trap m M s = 0 := by
      unfold trap
      rw [abs_of_pos h0]
      exact max_eq_right ((min_le_right _ _).trans (by linarith))
    simp only [this, Real.zero_rpow hq.ne']
  rw [e2, ← intervalIntegral.integral_of_le (by linarith)]
  have e3 : ∫ s in (0 : ℝ)..(m + M), trap m M s ^ q = ∫ s in (0 : ℝ)..(m + M), min (2 * m) s ^ q := by
    have := intervalIntegral.integral_comp_sub_left (fun s => min (2 * m) s ^ q) (m + M) (a := 0) (b := m + M)
    rw [sub_self, sub_zero] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le (by linarith)] at hs
    simp only [trap, abs_of_nonneg hs.1]
    rw [max_eq_left (le_min (by linarith) (by linarith [hs.2]))]
  have c : Continuous fun s : ℝ => min (2 * m) s ^ q :=
    (continuous_const.min continuous_id).rpow_const fun _ => Or.inr hq.le
  rw [e3, ← intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable 0 (2 * m)) (c.intervalIntegrable (2 * m) (m + M))]
  have e4 : ∫ s in (0 : ℝ)..(2 * m), min (2 * m) s ^ q = (2 * m) ^ (q + 1) / (q + 1) := by
    have : ∫ s in (0 : ℝ)..(2 * m), min (2 * m) s ^ q = ∫ s in (0 : ℝ)..(2 * m), s ^ q :=
      intervalIntegral.integral_congr fun s hs => by
        rw [uIcc_of_le (by linarith)] at hs
        simp only [min_eq_right hs.2]
    rw [this, integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero]
  have e5 : ∫ s in (2 * m)..(m + M), min (2 * m) s ^ q = (2 * m) ^ q * (M - m) := by
    have : ∫ s in (2 * m)..(m + M), min (2 * m) s ^ q = ∫ _ in (2 * m)..(m + M), (2 * m) ^ q :=
      intervalIntegral.integral_congr fun s hs => by
        rw [uIcc_of_le (by linarith)] at hs
        simp only [min_eq_left hs.1]
    rw [this, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [e4, e5, add_comm]

/-- The profile of the rectangles. -/
noncomputable def profile (p s : ℝ) : ℝ := Real.exp (-(p / 2 * |s|)) - p / (p + 2) * Real.exp (-((p + 2) / 2 * |s|))

/-- The integral of the powers of the chords in a fixed direction. -/
lemma integral_chord_box {θ : ℝ} (hS : 0 < Real.sin θ) (hc : 0 < Real.cos θ) (hq : 1 ≤ q) (t : ℝ) :
    ∫ s, chord (box t) θ s ^ q = 2 ^ (q + 1) * ((Real.cos θ * Real.sin θ) ^ (-((q - 1) / 2)) *
      profile (q - 1) (2 * t + Real.log (Real.cos θ / Real.sin θ))) := by
  set S := Real.sin θ
  set c := Real.cos θ
  have hk : 0 < c * S := mul_pos hc hS
  set σ := 2 * t + Real.log (c / S) with hσ
  have hq0 : 0 < q := by linarith
  have a1 : Real.exp t / S = Real.exp (-(Real.log (c * S) / 2) + σ / 2) := by
    rw [hσ, Real.log_mul hc.ne' hS.ne', Real.log_div hc.ne' hS.ne']
    rw [show -((Real.log c + Real.log S) / 2) + (2 * t + (Real.log c - Real.log S)) / 2 = t - Real.log S by ring, Real.exp_sub,
      Real.exp_log hS]
  have a2 : Real.exp (-t) / c = Real.exp (-(Real.log (c * S) / 2) - σ / 2) := by
    rw [hσ, Real.log_mul hc.ne' hS.ne', Real.log_div hc.ne' hS.ne']
    rw [show -((Real.log c + Real.log S) / 2) - (2 * t + (Real.log c - Real.log S)) / 2 = -t - Real.log c by ring, Real.exp_sub,
      Real.exp_log hc]
  set l := Real.log (c * S) with hl
  have b1 : min (Real.exp t / S) (Real.exp (-t) / c) = Real.exp (-(l / 2) - |σ| / 2) := by
    rw [a1, a2]
    rcases abs_cases σ with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h]
    · exact min_eq_right (Real.exp_le_exp.2 (by linarith))
    · rw [min_eq_left (Real.exp_le_exp.2 (by linarith))]; congr 1; ring
  have b2 : max (Real.exp t / S) (Real.exp (-t) / c) = Real.exp (-(l / 2) + |σ| / 2) := by
    rw [a1, a2]
    rcases abs_cases σ with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h]
    · exact max_eq_left (Real.exp_le_exp.2 (by linarith))
    · rw [max_eq_right (Real.exp_le_exp.2 (by linarith))]; congr 1; ring
  simp only [chord_box hS hc]
  have h1 := Measure.integral_comp_mul_left (fun s => trap (min (Real.exp t / S) (Real.exp (-t) / c))
    (max (Real.exp t / S) (Real.exp (-t) / c)) s ^ q) (c * S)⁻¹
  rw [h1, integral_trap (lt_min (by positivity) (by positivity)) min_le_max hq0, b1, b2, inv_inv, abs_of_pos hk, smul_eq_mul]
  have hkl : c * S = Real.exp l := (Real.exp_log hk).symm
  have x1 : (2 * Real.exp (-(l / 2) - |σ| / 2)) ^ q = 2 ^ q * Real.exp ((-(l / 2) - |σ| / 2) * q) := by
    rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul]
  have x2 : (2 * Real.exp (-(l / 2) - |σ| / 2)) ^ (q + 1) = 2 ^ q * 2 * Real.exp ((-(l / 2) - |σ| / 2) * (q + 1)) := by
    rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul, Real.rpow_add (by norm_num), Real.rpow_one]
  have x3 : (c * S) ^ (-((q - 1) / 2)) = Real.exp (l * (-((q - 1) / 2))) := by rw [hkl, ← Real.exp_mul]
  rw [x1, x2, x3, hkl, profile, Real.rpow_add (by norm_num), Real.rpow_one]
  have y1 : Real.exp l * (Real.exp ((-(l / 2) - |σ| / 2) * q) * Real.exp (-(l / 2) + |σ| / 2)) =
      Real.exp (l * (-((q - 1) / 2))) * Real.exp (-((q - 1) / 2 * |σ|)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have y2 : Real.exp l * (Real.exp ((-(l / 2) - |σ| / 2) * q) * Real.exp (-(l / 2) - |σ| / 2)) =
      Real.exp (l * (-((q - 1) / 2))) * Real.exp (-((q - 1 + 2) / 2 * |σ|)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have y3 : Real.exp ((-(l / 2) - |σ| / 2) * (q + 1)) =
      Real.exp ((-(l / 2) - |σ| / 2) * q) * Real.exp (-(l / 2) - |σ| / 2) := by rw [← Real.exp_add]; congr 1; ring
  rw [y3]
  have hq1 : q + 1 ≠ 0 := by linarith
  have hq2 : q - 1 + 2 ≠ 0 := by linarith
  have z : (1 : ℝ) - 2 / (q + 1) = (q - 1) / (q - 1 + 2) := by field_simp; ring
  linear_combination (2 * 2 ^ q) * y1 - (2 * 2 ^ q) * (1 - 2 / (q + 1)) * y2 -
    (2 * 2 ^ q) * (Real.exp (l * (-((q - 1) / 2))) * Real.exp (-((q - 1 + 2) / 2 * |σ|))) * z

end InverseConstants
