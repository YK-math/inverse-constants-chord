/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.LineEnergy

@[expose] public section

/-!
# The profile of the kernel of a linear form

The difference quotient `(|x| ^ (-β) - 1) / β` is bounded by a fixed integrable singularity, uniformly in small `β`, and it depends
on the linear form in a Hölder continuous way.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace InverseConstants

variable {β x y a b : ℝ}

/-- The difference quotient of the power in the exponent. -/
noncomputable def linePh (β x : ℝ) : ℝ := if x = 0 then 0 else (|x| ^ (-β) - 1) / β

lemma measurable_linePh (β : ℝ) : Measurable (linePh β) :=
  Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)

lemma linePh_abs (β x : ℝ) : linePh β |x| = linePh β x := by simp [linePh]

lemma one_add_mul_linePh (hβ : β ≠ 0) (hx : x ≠ 0) : 1 + β * linePh β x = |x| ^ (-β) := by
  rw [linePh, ite_eq_right hx]; field_simp; ring

/-- The powers with small exponents are at most a multiple of the model singularity. -/
lemma rpow_le_model {p : ℝ} (hx : 0 < x) (hx1 : x ≤ 16) (hp : -(7 / 8) ≤ p) (hp0 : p ≤ 1 / 8) : x ^ p ≤ 16 * x ^ (-(7 / 8) : ℝ) := by
  have e : x ^ p = x ^ (p + 7 / 8) * x ^ (-(7 / 8) : ℝ) := by rw [← Real.rpow_add hx]; congr 1; ring
  rw [e]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hx.le _)
  calc x ^ (p + 7 / 8) ≤ 16 ^ (p + 7 / 8) := Real.rpow_le_rpow hx.le hx1 (by linarith)
    _ ≤ 16 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = 16 := Real.rpow_one _

/-- The difference of two values of the profile. -/
lemma linePh_sub_le (hβ : 0 < β) (hβ1 : β ≤ 1 / 8) (hx : 0 < x) (hxy : x ≤ y) (hx1 : x ≤ 16) :
    |linePh β x - linePh β y| ≤ 32 * (y - x) ^ (3 / 4 : ℝ) * x ^ (-(7 / 8) : ℝ) := by
  have hy := hx.trans_le hxy
  have hr : 1 ≤ y / x := (one_le_div hx).2 hxy
  have h0 : 0 ≤ (y - x) / x := div_nonneg (by linarith) hx.le
  have m : y ^ (-β) ≤ x ^ (-β) := Real.rpow_le_rpow_of_nonpos hx hxy (by linarith)
  have e : linePh β x - linePh β y = (x ^ (-β) - y ^ (-β)) / β := by
    rw [linePh, linePh, ite_eq_right hx.ne', ite_eq_right hy.ne', abs_of_pos hx, abs_of_pos hy]; ring
  have l1 : Real.log (y / x) ≤ 4 / 3 * ((y - x) / x) ^ (3 / 4 : ℝ) := by
    have h1 : y / x = 1 + (y - x) / x := by field_simp; ring
    have h2 := Real.rpow_add_le_add_rpow (p := 3 / 4) zero_le_one h0 (by norm_num) (by norm_num)
    rw [Real.one_rpow, ← h1] at h2
    have h3 := Real.log_le_sub_one_of_pos (show 0 < (y / x) ^ (3 / 4 : ℝ) by positivity)
    rw [Real.log_rpow (by positivity)] at h3
    linarith
  have l2 : y ^ (-β) = x ^ (-β) * Real.exp (-(β * Real.log (y / x))) := by
    rw [Real.log_div hy.ne' hx.ne', Real.rpow_def_of_pos hy, Real.rpow_def_of_pos hx, ← Real.exp_add]; congr 1; ring
  have l3 := Real.add_one_le_exp (-(β * Real.log (y / x)))
  have p0 : 0 < x ^ (-β) := by positivity
  rw [e, abs_of_nonneg (div_nonneg (by linarith) hβ.le), div_le_iff₀ hβ]
  have k1 : x ^ (-β) - y ^ (-β) ≤ x ^ (-β) * (β * (4 / 3 * ((y - x) / x) ^ (3 / 4 : ℝ))) := by
    rw [l2]
    have : β * Real.log (y / x) ≤ β * (4 / 3 * ((y - x) / x) ^ (3 / 4 : ℝ)) := by gcongr
    nlinarith
  refine k1.trans ?_
  have k2 : x ^ (-β) * ((y - x) / x) ^ (3 / 4 : ℝ) = (y - x) ^ (3 / 4 : ℝ) * x ^ (-(β + 3 / 4)) := by
    rw [Real.div_rpow (by linarith) hx.le, div_eq_mul_inv, ← Real.rpow_neg hx.le, neg_add, Real.rpow_add hx]; ring
  have k3 := rpow_le_model (p := -(β + 3 / 4)) hx hx1 (by linarith) (by linarith)
  have k4 : 0 ≤ (y - x) ^ (3 / 4 : ℝ) := Real.rpow_nonneg (by linarith) _
  have k5 := mul_le_mul_of_nonneg_left k3 k4
  have k6 : 0 ≤ (y - x) ^ (3 / 4 : ℝ) * x ^ (-(7 / 8) : ℝ) := by positivity
  calc _ = β * (4 / 3) * (x ^ (-β) * ((y - x) / x) ^ (3 / 4 : ℝ)) := by ring
    _ ≤ β * (4 / 3) * ((y - x) ^ (3 / 4 : ℝ) * (16 * x ^ (-(7 / 8) : ℝ))) := by rw [k2]; gcongr
    _ ≤ _ := by nlinarith

/-- The Hölder bound for two linear forms. -/
lemma abs_linePh_sub_le (hβ : 0 < β) (hβ1 : β ≤ 1 / 8) (hx : x ≠ 0) (hy : y ≠ 0) (hx1 : |x| ≤ 16) (hy1 : |y| ≤ 16) :
    |linePh β x - linePh β y| ≤ 32 * |x - y| ^ (3 / 4 : ℝ) * (|x| ^ (-(7 / 8) : ℝ) + |y| ^ (-(7 / 8) : ℝ)) := by
  have p1 : 0 ≤ |x| ^ (-(7 / 8) : ℝ) := by positivity
  have p2 : 0 ≤ |y| ^ (-(7 / 8) : ℝ) := by positivity
  have p3 : 0 ≤ |x - y| ^ (3 / 4 : ℝ) := by positivity
  rw [← linePh_abs β x, ← linePh_abs β y]
  rcases le_total |x| |y| with h | h
  · refine (linePh_sub_le hβ hβ1 (abs_pos.2 hx) h hx1).trans ?_
    have : (|y| - |x|) ^ (3 / 4 : ℝ) ≤ |x - y| ^ (3 / 4 : ℝ) :=
      Real.rpow_le_rpow (by linarith) (by rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _) (by norm_num)
    gcongr; linarith
  · rw [abs_sub_comm]
    refine (linePh_sub_le hβ hβ1 (abs_pos.2 hy) h hy1).trans ?_
    have : (|x| - |y|) ^ (3 / 4 : ℝ) ≤ |x - y| ^ (3 / 4 : ℝ) := Real.rpow_le_rpow (by linarith) (abs_sub_abs_le_abs_sub _ _) (by norm_num)
    gcongr; linarith

/-- The profile is at most a multiple of the model singularity. -/
lemma abs_linePh_le (hβ : 0 < β) (hβ1 : β ≤ 1 / 8) (hx1 : |x| ≤ 16) : |linePh β x| ≤ 2 ^ 13 * |x| ^ (-(7 / 8) : ℝ) := by
  by_cases hx : x = 0
  · rw [linePh, ite_eq_left hx, abs_zero]; positivity
  have h := abs_linePh_sub_le hβ hβ1 hx one_ne_zero hx1 (by norm_num)
  have e : linePh β 1 = 0 := by simp [linePh]
  have hx0 := abs_pos.2 hx
  have m1 : 1 ≤ 16 * |x| ^ (-(7 / 8) : ℝ) := by
    have := rpow_le_model (p := 0) hx0 hx1 (by norm_num) (by norm_num)
    rwa [Real.rpow_zero] at this
  have m2 : |x - 1| ^ (3 / 4 : ℝ) ≤ 15 := by
    have h1 : |x - 1| ≤ 17 := by rw [abs_le] at hx1 ⊢; constructor <;> linarith
    calc _ ≤ (17 : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow (abs_nonneg _) h1 (by norm_num)
      _ ≤ 15 := by
        have : ((17 : ℝ) ^ (3 / 4 : ℝ)) ^ 4 ≤ 15 ^ 4 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) this
  rw [e, sub_zero, abs_one, Real.one_rpow] at h
  refine h.trans ?_
  have p1 : 0 ≤ |x| ^ (-(7 / 8) : ℝ) := by positivity
  calc _ ≤ 32 * 15 * (|x| ^ (-(7 / 8) : ℝ) + 16 * |x| ^ (-(7 / 8) : ℝ)) := by gcongr
    _ ≤ _ := by nlinarith

/-! ### The model singularity -/

/-- The integral of the model singularity over an interval. -/
noncomputable def lineConst : ℝ≥0∞ := ∫⁻ s in Icc (-16 : ℝ) 16, ENNReal.ofReal (|s| ^ (-(7 / 8) : ℝ))

lemma lineConst_lt_top : lineConst < ∞ := by
  have h : IntegrableOn (fun s : ℝ => |s| ^ (-(7 / 8) : ℝ)) (Icc (-16) 16) := by
    rw [← intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
    have h1 : IntervalIntegrable (fun s : ℝ => |s| ^ (-(7 / 8) : ℝ)) volume 0 16 :=
      (intervalIntegral.intervalIntegrable_rpow' (r := -(7 / 8)) (by norm_num)).congr fun s hs => by
        rw [uIoc_of_le (by norm_num)] at hs; simp only [abs_of_pos hs.1]
    have h2 := h1.comp_sub_left 0
    simp only [zero_sub, abs_neg, neg_zero] at h2
    exact h2.symm.trans h1
  exact h.lintegral_lt_top

/-- The value of a linear form. -/
def lineForm (a b : ℝ) (v : Plane) : ℝ := a * v 0 + b * v 1

lemma measurable_lineForm (a b : ℝ) : Measurable (lineForm a b) := by unfold lineForm; fun_prop

lemma abs_coord_le (v : Plane) (i : Fin 2) : |v i| ≤ ‖v‖ := by
  simpa using PiLp.norm_apply_le v i

/-- The normalized linear forms. -/
def IsUnitForm (a b : ℝ) : Prop := |a| ≤ 1 ∧ |b| ≤ 1 ∧ (a = 1 ∨ b = 1)

lemma IsUnitForm.abs_le (h : IsUnitForm a b) {v : Plane} (hv : ‖v‖ ≤ 8) : |lineForm a b v| ≤ 16 := by
  have h0 := (abs_coord_le v 0).trans hv
  have h1 := (abs_coord_le v 1).trans hv
  calc _ ≤ |a * v 0| + |b * v 1| := abs_add_le _ _
    _ ≤ 1 * 8 + 1 * 8 := by rw [abs_mul, abs_mul]; gcongr; exacts [h.1, h.2.1]
    _ = 16 := by norm_num

lemma lintegral_shift_le {d : ℝ} (hd : |d| ≤ 8) :
    ∫⁻ s in Icc (-8 : ℝ) 8, ENNReal.ofReal (|s + d| ^ (-(7 / 8) : ℝ)) ≤ lineConst := by
  have h := (measurePreserving_add_right (volume : Measure ℝ) d).setLIntegral_comp_preimage (s := Icc (-16) 16) measurableSet_Icc
    (f := fun s => ENNReal.ofReal (|s| ^ (-(7 / 8) : ℝ))) (by fun_prop)
  rw [lineConst, ← h]
  refine lintegral_mono_set fun s hs => ?_
  have := abs_le.1 hd
  constructor <;> simp only <;> linarith [hs.1, hs.2]

/-- **The model singularity of a linear form is integrable, uniformly in the form.** -/
lemma lintegral_lineForm_le (h : IsUnitForm a b) :
    ∫⁻ v in Metric.closedBall (0 : Plane) 8, ENNReal.ofReal (|lineForm a b v| ^ (-(7 / 8) : ℝ)) ≤ 16 * lineConst := by
  set F : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal (|a * p.1 + b * p.2| ^ (-(7 / 8) : ℝ)) with hF
  have mF : Measurable F := by rw [hF]; fun_prop
  have sub : Metric.closedBall (0 : Plane) 8 ⊆ (fun x : Plane => (x 0, x 1)) ⁻¹' (Icc (-8 : ℝ) 8 ×ˢ Icc (-8 : ℝ) 8) := fun v hv => by
    have hv := mem_closedBall_zero_iff.1 hv
    exact ⟨abs_le.1 ((abs_coord_le v 0).trans hv), abs_le.1 ((abs_coord_le v 1).trans hv)⟩
  refine (lintegral_mono_set sub).trans ?_
  have e := measurePreserving_coords.setLIntegral_comp_preimage (measurableSet_Icc.prod measurableSet_Icc) mF (s := Icc (-8 : ℝ) 8 ×ˢ Icc (-8 : ℝ) 8)
  refine (le_of_eq e).trans ?_
  have hv : ∫⁻ _ in Icc (-8 : ℝ) 8, lineConst = 16 * lineConst := by
    rw [setLIntegral_const, Real.volume_Icc, mul_comm]; norm_num
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← hv]
  have bd : ∀ r s : ℝ, |r| ≤ 1 → s ∈ Icc (-8 : ℝ) 8 → |r * s| ≤ 8 := fun r s hr hs => by
    rw [abs_mul]; nlinarith [abs_nonneg r, abs_nonneg s, abs_le.2 hs]
  rcases h.2.2 with rfl | rfl
  · rw [lintegral_prod_symm _ mF.aemeasurable]
    refine setLIntegral_mono' measurableSet_Icc fun s hs => ?_
    simpa only [hF, one_mul] using lintegral_shift_le (bd b s h.2.1 hs)
  · rw [lintegral_prod _ mF.aemeasurable]
    refine setLIntegral_mono' measurableSet_Icc fun s hs => ?_
    simpa only [hF, one_mul, add_comm] using lintegral_shift_le (bd a s h.1 hs)

end InverseConstants
