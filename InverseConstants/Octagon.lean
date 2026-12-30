/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module


public import InverseConstants.EndLaw
public import InverseConstants.BandCore

@[expose] public section

/-!
# Octagons near the critical ratio

Two squares with cut corners, stretched in opposite directions with the same cutting lines, have ratio at least the critical
ratio, distance of order `t`, and observations at distance of order `t²` for every law at the two end exponents. Hence the
square root in the inverse estimate at the critical ratio cannot be improved.
-/

open Set Filter Topology MeasureTheory

namespace InverseConstants

variable {κ m t : ℝ}

/-- The normals of the octagon. -/
noncomputable def octNormals : Fin 4 → Dir :=
  ![((0 : ℝ) : Dir), ((Real.pi / 2 : ℝ) : Dir), ((Real.pi / 4 : ℝ) : Dir), ((-(Real.pi / 4) : ℝ) : Dir)]

/-- The octagon with logarithmic support numbers `a`, `b` in the directions of the axes and `c`, `d` in the diagonal directions. -/
noncomputable def oct (a b c d : ℝ) : Set Plane := wulff octNormals ![a, b, c, d]

lemma mem_oct {a b c d : ℝ} {x : Plane} : x ∈ oct a b c d ↔ |x 0| ≤ Real.exp a ∧ |x 1| ≤ Real.exp b ∧
    |x 0 + x 1| ≤ √2 * Real.exp c ∧ |x 0 - x 1| ≤ √2 * Real.exp d := by
  have r2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have r0 : 0 < √2 := by positivity
  have h : ∀ y z : ℝ, |y * (√2 / 2)| ≤ z ↔ |y| ≤ √2 * z := fun y z => by
    have k : |y| = √2 * |y * (√2 / 2)| := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < √2 / 2)]; linear_combination -(|y| / 2) * r2
    rw [k]; exact (mul_le_mul_iff_of_pos_left r0).symm
  simp only [oct, wulff, mem_ofPred_eq, Fin.forall_fin_succ, octNormals]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, IsEmpty.forall_iff, and_true, proj_coe, Real.cos_zero, Real.sin_zero,
    Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four, mul_one, mul_zero,
    add_zero, zero_add, mul_neg, ← sub_eq_add_neg, ← add_mul, ← sub_mul, h]

lemma isBody_oct (a b c d : ℝ) : IsBody (oct a b c d) := by
  refine isBody_wulff (a := min (min a b) (min c d)) (fun i => ?_) ?_
  · fin_cases i <;> simp
  · refine (Metric.isBounded_closedBall (x := (0 : Plane)) (r := Real.exp a + Real.exp b)).subset fun x hx => ?_
    have h := mem_oct.1 hx
    rw [mem_closedBall_zero_iff]
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [norm_sq_coord]
    have h0 := pow_le_pow_left₀ (abs_nonneg _) h.1 2
    have h1 := pow_le_pow_left₀ (abs_nonneg _) h.2.1 2
    rw [sq_abs] at h0 h1
    nlinarith [mul_pos (Real.exp_pos a) (Real.exp_pos b)]

/-- The exchange of the coordinates. -/
lemma volume_oct_swap (a b c d : ℝ) : volume (oct b a c d) = volume (oct a b c d) := by
  have hmp : MeasurePreserving swapIso := swapIso.measurePreserving
  rw [← hmp.measure_preimage_emb swapIso.toHomeomorph.measurableEmbedding (oct a b c d)]
  congr 1; ext x
  rw [mem_preimage, mem_oct, mem_oct, swapIso_zero, swapIso_one, add_comm (x 1), abs_sub_comm (x 1)]
  tauto

/-- The area of an octagon with four equal cuts. -/
lemma volume_oct {A B : ℝ} (hm : 0 < m) (hA : 0 < A) (hB : 0 < B) (h1 : A ≤ m) (h2 : B ≤ m) (h3 : m ≤ A + B) :
    (volume (oct (Real.log A) (Real.log B) (Real.log (m / √2)) (Real.log (m / √2)))).toReal =
      4 * A * B - 2 * (A + B - m) ^ 2 := by
  have r0 : 0 < √2 := by positivity
  set S : Set (ℝ × ℝ) := {p | |p.1| ≤ A ∧ |p.2| ≤ min B (m - |p.1|)} with hS
  have mS1 : MeasurableSet {p : ℝ × ℝ | |p.1| ≤ A} := measurableSet_le (by fun_prop) (by fun_prop)
  have mS2 : MeasurableSet {p : ℝ × ℝ | |p.2| ≤ min B (m - |p.1|)} := measurableSet_le (by fun_prop) (by fun_prop)
  have mS : MeasurableSet S := mS1.inter mS2
  have e : oct (Real.log A) (Real.log B) (Real.log (m / √2)) (Real.log (m / √2)) = (fun x : Plane => (x 0, x 1)) ⁻¹' S := by
    ext x
    rw [mem_oct, Real.exp_log hA, Real.exp_log hB, Real.exp_log (by positivity), mul_div_cancel₀ _ r0.ne']
    simp only [hS, mem_preimage, mem_ofPred_eq, le_min_iff]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    constructor
    · rintro ⟨a, b⟩
      rw [abs_le] at a b
      rcases abs_cases (x 0) with h | h <;> rcases abs_cases (x 1) with h' | h' <;> rw [h.1, h'.1] <;> linarith
    · intro a
      constructor <;> rw [abs_le] <;> constructor <;>
        linarith [le_abs_self (x 0), neg_abs_le (x 0), le_abs_self (x 1), neg_abs_le (x 1)]
  rw [e, measurePreserving_coords.measure_preimage mS.nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_apply mS]
  have sec : ∀ x : ℝ, volume (Prod.mk x ⁻¹' S) = (Icc (-A) A).indicator (fun x => ENNReal.ofReal (2 * min B (m - |x|))) x := fun x => by
    by_cases hx : x ∈ Icc (-A) A
    · rw [indicator_of_mem hx]
      have : Prod.mk x ⁻¹' S = Icc (-min B (m - |x|)) (min B (m - |x|)) := by
        ext y; simp only [hS, mem_preimage, mem_ofPred_eq, mem_Icc, ← abs_le]
        exact and_iff_right (abs_le.2 hx)
      rw [this, Real.volume_Icc]; congr 1; ring
    · rw [indicator_of_notMem hx]
      have : Prod.mk x ⁻¹' S = ∅ := by
        ext y; simp only [hS, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact fun h => hx (abs_le.1 h.1)
      rw [this, measure_empty]
  have cF : Continuous fun x : ℝ => 2 * min B (m - |x|) := by fun_prop
  simp_rw [sec]
  rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal cF.integrableOn_Icc
    ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun x hx => mul_nonneg zero_le_two
      (le_min hB.le (by linarith [abs_le.2 hx]))))]
  rw [ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun x hx => mul_nonneg zero_le_two
      (le_min hB.le (by linarith [abs_le.2 hx]))), integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  have ii : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ => 2 * min B (m - |x|)) volume a b := fun a b => cF.intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii (-A) (-(m - B))) (ii (-(m - B)) A),
    ← intervalIntegral.integral_add_adjacent_intervals (ii (-(m - B)) (m - B)) (ii (m - B) A)]
  have i1 : ∫ x in (-A)..(-(m - B)), 2 * min B (m - |x|) = ∫ x in (-A)..(-(m - B)), (2 * m + 2 * x) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by linarith)] at hx
    rw [abs_of_nonpos (by linarith [hx.2]), min_eq_right (by linarith [hx.2])]; ring
  have i2 : ∫ x in (-(m - B))..(m - B), 2 * min B (m - |x|) = ∫ x in (-(m - B))..(m - B), 2 * B := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by linarith)] at hx
    rw [min_eq_left (by linarith [abs_le.2 hx])]
  have i3 : ∫ x in (m - B)..A, 2 * min B (m - |x|) = ∫ x in (m - B)..A, (2 * m + -2 * x) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by linarith)] at hx
    rw [abs_of_nonneg (by linarith [hx.1]), min_eq_right (by linarith [hx.1])]; ring
  have j : ∀ a b c d : ℝ, ∫ x in a..b, (c + d * x) = c * (b - a) + d * ((b ^ 2 - a ^ 2) / 2) := fun a b c d => by
    rw [intervalIntegral.integral_add intervalIntegrable_const ((by fun_prop : Continuous fun x : ℝ => d * x).intervalIntegrable a b),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id, smul_eq_mul, mul_comm]
  rw [i1, i2, i3, j, j, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- The cut and stretched square with the cutting lines at the level `m`. -/
noncomputable def cutBox (m t : ℝ) : Set Plane := oct t (-t) (Real.log (m / √2)) (Real.log (m / √2))

lemma isBody_cutBox (m t : ℝ) : IsBody (cutBox m t) := isBody_oct _ _ _ _

lemma mem_cutBox (hm : 0 < m) {x : Plane} : x ∈ cutBox m t ↔ |x 0| ≤ Real.exp t ∧ |x 1| ≤ Real.exp (-t) ∧
    |x 0 + x 1| ≤ m ∧ |x 0 - x 1| ≤ m := by
  have r0 : 0 < √2 := by positivity
  rw [cutBox, mem_oct, Real.exp_log (by positivity), mul_div_cancel₀ _ r0.ne']

lemma volume_cutBox (hm : 0 < m) (h1 : Real.exp t ≤ m) (h2 : Real.exp (-t) ≤ m) (h3 : m ≤ 2) :
    (volume (cutBox m t)).toReal = 4 - 2 * (Real.exp t + Real.exp (-t) - m) ^ 2 := by
  have e : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  have := volume_oct hm (Real.exp_pos t) (Real.exp_pos (-t)) h1 h2 (by linarith [Real.add_one_le_exp t, Real.add_one_le_exp (-t)])
  rw [Real.log_exp, Real.log_exp] at this
  rw [cutBox, this, mul_assoc, e, mul_one]

end InverseConstants
