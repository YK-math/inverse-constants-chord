module

public import InverseConstants.Stretch

@[expose] public section

/-!
# The second difference of the weight `‖x‖ ^ (q - 3)` under stretching
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace InverseConstants

variable {q t : ℝ}

lemma cosh_sub_one_nonneg (t : ℝ) : 0 ≤ Real.cosh (2 * t) - 1 := sub_nonneg.2 (Real.one_le_cosh _)

lemma cosh_sub_one_le (ht : |t| ≤ 1 / 2) : Real.cosh (2 * t) - 1 ≤ 4 * t ^ 2 := by
  have h1 : |2 * t| ≤ 1 := by rw [abs_mul, abs_two]; linarith
  have h2 := Real.abs_exp_sub_one_sub_id_le h1
  have h3 := Real.abs_exp_sub_one_sub_id_le (x := -(2 * t)) (by rwa [abs_neg])
  rw [Real.cosh_eq]
  nlinarith [(abs_le.1 h2).2, (abs_le.1 h3).2]

lemma norm_stretch_sq_add (t : ℝ) (x : Plane) :
    ‖stretch t x‖ ^ 2 + ‖stretch (-t) x‖ ^ 2 = 2 * Real.cosh (2 * t) * ‖x‖ ^ 2 := by
  rw [norm_stretch_sq, norm_stretch_sq, norm_sq_coord, Real.cosh_eq]
  ring_nf

lemma norm_stretch_sq_mul (t : ℝ) (x : Plane) : ‖x‖ ^ 4 ≤ ‖stretch t x‖ ^ 2 * ‖stretch (-t) x‖ ^ 2 ∧
    ‖stretch t x‖ ^ 2 * ‖stretch (-t) x‖ ^ 2 ≤ (Real.cosh (2 * t) * ‖x‖ ^ 2) ^ 2 := by
  constructor
  · rw [norm_stretch_sq, norm_stretch_sq, show ‖x‖ ^ 4 = (‖x‖ ^ 2) ^ 2 by ring, norm_sq_coord]
    have e1 : Real.exp (2 * t) * Real.exp (-(2 * t)) = 1 := by rw [← Real.exp_add]; simp
    have e2 : Real.exp (2 * -t) = Real.exp (-(2 * t)) := by congr 1; ring
    have e3 : Real.exp (-(2 * -t)) = Real.exp (2 * t) := by congr 1; ring
    rw [e2, e3]
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (x 0)) (sq_nonneg (x 1))) (sq_nonneg (Real.exp (2 * t) - Real.exp (-(2 * t)))),
      mul_nonneg (sq_nonneg (x 0)) (sq_nonneg (x 1))]
  · nlinarith [norm_stretch_sq_add t x, sq_nonneg (‖stretch t x‖ ^ 2 - ‖stretch (-t) x‖ ^ 2)]

lemma stretch_ne_zero {x : Plane} (hx : x ≠ 0) (t : ℝ) : stretch t x ≠ 0 := fun h => hx (by
  rw [← stretch_neg_stretch t x, h, map_zero])

lemma rpow_eq_sq_rpow {a : ℝ} (ha : 0 ≤ a) (p : ℝ) : a ^ p = (a ^ 2) ^ (p / 2) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; congr 1; push_cast; ring

/-- The second difference of the weight from below. -/
lemma weight_stretch_ge (hq : q ≤ 3) {x : Plane} (hx : x ≠ 0) (t : ℝ) :
    2 * ‖x‖ ^ (q - 3) * (1 - (3 - q) / 2 * (Real.cosh (2 * t) - 1)) ≤
      ‖stretch t x‖ ^ (q - 3) + ‖stretch (-t) x‖ ^ (q - 3) := by
  have h0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h1 : 0 < ‖stretch t x‖ := norm_pos_iff.2 (stretch_ne_zero hx t)
  have h2 : 0 < ‖stretch (-t) x‖ := norm_pos_iff.2 (stretch_ne_zero hx (-t))
  have hc := Real.one_le_cosh (2 * t)
  set C := Real.cosh (2 * t)
  set a := (3 - q) / 2 with ha
  have ha0 : 0 ≤ a := by rw [ha]; linarith
  set u := ‖stretch t x‖ ^ (q - 3) with hu
  set v := ‖stretch (-t) x‖ ^ (q - 3) with hv
  have hu0 : 0 < u := Real.rpow_pos_of_pos h1 _
  have hv0 : 0 < v := Real.rpow_pos_of_pos h2 _
  have key : (‖x‖ ^ (q - 3) * C ^ (-a)) ^ 2 ≤ u * v := by
    have e1 : u * v = (‖stretch t x‖ ^ 2 * ‖stretch (-t) x‖ ^ 2) ^ (-a) := by
      rw [hu, hv, rpow_eq_sq_rpow h1.le, rpow_eq_sq_rpow h2.le, ← Real.mul_rpow (sq_nonneg _) (sq_nonneg _)]
      congr 1; rw [ha]; ring
    have e2 : (‖x‖ ^ (q - 3) * C ^ (-a)) ^ 2 = ((C * ‖x‖ ^ 2) ^ 2) ^ (-a) := by
      rw [rpow_eq_sq_rpow h0.le, show (q - 3) / 2 = -a by rw [ha]; ring, ← Real.mul_rpow (sq_nonneg _) (by linarith),
        ← Real.rpow_natCast, ← Real.rpow_natCast (C * ‖x‖ ^ 2), ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
        mul_comm C]
      congr 1; ring
    rw [e1, e2]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (norm_stretch_sq_mul t x).2 (by linarith)
  have h3 : 2 * (‖x‖ ^ (q - 3) * C ^ (-a)) ≤ u + v := by
    refine le_of_sq_le_sq ?_ (by positivity)
    nlinarith [sq_nonneg (u - v)]
  have h4 : 1 - a * (C - 1) ≤ C ^ (-a) := by
    rw [Real.rpow_def_of_pos (by linarith)]
    have := Real.add_one_le_exp (Real.log C * -a)
    nlinarith [Real.log_le_sub_one_of_pos (by linarith : 0 < C)]
  have : 0 ≤ ‖x‖ ^ (q - 3) := Real.rpow_nonneg h0.le _
  nlinarith

/-- The second difference of the weight from above. -/
lemma weight_stretch_le (hq1 : 1 ≤ q) (hq : q ≤ 3) {x : Plane} (hx : x ≠ 0) (t : ℝ) :
    ‖stretch t x‖ ^ (q - 3) + ‖stretch (-t) x‖ ^ (q - 3) ≤ 2 * ‖x‖ ^ (q - 3) * (1 + (Real.cosh (2 * t) - 1)) := by
  have h0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h1 : 0 < ‖stretch t x‖ := norm_pos_iff.2 (stretch_ne_zero hx t)
  have h2 : 0 < ‖stretch (-t) x‖ := norm_pos_iff.2 (stretch_ne_zero hx (-t))
  have hc := Real.one_le_cosh (2 * t)
  set C := Real.cosh (2 * t)
  set a := (3 - q) / 2 with ha
  have ha0 : 0 ≤ a := by rw [ha]; linarith
  have ha1 : a ≤ 1 := by rw [ha]; linarith
  have hn : 0 < ‖x‖ ^ 2 := by positivity
  set u := ‖stretch t x‖ ^ 2 / ‖x‖ ^ 2 with hu
  set v := ‖stretch (-t) x‖ ^ 2 / ‖x‖ ^ 2 with hv
  have hu0 : 0 < u := by positivity
  have hv0 : 0 < v := by positivity
  have huv : u + v = 2 * C := by
    rw [hu, hv, ← add_div, norm_stretch_sq_add, mul_div_assoc, div_self hn.ne', mul_one]
  have huv1 : 1 ≤ u * v := by
    rw [hu, hv, div_mul_div_comm, le_div_iff₀ (by positivity)]
    linarith [(norm_stretch_sq_mul t x).1]
  have e : ∀ y : Plane, 0 < ‖y‖ → ‖y‖ ^ (q - 3) = ‖x‖ ^ (q - 3) * (‖y‖ ^ 2 / ‖x‖ ^ 2) ^ (-a) := fun y hy => by
    rw [rpow_eq_sq_rpow hy.le, rpow_eq_sq_rpow h0.le, show (q - 3) / 2 = -a by rw [ha]; ring,
      ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1; field_simp
  have b : ∀ w, 0 < w → w ^ a ≤ 1 + a * (w - 1) := fun w hw => by
    have := _root_.rpow_one_add_le_one_add_mul_self (s := w - 1) (by linarith) ha0 ha1
    rwa [add_sub_cancel] at this
  have h3 : u ^ (-a) + v ^ (-a) ≤ 2 * (1 + (C - 1)) := by
    have e1 : u ^ (-a) + v ^ (-a) = (u ^ a + v ^ a) * (u * v) ^ (-a) := by
      rw [Real.mul_rpow hu0.le hv0.le, Real.rpow_neg hu0.le, Real.rpow_neg hv0.le]
      have := Real.rpow_pos_of_pos hu0 a
      have := Real.rpow_pos_of_pos hv0 a
      field_simp; ring
    have e2 : (u * v) ^ (-a) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos huv1 (by linarith)
    have p : 0 < u ^ a + v ^ a := add_pos (Real.rpow_pos_of_pos hu0 a) (Real.rpow_pos_of_pos hv0 a)
    have := b u hu0
    have := b v hv0
    rw [e1]
    nlinarith
  rw [e _ h1, e _ h2]
  have : 0 ≤ ‖x‖ ^ (q - 3) := Real.rpow_nonneg h0.le _
  nlinarith

end InverseConstants
