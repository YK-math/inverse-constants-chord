/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.LowKer
public import InverseConstants.LowSquare
public import InverseConstants.EnergySecond

/-!
# The truncated kernel over the square

The second differences of the truncated kernel are bounded by the square of the time.  The part cut off is supported near the
origin, where the distribution of the differences of the square is almost linear, so that its second differences are bounded
below by a small multiple of the square of the time.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace InverseConstants

variable {a b m M t e θ H : ℝ} {v w : Plane}

lemma qf_nonneg (a b c : ℝ) (v : Plane) : 0 ≤ qf a b c v := by unfold qf; positivity

/-- The changes of the quadratic form along the flow. -/
lemma Frm.qf_change (F : Frm a b 1 m M) (ht : |t| ≤ 1 / 8) (v : Plane) :
    |qf a b 1 (InverseConstants.stretch t v) - qf a b 1 v| ≤ 4 * |t| * (M ^ 2 * ‖v‖ ^ 2) ∧
      |qf a b 1 (InverseConstants.stretch t v) + qf a b 1 (InverseConstants.stretch (-t) v) - 2 * qf a b 1 v| ≤ 8 * t ^ 2 * (M ^ 2 * ‖v‖ ^ 2) := by
  have t0 := abs_nonneg t
  set P := (a * v 0) ^ 2 with hP
  set Q := (b ^ 2 + 1 ^ 2) * v 1 ^ 2 with hQ
  set R := 2 * (a * v 0) * (b * v 1) with hR
  have hq : qf a b 1 v = P + Q + R := by simp only [qf, hP, hQ, hR]; ring
  have hq1 : ∀ t : ℝ, qf a b 1 (InverseConstants.stretch t v) = P * Real.exp (2 * t) + Q * Real.exp (-(2 * t)) + R := fun t => by
    have hEE : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
    rw [show 2 * t = t + t by ring, neg_add, Real.exp_add, Real.exp_add]
    simp only [qf, hP, hQ, hR, stretch_zero_apply, stretch_one_apply]
    linear_combination (2 * a * v 0 * b * v 1) * hEE
  set N := M ^ 2 * ‖v‖ ^ 2 with hN
  have hP0 : 0 ≤ P := sq_nonneg _
  have hQ0 : 0 ≤ Q := by positivity
  have cs : ∀ x : Plane, qf a b 1 x ≤ M ^ 2 * ‖x‖ ^ 2 := fun x => by
    have h1 := pow_le_pow_left₀ (nrm_nonneg a b 1 x) (F.up x) 2
    rwa [nrm_sq, mul_pow] at h1
  have nsq : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hPQ : P + Q ≤ N := by
    have k1 := cs v
    have k2 := cs !₂[v 0, -v 1]
    have n2 : ‖(!₂[v 0, -v 1] : Plane)‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
    have q2 : qf a b 1 !₂[v 0, -v 1] = P + Q - R := by simp only [qf, hP, hQ, hR]; simp; ring
    rw [n2, ← nsq, q2] at k2
    rw [hq] at k1
    linarith
  constructor
  · have k1 := abs_exp_sub_one_le (t := 2 * t) (by rw [abs_mul, abs_two]; linarith)
    have k2 := abs_exp_sub_one_le (t := -(2 * t)) (by rw [abs_neg, abs_mul, abs_two]; linarith)
    rw [abs_neg] at k2
    rw [abs_mul, abs_two] at k1 k2
    rw [hq1, hq, show P * Real.exp (2 * t) + Q * Real.exp (-(2 * t)) + R - (P + Q + R) = P * (Real.exp (2 * t) - 1) + Q * (Real.exp (-(2 * t)) - 1) by ring]
    calc _ ≤ |P * (Real.exp (2 * t) - 1)| + |Q * (Real.exp (-(2 * t)) - 1)| := abs_add_le _ _
      _ ≤ P * (2 * (2 * |t|)) + Q * (2 * (2 * |t|)) := by
          rw [abs_mul, abs_mul, abs_of_nonneg hP0, abs_of_nonneg hQ0]
          exact add_le_add (mul_le_mul_of_nonneg_left k1 hP0) (mul_le_mul_of_nonneg_left k2 hQ0)
      _ = 4 * |t| * (P + Q) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hPQ (by positivity)
  · have c2 := cosh_sub_one_bd (x := 2 * t) (by rw [abs_mul, abs_two]; linarith)
    have e1 : qf a b 1 (InverseConstants.stretch t v) + qf a b 1 (InverseConstants.stretch (-t) v) - 2 * qf a b 1 v = 2 * (P + Q) * (Real.cosh (2 * t) - 1) := by
      rw [hq1, hq1, hq, Real.cosh_eq, show 2 * -t = -(2 * t) by ring, neg_neg]; ring
    rw [e1, abs_of_nonneg (mul_nonneg (by positivity) c2.1)]
    calc _ ≤ 2 * (P + Q) * (2 * t) ^ 2 := mul_le_mul_of_nonneg_left c2.2 (by positivity)
      _ = 8 * t ^ 2 * (P + Q) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hPQ (by positivity)

/-- The constant of the second difference. -/
noncomputable def lowSec (θ M : ℝ) : ℝ := 8 * (64 * M ^ 2) / θ ^ 2 + 64 * (64 * M ^ 2) ^ 2 / θ ^ 3

lemma lowSec_nonneg (hθ : 0 < θ) (M : ℝ) : 0 ≤ lowSec θ M := by unfold lowSec; positivity

/-- **The second difference of the truncated kernel.** -/
theorem abs_sdiff_lowKer_le (hθ : 0 < θ) (hθ1 : θ ≤ 1) (he : 0 < e) (he1 : e ≤ 1) (F : Frm a b 1 m M) (ht : |t| ≤ 1 / 8) (hv : ‖v‖ ≤ 8) :
    |sdiff (lowKer e θ a b) t v| ≤ lowSec θ M * t ^ 2 := by
  rcases eq_or_ne v 0 with rfl | hv0
  · unfold sdiff
    rw [map_zero, map_zero, lowKer_zero]
    simpa using mul_nonneg (lowSec_nonneg hθ M) (sq_nonneg t)
  obtain ⟨h1, h3⟩ := F.qf_change ht v
  have h2 := (F.qf_change (t := -t) (by rwa [abs_neg]) v).1
  rw [abs_neg] at h2
  have hN : M ^ 2 * ‖v‖ ^ 2 ≤ 64 * M ^ 2 := by nlinarith [sq_nonneg M, norm_nonneg v, pow_le_pow_left₀ (norm_nonneg v) hv 2]
  have t1 := lowG_taylor hθ hθ1 he he1 (qf a b 1 v) (qf a b 1 (stretch t v))
  have t2 := lowG_taylor hθ hθ1 he he1 (qf a b 1 v) (qf a b 1 (stretch (-t) v))
  have t3 := abs_lowG1_le hθ hθ1 he he1 (qf a b 1 v)
  unfold sdiff
  rw [lowKer_of_ne hv0, lowKer_of_ne (stretch_ne_zero hv0 t), lowKer_of_ne (stretch_ne_zero hv0 (-t))]
  set x := qf a b 1 v
  set y := qf a b 1 (stretch t v)
  set z := qf a b 1 (stretch (-t) v)
  set N := M ^ 2 * ‖v‖ ^ 2
  have sq1 : ∀ u : ℝ, |u| ≤ 4 * |t| * N → u ^ 2 ≤ 16 * t ^ 2 * (64 * M ^ 2) ^ 2 := fun u hu => by
    have k1 : |u| ≤ 4 * |t| * (64 * M ^ 2) := hu.trans (mul_le_mul_of_nonneg_left hN (by positivity))
    have := pow_le_pow_left₀ (abs_nonneg _) k1 2
    rw [sq_abs, mul_pow, mul_pow, sq_abs] at this
    linarith
  have s1 := mul_le_mul_of_nonneg_left (sq1 _ h1) (by positivity : 0 ≤ 2 / θ ^ 3)
  have s2 := mul_le_mul_of_nonneg_left (sq1 _ h2) (by positivity : 0 ≤ 2 / θ ^ 3)
  have s3 : |lowG1 e θ x * (y + z - 2 * x)| ≤ 1 / θ ^ 2 * (8 * t ^ 2 * (64 * M ^ 2)) := by
    rw [abs_mul]
    exact mul_le_mul t3 (h3.trans (mul_le_mul_of_nonneg_left hN (by positivity))) (abs_nonneg _) (by positivity)
  have e1 : lowG e θ y + lowG e θ z - 2 * lowG e θ x =
      (lowG e θ y - lowG e θ x - lowG1 e θ x * (y - x)) + (lowG e θ z - lowG e θ x - lowG1 e θ x * (z - x)) + lowG1 e θ x * (y + z - 2 * x) := by ring
  rw [e1]
  refine (abs_add_three _ _ _).trans ?_
  have e2 : lowSec θ M * t ^ 2 = 2 / θ ^ 3 * (16 * t ^ 2 * (64 * M ^ 2) ^ 2) + 2 / θ ^ 3 * (16 * t ^ 2 * (64 * M ^ 2) ^ 2) + 1 / θ ^ 2 * (8 * t ^ 2 * (64 * M ^ 2)) := by
    unfold lowSec; ring
  rw [e2]
  exact add_le_add (add_le_add (t1.trans s1) (t2.trans s2)) s3

/-- The part cut off. -/
noncomputable def lowRes (e θ a b : ℝ) (v : Plane) : ℝ := max 0 (nrm a b 1 v ^ (e - 2) - lowKer e θ a b v)

lemma lowRes_nonneg (e θ a b : ℝ) (v : Plane) : 0 ≤ lowRes e θ a b v := le_max_left _ _

lemma measurable_lowRes (hθ : 0 < θ) (hθ1 : θ ≤ 1) (he : 0 < e) (he1 : e ≤ 1) (F : Frm a b 1 m M) : Measurable (lowRes e θ a b) :=
  measurable_const.max ((((continuous_nrm a b 1).measurable).pow_const _).sub (ker_lowKer hθ hθ1 he he1 F).meas)

lemma nrm_rpow_eq (e a b : ℝ) (v : Plane) : qf a b 1 v ^ (-(1 - e / 2)) = nrm a b 1 v ^ (e - 2) := by
  rw [← nrm_sq, ← Real.rpow_natCast, ← Real.rpow_mul (nrm_nonneg _ _ _ _)]; congr 1; push_cast; ring

lemma lowKer_le_rpow (hθ : 0 < θ) (he1 : e ≤ 1) (F : Frm a b 1 m M) (v : Plane) : lowKer e θ a b v ≤ nrm a b 1 v ^ (e - 2) := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [lowKer_zero]; exact Real.rpow_nonneg (nrm_nonneg _ _ _ _) _
  · rw [lowKer_of_ne hv, ← nrm_rpow_eq]
    exact lowG_le_rpow hθ he1 (qf_pos F.ha.ne' F.hc.ne' hv)

lemma lowKer_add_lowRes (hθ : 0 < θ) (he1 : e ≤ 1) (F : Frm a b 1 m M) (v : Plane) :
    lowKer e θ a b v + lowRes e θ a b v = nrm a b 1 v ^ (e - 2) := by
  rw [lowRes, max_eq_right (sub_nonneg.2 (lowKer_le_rpow hθ he1 F v))]; ring

lemma lowRes_eq_zero (hv : v ≠ 0) (h : θ ≤ nrm a b 1 v ^ 2) : lowRes e θ a b v = 0 := by
  rw [nrm_sq] at h
  rw [lowRes, lowKer_of_ne hv, lowG_of_ge h, nrm_rpow_eq, sub_self, max_self]

lemma lowRes_zero (he1 : e ≤ 1) (θ a b : ℝ) : lowRes e θ a b 0 = 0 := by
  have : nrm a b 1 0 = 0 := by simp [nrm, qf]
  rw [lowRes, this, lowKer_zero, Real.zero_rpow (by linarith), sub_self, max_self]

lemma lowKer_nonneg (hθ : 0 < θ) (he1 : e ≤ 1) (a b : ℝ) (v : Plane) : 0 ≤ lowKer e θ a b v := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [lowKer_zero]
  · rw [lowKer_of_ne hv]; exact lowG_nonneg hθ he1 _

/-- The part cut off is small in the mean with the weight of the norm. -/
lemma norm_mul_lowRes_le (hθ : 0 < θ) (hθ1 : θ ≤ 1) (he : 0 < e) (he1 : e ≤ 1) (F : Frm a b 1 m M) (v : Plane) :
    ‖v‖ * lowRes e θ a b v ≤ θ ^ (1 / 4 : ℝ) * m ^ (-(5 / 2) : ℝ) * ‖v‖ ^ ((3 / 2 : ℝ) - 3) := by
  have hm := F.hm
  rcases eq_or_ne v 0 with rfl | hv
  · rw [norm_zero, zero_mul, Real.zero_rpow (by norm_num), mul_zero]
  have hv0 := norm_pos_iff.2 hv
  rcases le_or_gt θ (nrm a b 1 v ^ 2) with h | h
  · rw [lowRes_eq_zero hv h, mul_zero]; positivity
  have r0 := F.pos hv
  have lo := F.lo v
  set r := nrm a b 1 v with hr
  have hr1 : r ≤ 1 := by nlinarith
  have k1 : lowRes e θ a b v ≤ r ^ (-2 : ℝ) := by
    refine (max_le (Real.rpow_nonneg r0.le _) (sub_le_self _ (lowKer_nonneg hθ he1 _ _ _))).trans ?_
    exact Real.rpow_le_rpow_of_exponent_ge r0 hr1 (by linarith)
  have k2 : ‖v‖ ≤ r / m := by rw [le_div_iff₀ hm]; linarith
  have k3 : r ^ (1 / 2 : ℝ) ≤ θ ^ (1 / 4 : ℝ) := by
    have := Real.rpow_le_rpow (sq_nonneg r) h.le (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul r0.le, show ((2 : ℕ) : ℝ) * (1 / 4) = 1 / 2 by norm_num] at this
  have k4 : r ^ ((3 / 2 : ℝ) - 3) ≤ m ^ ((3 / 2 : ℝ) - 3) * ‖v‖ ^ ((3 / 2 : ℝ) - 3) := by
    rw [← Real.mul_rpow hm.le hv0.le]; exact Real.rpow_le_rpow_of_nonpos (mul_pos hm hv0) lo (by norm_num)
  have e1 : r / m * r ^ (-2 : ℝ) = r ^ (1 / 2 : ℝ) * r ^ ((3 / 2 : ℝ) - 3) * m⁻¹ := by
    rw [← Real.rpow_add r0, show (1 / 2 : ℝ) + (3 / 2 - 3) = 1 + -2 by norm_num, Real.rpow_add r0, Real.rpow_one]; ring
  have e2 : m ^ (-(5 / 2) : ℝ) = m ^ ((3 / 2 : ℝ) - 3) * m⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hm]; congr 1; norm_num
  calc ‖v‖ * lowRes e θ a b v ≤ r / m * r ^ (-2 : ℝ) := mul_le_mul k2 k1 (lowRes_nonneg _ _ _ _ _) (by positivity)
    _ = r ^ (1 / 2 : ℝ) * r ^ ((3 / 2 : ℝ) - 3) * m⁻¹ := e1
    _ ≤ θ ^ (1 / 4 : ℝ) * (m ^ ((3 / 2 : ℝ) - 3) * ‖v‖ ^ ((3 / 2 : ℝ) - 3)) * m⁻¹ :=
        mul_le_mul_of_nonneg_right (mul_le_mul k3 k4 (by positivity) (by positivity)) (by positivity)
    _ = _ := by rw [e2]; ring

/-- The support of the part cut off. -/
lemma norm_le_of_lowRes_ne (he1 : e ≤ 1) (F : Frm a b 1 m M) (hθm : θ ≤ m ^ 2 * κ ^ 2) (hκ : 0 ≤ κ) (h : lowRes e θ a b v ≠ 0) : ‖v‖ ≤ κ := by
  have hm := F.hm
  have hv : v ≠ 0 := by rintro rfl; exact h (lowRes_zero he1 _ _ _)
  have h1 : nrm a b 1 v ^ 2 < θ := by by_contra hc; exact h (lowRes_eq_zero hv (not_lt.1 hc))
  have h2 := pow_le_pow_left₀ (by positivity) (F.lo v) 2
  have h3 : (m * ‖v‖) ^ 2 ≤ (m * κ) ^ 2 := by rw [mul_pow m κ]; linarith
  exact le_of_mul_le_mul_left (le_of_sq_le_sq h3 (by positivity)) hm

/-- The integral of the part cut off with the weight of the norm. -/
lemma lintegral_norm_lowRes_le (hθ : 0 < θ) (hθ1 : θ ≤ 1) (he : 0 < e) (he1 : e ≤ 1) (F : Frm a b 1 m M) (hθm : θ ≤ m ^ 2 * 8 ^ 2) :
    ∫⁻ v, ENNReal.ofReal (‖v‖ * lowRes e θ a b v) ≤ ENNReal.ofReal (θ ^ (1 / 4 : ℝ) * m ^ (-(5 / 2) : ℝ) * ballInt (3 / 2)) := by
  have hm := F.hm
  set S : Set Plane := Metric.closedBall 0 8 with hS
  have mS : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  have i : IntegrableOn (fun d : Plane => ‖d‖ ^ ((3 / 2 : ℝ) - 3)) S := integrableOn_norm (by norm_num) (by norm_num)
  have h1 : ∀ v, ENNReal.ofReal (‖v‖ * lowRes e θ a b v) ≤ S.indicator (fun v => ENNReal.ofReal (θ ^ (1 / 4 : ℝ) * m ^ (-(5 / 2) : ℝ) * ‖v‖ ^ ((3 / 2 : ℝ) - 3))) v := fun v => by
    by_cases hv : v ∈ S
    · rw [indicator_of_mem hv]; exact ENNReal.ofReal_le_ofReal (norm_mul_lowRes_le hθ hθ1 he he1 F v)
    · have : lowRes e θ a b v = 0 := by
        by_contra hc
        exact hv (mem_closedBall_zero_iff.2 (norm_le_of_lowRes_ne he1 F hθm (by norm_num) hc))
      rw [this, mul_zero, ENNReal.ofReal_zero]; exact zero_le
  refine (lintegral_mono h1).trans (le_of_eq ?_)
  rw [lintegral_indicator mS, ← ofReal_integral_eq_lintegral_ofReal (i.const_mul _) (ae_of_all _ fun v => by positivity), integral_const_mul]
  rfl

end InverseConstants
