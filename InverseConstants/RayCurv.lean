/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.RayDeriv
public import InverseConstants.RayMix
public import InverseConstants.LinearImage

/-!
# The second variation from the integrals along the rays

The losses along the rays bound the second variation of the logarithm of the mixture from below, up to the variance of the
logarithmic derivatives along the rays.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal Pointwise

namespace InverseConstants

variable {ι : Type} [Fintype ι] {u v : ι → Dir} {α c z ε : ι → ℝ} {i : ι} {d w : Plane} {s t e a J D m σ : ℝ} {K L : Set Plane}
  {F : ℝ → ℝ} {S : Plane ≃L[ℝ] Plane}

/-! ## The integrals of the dilates -/

lemma IsBody.rayInt_smul (hK : IsBody K) (e σ : ℝ) (w : Plane) : rayInt e (Real.exp σ • K) w = Real.exp ((2 + e) * σ) * rayInt e K w := by
  have h : ∀ x, rayDens e (Real.exp σ • K) w x = Real.exp ((2 + e) * σ) * rayDens e K w (x - σ) := fun x => by
    have e1 : Real.exp x • w = Real.exp σ • (Real.exp (x - σ) • w) := by rw [smul_smul, ← Real.exp_add]; congr 2; ring
    rw [rayDens, rayDens, e1, hK.covR_smul (Real.exp_pos _) (hK.exp_smul σ), ← Real.exp_natCast_mul, ← mul_assoc, ← mul_assoc, ← Real.exp_add,
      ← Real.exp_add]
    congr 2; push_cast; ring
  rw [rayInt, rayInt]
  simp only [h]
  rw [integral_const_mul, integral_sub_right_eq_self (fun x => rayDens e K w x)]

lemma IsBody.rayInt_mono (hK : IsBody K) (hL : IsBody L) (he : 0 < e) (hw : w ≠ 0) (h : K ⊆ L) : rayInt e K w ≤ rayInt e L w :=
  integral_mono (hK.integrable_rayDens he hw) (hL.integrable_rayDens he hw) fun _ =>
    mul_le_mul_of_nonneg_left (hL.covR_mono h _) (Real.exp_pos _).le

lemma IsNet.rayInt_line (H : IsNet α u c) (hz : ∀ i, |z i| ≤ 2) (he : 0 < e) (he1 : e ≤ 1) (hw : w ≠ 0) (t : ℝ) :
    Real.exp (-(6 * |t|)) * rayInt e (wulff u c) w ≤ rayInt e (wulff u (lineC c z t)) w ∧
      rayInt e (wulff u (lineC c z t)) w ≤ Real.exp (6 * |t|) * rayInt e (wulff u c) w := by
  have c0 : lineC c z 0 = c := by funext i; simp [lineC]
  have h1 := H.line_subset hz 0 t
  have h2 := H.line_subset hz t 0
  rw [c0, sub_zero] at h1
  rw [c0, zero_sub, abs_neg] at h2
  have B := (H.congr (lineC c z t)).isBody
  have a1 := B.rayInt_mono (H.isBody.exp_smul _) he hw h1
  have a2 := H.isBody.rayInt_mono (B.exp_smul _) he hw h2
  rw [IsBody.rayInt_smul H.isBody] at a1
  rw [IsBody.rayInt_smul B] at a2
  have h3 : Real.exp ((2 + e) * (2 * |t|)) ≤ Real.exp (6 * |t|) := Real.exp_le_exp.2 (by nlinarith [abs_nonneg t])
  refine ⟨?_, a1.trans (mul_le_mul_of_nonneg_right h3 (rayInt_nonneg _ _ _))⟩
  have := a2.trans (mul_le_mul_of_nonneg_right h3 (rayInt_nonneg _ _ _))
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]; exact this

/-! ## The two quotients -/

/-- The difference of the square roots. -/
noncomputable def rootDiff (F : ℝ → ℝ) (a t : ℝ) : ℝ := √(Real.exp (-(a * t)) * F t) - √(Real.exp (a * t) * F (-t))

/-- The change of the sum by the weights. -/
noncomputable def tiltSum (F : ℝ → ℝ) (a t : ℝ) : ℝ := (Real.exp (-(a * t)) - 1) * F t + (Real.exp (a * t) - 1) * F (-t)

lemma half_sum_eq (h1 : 0 ≤ F t) (h2 : 0 ≤ F (-t)) :
    (Real.exp (-(a * t)) * F t + Real.exp (a * t) * F (-t)) / 2 = √(F t * F (-t)) + rootDiff F a t ^ 2 / 2 := by
  have E1 := Real.exp_pos (-(a * t)); have E2 := Real.exp_pos (a * t)
  have h : √(Real.exp (-(a * t)) * F t) * √(Real.exp (a * t) * F (-t)) = √(F t * F (-t)) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    calc _ = Real.exp (-(a * t)) * Real.exp (a * t) * (F t * F (-t)) := by ring
      _ = _ := by rw [← Real.exp_add]; simp
  rw [rootDiff, sub_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), mul_assoc 2, h]; ring

lemma tendsto_rootDiff (hJ : 0 < J) (h0 : F 0 = J) (hF : HasDerivAt F D 0) (a : ℝ) :
    Tendsto (fun t => rootDiff F a t ^ 2 / t ^ 2) (𝓝[>] 0) (𝓝 ((D - a * J) ^ 2 / J)) := by
  have sJ := Real.sqrt_pos.2 hJ
  have e1 : HasDerivAt (fun t => Real.exp (-(a * t))) (-a) 0 := by
    have := ((hasDerivAt_id' (0 : ℝ)).const_mul a).neg.exp
    simpa using this
  have h1 : HasDerivAt (fun t => √(Real.exp (-(a * t)) * F t)) ((D - a * J) / (2 * √J)) 0 := by
    have := (e1.mul hF).sqrt (by simp [h0, hJ.ne'])
    refine this.congr_deriv ?_
    simp [h0]; ring
  have h2 : HasDerivAt (fun t => √(Real.exp (a * t) * F (-t))) (-((D - a * J) / (2 * √J))) 0 := by
    have h1' : HasDerivAt (fun t => √(Real.exp (-(a * t)) * F t)) ((D - a * J) / (2 * √J)) (-(0 : ℝ)) := by rwa [neg_zero]
    have := h1'.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    simpa [Function.comp_def] using this
  have h3 := (hasDerivAt_iff_tendsto_slope.1 (h1.sub h2)).mono_left (nhdsGT_le_nhdsNE (0 : ℝ))
  have h4 := h3.pow 2
  have e2 : ((D - a * J) / (2 * √J) - -((D - a * J) / (2 * √J))) ^ 2 = (D - a * J) ^ 2 / J := by
    rw [sub_neg_eq_add]
    have hq := Real.sq_sqrt hJ.le
    have e3 : ((D - a * J) / (2 * √J) + (D - a * J) / (2 * √J)) ^ 2 = (D - a * J) ^ 2 / √J ^ 2 := by field_simp; ring
    rw [e3, hq]
  rw [e2] at h4
  refine h4.congr fun t => ?_
  simp [slope_def_field, rootDiff, div_pow]

lemma tendsto_tiltSum (h0 : F 0 = J) (hF : HasDerivAt F D 0) (a : ℝ) :
    Tendsto (fun t => tiltSum F a t / t ^ 2) (𝓝[>] 0) (𝓝 (a ^ 2 * J - 2 * a * D)) := by
  have hm := nhdsGT_le_nhdsNE (0 : ℝ)
  have p1 : HasDerivAt (fun t => Real.exp (a * t)) a 0 := by
    have := ((hasDerivAt_id' (0 : ℝ)).const_mul a).exp
    simpa using this
  have p2 : HasDerivAt (fun t => Real.exp (-(a * t))) (-a) 0 := by
    have := ((hasDerivAt_id' (0 : ℝ)).const_mul a).neg.exp
    simpa using this
  have p3 : HasDerivAt (fun t => F (-t)) (-D) 0 := by
    have hF' : HasDerivAt F D (-(0 : ℝ)) := by rwa [neg_zero]
    simpa [Function.comp_def] using hF'.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
  have p4 : HasDerivAt (fun t => Real.exp (a / 2 * t) - Real.exp (-(a / 2 * t))) a 0 := by
    have h1 := ((hasDerivAt_id' (0 : ℝ)).const_mul (a / 2)).exp
    have h2 := ((hasDerivAt_id' (0 : ℝ)).const_mul (a / 2)).neg.exp
    refine (h1.sub h2).congr_deriv ?_
    simp
  have s1 := (hasDerivAt_iff_tendsto_slope.1 p1).mono_left hm
  have s2 := (hasDerivAt_iff_tendsto_slope.1 p2).mono_left hm
  have s3 := (hasDerivAt_iff_tendsto_slope.1 p3).mono_left hm
  have s4 := (hasDerivAt_iff_tendsto_slope.1 p4).mono_left hm
  have s5 := (hasDerivAt_iff_tendsto_slope.1 hF).mono_left hm
  have := ((s2.mul s5).add (s1.mul s3)).add ((s4.pow 2).const_mul J)
  rw [show -a * D + a * -D + J * a ^ 2 = a ^ 2 * J - 2 * a * D by ring] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have E1 : Real.exp (a / 2 * t) ^ 2 = Real.exp (a * t) := by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have E2 : Real.exp (-(a / 2 * t)) ^ 2 = Real.exp (-(a * t)) := by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have E3 : Real.exp (a / 2 * t) * Real.exp (-(a / 2 * t)) = 1 := by rw [← Real.exp_add]; simp
  have E4 : (Real.exp (a / 2 * t) - Real.exp (-(a / 2 * t))) ^ 2 = Real.exp (a * t) + Real.exp (-(a * t)) - 2 := by
    rw [sub_sq, E1, E2, mul_assoc, E3]; ring
  simp only [slope_def_field, sub_zero, mul_zero, neg_zero, Real.exp_zero, sub_self, h0, tiltSum]
  rw [div_pow, E4]
  field_simp; ring

lemma exp_bounds {x : ℝ} (hx : |x| ≤ 1) : |Real.exp x - 1| ≤ 2 * |x| := Real.abs_exp_sub_one_le hx

/-- The bounds of the two quotients. -/
lemma quotient_bounds (hJ : 0 ≤ J) (hF : ∀ t, Real.exp (-(6 * |t|)) * J ≤ F t ∧ F t ≤ Real.exp (6 * |t|) * J) (ht : 0 < t)
    (ht1 : (6 + |a|) * t ≤ 1) :
    rootDiff F a t ^ 2 / t ^ 2 ≤ (4 * (6 + |a|)) ^ 2 * J ∧ |tiltSum F a t / t ^ 2| ≤ (4 * (6 + |a|)) ^ 2 * J := by
  have ha := abs_nonneg a
  set n := 6 + |a| with hn
  have n6 : 6 ≤ n := by linarith
  have at1 : |a * t| ≤ |a| * t := by rw [abs_mul, abs_of_pos ht]
  have at2 := abs_le.1 at1
  have F1 := hF t
  have F2 := hF (-t)
  rw [abs_neg] at F2
  rw [abs_of_pos ht] at F1 F2
  have nt : 0 ≤ n * t := by positivity
  have sq : ∀ {x y : ℝ}, Real.exp (-(6 * t)) * J ≤ y → y ≤ Real.exp (6 * t) * J → -(|a| * t) ≤ x → x ≤ |a| * t →
      Real.exp (-(n * t)) * √J ≤ √(Real.exp x * y) ∧ √(Real.exp x * y) ≤ Real.exp (n * t) * √J := fun {x y} h1 h2 h3 h4 => by
    have y0 : 0 ≤ y := le_trans (by positivity) h1
    have e0 : ∀ r, Real.exp r * √J = √(Real.exp (2 * r) * J) := fun r => by
      rw [Real.sqrt_mul (Real.exp_pos _).le, show Real.exp (2 * r) = Real.exp r ^ 2 by rw [← Real.exp_natCast_mul]; push_cast; rfl,
        Real.sqrt_sq (Real.exp_pos _).le]
    rw [e0, e0]
    refine ⟨Real.sqrt_le_sqrt ?_, Real.sqrt_le_sqrt ?_⟩
    · calc _ ≤ Real.exp (-(|a| * t)) * (Real.exp (-(6 * t)) * J) := by
            rw [← mul_assoc, ← Real.exp_add]
            exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by rw [hn] at nt ⊢; nlinarith)) hJ
        _ ≤ _ := mul_le_mul (Real.exp_le_exp.2 h3) h1 (by positivity) (Real.exp_pos _).le
    · calc _ ≤ Real.exp (|a| * t) * (Real.exp (6 * t) * J) := mul_le_mul (Real.exp_le_exp.2 h4) h2 y0 (Real.exp_pos _).le
        _ ≤ _ := by
            rw [← mul_assoc, ← Real.exp_add]
            exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by rw [hn] at nt ⊢; nlinarith)) hJ
  have q1 := sq F1.1 F1.2 (x := -(a * t)) (by linarith [at2.2]) (by linarith [at2.1])
  have q2 := sq F2.1 F2.2 (x := a * t) at2.1 at2.2
  have E1 := (abs_le.1 (exp_bounds (x := n * t) (by rwa [abs_of_nonneg nt]))).2
  have E2 := (abs_le.1 (exp_bounds (x := -(n * t)) (by rwa [abs_neg, abs_of_nonneg nt]))).1
  rw [abs_of_nonneg nt] at E1
  rw [abs_neg, abs_of_nonneg nt] at E2
  have sJ := Real.sqrt_nonneg J
  have d1 : |rootDiff F a t| ≤ 4 * (n * t) * √J := by
    have : Real.exp (n * t) * √J - Real.exp (-(n * t)) * √J ≤ 4 * (n * t) * √J := by
      rw [← sub_mul]; exact mul_le_mul_of_nonneg_right (by linarith) sJ
    rw [rootDiff, abs_le]; constructor <;> linarith [q1.1, q1.2, q2.1, q2.2]
  constructor
  · rw [div_le_iff₀ (by positivity), ← sq_abs]
    calc _ ≤ (4 * (n * t) * √J) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) d1 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt hJ]; ring
  · have b1 : |Real.exp (-(a * t)) - 1| ≤ 2 * (|a| * t) :=
      (exp_bounds (by rw [abs_neg]; nlinarith)).trans (by rw [abs_neg]; linarith)
    have b2 : |Real.exp (a * t) - 1| ≤ 2 * (|a| * t) := (exp_bounds (by nlinarith)).trans (by linarith)
    have c1 := (abs_le.1 (exp_bounds (x := 6 * t) (by rw [abs_of_pos (by positivity)]; nlinarith))).2
    have c2 := (abs_le.1 (exp_bounds (x := -(6 * t)) (by rw [abs_neg, abs_of_pos (by positivity)]; nlinarith))).1
    rw [abs_of_pos (by positivity)] at c1
    rw [abs_neg, abs_of_pos (by positivity)] at c2
    have G : ∀ {y : ℝ}, Real.exp (-(6 * t)) * J ≤ y → y ≤ Real.exp (6 * t) * J → |y - J| ≤ 12 * t * J := fun {y} h1 h2 => by
      refine abs_le.2 ⟨?_, ?_⟩ <;> nlinarith [mul_le_mul_of_nonneg_right c1 hJ, mul_le_mul_of_nonneg_right c2 hJ]
    have g1 := G F1.1 F1.2
    have g2 := G F2.1 F2.2
    have b3 : |Real.exp (-(a * t)) + Real.exp (a * t) - 2| ≤ 4 * (|a| * t) ^ 2 := by
      have e0 : Real.exp (-(a * t)) + Real.exp (a * t) - 2 = -((Real.exp (-(a * t)) - 1) * (Real.exp (a * t) - 1)) := by
        have : Real.exp (-(a * t)) * Real.exp (a * t) = 1 := by rw [← Real.exp_add]; simp
        linear_combination this
      rw [e0, abs_neg, abs_mul]
      calc _ ≤ 2 * (|a| * t) * (2 * (|a| * t)) := mul_le_mul b1 b2 (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have e1 : tiltSum F a t = (Real.exp (-(a * t)) - 1) * (F t - J) + (Real.exp (a * t) - 1) * (F (-t) - J) +
        (Real.exp (-(a * t)) + Real.exp (a * t) - 2) * J := by rw [tiltSum]; ring
    rw [abs_div, abs_of_pos (show 0 < t ^ 2 by positivity), div_le_iff₀ (by positivity), e1]
    calc _ ≤ 2 * (|a| * t) * (12 * t * J) + 2 * (|a| * t) * (12 * t * J) + 4 * (|a| * t) ^ 2 * J := by
          refine (abs_add_three _ _ _).trans (add_le_add (add_le_add ?_ ?_) ?_) <;> rw [abs_mul]
          · exact mul_le_mul b1 g1 (abs_nonneg _) (by positivity)
          · exact mul_le_mul b2 g2 (abs_nonneg _) (by positivity)
          · rw [abs_of_nonneg hJ]; exact mul_le_mul_of_nonneg_right b3 hJ
      _ = (48 * |a| + 4 * |a| ^ 2) * (t ^ 2 * J) := by ring
      _ ≤ (4 * n) ^ 2 * (t ^ 2 * J) := mul_le_mul_of_nonneg_right (by rw [hn]; nlinarith) (by positivity)
      _ = _ := by ring

end InverseConstants
