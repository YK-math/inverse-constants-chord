/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.BoxLaw
public import InverseConstants.SmallScaleDeficit

@[expose] public section

/-!
# The upper bound at the critical ratio

At the ratio `1 / √2` the square has no room in the class. Squares with the corners cut off are used instead: the length of the cut and
the length of the step tend to zero together.
-/

open Set Filter Topology MeasureTheory

namespace InverseConstants

variable {K L : Set Plane} {q s t κ : ℝ}

/-! ### The second difference and the inclusion of bodies -/

lemma abs_integral_weightDiff_le {g : Plane → ℝ} (hg : ∀ d, 0 ≤ g d) (hq1 : 1 ≤ q) (hq3 : q ≤ 3) (ht : |t| ≤ 1 / 2)
    (i : Integrable fun d => ‖d‖ ^ (q - 3) * g d) :
    |∫ d, weightDiff q t d * g d| ≤ 8 * t ^ 2 * ∫ d, ‖d‖ ^ (q - 3) * g d := by
  rw [← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg (ae_of_all _ fun d => abs_nonneg _) (i.const_mul _) ?_)
  filter_upwards [ae_ne_zero] with d hd
  rw [abs_mul, abs_of_nonneg (hg d), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (abs_weightDiff_le hq1 hq3 ht hd) (hg d)

lemma IsBody.second_one (hK : IsBody K) (t : ℝ) :
    chordInt 1 (stretched t K) + chordInt 1 (stretched (-t) K) - 2 * chordInt 1 K = 0 := by
  have hv : ∀ t, volume (stretched t K) = volume K := fun t =>
    (measurePreserving_stretch (-t)).measure_preimage hK.measurableSet.nullMeasurableSet
  rw [hK.chordInt_one, (isBody_stretched hK t).chordInt_one, (isBody_stretched hK (-t)).chordInt_one, hv, hv]
  ring

lemma IsBody.integrable_norm_covR (hK : IsBody K) (hq : 1 < q) :
    Integrable (fun d => ‖d‖ ^ (q - 3) * covR K d) ∧ chordInt q K = q * (q - 1) / 2 * ∫ d, ‖d‖ ^ (q - 3) * covR K d := by
  have h := hK.integrable_weight hq 0
  rw [stretched_zero] at h
  simpa only [stretch_zero, LinearMap.id_apply] using h

lemma IsBody.abs_second_le (hK : IsBody K) (hq1 : 1 ≤ q) (hq3 : q ≤ 3) (ht : |t| ≤ 1 / 2) :
    |chordInt q (stretched t K) + chordInt q (stretched (-t) K) - 2 * chordInt q K| ≤ 8 * t ^ 2 * chordInt q K := by
  rcases hq1.eq_or_lt with rfl | hq
  · rw [hK.second_one, abs_zero]
    have := (hK.chordInt_pos (q := 1) (by norm_num)).le
    positivity
  have hc : 0 ≤ q * (q - 1) / 2 := by have := sub_pos.2 hq; positivity
  obtain ⟨i, e⟩ := hK.integrable_norm_covR hq
  rw [(hK.integrable_weightDiff hq t).2, abs_mul, abs_of_nonneg hc, e]
  calc _ ≤ q * (q - 1) / 2 * (8 * t ^ 2 * ∫ d, ‖d‖ ^ (q - 3) * covR K d) :=
        mul_le_mul_of_nonneg_left (abs_integral_weightDiff_le (covR_nonneg K) hq1 hq3 ht i) hc
    _ = _ := by ring

lemma IsBody.abs_second_sub_le (hK : IsBody K) (hL : IsBody L) (h : K ⊆ L) (hq1 : 1 ≤ q) (hq3 : q ≤ 3) (ht : |t| ≤ 1 / 2) :
    |(chordInt q (stretched t L) + chordInt q (stretched (-t) L) - 2 * chordInt q L) -
      (chordInt q (stretched t K) + chordInt q (stretched (-t) K) - 2 * chordInt q K)| ≤ 8 * t ^ 2 * (chordInt q L - chordInt q K) := by
  rcases hq1.eq_or_lt with rfl | hq
  · rw [hK.second_one, hL.second_one, sub_zero, abs_zero]
    have := hK.chordInt_mono hL h (q := 1) (by norm_num)
    exact mul_nonneg (by positivity) (by linarith)
  have hc : 0 ≤ q * (q - 1) / 2 := by have := sub_pos.2 hq; positivity
  obtain ⟨iK, eK⟩ := hK.integrable_norm_covR hq
  obtain ⟨iL, eL⟩ := hL.integrable_norm_covR hq
  obtain ⟨jK, fK⟩ := hK.integrable_weightDiff hq t
  obtain ⟨jL, fL⟩ := hL.integrable_weightDiff hq t
  have hg : ∀ d, 0 ≤ covR L d - covR K d := fun d => sub_nonneg.2 <|
    ENNReal.toReal_mono ((cov_le hL.measurableSet d).trans_lt hL.volume_ne_top.lt_top).ne (cov_mono h d)
  have e1 : (fun d => ‖d‖ ^ (q - 3) * (covR L d - covR K d)) =
      fun d => ‖d‖ ^ (q - 3) * covR L d - ‖d‖ ^ (q - 3) * covR K d := funext fun d => mul_sub _ _ _
  have e2 : (fun d => weightDiff q t d * (covR L d - covR K d)) =
      fun d => weightDiff q t d * covR L d - weightDiff q t d * covR K d := funext fun d => mul_sub _ _ _
  have i : Integrable fun d => ‖d‖ ^ (q - 3) * (covR L d - covR K d) := by rw [e1]; exact iL.sub iK
  have h1 := abs_integral_weightDiff_le hg hq1 hq3 ht i
  rw [e1, e2, integral_sub jL jK, integral_sub iL iK] at h1
  rw [fK, fL, eK, eL, ← mul_sub, ← mul_sub, abs_mul, abs_of_nonneg hc]
  calc _ ≤ q * (q - 1) / 2 * (8 * t ^ 2 * ((∫ d, ‖d‖ ^ (q - 3) * covR L d) - ∫ d, ‖d‖ ^ (q - 3) * covR K d)) := by
        refine mul_le_mul_of_nonneg_left (h1.trans (le_of_eq ?_)) hc; ring
    _ = _ := by ring

/-! ### Comparison of the cut squares with the rectangles -/

lemma log_compare {F₀ F I₀ I W A B t : ℝ} (hF0 : 0 < F₀) (hF : 0 < F) (hW : 0 < W) (hA : 0 ≤ A) (hB : 0 ≤ B) (ht : 0 < t)
    (ht1 : t ≤ 1 / 40) (hBt : B * t ^ 2 ≤ 1 / 10) (h1 : |F₀ - F| ≤ 4 * t ^ 2 * F₀) (h2 : I₀ ≤ F₀) (h3 : F₀ - I₀ ≤ B * t ^ 2 * F₀)
    (h4 : I₀ - (F₀ - F) - 4 * t ^ 2 * (F₀ - I₀) ≤ I) (h5 : W ≤ I₀ + A * t ^ 3 * F₀) :
    0 < I ∧ Real.log W - Real.log I ≤ Real.log F₀ - Real.log F + (16 * B + 4 * A) * t ^ 3 := by
  obtain ⟨a1, a2⟩ := abs_le.1 h1
  have t2 : t ^ 2 ≤ 1 / 1600 := by nlinarith
  have c1 : 4 * t ^ 2 * F₀ ≤ F₀ / 400 := by nlinarith
  have c2 : B * t ^ 2 * F₀ ≤ F₀ / 10 := by nlinarith
  have c3 : 4 * t ^ 2 * (F₀ - I₀) ≤ F₀ / 4000 := by nlinarith
  have c4 : 4 * t ^ 2 * (F₀ - I₀) ≤ 4 * t ^ 2 * (B * t ^ 2 * F₀) := mul_le_mul_of_nonneg_left h3 (by positivity)
  have hI : F₀ / 2 ≤ I := by linarith
  have hI0 : 0 < I := by linarith
  refine ⟨hI0, ?_⟩
  have t4 : B * t ^ 4 ≤ B * t ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.le (by linarith) (by norm_num)) hB
  have k1 : (F₀ - F) * (F₀ - I₀) ≤ 4 * t ^ 2 * F₀ * (B * t ^ 2 * F₀) :=
    mul_le_mul a2 h3 (by linarith) (by positivity)
  have k2 : W * F ≤ (I₀ + A * t ^ 3 * F₀) * F := mul_le_mul_of_nonneg_right h5 hF.le
  have k3 : (I₀ - (F₀ - F) - 4 * t ^ 2 * (B * t ^ 2 * F₀)) * F₀ ≤ I * F₀ := mul_le_mul_of_nonneg_right (by linarith) hF0.le
  have k4 : A * t ^ 3 * F₀ * F ≤ A * t ^ 3 * F₀ * (2 * F₀) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have k5 : W * F ≤ I * F₀ + (8 * B + 2 * A) * t ^ 3 * F₀ ^ 2 := by
    have := mul_le_mul_of_nonneg_right t4 (sq_nonneg F₀)
    nlinarith
  have k6 : (8 * B + 2 * A) * t ^ 3 * F₀ ^ 2 ≤ (16 * B + 4 * A) * t ^ 3 * (I * F₀) := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hI hF0.le) (show 0 ≤ (16 * B + 4 * A) * t ^ 3 by positivity)
    refine le_trans (le_of_eq ?_) this; ring
  have k7 : W * F ≤ I * F₀ * Real.exp ((16 * B + 4 * A) * t ^ 3) := by
    have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((16 * B + 4 * A) * t ^ 3)) (mul_pos hI0 hF0).le
    linarith
  have := Real.log_le_log (by positivity) k7
  rw [Real.log_mul hW.ne' hF.ne', Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul hI0.ne' hF0.ne', Real.log_exp] at this
  linarith

lemma stretched_neg_square (hq : 1 ≤ q) (t : ℝ) : chordInt q (box (-t)) = chordInt q (box t) := by
  rw [box_eq, box_eq]; exact chordInt_stretched_neg two_pos t hq

/-- The deficit of the pair of cut squares is at most the drop of the chord integrals of the rectangles, up to a third order term. -/
lemma exists_deficit_cut_le : ∃ C, 0 ≤ C ∧ ∀ (q : Icc (1 : ℝ) 3) (t : ℝ), 0 < t → t ≤ 1 / 2000 →
    deficit (logChord (ExpLaw.single q).law) (stretched t (cutSquare (2 - 8 * t))) (stretched (-t) (cutSquare (2 - 8 * t))) ≤
      Real.log (chordInt q (box 0)) / ((q : ℝ) + 1) - Real.log (chordInt q (box t)) / ((q : ℝ) + 1) + C * t ^ 3 := by
  refine ⟨16 * 196608 + 4 * 245760, by norm_num, fun q t ht ht1 => ?_⟩
  have hpi := Real.pi_pos
  set s := 2 - 8 * t with hs
  have hs1 : 1 ≤ s := by rw [hs]; linarith
  have hs0 : 0 < s := by linarith
  have hM := isBody_cutSquare hs0
  have hN := isBody_cutSquare two_pos
  have hK := isBody_stretched hM t
  have hL := isBody_stretched hM (-t)
  have hq0 : (0 : ℝ) < q := by linarith [q.2.1]
  have ht2 : |t| ≤ 1 / 2 := by rw [abs_of_pos ht]; linarith
  have hsub : cutSquare s ⊆ cutSquare 2 := cutSquare_mono (by rw [hs]; linarith)
  obtain ⟨b1, b2⟩ := cutBound_bounds ht.le (by linarith) hs
  set W := wulff id (interp (logSupp (stretched t (cutSquare s))) (logSupp (stretched (-t) (cutSquare s))) (1 / 2)) with hW
  have hWb : IsBody W := isBody_interp hK hL _
  have hM' := isBody_cutSquare (hs0.trans_le b1)
  have h2 : chordInt q W ≤ chordInt q (cutSquare (cutBound s t)) :=
    chordInt_mono hWb.measurableSet hM'.measurableSet (midpoint_subset hs1 ht.le) hq0 two_pos.le fun x hx => cutSquare_norm_le hx
  have h3 := hM.chordInt_sub_le hM' (cutSquare_mono b1) q.2 (R := 2) (by norm_num) fun x hx => cutSquare_norm_le hx
  have h4 := volume_cutSquare_sub_le b1 (by rw [hs]; linarith) hs0
  have h5 : 4 * (2 - s) * (cutBound s t - s) ≤ 320 * t ^ 3 := by
    have : 4 * (2 - s) = 32 * t := by rw [hs]; ring
    rw [this]
    calc 32 * t * (cutBound s t - s) ≤ 32 * t * (10 * t ^ 2) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  have h6 : chordInt q W ≤ chordInt q (cutSquare s) + 15360 * Real.pi * t ^ 3 := by
    have : 3 * (2 * (2 : ℝ)) ^ 2 * Real.pi * ((volume (cutSquare (cutBound s t))).toReal - (volume (cutSquare s)).toReal) ≤
        3 * (2 * (2 : ℝ)) ^ 2 * Real.pi * (320 * t ^ 3) := mul_le_mul_of_nonneg_left (h4.trans h5) (by positivity)
    nlinarith
  have e0 : box 0 = cutSquare 2 := by rw [box_eq, stretched_zero]
  set F₀ := chordInt q (box 0) with hF0
  have h8 : Real.pi / 16 ≤ F₀ := by
    have hb : Metric.closedBall 0 (2 * (1 / 4 : ℝ)) ⊆ box 0 := by
      rw [e0]
      exact Subset.trans (Metric.closedBall_subset_closedBall (by norm_num)) (closedBall_subset_cutSquare one_le_two (by norm_num))
    have a := le_chordInt (isBody_box 0).measurableSet hq0 (R := 2) (by norm_num)
      (fun x hx => cutSquare_norm_le (by rwa [e0] at hx)) (by norm_num) hb
    refine le_trans ?_ a
    have : (1 / 8 : ℝ) ≤ (2 * (1 / 4)) ^ (q : ℝ) := by
      calc (1 / 8 : ℝ) = (2 * (1 / 4)) ^ (3 : ℝ) := by norm_num
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) q.2.2
    nlinarith
  have h9 := hM.chordInt_sub_le hN hsub q.2 (R := 2) (by norm_num) fun x hx => cutSquare_norm_le hx
  have h10 := volume_cutSquare_sub_le (s := s) (s' := 2) (by rw [hs]; linarith) (by rw [hs]; linarith) hs0
  have h11 : F₀ - chordInt q (cutSquare s) ≤ 196608 * t ^ 2 * F₀ := by
    have a1 : 4 * (2 - s) * (2 - s) = 256 * t ^ 2 := by rw [hs]; ring
    have a2 : 3 * (2 * (2 : ℝ)) ^ 2 * Real.pi * ((volume (cutSquare 2)).toReal - (volume (cutSquare s)).toReal) ≤
        3 * (2 * (2 : ℝ)) ^ 2 * Real.pi * (256 * t ^ 2) := mul_le_mul_of_nonneg_left (h10.trans a1.le) (by positivity)
    have a3 := mul_le_mul_of_nonneg_left h8 (show 0 ≤ 196608 * t ^ 2 by positivity)
    rw [hF0, e0] at *
    nlinarith
  have h12 := hN.abs_second_le q.2.1 q.2.2 ht2
  have h13 := hM.abs_second_sub_le hN hsub q.2.1 q.2.2 ht2
  rw [chordInt_stretched_neg two_pos t q.2.1, ← box_eq, ← e0, ← hF0] at h12 h13
  rw [chordInt_stretched_neg hs0 t q.2.1] at h13
  have h14 : chordInt q (cutSquare s) ≤ F₀ := by rw [hF0, e0]; exact hM.chordInt_mono hN hsub q.2
  have hF := (isBody_box t).chordInt_pos q.2
  have hW0 : 0 < chordInt q W := hWb.chordInt_pos q.2
  have h15 : W.Nonempty := ⟨0, interior_subset hWb.zero_mem_interior⟩
  have t2 : t ^ 2 ≤ 1 / 4000000 := by nlinarith
  obtain ⟨-, h16⟩ := log_compare (F₀ := F₀) (F := chordInt q (box t)) (I₀ := chordInt q (cutSquare s))
    (I := chordInt q (stretched t (cutSquare s))) (W := chordInt q W) (A := 245760) (B := 196608) (t := t)
    (by linarith [div_pos hpi (by norm_num : (0 : ℝ) < 16)]) hF hW0 (by norm_num) (by norm_num) ht (by linarith) (by linarith)
    (by
      rw [abs_le] at h12 ⊢
      constructor <;> linarith [h12.1, h12.2]) h14 h11 (by linarith [(abs_le.1 h13).2])
    (by
      have a3 := mul_le_mul_of_nonneg_left h8 (show 0 ≤ 245760 * t ^ 3 by positivity)
      linarith)
  rw [deficit, logChord_single, logChord_single, logChord_single, ← hW, chordInt_stretched_neg hs0 t q.2.1]
  have e : Real.log (chordInt q W) / ((q : ℝ) + 1) - (Real.log (chordInt q (stretched t (cutSquare s))) / ((q : ℝ) + 1) +
      Real.log (chordInt q (stretched t (cutSquare s))) / ((q : ℝ) + 1)) / 2 =
      (Real.log (chordInt q W) - Real.log (chordInt q (stretched t (cutSquare s)))) / ((q : ℝ) + 1) := by ring
  have e' : Real.log F₀ / ((q : ℝ) + 1) - Real.log (chordInt q (box t)) / ((q : ℝ) + 1) =
      (Real.log F₀ - Real.log (chordInt q (box t))) / ((q : ℝ) + 1) := by ring
  rw [e, e']
  have h17 : (16 * 196608 + 4 * 245760) * t ^ 3 / ((q : ℝ) + 1) ≤ (16 * 196608 + 4 * 245760) * t ^ 3 :=
    div_le_self (by positivity) (by linarith)
  calc _ ≤ (Real.log F₀ - Real.log (chordInt q (box t)) + (16 * 196608 + 4 * 245760) * t ^ 3) / ((q : ℝ) + 1) :=
        div_le_div_of_nonneg_right h16 (by linarith)
    _ ≤ _ := by rw [add_div]; linarith

/-! ### The bound at the critical ratio -/

lemma boxLog_neg (P : ExpLaw) (s : ℝ) : boxLog P (-s) = boxLog P s := by
  have h : logChord P.law (box (-(s / 2))) = logChord P.law (box (s / 2)) :=
    integral_congr_ae (P.mem.mono fun q hq => by simp only [stretched_neg_square hq.1])
  rw [logChord_box, logChord_box, show 2 * -(s / 2) = -s by ring, mul_div_cancel₀ _ two_ne_zero] at h
  linarith

lemma tendsto_boxLog_zero (P : ExpLaw) :
    Tendsto (fun s => 8 * (boxLog P 0 - boxLog P s) / s ^ 2) (𝓝[≠] 0) (𝓝 (boxAvg P 0)) := by
  have d1 := hasDerivAt_boxLog P
  have d2 : HasDerivAt (deriv (boxLog P)) (-(boxAvg P 0) / 4) 0 := by
    rw [show deriv (boxLog P) = _ from funext fun s => (d1 s).deriv]; exact hasDerivAt_boxLog₁ P 0
  have ht : TwiceDiffAt (boxLog P) 0 :=
    twiceDiffAt_of_deriv (Eventually.of_forall fun s => (d1 s).differentiableAt) d2.differentiableAt
  have h0 : deriv (boxLog P) 0 = 0 := by
    have h1 : HasDerivAt (boxLog P) (deriv (boxLog P) 0) 0 := (d1 0).differentiableAt.hasDerivAt
    have h2 : HasDerivAt (fun s => boxLog P (-s)) (-deriv (boxLog P) 0) 0 := by
      have h3 : HasDerivAt (boxLog P) (deriv (boxLog P) 0) (-0) := by rwa [neg_zero]
      exact (h3.comp 0 (hasDerivAt_neg (0 : ℝ))).congr_deriv (mul_neg_one _)
    simp only [boxLog_neg] at h2
    linarith [h1.unique h2]
  have h := (tendsto_taylor_two ht).const_mul (-8)
  rw [iteratedDeriv_two, d2.deriv, show -8 * (-(boxAvg P 0) / 4 / 2) = boxAvg P 0 by ring] at h
  refine h.congr fun s => ?_
  rw [h0]; ring

/-- **The common test at the critical ratio.** -/
theorem bestConst_le_boxAvg_crit (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (P : ExpLaw) :
    bestConst P (1 / √2) ≤ boxAvg P 0 := by
  obtain ⟨C, hC, h⟩ := exists_deficit_cut_le
  have hκ : (0 : ℝ) ≤ 1 / √2 := by positivity
  have hκ1 : 1 / √2 < 1 := by rw [div_lt_one (by positivity)]; exact Real.lt_sqrt_of_sq_lt (by norm_num)
  have l1 : Tendsto (fun t : ℝ => 2 * t) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : ContinuousAt (fun t : ℝ => 2 * t) 0 := by fun_prop
      simpa using this.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_ne_zero two_ne_zero (ne_of_gt ht)
  have l2 : Tendsto (fun t : ℝ => 2 * C * t) (𝓝[>] 0) (𝓝 0) := by
    have : ContinuousAt (fun t : ℝ => 2 * C * t) 0 := by fun_prop
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  have l3 := ((tendsto_boxLog_zero P).comp l1).add l2
  rw [add_zero] at l3
  refine ge_of_tendsto l3 ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2000 by norm_num)] with t ht
  have ht0 := ht.1
  have ht1 := ht.2.le
  have hs1 : 1 ≤ 2 - 8 * t := by linarith
  have hM := isBody_cutSquare (by linarith : 0 < 2 - 8 * t)
  have hK := isBody_stretched hM t
  have hL := isBody_stretched hM (-t)
  have hd := le_logDist_stretched hs1 t
  have hA : Admissible (1 / √2) (stretched t (cutSquare (2 - 8 * t))) (stretched (-t) (cutSquare (2 - 8 * t))) :=
    ⟨hK, hL, round_stretched ht0 (by linarith) rfl (abs_of_pos ht0) hκ (by linarith),
      round_stretched ht0 (by linarith) rfl (by rw [abs_neg, abs_of_pos ht0]) hκ (by linarith), by linarith⟩
  have h1 := bestConst_mul_le hBM P hκ hκ1 hA
  rw [deficit_logChord P hK hL] at h1
  have i0 := integrable_logChord P.mem (isBody_box 0)
  have i1 := integrable_logChord P.mem (isBody_box t)
  have i2 : Integrable (fun q : ℝ => Real.log (chordInt q (box 0)) / (q + 1) - Real.log (chordInt q (box t)) / (q + 1)) P.law :=
    i0.sub i1
  have h2 : ∫ q, deficit (logChord (ExpLaw.single (expProj q)).law) (stretched t (cutSquare (2 - 8 * t)))
      (stretched (-t) (cutSquare (2 - 8 * t))) ∂P.law ≤
      ∫ q, (Real.log (chordInt q (box 0)) / (q + 1) - Real.log (chordInt q (box t)) / (q + 1) + C * t ^ 3) ∂P.law :=
    integral_mono_ae (integrable_deficit P hK hL) (i2.add (integrable_const _))
      (P.mem.mono fun q hq => by
        have := h (expProj q) t ht0 ht1
        rwa [expProj_eq hq] at this)
  have h3 : ∫ q, (Real.log (chordInt q (box 0)) / (q + 1) - Real.log (chordInt q (box t)) / (q + 1) + C * t ^ 3) ∂P.law =
      boxLog P 0 - boxLog P (2 * t) + C * t ^ 3 := by
    rw [integral_add i2 (integrable_const _), integral_sub i0 i1]
    have e0 := logChord_box P 0
    have e1 := logChord_box P t
    rw [mul_zero] at e0
    rw [logChord] at e0 e1
    rw [e0, e1]
    simp
  rw [h3] at h2
  have h4 : bestConst P (1 / √2) * (2 * t) ^ 2 ≤ bestConst P (1 / √2) * logDist (stretched t (cutSquare (2 - 8 * t)))
      (stretched (-t) (cutSquare (2 - 8 * t))) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hd 2) (bestConst_nonneg hBM P hκ hκ1)
  have h5 : bestConst P (1 / √2) * (2 * t) ^ 2 ≤ 8 * (boxLog P 0 - boxLog P (2 * t)) + 2 * C * t * (2 * t) ^ 2 := by nlinarith
  have hs2 : 0 < (2 * t) ^ 2 := by positivity
  simp only [Function.comp_apply]
  rw [← mul_div_cancel_right₀ (2 * C * t) hs2.ne', ← add_div, le_div_iff₀ hs2]
  exact h5

lemma exists_boxCurv_low_zero_le {ε : ℝ} (hε : 0 < ε) : ∃ a₀ > 0, ∀ a, 0 ≤ a → a ≤ a₀ →
    boxCurv (2 * a) 0 ≤ (1 + ε) * (dMinus 1 * (2 * a)) := by
  have t1 : ∀ᶠ a : ℝ in 𝓝 0, (1 + 200 * a) * (1 + a) * 2 ^ a < 1 + ε := by
    have c : Continuous fun a : ℝ => (1 + 200 * a) * (1 + a) * 2 ^ a := by
      have : Continuous fun a : ℝ => (2 : ℝ) ^ a := Real.continuous_const_rpow two_ne_zero
      fun_prop
    refine c.continuousAt.eventually_lt continuousAt_const ?_
    norm_num; linarith
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.1 t1
  refine ⟨min (r / 2) 1, by positivity, fun a ha hle => ?_⟩
  have har : a < r := by linarith [hle.trans (min_le_left _ _)]
  have h1 := h (y := a) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg ha]; exact har)
  have hI : a ∈ Icc (0 : ℝ) 1 := ⟨ha, hle.trans (min_le_right _ _)⟩
  have hpi := Real.pi_pos
  have hf := boxFun_pos (mem_two_mul hI) 0
  have hE := lowInt_pos hI le_rfl
  have hB := baseInt_pos 0
  have k0 := le_boxFun_low hI le_rfl
  have k1 := lowInt_le_bounded hI le_rfl
  simp only [mul_zero, Real.exp_zero, one_mul, mul_one] at k0 k1
  have k2 : lowInt a 0 / boxFun (2 * a) 0 ≤ (1 + a) * (2 / Real.pi) * (2 ^ a * baseInt 0) := by
    rw [div_le_iff₀ hf]
    have e : baseInt 0 = 2 / Real.pi * baseInt 0 * (Real.pi / 2) := by field_simp
    calc lowInt a 0 ≤ 2 ^ a * (2 / Real.pi * baseInt 0 * (Real.pi / 2)) := by rw [← e]; exact k1
      _ ≤ 2 ^ a * (2 / Real.pi * baseInt 0 * ((1 + a) * boxFun (2 * a) 0)) := by gcongr
      _ = _ := by ring
  have e1 : dMinus 1 = 2 / Real.pi * baseInt 0 := by rw [← dMinus_exp, Real.exp_zero]
  rw [e1]
  calc boxCurv (2 * a) 0 ≤ 2 * a * (1 + 200 * a) * (lowInt a 0 / boxFun (2 * a) 0) := boxCurv_le_lowInt hI le_rfl
    _ ≤ 2 * a * (1 + 200 * a) * ((1 + a) * (2 / Real.pi) * (2 ^ a * baseInt 0)) := by gcongr
    _ = (1 + 200 * a) * (1 + a) * 2 ^ a * (2 / Real.pi * baseInt 0 * (2 * a)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h1.le (by positivity)

/-- **The upper bound near the two ends at the critical ratio.** -/
theorem exists_bestConst_ends_le_crit (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) {ε : ℝ} (hε : 0 < ε) :
    ∃ e₀ > 0, ∀ P : ExpLaw, (∀ᵐ q ∂P.law, q ≤ 1 + e₀ ∨ 3 - e₀ ≤ q) →
      bestConst P (1 / √2) ≤ (1 + ε) * (dPlus 1 * ∫ q in Ici 2, (3 - q) ∂P.law + dMinus 1 * ∫ q in Iio 2, (q - 1) ∂P.law) := by
  obtain ⟨b₀, hb0, hb⟩ := exists_boxCurv_high_le hε
  obtain ⟨a₀, ha0, ha⟩ := exists_boxCurv_low_zero_le hε
  refine ⟨min (min a₀ b₀) (1 / 2), by positivity, fun P hP => (bestConst_le_boxAvg_crit hBM P).trans ?_⟩
  set e₀ := min (min a₀ b₀) (1 / 2) with he
  have k1 : e₀ ≤ a₀ := (min_le_left _ _).trans (min_le_left _ _)
  have k2 : e₀ ≤ b₀ := (min_le_left _ _).trans (min_le_right _ _)
  have k3 : e₀ ≤ 1 / 2 := min_le_right _ _
  have i1 : Integrable (fun q : ℝ => 3 - q) P.law := integrable_of_continuousOn P.mem (by fun_prop)
  have i2 : Integrable (fun q : ℝ => q - 1) P.law := integrable_of_continuousOn P.mem (by fun_prop)
  have ib := integrable_boxCurv P 0
  have h1 : ∫ q in Ici 2, boxCurv (q - 1) 0 ∂P.law ≤ (1 + ε) * (dPlus 1 * ∫ q in Ici 2, (3 - q) ∂P.law) := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine setIntegral_mono_on_ae ib.integrableOn ((i1.const_mul _).const_mul _).integrableOn measurableSet_Ici ?_
    filter_upwards [hP, P.mem] with q hq hm hq2
    have hq2' : 2 ≤ q := hq2
    have hq3 : 3 - e₀ ≤ q := hq.resolve_left (by linarith)
    have := hb ((3 - q) / 2) (by linarith [hm.2]) (by linarith) 0 le_rfl
    rw [show 2 - 2 * ((3 - q) / 2) = q - 1 by ring, show 2 * ((3 - q) / 2) = 3 - q by ring, mul_zero, Real.exp_zero, mul_one] at this
    refine this.trans (le_of_eq ?_); ring
  have h2 : ∫ q in Iio 2, boxCurv (q - 1) 0 ∂P.law ≤ (1 + ε) * (dMinus 1 * ∫ q in Iio 2, (q - 1) ∂P.law) := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine setIntegral_mono_on_ae ib.integrableOn ((i2.const_mul _).const_mul _).integrableOn measurableSet_Iio ?_
    filter_upwards [hP, P.mem] with q hq hm hq2
    have hq2' : q < 2 := hq2
    have hq3 : q ≤ 1 + e₀ := hq.resolve_right (by linarith)
    have := ha ((q - 1) / 2) (by linarith [hm.1]) (by linarith)
    rwa [show 2 * ((q - 1) / 2) = q - 1 by ring] at this
  rw [boxAvg, ← integral_add_compl (s := Ici (2 : ℝ)) measurableSet_Ici ib, compl_Ici]
  linarith

end InverseConstants
