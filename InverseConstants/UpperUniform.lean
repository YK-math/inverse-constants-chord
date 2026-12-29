/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.HighUniform

@[expose] public section

/-!
# The lower bound at the upper end for all ratios

The lower bound for small ratios and the lower bound on a compact interval of ratios are combined, and the result is averaged with
respect to a law.
-/

open Set Filter Topology MeasureTheory

namespace InverseConstants

variable {κ ε H : ℝ}

lemma dPlus_pos (hH : 0 < H) : 0 < dPlus H := by
  have hp : ∀ s, 0 < profile 2 s := fun s => by
    have := exp_le_two_mul_profile (p := 2) ⟨by norm_num, le_rfl⟩ s
    linarith [Real.exp_pos (-((2 : ℝ) / 2 * |s|))]
  have h0 : ∀ u : ℝ, 0 < 1 / Real.cosh u ^ 2 * profile 2 (Real.log H + u) := fun u =>
    mul_pos (one_div_pos.2 (pow_pos (Real.cosh_pos u) 2)) (hp _)
  have := (integral_pos_iff_support_of_nonneg (fun u => (h0 u).le) (integrable_sech_two (Real.log H))).2 (by
    rw [show Function.support (fun u : ℝ => 1 / Real.cosh u ^ 2 * profile 2 (Real.log H + u)) = univ from
      eq_univ_of_forall fun u => (h0 u).ne']
    simp)
  rw [integral_sech_profile, Real.exp_log hH] at this
  linarith

lemma continuousOn_sideRatio : ContinuousOn sideRatio (Ioi 0) := by
  unfold sideRatio
  exact (((continuousOn_inv₀.mono fun x hx => (mem_Ioi.1 hx).ne').pow 2).sub continuousOn_const).sqrt

lemma sideRatio_le (hκ : 0 < κ) : sideRatio κ ≤ κ⁻¹ := by
  rw [sideRatio, Real.sqrt_le_left (by positivity)]; linarith

/-- **The lower bound at the upper end, uniformly in the ratio.** -/
theorem exists_high_uniform (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (h4 : VolumeLogBrunnMinkowski 4) (hε : 0 < ε) :
    ∃ b₀ > 0, ∀ q : Icc (1 : ℝ) 3, 3 - (q : ℝ) ≤ b₀ → ∀ κ, 0 < κ → κ ≤ 1 / √2 →
      (1 - ε) * ((3 - q) * dPlus (sideRatio κ) * sideRatio κ ^ (3 - (q : ℝ))) ≤ bestConst (ExpLaw.single q) κ := by
  have s2 : (1 : ℝ) / √2 < 1 := by
    rw [div_lt_one (by positivity)]; exact Real.lt_sqrt_of_sq_lt (by norm_num)
  have hq0 : ∀ q : Icc (1 : ℝ) 3, 0 ≤ 3 - (q : ℝ) := fun q => by linarith [q.2.2]
  wlog hε1 : ε ≤ 1 generalizing ε
  · refine ⟨1, one_pos, fun q _ κ hκ hκ1 => le_trans ?_ (bestConst_nonneg hBM _ hκ.le (by linarith))⟩
    have h1 := one_le_sideRatio hκ hκ1
    refine mul_nonpos_of_nonpos_of_nonneg (by linarith [not_le.1 hε1]) ?_
    exact mul_nonneg (mul_nonneg (hq0 q) (dPlus_nonneg (by linarith))) (Real.rpow_nonneg (by linarith) _)
  obtain ⟨κ₀, hκ₀, b₁, hb₁, thin⟩ := exists_high_thin hBM h4 hε hε1
  obtain ⟨m, hm, hd⟩ : ∃ m > (0 : ℝ), ∀ κ, κ₀ ≤ κ → κ ≤ 1 / √2 → m ≤ dPlus (sideRatio κ) := by
    rcases le_or_gt κ₀ (1 / √2) with h | h
    · have c : ContinuousOn (fun κ => dPlus (sideRatio κ)) (Icc κ₀ (1 / √2)) :=
        continuousOn_dPlus.comp (continuousOn_sideRatio.mono fun x hx => hκ₀.trans_le hx.1)
          fun x hx => one_pos.trans_le (one_le_sideRatio (hκ₀.trans_le hx.1) hx.2)
      obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 h) c
      exact ⟨_, dPlus_pos (one_pos.trans_le (one_le_sideRatio (hκ₀.trans_le hx.1) hx.2)), fun κ h1 h2 => hmin ⟨h1, h2⟩⟩
    · exact ⟨1, one_pos, fun κ h1 h2 => absurd (h1.trans h2) (not_le.2 h)⟩
  obtain ⟨b₂, hb₂, high⟩ := exists_le_bestConst_high hBM h4 hκ₀ (ε := ε * m / 2) (by positivity)
  have hF : ∀ᶠ β : ℝ in 𝓝 0, κ₀⁻¹ ^ β < 1 + ε / 2 :=
    (Real.continuousAt_const_rpow (inv_ne_zero hκ₀.ne')).eventually (gt_mem_nhds (by simp only [Real.rpow_zero]; linarith))
  obtain ⟨b₃, hb₃, hF⟩ := Metric.eventually_nhds_iff.1 hF
  refine ⟨min b₁ (min b₂ (b₃ / 2)), by positivity, fun q hq κ hκ hκ1 => ?_⟩
  rcases (hq0 q).eq_or_lt with h0 | h0
  · rw [← h0]; simpa using bestConst_nonneg hBM _ hκ.le (by linarith)
  rcases le_total κ κ₀ with h | h
  · exact thin q h0 (hq.trans (min_le_left _ _)) κ hκ h
  · refine le_trans ?_ (high q (hq.trans ((min_le_right _ _).trans (min_le_left _ _))) κ h hκ1)
    have h3 := hq.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hF := hF (y := 3 - (q : ℝ)) (by rw [Real.dist_eq, sub_zero, abs_of_pos h0]; linarith)
    have r0 : 0 ≤ sideRatio κ := Real.sqrt_nonneg _
    have e1 : sideRatio κ ^ (3 - (q : ℝ)) ≤ 1 + ε / 2 :=
      (Real.rpow_le_rpow r0 ((sideRatio_le hκ).trans (inv_anti₀ hκ₀ h)) h0.le).trans hF.le
    have d := hd κ h hκ1
    have d0 : 0 ≤ dPlus (sideRatio κ) := hm.le.trans d
    have e2 : (1 - ε) * (1 + ε / 2) ≤ 1 - ε / 2 := by nlinarith
    calc _ = (3 - (q : ℝ)) * (dPlus (sideRatio κ) * ((1 - ε) * sideRatio κ ^ (3 - (q : ℝ)))) := by ring
      _ ≤ (3 - (q : ℝ)) * (dPlus (sideRatio κ) * (1 - ε / 2)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ d0) h0.le
        exact (mul_le_mul_of_nonneg_left e1 (by linarith)).trans e2
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ h0.le
        nlinarith

/-- **The part of a law near the upper end.** The number `e₀` depends neither on the law nor on the ratio. -/
theorem exists_highTerm_le (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (h4 : VolumeLogBrunnMinkowski 4) (hε : 0 < ε) :
    ∃ e₀ > 0, ∀ P : ExpLaw, (∀ᵐ q ∂P.law, q < 2 ∨ 3 - e₀ ≤ q) → ∀ κ, 0 < κ → κ ≤ 1 / √2 →
      (1 - ε) * highTerm P (sideRatio κ) ≤ ∫ q in Ici 2, bestConst (ExpLaw.single (expProj q)) κ ∂P.law := by
  have s2 : (1 : ℝ) / √2 < 1 := by
    rw [div_lt_one (by positivity)]; exact Real.lt_sqrt_of_sq_lt (by norm_num)
  obtain ⟨b₀, hb₀, h⟩ := exists_high_uniform hBM h4 hε
  refine ⟨b₀, hb₀, fun P hP κ hκ hκ1 => ?_⟩
  have i := integrable_bestConst hBM P hκ.le (by linarith)
  have h1 := one_le_sideRatio hκ hκ1
  rw [highTerm, ← integral_const_mul, ← integral_const_mul]
  have hc : Continuous fun q : ℝ => (3 - q) * sideRatio κ ^ (3 - q) :=
    (continuous_const.sub continuous_id).mul (Real.continuous_const_rpow (by linarith) |>.comp (by fun_prop))
  have i1 : Integrable (fun q : ℝ => (3 - q) * sideRatio κ ^ (3 - q)) P.law := by
    have := P.prob
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (1 : ℝ) 3) hc.continuousOn
    exact Integrable.of_bound hc.aestronglyMeasurable C (P.mem.mono hC)
  refine setIntegral_mono_on_ae ((i1.const_mul _).const_mul _).integrableOn i.integrableOn measurableSet_Ici ?_
  filter_upwards [hP, P.mem] with q hq hm hq2
  have := h (expProj q) (by rw [expProj_eq hm]; linarith [hq.resolve_left (not_lt.2 hq2)]) κ hκ hκ1
  rw [expProj_eq hm] at this
  exact (le_of_eq (by ring)).trans this

end InverseConstants
