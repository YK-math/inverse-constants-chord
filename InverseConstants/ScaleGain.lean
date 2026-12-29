/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.PairVolume

/-!
# From the scales to the chord integrals

If the volumes of pairs at the scales satisfy the inequality of the geometric means with a relative gain `η` on a set `J` of
scales, then the logarithmic deficit of the chord integral is at least `2 η` times the relative weight of `J`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace InverseConstants

variable {K L W : Set Plane} {q : ℝ}

/-- The density of the chord integral over the logarithmic scales. -/
noncomputable def scaleDens (q : ℝ) (K : Set Plane) (s : ℝ) : ℝ :=
  q * (q - 1) * (3 - q) / 2 * (Real.exp ((q - 3) * s) * pairVol K (Real.exp s))

lemma scaleDens_nonneg (hq : 1 < q) (hq3 : q < 3) (K : Set Plane) (s : ℝ) : 0 ≤ scaleDens q K s := by
  have h1 := sub_pos.2 hq
  have h2 := sub_pos.2 hq3
  have := pairVol_nonneg K (Real.exp s)
  unfold scaleDens; positivity

lemma IsBody.measurable_scaleDens (hK : IsBody K) : Measurable (scaleDens q K) := by
  have := hK.measurable_pairVol.comp Real.measurable_exp
  unfold scaleDens
  exact Measurable.const_mul (Measurable.mul (by fun_prop) this) _

lemma IsBody.lintegral_scaleDens (hK : IsBody K) (hq : 1 < q) (hq3 : q < 3) :
    ∫⁻ s, ENNReal.ofReal (scaleDens q K s) = ENNReal.ofReal (chordInt q K) := by
  have h1 := sub_pos.2 hq
  have h2 := sub_pos.2 hq3
  rw [hK.ofReal_chordInt_scale hq hq3, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun s => by rw [scaleDens, ENNReal.ofReal_mul (by positivity)]

lemma IsBody.integral_scaleDens (hK : IsBody K) (hq : 1 < q) (hq3 : q < 3) :
    Integrable (scaleDens q K) ∧ ∫ s, scaleDens q K s = chordInt q K := by
  have h := hK.lintegral_scaleDens hq hq3
  have hp := (hK.chordInt_pos (q := q) (by constructor <;> linarith)).le
  refine ⟨⟨hK.measurable_scaleDens.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (scaleDens_nonneg hq hq3 K)), h]
    exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (scaleDens_nonneg hq hq3 K))
      hK.measurable_scaleDens.aestronglyMeasurable, h, ENNReal.toReal_ofReal hp]

lemma IsBody.bddAbove_scaleDens (hK : IsBody K) (hq : 1 < q) (hq3 : q < 3) : BddAbove (range (scaleDens q K)) := by
  have h1 := sub_pos.2 hq
  have h2 := sub_pos.2 hq3
  have hV : 0 ≤ (volume K).toReal := ENNReal.toReal_nonneg
  refine ⟨q * (q - 1) * (3 - q) / 2 * (Real.pi * (volume K).toReal + (volume K).toReal ^ 2), ?_⟩
  rintro _ ⟨s, rfl⟩
  have hp := Real.pi_pos
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases le_total s 0 with h | h
  · have h3 := hK.pairVol_le (Real.exp_pos s).le
    have h4 : Real.exp ((q - 3) * s) * Real.exp s ^ 2 ≤ 1 := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]
      exact Real.exp_le_one_iff.2 (by push_cast; nlinarith)
    calc Real.exp ((q - 3) * s) * pairVol K (Real.exp s)
        ≤ Real.exp ((q - 3) * s) * (Real.pi * Real.exp s ^ 2 * (volume K).toReal) := by gcongr
      _ = (Real.exp ((q - 3) * s) * Real.exp s ^ 2) * (Real.pi * (volume K).toReal) := by ring
      _ ≤ 1 * (Real.pi * (volume K).toReal) := by gcongr
      _ ≤ _ := by nlinarith [sq_nonneg (volume K).toReal]
  · have h3 := hK.pairVol_le_sq (Real.exp s)
    have h4 : Real.exp ((q - 3) * s) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    calc Real.exp ((q - 3) * s) * pairVol K (Real.exp s) ≤ 1 * (volume K).toReal ^ 2 :=
          mul_le_mul h4 h3 (pairVol_nonneg _ _) zero_le_one
      _ ≤ _ := by nlinarith [mul_nonneg hp.le hV]

/-- A gain on a set of scales gives a deficit of the chord integral. -/
theorem deficit_ge_of_scales (hK : IsBody K) (hL : IsBody L) (hW : IsBody W) (hq : 1 < q) (hq3 : q < 3) {J : Set ℝ}
    (hJ : MeasurableSet J) {η : ℝ} (h1 : η ≤ 1)
    (H : ∀ s s', pairVol K (Real.exp s) * pairVol L (Real.exp s') ≤
      (pairVol W (Real.exp ((s + s') / 2)) * (1 - J.indicator (fun _ => η) ((s + s') / 2))) ^ 2) :
    2 * (η * ∫ s in J, scaleDens q W s) / chordInt q W ≤
      2 * Real.log (chordInt q W) - Real.log (chordInt q K) - Real.log (chordInt q L) := by
  obtain ⟨iK, eK⟩ := hK.integral_scaleDens hq hq3
  obtain ⟨iL, eL⟩ := hL.integral_scaleDens hq hq3
  obtain ⟨iW, eW⟩ := hW.integral_scaleDens hq hq3
  have pK := hK.chordInt_pos (q := q) (by constructor <;> linarith)
  have pL := hL.chordInt_pos (q := q) (by constructor <;> linarith)
  have pW := hW.chordInt_pos (q := q) (by constructor <;> linarith)
  have hη : ∀ s, 0 ≤ 1 - J.indicator (fun _ => η) s := fun s => by
    by_cases h : s ∈ J
    · rw [indicator_of_mem h]; linarith
    · rw [indicator_of_notMem h]; norm_num
  set h : ℝ → ℝ := fun s => scaleDens q W s * (1 - J.indicator (fun _ => η) s) with hh
  have hm : Measurable h := hW.measurable_scaleDens.mul (measurable_const.sub (measurable_const.indicator hJ))
  have hn : ∀ s, 0 ≤ h s := fun s => mul_nonneg (scaleDens_nonneg hq hq3 W s) (hη s)
  have e : h = fun s => scaleDens q W s - η * J.indicator (scaleDens q W) s := by
    ext s
    simp only [hh]
    by_cases hs : s ∈ J
    · rw [indicator_of_mem hs, indicator_of_mem hs]; ring
    · rw [indicator_of_notMem hs, indicator_of_notMem hs]; ring
  have ih : Integrable h := by rw [e]; exact iW.sub ((iW.indicator hJ).const_mul η)
  have eh : ∫ s, h s = chordInt q W - η * ∫ s in J, scaleDens q W s := by
    rw [e, integral_sub iW ((iW.indicator hJ).const_mul η), integral_const_mul, integral_indicator hJ, eW]
  have key := prekopaLeindler hK.measurable_scaleDens hL.measurable_scaleDens hm (scaleDens_nonneg hq hq3 K)
    (scaleDens_nonneg hq hq3 L) hn (hK.bddAbove_scaleDens hq hq3) (hL.bddAbove_scaleDens hq hq3) fun s s' => by
      have a := H s s'
      have hE : Real.exp ((q - 3) * s) * Real.exp ((q - 3) * s') = Real.exp ((q - 3) * ((s + s') / 2)) ^ 2 := by
        rw [← Real.exp_add, sq, ← Real.exp_add]; congr 1; ring
      simp only [hh, scaleDens]
      calc _ = (q * (q - 1) * (3 - q) / 2) ^ 2 * (Real.exp ((q - 3) * s) * Real.exp ((q - 3) * s')) *
            (pairVol K (Real.exp s) * pairVol L (Real.exp s')) := by ring
        _ ≤ (q * (q - 1) * (3 - q) / 2) ^ 2 * (Real.exp ((q - 3) * s) * Real.exp ((q - 3) * s')) *
            (pairVol W (Real.exp ((s + s') / 2)) * (1 - J.indicator (fun _ => η) ((s + s') / 2))) ^ 2 := by gcongr
        _ = _ := by rw [hE]; ring
  rw [hK.lintegral_scaleDens hq hq3, hL.lintegral_scaleDens hq hq3, ← ofReal_integral_eq_lintegral_ofReal ih (ae_of_all _ hn), eh,
    ← ENNReal.ofReal_mul pK.le] at key
  set m := η * ∫ s in J, scaleDens q W s with hmdef
  have hnn : 0 ≤ chordInt q W - m := by rw [← eh]; exact integral_nonneg hn
  rw [← ENNReal.ofReal_pow hnn, ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at key
  have hpos : 0 < chordInt q W - m := by
    rcases hnn.eq_or_lt with h' | h'
    · rw [← h'] at key; nlinarith [mul_pos pK pL]
    · exact h'
  have l1 := Real.log_le_log (mul_pos pK pL) key
  rw [Real.log_mul pK.ne' pL.ne', Real.log_pow] at l1
  have l2 := Real.log_le_sub_one_of_pos (div_pos hpos pW)
  rw [Real.log_div hpos.ne' pW.ne', sub_div, div_self pW.ne'] at l2
  push_cast at l1
  have : 2 * m / chordInt q W = 2 * (m / chordInt q W) := by ring
  rw [this]
  linarith

end InverseConstants
