/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.StretchInt

/-!
# The area lost by the intersection with a translate

`loss K d` is the area of `K` minus the area of `K ∩ (K - d)`. In terms of the chords in the direction of `d` it is the integral of
the minimum of the length of the chord and of `|d|`. It is therefore monotone in `K`, and at most linear in the length of `d`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal Pointwise

namespace InverseConstants

variable {K L P : Set Plane} {θ r t R : ℝ}

/-- The area of `K` minus the area of the intersection of `K` with its translate. -/
noncomputable def loss (K : Set Plane) (d : Plane) : ℝ := (volume K).toReal - covR K d

lemma exists_eq_smul_along (d : Plane) : ∃ θ, d = ‖d‖ • along θ := by
  set z : ℂ := ⟨d 0, d 1⟩ with hz
  have hn : ‖d‖ = ‖z‖ := by
    rw [EuclideanSpace.norm_eq, Complex.norm_def, Complex.normSq_apply]; simp [Fin.sum_univ_two, sq, hz]
  refine ⟨Complex.arg z - Real.pi / 2, ?_⟩
  rw [along, sub_add_cancel, hn]
  ext i; fin_cases i
  · simp [unitVec, Complex.norm_mul_cos_arg, hz]
  · simp [unitVec, Complex.norm_mul_sin_arg, hz]

lemma IsBody.cov_along (hK : IsBody K) (θ : ℝ) (ht : 0 ≤ t) :
    cov K (t • along θ) = ∫⁻ s, ENNReal.ofReal (chord K θ s - t) := by
  have hm : Measurable (K.indicator (1 : Plane → ℝ≥0∞)) := measurable_one.indicator hK.measurableSet
  rw [cov, ← lintegral_linePt θ (show Measurable fun x => K.indicator (1 : Plane → ℝ≥0∞) x * K.indicator 1 (x + t • along θ) from
    hm.mul (hm.comp (measurable_add_const _)))]
  refine lintegral_congr fun s => ?_
  simp only [← linePt_add]
  by_cases h : ∃ τ, linePt θ s τ ∈ K
  · have e := hK.chord_set_eq h
    have e' : ∀ τ, K.indicator (1 : Plane → ℝ≥0∞) (linePt θ s τ) =
        (Icc (-top K θ (-s)) (top K θ s)).indicator 1 τ := fun τ => by rw [← e]; rfl
    simp only [e']
    set a := -top K θ (-s)
    set b := top K θ s
    have e2 : ∀ τ, (Icc a b).indicator (1 : ℝ → ℝ≥0∞) τ * (Icc a b).indicator 1 (τ + t) = (Icc a (b - t)).indicator 1 τ := fun τ => by
      by_cases h1 : a ≤ τ <;> by_cases h2 : τ + t ≤ b
      · rw [indicator_of_mem (by constructor <;> linarith), indicator_of_mem (by constructor <;> linarith),
          indicator_of_mem (by constructor <;> linarith)]; simp
      · rw [indicator_of_notMem (a := τ + t) (fun h : τ + t ∈ Icc a b => h2 h.2), indicator_of_notMem (a := τ) (fun h : τ ∈ Icc a (b - t) => h2 (by linarith [h.2])),
          mul_zero]
      · rw [indicator_of_notMem (a := τ) (fun h : τ ∈ Icc a b => h1 h.1), indicator_of_notMem (a := τ) (fun h : τ ∈ Icc a (b - t) => h1 h.1), zero_mul]
      · rw [indicator_of_notMem (a := τ) (fun h : τ ∈ Icc a b => h1 h.1), indicator_of_notMem (a := τ) (fun h : τ ∈ Icc a (b - t) => h1 h.1), zero_mul]
    simp only [e2]
    rw [lintegral_indicator_one measurableSet_Icc, Real.volume_Icc, chord, e, Real.volume_Icc]
    obtain ⟨τ, hτ⟩ := h
    have hτ' : τ ∈ Icc a b := by rw [← e]; exact hτ
    rw [ENNReal.toReal_ofReal (by linarith [hτ'.1, hτ'.2])]
    congr 1; ring
  · have e : {τ | linePt θ s τ ∈ K} = ∅ := eq_empty_of_forall_notMem fun τ hτ => h ⟨τ, hτ⟩
    have e' : ∀ τ, K.indicator (1 : Plane → ℝ≥0∞) (linePt θ s τ) = 0 := fun τ => indicator_of_notMem (fun h' => h ⟨τ, h'⟩) _
    simp [e', chord, e, ht]

lemma IsBody.loss_nonneg (hK : IsBody K) (d : Plane) : 0 ≤ loss K d := sub_nonneg.2 (hK.covR_le d)

lemma IsBody.volume_eq_chord (hK : IsBody K) (θ : ℝ) : volume K = ∫⁻ s, ENNReal.ofReal (chord K θ s) := by
  simp only [hK.ofReal_chord]
  rw [lintegral_linePt θ (measurable_one.indicator hK.measurableSet), lintegral_indicator_one hK.measurableSet]

lemma measurable_chord_right (hK : MeasurableSet K) (θ : ℝ) : Measurable fun s => chord K θ s := by
  have h := (measurable_chord hK).comp (measurable_prodMk_left (x := θ))
  exact h

lemma IsBody.volume_eq_cov_add (hK : IsBody K) (θ : ℝ) (ht : 0 ≤ t) :
    volume K = cov K (t • along θ) + ∫⁻ s, ENNReal.ofReal (min (chord K θ s) t) := by
  have mc := measurable_chord_right hK.measurableSet θ
  rw [hK.cov_along θ ht, ← lintegral_add_left (mc.sub_const t).ennreal_ofReal, hK.volume_eq_chord θ]
  refine lintegral_congr fun s => ?_
  have h0 := chord_nonneg K θ s
  rcases le_total (chord K θ s) t with h | h
  · rw [min_eq_left h, ENNReal.ofReal_of_nonpos (show chord K θ s - t ≤ 0 by linarith), zero_add]
  · rw [min_eq_right h, ← ENNReal.ofReal_add (by linarith) ht]; congr 1; ring

lemma IsBody.ofReal_loss (hK : IsBody K) (θ : ℝ) (ht : 0 ≤ t) :
    ENNReal.ofReal (loss K (t • along θ)) = ∫⁻ s, ENNReal.ofReal (min (chord K θ s) t) := by
  have e2 := hK.volume_eq_cov_add θ ht
  have hc : cov K (t • along θ) ≠ ∞ := ((cov_le hK.measurableSet _).trans_lt hK.volume_ne_top.lt_top).ne
  rw [loss, ENNReal.ofReal_sub _ (covR_nonneg _ _), hK.ofReal_covR, ENNReal.ofReal_toReal hK.volume_ne_top]
  exact ENNReal.sub_eq_of_eq_add_rev hc e2

lemma IsBody.loss_mono (hK : IsBody K) (hL : IsBody L) (h : K ⊆ L) (d : Plane) : loss K d ≤ loss L d := by
  obtain ⟨θ, hθ⟩ := exists_eq_smul_along d
  rw [hθ, ← ENNReal.ofReal_le_ofReal_iff (hL.loss_nonneg _), hK.ofReal_loss θ (norm_nonneg _), hL.ofReal_loss θ (norm_nonneg _)]
  refine lintegral_mono fun s => ENNReal.ofReal_le_ofReal (min_le_min_right _ ?_)
  obtain ⟨R, hR⟩ := hL.compact.isBounded.exists_norm_le
  exact chord_mono h hR θ s

lemma IsBody.loss_smul_le (hK : IsBody K) (d : Plane) {ρ : ℝ} (hρ : 0 ≤ ρ) : loss K (ρ • d) ≤ max 1 ρ * loss K d := by
  obtain ⟨θ, hθ⟩ := exists_eq_smul_along d
  have h0 : 0 ≤ max 1 ρ * loss K d := mul_nonneg (by positivity) (hK.loss_nonneg _)
  have hn := norm_nonneg d
  rw [← ENNReal.ofReal_le_ofReal_iff h0, ENNReal.ofReal_mul (by positivity), hθ, smul_smul,
    hK.ofReal_loss θ hn, hK.ofReal_loss θ (by positivity), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun s => ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := chord_nonneg K θ s
  have h2 : (1 : ℝ) ≤ max 1 ρ := le_max_left _ _
  have h3 : ρ ≤ max 1 ρ := le_max_right _ _
  rw [mul_min_of_nonneg _ _ (by positivity)]
  exact min_le_min (le_mul_of_one_le_left h1 h2) (by gcongr)

end InverseConstants
