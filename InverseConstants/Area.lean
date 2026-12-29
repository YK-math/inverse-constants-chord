module

public import InverseConstants.Plane
public import InverseConstants.Law

/-!
# The two exponents that only see the area

`I_1(K) = π |K|` and `I_3(K) = 3 |K|²`. The logarithmic Brunn–Minkowski inequality at the exponents `1` and `3` is therefore
the one for the area, and all laws carried by `{1, 3}` have the same observation and the same best constant.
-/

@[expose] public section

open Set MeasureTheory Filter Topology

namespace InverseConstants

variable {K L : Set Plane} {κ : ℝ}

lemma IsBody.area_pos (hK : IsBody K) : 0 < (volume K).toReal := by
  have h := hK.chordInt_pos (q := 1) (by constructor <;> norm_num)
  rw [hK.chordInt_one] at h
  exact pos_of_mul_pos_right h Real.pi_pos.le

lemma isBody_interp (hK : IsBody K) (hL : IsBody L) (t : ℝ) : IsBody (wulff id (interp (logSupp K) (logSupp L) t)) :=
  isBody_wulff_id ((continuous_const.mul hK.continuous_logSupp).add (continuous_const.mul hL.continuous_logSupp))

/-- At the exponent `1` the hypothesis is the logarithmic Brunn–Minkowski inequality for the area. -/
theorem logBrunnMinkowski_one_iff : LogBrunnMinkowski 1 ↔ ∀ K L : Set Plane, IsBody K → IsBody L →
    ∀ t ∈ Icc (0 : ℝ) 1, (volume K).toReal ^ (1 - t) * (volume L).toReal ^ t ≤
      (volume (wulff id (interp (logSupp K) (logSupp L) t))).toReal := by
  refine forall₂_congr fun K L => forall₂_congr fun hK hL => forall₂_congr fun t ht => ?_
  rw [hK.chordInt_one, hL.chordInt_one, (isBody_interp hK hL t).chordInt_one,
    Real.mul_rpow Real.pi_pos.le hK.area_pos.le, Real.mul_rpow Real.pi_pos.le hL.area_pos.le,
    mul_mul_mul_comm, ← Real.rpow_add Real.pi_pos, sub_add_cancel, Real.rpow_one, mul_le_mul_iff_right₀ Real.pi_pos]

/-- The hypotheses at the exponents `1` and `3` are equivalent. -/
theorem logBrunnMinkowski_three_iff : LogBrunnMinkowski 3 ↔ LogBrunnMinkowski 1 := by
  rw [logBrunnMinkowski_one_iff]
  refine forall₂_congr fun K L => forall₂_congr fun hK hL => forall₂_congr fun t ht => ?_
  have hsq : ∀ a : ℝ, 0 ≤ a → ∀ s : ℝ, (a ^ 2) ^ s = (a ^ s) ^ 2 := fun a ha s => by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul ha, ← Real.rpow_mul ha, mul_comm]
  rw [hK.chordInt_three, hL.chordInt_three, (isBody_interp hK hL t).chordInt_three,
    Real.mul_rpow three_pos.le (sq_nonneg _), Real.mul_rpow three_pos.le (sq_nonneg _),
    mul_mul_mul_comm, ← Real.rpow_add three_pos, sub_add_cancel, Real.rpow_one, mul_le_mul_iff_right₀ three_pos,
    hsq _ hK.area_pos.le, hsq _ hL.area_pos.le, ← mul_pow]
  exact pow_le_pow_iff_left₀ (by positivity) ENNReal.toReal_nonneg two_ne_zero

lemma logChord_endpoint (P : ExpLaw) (h : ∀ᵐ q ∂P.law, q = 1 ∨ q = 3) :
    ∃ C, ∀ K, IsBody K → logChord P.law K = Real.log (volume K).toReal / 2 + C := by
  let g : ℝ → ℝ := fun q => if q = 1 then Real.log Real.pi / 2 else Real.log 3 / 4
  refine ⟨∫ q, g q ∂P.law, fun K hK => ?_⟩
  have hg : Integrable g P.law := by
    refine Integrable.of_bound (C := max |Real.log Real.pi / 2| |Real.log 3 / 4|)
      (Measurable.ite (measurableSet_singleton _) measurable_const measurable_const).aestronglyMeasurable
      (ae_of_all _ fun q => ?_)
    dsimp only [g]
    split_ifs
    exacts [le_max_left _ _, le_max_right _ _]
  have hc : ∫ _, Real.log (volume K).toReal / 2 ∂P.law = Real.log (volume K).toReal / 2 := by simp
  rw [← hc, ← integral_add (integrable_const _) hg, logChord]
  refine integral_congr_ae ?_
  filter_upwards [h] with q hq
  have hV := hK.area_pos
  rcases hq with rfl | rfl
  · simp only [g, ite_true]
    rw [hK.chordInt_one, Real.log_mul Real.pi_pos.ne' hV.ne']; ring
  · simp only [g, ite_eq_right (by norm_num : (3 : ℝ) ≠ 1)]
    rw [hK.chordInt_three, Real.log_mul three_ne_zero (by positivity), Real.log_pow]; push_cast; ring

lemma isFirstVariation_endpoint {P Q : ExpLaw} (hP : ∀ᵐ q ∂P.law, q = 1 ∨ q = 3) (hQ : ∀ᵐ q ∂Q.law, q = 1 ∨ q = 3)
    (hK : IsBody K) {η : Measure Dir} (h : IsFirstVariation P.law K η) : IsFirstVariation Q.law K η := fun v hv => by
  obtain ⟨C, hC⟩ := logChord_endpoint P hP
  obtain ⟨D, hD⟩ := logChord_endpoint Q hQ
  refine ((h v hv).add_const (D - C)).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  have hb : IsBody (wulff id fun θ => logSupp K θ + t * v θ) :=
    isBody_wulff_id (hK.continuous_logSupp.add (continuous_const.mul hv))
  dsimp only
  rw [hC _ hb, hD _ hb]; ring

/-- All laws carried by the exponents `1` and `3` have the same best constant. -/
theorem bestConst_endpoint {P Q : ExpLaw} (hP : ∀ᵐ q ∂P.law, q = 1 ∨ q = 3) (hQ : ∀ᵐ q ∂Q.law, q = 1 ∨ q = 3) (κ : ℝ) :
    bestConst P κ = bestConst Q κ := by
  have key : ∀ {P Q : ExpLaw}, (∀ᵐ q ∂P.law, q = 1 ∨ q = 3) → (∀ᵐ q ∂Q.law, q = 1 ∨ q = 3) →
      observedValues P.law κ ⊆ observedValues Q.law κ := by
    rintro P Q hP hQ _ ⟨K, L, μ, η, i, j, h, h1, h2, rfl⟩
    exact ⟨K, L, μ, η, i, j, h, isFirstVariation_endpoint hP hQ h.1 h1, isFirstVariation_endpoint hP hQ h.2.1 h2, rfl⟩
  rw [bestConst, bestConst, (key hP hQ).antisymm (key hQ hP)]

end InverseConstants
