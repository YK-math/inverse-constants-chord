module

public import InverseConstants.Edge
public import InverseConstants.PolygonGrad

@[expose] public section

/-!
# The first variation weight of an edge as an integral over the edge
-/

open Set Filter Topology MeasureTheory
open scoped Pointwise

namespace InverseConstants

variable {ι : Type} [Fintype ι] {u : ι → Dir} {α : ι → ℝ} {a : ι → ℝ}

/-- The part of the lines of normal `θ` whose upper end point lies on the edge `i`. -/
lemma ae_indicator_edge (hP : IsPolygon u a) (hα : ∀ k, (α k : Dir) = u k) {i : ι} {β₁ β₂ : ℝ} (hβ : β₁ < β₂)
    (hE : ∀ X, pt α i a X ∈ wulff u a ↔ X ∈ Icc β₁ β₂) {b : Dir → ℝ} (hb1 : b (u i) = 1) (hb0 : ∀ j, j ≠ i → b (u j) = 0)
    {q θ : ℝ} (hθ : Real.sin (α i - θ) ≠ 0) (hc : ∀ᵐ s : ℝ, (θ, s) ∉ corner (wulff u a)) :
    ∀ᵐ s : ℝ, (cross (wulff u a)).indicator (rate q (wulff u a) b) (θ, s) =
      ((fun σ => sg (Real.sin (α i - θ)) * inner ℝ (unitVec θ) (pt α i a (β₁ + σ * (β₂ - β₁)))) '' Ioo 0 1).indicator
        (fun s => 2 * q * chord (wulff u a) θ s ^ (q - 1) * (Real.exp (a i) / |Real.sin (α i - θ)|)) s := by
  set K := wulff u a with hK
  have hB : IsBody K := hP.isBody
  set d := Real.sin (α i - θ) with hd
  set φ : ℝ → ℝ := fun σ => sg d * inner ℝ (unitVec θ) (pt α i a (β₁ + σ * (β₂ - β₁))) with hφ
  have hH := Real.exp_pos (a i)
  have hd0 : 0 < |d| := abs_pos.2 hθ
  have hsupp : ∀ j, supp K (u j) = Real.exp (a j) := fun j => by
    rw [← hB.exp_logSupp, hP.logSupp_eq]
  have hpd : proj (u i) (along θ) = |d| := by rw [← hα, proj_along]
  have hsgmem : ∀ {x}, x ∈ K → sg d • x ∈ K := fun {x} hx => by
    rcases sg_eq d with h | h <;> rw [h]
    · rwa [one_smul]
    · rw [neg_one_smul]; exact hB.symm x hx
  have hne : ∀ x : ℝ, ∀ᵐ s : ℝ, s ≠ x := fun x => by simp [ae_iff]
  filter_upwards [hc, hne (supp K (θ : Dir)), hne (-supp K (θ : Dir)), hne (φ 0), hne (φ 1)] with s h1 h2 h3 h4 h5
  have hproj : ∀ T, proj (u i) (linePt θ s T) = |inner ℝ (unitVec (α i)) (linePt θ s T)| := fun T => by
    rw [← hα, proj_coe_eq]
  have hstep : ∀ T r, inner ℝ (unitVec (α i)) (linePt θ s T) = inner ℝ (unitVec (α i)) (linePt θ s r) + (T - r) * d :=
    fun T r => by
      have : linePt θ s T = linePt θ s r + (T - r) • along θ := by rw [← linePt_add]; congr 1; ring
      rw [this, inner_add_right, inner_smul_right, inner_unitVec_along]
  by_cases hs : s ∈ φ '' Ioo 0 1
  · rw [indicator_of_mem hs]
    obtain ⟨σ, hσ, rfl⟩ := hs
    set x := pt α i a (β₁ + σ * (β₂ - β₁)) with hx
    have hxK : x ∈ K := (hE _).2 ⟨by nlinarith [hσ.1], by nlinarith [hσ.2]⟩
    have hz := hsgmem hxK
    obtain ⟨s', r, hr⟩ := exists_linePt θ (sg d • x)
    have hs' : s' = φ σ := by
      have : inner ℝ (unitVec θ) (sg d • x) = s' := by rw [hr, inner_unitVec_linePt]; simp
      rw [← this, inner_smul_right]
    subst hs'
    rw [hr] at hz
    have hcross : (θ, φ σ) ∈ cross K := by
      have h6 := hB.proj_le_supp hz (θ : Dir)
      rw [proj_linePt_self] at h6
      refine lt_of_le_of_ne h6 fun h => ?_
      rcases eq_or_eq_neg_of_abs_eq h with h | h
      · exact h2 h
      · exact h3 h
    have hin : inner ℝ (unitVec (α i)) (linePt θ (φ σ) r) = sg d * Real.exp (a i) := by
      rw [← hr, inner_smul_right, hx, pt, inner_unitVec_linePt]; simp
    have htop : top K θ (φ σ) = r := by
      refine le_antisymm ?_ (hB.le_top hz)
      by_contra! hlt
      have h6 := hB.top_mem ⟨r, hz⟩ i
      rw [hproj, hstep _ r, hin, abs_le_iff_sg d, mul_add, ← mul_assoc, sg_sq, one_mul, mul_left_comm, sg_mul_self] at h6
      have := mul_pos (sub_pos.2 hlt) hd0
      linarith [h6.1]
    have hnor : u i = normal K (θ, φ σ) := by
      refine hB.eq_normal hcross h1 ?_
      show proj (u i) (linePt θ (φ σ) (top K θ (φ σ))) = supp K (u i)
      rw [htop, hproj, hin, abs_sg_mul, abs_of_pos hH, hsupp]
    rw [indicator_of_mem hcross, rate, speed, ← hnor, hb1, hsupp, hpd, mul_one]
  · rw [indicator_of_notMem hs]
    by_cases hcross : (θ, s) ∈ cross K
    · rw [indicator_of_mem hcross]
      have hm := hB.exists_mem hcross
      let _ : TopologicalSpace ι := ⊥
      have : DiscreteTopology ι := ⟨rfl⟩
      obtain ⟨j, hj⟩ := exists_active (θ := θ) (s := s) (u := u) (c := a) continuous_of_discreteTopology
        continuous_of_discreteTopology hB hm
      have hjn : IsNormal K θ s (u j) := by
        show proj (u j) _ = supp K (u j); rw [hsupp]; exact hj
      have hnor : u j = normal K (θ, s) := hB.eq_normal hcross h1 hjn
      by_cases hji : j = i
      · exfalso
        subst hji
        apply hs
        set T := top K θ s with hT
        have hg := (hjn.growth hB hcross).2 1 zero_le_one
        rw [hproj, hstep _ T, add_sub_cancel_left, one_mul, one_mul, hpd, hsupp] at hg
        have hj' : |inner ℝ (unitVec (α j)) (linePt θ s T)| = Real.exp (a j) := by rw [← hproj]; exact hj
        set y := inner ℝ (unitVec (α j)) (linePt θ s T) with hy
        have hy1 : sg d * y = Real.exp (a j) := by
          have e1 : |y + d| = |sg d * y + (|d|)| := by
            rw [← abs_sg_mul d (y + d), mul_add, sg_mul_self]
          rw [e1] at hg
          rcases eq_or_eq_neg_of_abs_eq ((abs_sg_mul d y).trans hj') with h | h
          · exact h
          · exfalso
            rw [h] at hg
            rcases abs_cases (-Real.exp (a j) + |d|) with ⟨h6, -⟩ | ⟨h6, -⟩ <;> linarith
        have hzK := hsgmem (hB.top_mem hm)
        obtain ⟨H, X, hX⟩ := exists_linePt (α j) (sg d • linePt θ s T)
        have hH' : H = Real.exp (a j) := by
          have : inner ℝ (unitVec (α j)) (sg d • linePt θ s T) = H := by rw [hX, inner_unitVec_linePt]; simp
          rw [← this, inner_smul_right]; exact hy1
        subst hH'
        rw [hX] at hzK
        have hXm := (hE X).1 hzK
        have hl : 0 < β₂ - β₁ := sub_pos.2 hβ
        have hσ : φ ((X - β₁) / (β₂ - β₁)) = s := by
          simp only [hφ]
          rw [div_mul_cancel₀ _ hl.ne', add_sub_cancel, pt, ← hX, inner_smul_right, ← mul_assoc, sg_sq, one_mul,
            inner_unitVec_linePt]
          simp
        refine ⟨_, ⟨lt_of_le_of_ne (div_nonneg (by linarith [hXm.1]) hl.le) fun h => ?_,
          lt_of_le_of_ne ((div_le_one hl).2 (by linarith [hXm.2])) fun h => ?_⟩, hσ⟩
        · rw [← h] at hσ; exact h4 hσ.symm
        · rw [h] at hσ; exact h5 hσ.symm
      · rw [rate, ← hnor, hb0 j hji]; ring
    · rw [indicator_of_notMem hcross]

/-- The weight of an edge. -/
theorem integral_rate_edge (hP : IsPolygon u a) (hα : ∀ k, (α k : Dir) = u k) {i : ι} {β₁ β₂ : ℝ} (hβ : β₁ < β₂)
    (hE : ∀ X, pt α i a X ∈ wulff u a ↔ X ∈ Icc β₁ β₂) {b : Dir → ℝ} (hb : Continuous b) (hb1 : b (u i) = 1)
    (hb0 : ∀ j, j ≠ i → b (u j) = 0) {q : ℝ} (hq : 1 ≤ q) :
    ∫ p in lines (wulff u a), rate q (wulff u a) b p = 2 * q * Real.exp (a i) * (β₂ - β₁) *
      ∫ θ in Ioc 0 Real.pi, ∫ σ in Ioo (0 : ℝ) 1,
        chord (wulff u a) θ (inner ℝ (unitVec θ) (pt α i a (β₁ + σ * (β₂ - β₁)))) ^ (q - 1) := by
  set K := wulff u a with hK
  have hB : IsBody K := hP.isBody
  have hi : IntegrableOn (rate q K b) (lines K) := by
    have := (hB.integrableOn_pow_mul hq (hB.integrableOn_speed_mul hb)).const_mul 2
    refine this.congr (ae_of_all _ fun p => ?_)
    simp only [rate]; ring
  have hi2 : IntegrableOn ((cross K).indicator (rate q K b)) strip := by
    rw [integrableOn_indicator_iff hB.measurableSet_cross.nullMeasurableSet, inter_comm]; exact hi
  rw [IntegrableOn, restrict_strip] at hi2
  rw [lines, ← setIntegral_indicator hB.measurableSet_cross, restrict_strip, integral_prod _ hi2, ← integral_const_mul]
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  have hcor : ∀ᵐ θ : ℝ, ∀ᵐ s : ℝ, (θ, s) ∉ corner K := Measure.ae_ae_of_ae_prod hB.ae_notMem_corner
  filter_upwards [hcor, ae_sin_ne (α i)] with θ h1 h2
  rw [integral_congr_ae (ae_indicator_edge hP hα hβ hE hb1 hb0 h2 h1)]
  set d := Real.sin (α i - θ) with hd
  have hd0 : 0 < |d| := abs_pos.2 h2
  have hl : 0 < β₂ - β₁ := sub_pos.2 hβ
  set m := sg d * ((β₂ - β₁) * Real.sin (θ - α i)) with hm
  have hφ : ∀ σ, sg d * inner ℝ (unitVec θ) (pt α i a (β₁ + σ * (β₂ - β₁))) =
      sg d * (Real.exp (a i) * Real.cos (θ - α i) + β₁ * Real.sin (θ - α i)) + σ * m := fun σ => by
    rw [pt, inner_unitVec_linePt, hm]; ring
  have hsin : Real.sin (θ - α i) = -d := by rw [hd, ← Real.sin_neg]; congr 1; ring
  have hmabs : |m| = (β₂ - β₁) * |d| := by rw [hm, abs_sg_mul, abs_mul, abs_of_pos hl, hsin, abs_neg]
  have hm0 : m ≠ 0 := abs_pos.1 (by rw [hmabs]; positivity)
  have hder : ∀ σ ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt
      (fun σ => sg d * inner ℝ (unitVec θ) (pt α i a (β₁ + σ * (β₂ - β₁)))) m (Ioo 0 1) σ := fun σ _ => by
    simp only [hφ]
    have := ((hasDerivAt_id' σ).mul_const m).const_add
      (sg d * (Real.exp (a i) * Real.cos (θ - α i) + β₁ * Real.sin (θ - α i)))
    rw [one_mul] at this
    exact this.hasDerivWithinAt
  have hinj : InjOn (fun σ => sg d * inner ℝ (unitVec θ) (pt α i a (β₁ + σ * (β₂ - β₁)))) (Ioo 0 1) := fun x _ y _ h => by
    simp only [hφ] at h
    exact mul_right_cancel₀ hm0 (add_left_cancel h)
  have hms : MeasurableSet ((fun σ => sg d * inner ℝ (unitVec θ) (pt α i a (β₁ + σ * (β₂ - β₁)))) '' Ioo 0 1) :=
    measurable_image_of_fderivWithin measurableSet_Ioo (fun σ hσ => (hder σ hσ).hasFDerivWithinAt) hinj
  rw [integral_indicator hms, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hder hinj, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  dsimp only
  have hch : ∀ s, chord K θ (sg d * s) = chord K θ s := fun s => by
    rcases sg_eq d with h | h <;> rw [h]
    · rw [one_mul]
    · rw [neg_one_mul, hB.chord_neg]
  rw [hch, hmabs, smul_eq_mul]
  field_simp

end InverseConstants
