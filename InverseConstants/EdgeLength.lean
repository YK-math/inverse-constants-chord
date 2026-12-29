module

public import InverseConstants.EdgeInt
public import InverseConstants.PolarSum

@[expose] public section

/-!
# The lengths of the edges and the support function

A symmetric polygon is a sum of segments parallel to its edges: the support function in the direction `θ` is half the sum
of the edge lengths, one edge out of each parallel pair, times `|sin (α i - θ)|`. We obtain the formula by counting, for the
lines of normal `θ`, the edge that contains the upper end point of the chord.
-/

open Set Filter Topology MeasureTheory
open scoped Pointwise

namespace InverseConstants

variable {ι : Type} [Fintype ι] {u : ι → Dir} {α : ι → ℝ} {c : ι → ℝ}

/-- The length of the edge with the outer normal `α i`. -/
noncomputable def edgeLen (α : ι → ℝ) (u : ι → Dir) (c : ι → ℝ) (i : ι) : ℝ := (volume (edgeSet α u c i)).toReal

omit [Fintype ι] in
lemma edgeLen_nonneg (i : ι) : 0 ≤ edgeLen α u c i := ENNReal.toReal_nonneg

lemma exists_edge (hP : IsPolygon u c) (hα : ∀ k, (α k : Dir) = u k) (i : ι) :
    ∃ β₁ β₂, β₁ < β₂ ∧ ∀ X, pt α i c X ∈ wulff u c ↔ X ∈ Icc β₁ β₂ := by
  have C := config_of_polygon hP hP.injective hα i
  obtain ⟨jp, hjp, hp⟩ := C.exists_first
  obtain ⟨jm, hjm, hm⟩ := C.neg.exists_first
  obtain ⟨τ, hτ⟩ := C.exists_between
  have weak : ∀ {f : ι → ℝ} {j}, (∀ k, k ≠ i → k ≠ j → f j < f k) → ∀ k, k ≠ i → f j ≤ f k := fun {f j} h k hk => by
    by_cases e : k = j
    · rw [e]
    · exact (h k hk e).le
  refine ⟨_, _, ?_, fun X => pt_mem_iff hα (fun j hj => C.μ0 j hj) hjp hjm
    (weak (f := fun k => bnd (kap α i) (muu α i) i k c) hp)
    (weak (f := fun k => bnd (kap α i) (fun k => -muu α i k) i k c) hm)⟩
  have h1 := (hτ jp hjp).1; have h2 := (hτ jm hjm).2; linarith

omit [Fintype ι] in
lemma edgeLen_eq {i : ι} {β₁ β₂ : ℝ} (hβ : β₁ < β₂) (hE : ∀ X, pt α i c X ∈ wulff u c ↔ X ∈ Icc β₁ β₂) :
    edgeLen α u c i = β₂ - β₁ := by
  have es : edgeSet α u c i = Icc β₁ β₂ := Set.ext hE
  rw [edgeLen, es, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]

/-- The unnormalized weight at the exponent `1`. -/
lemma rate_one_edge (hP : IsPolygon u c) (hα : ∀ k, (α k : Dir) = u k) {i : ι} {b : Dir → ℝ} (hb : Continuous b)
    (hb1 : b (u i) = 1) (hb0 : ∀ j, j ≠ i → b (u j) = 0) :
    ∫ p in lines (wulff u c), rate 1 (wulff u c) b p = 2 * Real.pi * Real.exp (c i) * edgeLen α u c i := by
  obtain ⟨β₁, β₂, hβ, hE⟩ := exists_edge hP hα i
  rw [integral_rate_edge hP hα hβ hE hb hb1 hb0 le_rfl, edgeLen_eq hβ hE]
  simp [Real.pi_pos.le]
  ring

lemma volume_image_affine (p m : ℝ) : volume ((fun σ : ℝ => p + σ * m) '' Ioo 0 1) = ENNReal.ofReal |m| := by
  have e : (fun σ : ℝ => p + σ * m) '' Ioo 0 1 = p +ᵥ (m • Ioo (0 : ℝ) 1) := by
    ext x; simp only [mem_image, mem_vadd_set, mem_smul_set, vadd_eq_add, smul_eq_mul]
    constructor
    · rintro ⟨σ, h, rfl⟩; exact ⟨_, ⟨σ, h, rfl⟩, by ring⟩
    · rintro ⟨_, ⟨σ, h, rfl⟩, rfl⟩; exact ⟨σ, h, by ring⟩
  rw [e, measure_vadd, Measure.addHaar_smul]
  simp

/-- Almost every upper end point lies on exactly one edge. -/
lemma ae_sum_edges (hP : IsPolygon u c) (hα : ∀ k, (α k : Dir) = u k) {θ : ℝ} (hθ : ∀ i, Real.sin (α i - θ) ≠ 0)
    (hc : ∀ᵐ s : ℝ, (θ, s) ∉ corner (wulff u c)) :
    ∑ i, edgeLen α u c i * |Real.sin (α i - θ)| = 2 * supp (wulff u c) (θ : Dir) := by
  classical
  set K := wulff u c with hK
  have hB : IsBody K := hP.isBody
  choose b hb hb1 hb0 using exists_bump hP.injective
  choose β₁ β₂ hβ hE using fun i => exists_edge hP hα i
  set E : ι → Set ℝ := fun i =>
    (fun σ => sg (Real.sin (α i - θ)) * inner ℝ (unitVec θ) (pt α i c (β₁ i + σ * (β₂ i - β₁ i)))) '' Ioo 0 1 with hEdef
  have hEv : ∀ i, volume (E i) = ENNReal.ofReal (edgeLen α u c i * |Real.sin (α i - θ)|) := fun i => by
    have e : (fun σ => sg (Real.sin (α i - θ)) * inner ℝ (unitVec θ) (pt α i c (β₁ i + σ * (β₂ i - β₁ i)))) =
        fun σ => sg (Real.sin (α i - θ)) * (Real.exp (c i) * Real.cos (θ - α i) + β₁ i * Real.sin (θ - α i)) +
          σ * (sg (Real.sin (α i - θ)) * ((β₂ i - β₁ i) * Real.sin (θ - α i))) := by
      funext σ; rw [pt, inner_unitVec_linePt]; ring
    simp only [hEdef]
    rw [e, volume_image_affine, abs_sg_mul, abs_mul, abs_of_pos (sub_pos.2 (hβ i)), edgeLen_eq (hβ i) (hE i),
      ← abs_neg (Real.sin (α i - θ)), ← Real.sin_neg, neg_sub]
  have hEm : ∀ i, MeasurableSet (E i) := fun i => by
    have : E i = (fun σ => sg (Real.sin (α i - θ)) * (Real.exp (c i) * Real.cos (θ - α i) + β₁ i * Real.sin (θ - α i)) +
          σ * (sg (Real.sin (α i - θ)) * ((β₂ i - β₁ i) * Real.sin (θ - α i)))) '' Ioo 0 1 := by
      simp only [hEdef]; congr 1; funext σ; rw [pt, inner_unitVec_linePt]; ring
    rw [this]
    refine (isPreconnected_Ioo.image _ (by fun_prop)).ordConnected.measurableSet
  have hae : ∀ᵐ s : ℝ, ∑ i, (E i).indicator (fun _ => (1 : ℝ)) s =
      (Ioo (-supp K (θ : Dir)) (supp K (θ : Dir))).indicator (fun _ => (1 : ℝ)) s := by
    have h1 := ae_all_iff.2 fun i => ae_indicator_edge (q := 1) hP hα (hβ i) (hE i) (hb1 i) (hb0 i) (hθ i) hc
    filter_upwards [h1, hc] with s h1 hcs
    have pos : ∀ i, 0 < Real.exp (c i) / |Real.sin (α i - θ)| := fun i =>
      div_pos (Real.exp_pos _) (abs_pos.2 (hθ i))
    have hval : ∀ i, s ∈ E i ↔ (cross K).indicator (rate 1 K (b i)) (θ, s) ≠ 0 := fun i => by
      rw [h1 i]
      by_cases h : s ∈ E i
      · simp only [h, true_iff]
        rw [indicator_of_mem h]
        simp only [sub_self, Real.rpow_zero]
        have := pos i
        positivity
      · simp only [h, false_iff, not_not]
        exact indicator_of_notMem h _
    by_cases hs : |s| < supp K (θ : Dir)
    · have hcr : (θ, s) ∈ cross K := hs
      rw [indicator_of_mem (abs_lt.1 hs)]
      obtain ⟨k, hk⟩ : ∃ k, u k = normal K (θ, s) := by
        let _ : TopologicalSpace ι := ⊥
        have : DiscreteTopology ι := ⟨rfl⟩
        obtain ⟨k, hk⟩ := exists_active (θ := θ) (s := s) (u := u) (c := c) continuous_of_discreteTopology
          continuous_of_discreteTopology hB (hB.exists_mem hs)
        refine ⟨k, hB.eq_normal hcr hcs ?_⟩
        change proj _ _ = supp K (u k)
        rw [← hB.exp_logSupp, hP.logSupp_eq]; exact hk
      have hsp : 0 < speed K (θ, s) := div_pos (hB.supp_pos _) (hB.normal_pos hcr)
      rw [Finset.sum_eq_single k]
      · refine indicator_of_mem ((hval k).2 ?_) _
        rw [indicator_of_mem hcr, rate, ← hk, hb1]
        simp only [sub_self, Real.rpow_zero]
        positivity
      · intro i _ hik
        refine indicator_of_notMem (fun h => (hval i).1 h ?_) _
        rw [indicator_of_mem hcr, rate, ← hk, hb0 i k hik.symm]
        simp
      · simp
    · rw [indicator_of_notMem (fun h => hs (abs_lt.2 h))]
      refine Finset.sum_eq_zero fun i _ => indicator_of_notMem (fun h => (hval i).1 h ?_) _
      exact indicator_of_notMem (fun h' => hs h') _
  have hint := integral_congr_ae hae
  rw [integral_finsetSum _ fun i _ => (integrable_indicator_iff (hEm i)).2
      (integrableOn_const (by rw [hEv i]; exact ENNReal.ofReal_ne_top)),
    integral_indicator measurableSet_Ioo] at hint
  simp only [integral_indicator (hEm _), setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Real.volume_Ioo] at hint
  rw [ENNReal.toReal_ofReal (by linarith [hB.supp_pos (θ : Dir)])] at hint
  rw [show 2 * supp K (θ : Dir) = supp K (θ : Dir) - -supp K (θ : Dir) by ring, ← hint]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hEv i, ENNReal.toReal_ofReal (mul_nonneg (edgeLen_nonneg i) (abs_nonneg _))]

/-- **The support function is half the sum of the projections of the edges.** -/
theorem sum_edgeLen (hP : IsPolygon u c) (hα : ∀ k, (α k : Dir) = u k) (θ : ℝ) :
    ∑ i, edgeLen α u c i * |Real.sin (α i - θ)| = 2 * supp (wulff u c) (θ : Dir) := by
  have hB := hP.isBody
  have h1 : ∀ᵐ θ : ℝ, ∑ i, edgeLen α u c i * |Real.sin (α i - θ)| = 2 * supp (wulff u c) (θ : Dir) := by
    have hc : ∀ᵐ θ : ℝ, ∀ᵐ s : ℝ, (θ, s) ∉ corner (wulff u c) := Measure.ae_ae_of_ae_prod hB.ae_notMem_corner
    filter_upwards [ae_all_iff.2 fun i => ae_sin_ne (α i), hc] with θ h h'
    exact ae_sum_edges hP hα h h'
  have h2 : Continuous fun θ : ℝ => ∑ i, edgeLen α u c i * |Real.sin (α i - θ)| := by fun_prop
  have h3 : Continuous fun θ : ℝ => 2 * supp (wulff u c) (θ : Dir) :=
    continuous_const.mul (hB.continuous_supp.comp (AddCircle.continuous_mk' _))
  exact congrFun ((h2.ae_eq_iff_eq volume h3).1 h1) θ

end InverseConstants
