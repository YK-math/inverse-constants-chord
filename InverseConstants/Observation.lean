module

public import InverseConstants.Concrete
public import InverseConstants.Defs

@[expose] public section

/-!
# The normalized cone chord measure as a first variation

The averaged normalized cone chord measure of a planar body is the unique finite measure on the undirected normal directions
that represents the first variation of the averaged logarithmic chord integral in the logarithm of the support constraint.
We state the main results for this characterization, so that no formula for the measure is needed.
-/

open Set Filter Topology MeasureTheory

namespace InverseConstants

variable {K L : Set Plane} {κ : ℝ}

lemma isFirstVariation_cone (P : ExpLaw) (hK : IsBody K) : IsFirstVariation P.law K (P.cone K) := fun v hv => by
  rw [P.cone_eq hK]
  have h := hasDerivAt_logChord (u := id) (V := v) P.mem continuous_id hK.continuous_logSupp hv
    (by rw [hK.wulff_logSupp]; exact hK)
  rw [hK.wulff_logSupp] at h
  exact h

lemma IsFirstVariation.eq {ν : Measure ℝ} {μ η : Measure Dir} [IsFiniteMeasure μ] [IsFiniteMeasure η]
    (h : IsFirstVariation ν K μ) (h' : IsFirstVariation ν K η) : μ = η :=
  ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => (h f f.continuous).unique (h' f f.continuous)

/-- Every planar body has exactly one normalized cone chord measure. -/
theorem existsUnique_firstVariation (P : ExpLaw) (hK : IsBody K) :
    ∃! η : Measure Dir, IsProbabilityMeasure η ∧ IsFirstVariation P.law K η := by
  have hp : IsProbabilityMeasure (P.cone K) := by rw [P.cone_eq hK]; exact hK.isProbabilityMeasure_coneChord P.mem
  refine ⟨P.cone K, ⟨hp, isFirstVariation_cone P hK⟩, ?_⟩
  rintro η ⟨h1, h2⟩
  exact h2.eq (isFirstVariation_cone P hK)

lemma observedValues_eq (P : ExpLaw) (κ : ℝ) : observedValues P.law κ = tvValues P.cone κ := by
  ext r
  constructor
  · rintro ⟨K, L, μ, η, _, _, h, h1, h2, rfl⟩
    refine ⟨K, L, h, ?_⟩
    obtain rfl := h1.eq (isFirstVariation_cone P h.1)
    obtain rfl := h2.eq (isFirstVariation_cone P h.2.1)
    rfl
  · rintro ⟨K, L, h, rfl⟩
    have p1 : IsProbabilityMeasure (P.cone K) := by rw [P.cone_eq h.1]; exact h.1.isProbabilityMeasure_coneChord P.mem
    have p2 : IsProbabilityMeasure (P.cone L) := by
      rw [P.cone_eq h.2.1]; exact h.2.1.isProbabilityMeasure_coneChord P.mem
    exact ⟨K, L, _, _, p1, p2, h, isFirstVariation_cone P h.1, isFirstVariation_cone P h.2.1, rfl⟩

/-- On polygons the averaged logarithmic chord integral is twice differentiable in the logarithmic support numbers. -/
theorem twiceDiffAt_polygon (P : ExpLaw) {ι : Type} [Fintype ι] {u : ι → Dir} {c : ι → ℝ} (hP : IsPolygon u c) :
    TwiceDiffAt (fun c' => logChord P.law (wulff u c')) c := twiceDiffAt_logChord_polygon P.mem hP

/-- **The three infima agree.** The best constant in the inverse estimate in total variation is the best constant in the
midpoint estimate and the smallest second variation over polygons. -/
theorem threeInfima (P : ExpLaw) (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (hκ : 0 ≤ κ) (hκ1 : κ < 1) :
    (observedValues P.law κ).Nonempty ∧
      bestConst P κ = sInf (deficitValues (logChord P.law) κ) ∧
      bestConst P κ = sInf (polygonValues (logChord P.law) κ) := by
  have H := logFunctional_logChord P hBM
  have h := tripleInfimum_chord P hBM hκ hκ1
  rw [bestConst, observedValues_eq]
  refine ⟨?_, h.1.trans h.2.symm, h.1⟩
  obtain ⟨_, ι, _, u, c, z, hP, hr, hz, rfl⟩ := nonempty_polygonValues (Φ := logChord P.law) hκ hκ1
  obtain ⟨L, hL, rL, hδ, -, -⟩ := H.exists_pair hκ hP hr hz (lt_add_one _)
  exact ⟨_, _, _, ⟨hP.isBody, hL, fun θ φ => (hr θ φ).le, rL, hδ⟩, rfl⟩

/-- The pairing of the logarithmic velocity with the difference of the observations is at least `bestConst P κ * δ²`. -/
theorem bestConst_mul_le_pairing (P : ExpLaw) (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (hκ : 0 ≤ κ)
    (hκ1 : κ < 1) (h : Admissible κ K L) {μ η : Measure Dir} [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    (hμ : IsFirstVariation P.law K μ) (hη : IsFirstVariation P.law L η) :
    bestConst P κ * logDist K L ^ 2 ≤
      ∫ θ, (logSupp L θ - logSupp K θ) ∂μ - ∫ θ, (logSupp L θ - logSupp K θ) ∂η := by
  rw [(threeInfima P hBM hκ hκ1).2.2, hμ.eq (isFirstVariation_cone P h.1), hη.eq (isFirstVariation_cone P h.2.1)]
  exact pairing_ge (logFunctional_logChord P hBM) hκ hκ1 h.1 h.2.1 h.2.2.1 h.2.2.2.1

end InverseConstants
