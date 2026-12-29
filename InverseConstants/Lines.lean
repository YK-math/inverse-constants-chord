module

public import InverseConstants.Calculus

@[expose] public section

/-!
# Second derivatives along lines
-/

open Set Filter Topology

namespace InverseConstants

section Line

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : E → ℝ} {c : E}

lemma hasDerivAt_line (z : E) (t₀ t : ℝ) : HasDerivAt (fun s : ℝ => c + (s - t₀) • z) z t := by
  simpa using (((hasDerivAt_id t).sub_const t₀).smul_const z).const_add c

lemma eventually_deriv_line (hG : TwiceDiffAt G c) (z : E) (t₀ : ℝ) :
    ∀ᶠ t in 𝓝 t₀, HasDerivAt (fun s => G (c + (s - t₀) • z)) (fderiv ℝ G (c + (t - t₀) • z) z) t := by
  have hl : Tendsto (fun s : ℝ => c + (s - t₀) • z) (𝓝 t₀) (𝓝 c) := by
    have := (hasDerivAt_line (c := c) z t₀ t₀).continuousAt.tendsto
    simpa using this
  filter_upwards [hl.eventually hG.near] with t ht
  exact ht.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_line z t₀ t)

lemma hasDerivAt_fderiv_line (hG : TwiceDiffAt G c) (z y : E) (t₀ : ℝ) :
    HasDerivAt (fun t => fderiv ℝ G (c + (t - t₀) • z) y) (fderiv ℝ (fderiv ℝ G) c z y) t₀ := by
  have h1 : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) c) (c + (t₀ - t₀) • z) := by
    have : c + (t₀ - t₀) • z = c := by simp
    rw [this]
    exact hG.second.hasFDerivAt
  exact (ContinuousLinearMap.apply ℝ ℝ y).hasFDerivAt.comp_hasDerivAt t₀ (h1.comp_hasDerivAt t₀ (hasDerivAt_line z t₀ t₀))

lemma iteratedDeriv_line (hG : TwiceDiffAt G c) (z : E) (t₀ : ℝ) :
    iteratedDeriv 2 (fun s => G (c + (s - t₀) • z)) t₀ = fderiv ℝ (fderiv ℝ G) c z z := by
  rw [iteratedDeriv_two]
  have h : _root_.deriv (fun s => G (c + (s - t₀) • z)) =ᶠ[𝓝 t₀] fun t => fderiv ℝ G (c + (t - t₀) • z) z :=
    (eventually_deriv_line hG z t₀).mono fun t ht => ht.deriv
  rw [h.deriv_eq]
  exact (hasDerivAt_fderiv_line hG z z t₀).deriv

lemma twiceDiffAt_line (hG : TwiceDiffAt G c) (z : E) (t₀ : ℝ) :
    TwiceDiffAt (fun s : ℝ => G (c + (s - t₀) • z)) t₀ := by
  have h := eventually_deriv_line hG z t₀
  refine ⟨h.mono fun t ht => ht.differentiableAt, ?_⟩
  have e : fderiv ℝ (fun s : ℝ => G (c + (s - t₀) • z)) =ᶠ[𝓝 t₀] fun t =>
      (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)) (fderiv ℝ G (c + (t - t₀) • z) z) :=
    h.mono fun t ht => by
      ext; simp [ht.deriv]
  refine DifferentiableAt.congr_of_eventuallyEq ?_ e
  exact (ContinuousLinearEquiv.differentiableAt _).comp t₀ (hasDerivAt_fderiv_line hG z z t₀).differentiableAt

end Line


end InverseConstants
