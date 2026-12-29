module

public import InverseConstants.Plane

@[expose] public section

/-!
# Integrals over an edge in polar coordinates

The substitution `X = h tan ψ` on the line at distance `h` from the origin.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace InverseConstants

/-- The integral of a periodic function over a period does not depend on the period. -/
lemma lintegral_periodic {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ≥0∞} (hg : Function.Periodic g T) (a b : ℝ) :
    ∫⁻ x in Ioc a (a + T), g x = ∫⁻ x in Ioc b (b + T), g x := by
  refine (isAddFundamentalDomain_Ioc hT a).setLIntegral_eq (isAddFundamentalDomain_Ioc hT b) g ?_
  rintro ⟨_, n, rfl⟩ x
  have := hg.int_mul n x
  simpa [AddSubgroup.vadd_def, add_comm] using this

lemma lintegral_shift (g : ℝ → ℝ≥0∞) (a b c : ℝ) :
    ∫⁻ x in Ioc a b, g (x + c) = ∫⁻ x in Ioc (a + c) (b + c), g x := by
  have hp := (measurePreserving_add_right (volume : Measure ℝ) c).setLIntegral_comp_preimage_emb
    (measurableEmbedding_addRight c) g (Ioc (a + c) (b + c))
  rw [← hp]; congr 2; ext; simp

lemma linePt_tan (α h : ℝ) {ψ : ℝ} (hψ : Real.cos ψ ≠ 0) :
    linePt α h (h * Real.tan ψ) = (h / Real.cos ψ) • unitVec (α + ψ) := by
  rw [linePt, unitVec, unitVec, unitVec, Real.tan_eq_sin_div_cos]
  ext i; fin_cases i
  · simp [Real.cos_add, Real.sin_add]; field_simp; ring
  · simp [Real.cos_add, Real.sin_add]; field_simp

/-- The point of the line `{x | x · u_α = h}` in direction `φ`. -/
noncomputable def ray (α h φ : ℝ) : Plane := (h / Real.cos (φ - α)) • unitVec φ

lemma ray_add_pi (α h φ : ℝ) : ray α h (φ + Real.pi) = ray α h φ := by
  rw [ray, ray, unitVec_add_pi, show φ + Real.pi - α = φ - α + Real.pi by ring, Real.cos_add_pi, div_neg, neg_smul,
    smul_neg, neg_neg]

/-- An integral over a line in polar coordinates. -/
lemma lintegral_ray (α : ℝ) {h : ℝ} (hh : 0 < h) (F : Plane → ℝ≥0∞) :
    ∫⁻ X, ENNReal.ofReal h * F (linePt α h X) =
      ∫⁻ φ in Ioc 0 Real.pi, ENNReal.ofReal ((h / Real.cos (φ - α)) ^ 2) * F (ray α h φ) := by
  set g : ℝ → ℝ≥0∞ := fun φ => ENNReal.ofReal ((h / Real.cos (φ - α)) ^ 2) * F (ray α h φ) with hg
  have hper : Function.Periodic g Real.pi := fun φ => by
    simp only [hg, ray_add_pi]
    rw [show φ + Real.pi - α = φ - α + Real.pi by ring, Real.cos_add_pi, div_neg, neg_sq]
  have im : (fun ψ => h * Real.tan ψ) '' Ioo (-(Real.pi / 2)) (Real.pi / 2) = univ := by
    rw [show (fun ψ => h * Real.tan ψ) = (fun y => h * y) ∘ Real.tan from rfl, image_comp, Real.image_tan_Ioo, image_univ]
    exact (mul_left_surjective₀ hh.ne').range_eq
  have cs : ∀ ψ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), 0 < Real.cos ψ := fun ψ hψ => Real.cos_pos_of_mem_Ioo hψ
  have key := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioo (-(Real.pi / 2)) (Real.pi / 2)) measurableSet_Ioo
    (f := fun ψ => h * Real.tan ψ) (f' := fun ψ => h * (1 / Real.cos ψ ^ 2))
    (fun ψ hψ => ((Real.hasDerivAt_tan (cs ψ hψ).ne').const_mul h).hasDerivWithinAt)
    (fun x hx y hy e => Real.injOn_tan hx hy (mul_left_cancel₀ hh.ne' e))
    (fun X => ENNReal.ofReal h * F (linePt α h X))
  rw [im, setLIntegral_univ] at key
  rw [key]
  have e1 : ∫⁻ ψ in Ioo (-(Real.pi / 2)) (Real.pi / 2), ENNReal.ofReal |h * (1 / Real.cos ψ ^ 2)| *
      (ENNReal.ofReal h * F (linePt α h (h * Real.tan ψ))) = ∫⁻ ψ in Ioc (-(Real.pi / 2)) (Real.pi / 2), g (ψ + α) := by
    rw [← setLIntegral_congr Ioo_ae_eq_Ioc]
    refine setLIntegral_congr_fun measurableSet_Ioo fun ψ hψ => ?_
    have hc := cs ψ hψ
    simp only [hg, ray, add_sub_cancel_right]
    rw [linePt_tan α h hc.ne', ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), abs_of_pos (by positivity), add_comm α ψ]
    congr 2; ring
  rw [e1, lintegral_shift, show Real.pi / 2 + α = -(Real.pi / 2) + α + Real.pi by ring, lintegral_periodic Real.pi_pos hper _ 0,
    zero_add]

end InverseConstants
