/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.RayInt
public import InverseConstants.SquareLog

/-!
# The double integral as a mixture of the integrals along rays

The double integral of a power of the norm of the image of the difference is the integral, over the rays through the points `(r, 1)`,
of the integrals along the rays with the power of the norm as the weight.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal Pointwise

namespace InverseConstants

variable {K : Set Plane} {β r : ℝ} {S : Plane ≃L[ℝ] Plane}

/-- The point `(r, 1)`. -/
noncomputable def rayP (r : ℝ) : Plane := !₂[r, 1]

lemma rayP_ne_zero (r : ℝ) : rayP r ≠ 0 := fun h => by
  have := congrArg (fun v : Plane => v 1) h
  simp [rayP] at this

@[fun_prop]
lemma continuous_rayP : Continuous rayP := by unfold rayP; fun_prop

lemma norm_rayP (r : ℝ) : ‖rayP r‖ = √(r ^ 2 + 1) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [rayP]

lemma one_le_norm_rayP (r : ℝ) : 1 ≤ ‖rayP r‖ := by
  rw [norm_rayP]; exact Real.one_le_sqrt.2 (by nlinarith [sq_nonneg r])

lemma norm_rayP_le (r : ℝ) : ‖rayP r‖ ≤ 1 + |r| := by
  rw [norm_rayP]; exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_abs r, abs_nonneg r]⟩

lemma rayP_sub (r r' : ℝ) : ‖rayP r - rayP r'‖ = |r - r'| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [rayP, Real.sqrt_sq_eq_abs]

lemma IsBody.covR_neg (hK : IsBody K) (d : Plane) : covR K (-d) = covR K d := by
  rw [← hK.volume_sliceBody, ← hK.volume_sliceBody]
  congr 2; ext x
  have e1 : x + (1 / 2 : ℝ) • -d = x - (1 / 2 : ℝ) • d := by module
  have e2 : x - (1 / 2 : ℝ) • -d = x + (1 / 2 : ℝ) • d := by module
  simp only [sliceBody, mem_inter_iff, mem_ofPred_eq, e1, e2, and_comm]

/-- The integral over the plane in the coordinates `(r, s) ↦ s • (r, 1)`. -/
lemma lintegral_rayP {F : Plane → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ d, F d = ∫⁻ r, ∫⁻ s, ENNReal.ofReal |s| * F (s • rayP r) := by
  have m0 : Measurable fun p : ℝ × ℝ => F !₂[p.1, p.2] := hF.comp (by fun_prop)
  have e1 : ∫⁻ d, F d = ∫⁻ p : ℝ × ℝ, F !₂[p.1, p.2] := by
    rw [← measurePreserving_coords.lintegral_comp m0]
    refine lintegral_congr fun d => ?_
    congr 1; ext i; fin_cases i <;> simp
  have m1 : Measurable (Function.uncurry fun s r : ℝ => ENNReal.ofReal |s| * F (s • rayP r)) :=
    Measurable.mul (by fun_prop) (hF.comp (by fun_prop))
  rw [e1, Measure.volume_eq_prod, lintegral_prod_symm _ m0.aemeasurable, lintegral_lintegral_swap (f := fun r s => ENNReal.ofReal |s| * F (s • rayP r))
    (m1.comp measurable_swap).aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with s hs
  have hs : s ≠ 0 := hs
  have h2 : Measurable fun a : ℝ => F !₂[a, s] := hF.comp (by fun_prop)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  conv_lhs => rw [← Real.smul_map_volume_mul_left hs]
  rw [lintegral_smul_measure, lintegral_map h2 (measurable_const_mul s), smul_eq_mul]
  congr 1
  refine lintegral_congr fun r => ?_
  congr 1; ext i; fin_cases i <;> simp [rayP]

/-- **The double integral is the mixture of the integrals along the rays.** -/
theorem linEn_eq_ray (hK : IsBody K) (hβ : β < 2) (S : Plane ≃L[ℝ] Plane) :
    linEn β S K = 2 * ∫⁻ r, ENNReal.ofReal (‖S (rayP r)‖ ^ (-β) * rayInt (2 - β) K (rayP r)) := by
  have he : 0 < 2 - β := by linarith
  have m1 : Measurable fun v : Plane => ENNReal.ofReal (‖S v‖ ^ (-β)) := by fun_prop
  rw [linEn, ← lintegral_cov_pair hK.measurableSet m1 (fun v => by rw [map_neg, norm_neg]),
    lintegral_rayP (F := fun d => ENNReal.ofReal (‖S d‖ ^ (-β)) * cov K d) (m1.mul (measurable_cov hK.measurableSet)), ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_congr fun r => ?_
  have hs : ∀ (s : ℝ) , ENNReal.ofReal |-s| * (ENNReal.ofReal (‖S (-s • rayP r)‖ ^ (-β)) * cov K (-s • rayP r)) =
      ENNReal.ofReal |s| * (ENNReal.ofReal (‖S (s • rayP r)‖ ^ (-β)) * cov K (s • rayP r)) := fun s => by
    rw [neg_smul, map_neg, norm_neg, abs_neg, ← hK.ofReal_covR, ← hK.ofReal_covR, hK.covR_neg]
  rw [lintegral_even hs, lintegral_exp_sub one_pos, ENNReal.ofReal_mul (by positivity), ← hK.lintegral_rayDens he (rayP_ne_zero r),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_neg_eq_self]
  congr 1
  refine lintegral_congr fun x => ?_
  have E := Real.exp_pos x
  rw [neg_neg, one_mul, abs_of_pos E, map_smul, norm_smul, Real.norm_of_nonneg E.le, ← hK.ofReal_covR, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul E.le, ← ENNReal.ofReal_mul E.le, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Real.mul_rpow E.le (norm_nonneg _), rayDens, ← Real.exp_mul, show Real.exp ((2 - β) * x) = Real.exp x * (Real.exp x * Real.exp (x * -β)) by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring]
  ring

end InverseConstants
