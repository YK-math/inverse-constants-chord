/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.LinearImage

@[expose] public section

/-!
# The kernel as a mixture of kernels of linear forms

A negative power of an elliptic norm is an average of negative powers of linear forms. The densities for two different axes are
comparable, and the double integral of the kernel of a linear form is logarithmically concave.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace InverseConstants

variable {β y ρ a b s u : ℝ}

/-- The density of the mixture for the axis `y`. -/
noncomputable def mixDen (β y u : ℝ) : ℝ := y ^ (1 - β) * (u ^ 2 + y ^ 2) ^ (-((2 - β) / 2))

/-- The total mass of the mixture. -/
noncomputable def mixMass (β : ℝ) : ℝ≥0∞ := ∫⁻ θ in Ioo (-(Real.pi / 2)) (Real.pi / 2), ENNReal.ofReal (|Real.cos θ| ^ (-β))

lemma mixDen_nonneg (hy : 0 < y) (u : ℝ) : 0 ≤ mixDen β y u := by unfold mixDen; positivity

lemma measurable_mixDen (β y : ℝ) : Measurable (mixDen β y) := by unfold mixDen; fun_prop

/-- The two densities are comparable. -/
lemma mixDen_le (hy : 0 < y) (hyρ : y ≤ ρ) (hβ : β ≤ 2) (u : ℝ) : (y / ρ) ^ (1 - β) * mixDen β ρ u ≤ mixDen β y u := by
  have hρ := hy.trans_le hyρ
  unfold mixDen
  rw [Real.div_rpow hy.le hρ.le, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by linarith)

lemma lintegral_cos_shift (β φ : ℝ) :
    ∫⁻ θ in Ioo (-(Real.pi / 2)) (Real.pi / 2), ENNReal.ofReal (|Real.cos (θ - φ)| ^ (-β)) = mixMass β := by
  have hp := Real.pi_pos
  have e : ∀ x : ℝ, ∫⁻ θ in Ioo x (x + Real.pi), ENNReal.ofReal (|Real.cos θ| ^ (-β)) =
      ∫⁻ θ in Ioc x (x + Real.pi), ENNReal.ofReal (|Real.cos θ| ^ (-β)) := fun x => by
    rw [restrict_Ioo_eq_restrict_Ioc]
  have h1 := (isAddFundamentalDomain_Ioc' hp (-(Real.pi / 2) - φ)).setLIntegral_eq (isAddFundamentalDomain_Ioc' hp (-(Real.pi / 2)))
    (fun θ => ENNReal.ofReal (|Real.cos θ| ^ (-β))) (by
      rintro ⟨g, k, hk⟩ x
      change ENNReal.ofReal (|Real.cos (x + g.unop)| ^ (-β)) = _
      have hk' : g.unop = k * Real.pi := by rw [← zsmul_eq_mul]; exact hk.symm
      rw [hk', Real.cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul])
  rw [← e, ← e] at h1
  have e3 : -(Real.pi / 2) + Real.pi = Real.pi / 2 := by ring
  rw [e3] at h1
  rw [mixMass]
  refine Eq.trans ?_ h1
  have h2 := (measurePreserving_sub_right (volume : Measure ℝ) φ).setLIntegral_comp_preimage
    (s := Ioo (-(Real.pi / 2) - φ) (-(Real.pi / 2) - φ + Real.pi)) measurableSet_Ioo
    (f := fun θ => ENNReal.ofReal (|Real.cos θ| ^ (-β))) (by fun_prop)
  rw [← h2]
  congr 2
  ext θ; simp only [mem_preimage, mem_Ioo]; constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith

lemma lintegral_form_dir (a b : ℝ) :
    ∫⁻ θ in Ioo (-(Real.pi / 2)) (Real.pi / 2), ENNReal.ofReal (|a * Real.cos θ + b * Real.sin θ| ^ (-β)) =
      mixMass β * ENNReal.ofReal (√(a ^ 2 + b ^ 2) ^ (-β)) := by
  set z : ℂ := ⟨a, b⟩ with hz
  have e1 : ‖z‖ * Real.cos z.arg = a := Complex.norm_mul_cos_arg z
  have e2 : ‖z‖ * Real.sin z.arg = b := Complex.norm_mul_sin_arg z
  have eR : √(a ^ 2 + b ^ 2) = ‖z‖ := by
    rw [← Real.sqrt_sq (norm_nonneg z)]; congr 1
    rw [← e1, ← e2]; linear_combination ‖z‖ ^ 2 * Real.sin_sq_add_cos_sq z.arg
  have form : ∀ θ, |a * Real.cos θ + b * Real.sin θ| = ‖z‖ * |Real.cos (θ - z.arg)| := fun θ => by
    have : a * Real.cos θ + b * Real.sin θ = ‖z‖ * Real.cos (θ - z.arg) := by
      rw [Real.cos_sub]; linear_combination -Real.cos θ * e1 - Real.sin θ * e2
    rw [this, abs_mul, abs_of_nonneg (norm_nonneg z)]
  simp only [form]
  rw [eR, ← lintegral_cos_shift β z.arg, ← lintegral_mul_const _ (by fun_prop)]
  refine lintegral_congr fun θ => ?_
  rw [Real.mul_rpow (norm_nonneg _) (abs_nonneg _), mul_comm, ENNReal.ofReal_mul (by positivity)]

/-- **The mixture.** -/
theorem lintegral_mixDen (hy : 0 < y) (β a b : ℝ) :
    ∫⁻ u, ENNReal.ofReal (mixDen β y u) * ENNReal.ofReal (|a + u * b| ^ (-β)) =
      mixMass β * ENNReal.ofReal (√(a ^ 2 + (y * b) ^ 2) ^ (-β)) := by
  have im : (fun θ => y * Real.tan θ) '' Ioo (-(Real.pi / 2)) (Real.pi / 2) = univ := by
    rw [show (fun θ => y * Real.tan θ) = (fun x => y * x) ∘ Real.tan from rfl, image_comp, Real.image_tan_Ioo, image_univ]
    exact (mul_left_surjective₀ hy.ne').range_eq
  have hc : ∀ θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), 0 < Real.cos θ := fun θ h => Real.cos_pos_of_mem_Ioo h
  have hinj : InjOn (fun θ => y * Real.tan θ) (Ioo (-(Real.pi / 2)) (Real.pi / 2)) := fun p hp q hq h =>
    Real.injOn_tan hp hq (mul_left_cancel₀ hy.ne' h)
  rw [← setLIntegral_univ, ← im, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (f' := fun θ => y * (1 / Real.cos θ ^ 2)) (fun θ h => ((Real.hasDerivAt_tan (hc θ h).ne').const_mul y).hasDerivWithinAt) hinj,
    ← lintegral_form_dir]
  refine setLIntegral_congr_fun measurableSet_Ioo fun θ h => ?_
  have c0 := hc θ h
  rw [← ENNReal.ofReal_mul (mixDen_nonneg hy _), ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  have t1 : (y * Real.tan θ) ^ 2 + y ^ 2 = (y / Real.cos θ) ^ 2 := by
    rw [Real.tan_eq_sin_div_cos]; field_simp; rw [Real.sin_sq_add_cos_sq]
  have t2 : |a + y * Real.tan θ * b| = |a * Real.cos θ + y * b * Real.sin θ| / Real.cos θ := by
    rw [← abs_of_pos c0, ← abs_div, abs_of_pos c0]; congr 1
    rw [Real.tan_eq_sin_div_cos]; field_simp
  have t3 : ((y / Real.cos θ) ^ 2) ^ (-((2 - β) / 2)) = y ^ (-(2 - β)) * Real.cos θ ^ (2 - β) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.div_rpow hy.le c0.le, div_eq_mul_inv, ← Real.rpow_neg c0.le]
    congr 2 <;> push_cast <;> ring
  rw [mixDen, t1, t2, t3, Real.div_rpow (abs_nonneg _) c0.le, div_eq_mul_inv _ (Real.cos θ ^ (-β)), ← Real.rpow_neg c0.le, neg_neg,
    abs_of_pos (by positivity)]
  have p1 : y * y ^ (1 - β) * y ^ (-(2 - β)) = 1 := by
    nth_rewrite 1 [← Real.rpow_one y]
    rw [← Real.rpow_add hy, ← Real.rpow_add hy, show 1 + (1 - β) + -(2 - β) = 0 by ring, Real.rpow_zero]
  have p2 : Real.cos θ ^ (2 - β) * Real.cos θ ^ β = Real.cos θ ^ 2 := by
    rw [← Real.rpow_add c0, ← Real.rpow_natCast]; congr 1; push_cast; ring
  calc _ = (y * y ^ (1 - β) * y ^ (-(2 - β))) * (Real.cos θ ^ (2 - β) * Real.cos θ ^ β) / Real.cos θ ^ 2 *
        |a * Real.cos θ + y * b * Real.sin θ| ^ (-β) := by ring
    _ = _ := by rw [p1, p2]; field_simp

lemma one_le_mixMass (hβ : 0 ≤ β) : 1 ≤ mixMass β := by
  have hp := Real.pi_gt_three
  calc (1 : ℝ≥0∞) ≤ ENNReal.ofReal Real.pi := by rw [ENNReal.one_le_ofReal]; linarith
    _ = ∫⁻ θ in Ioo (-(Real.pi / 2)) (Real.pi / 2), 1 := by rw [setLIntegral_one, Real.volume_Ioo]; congr 1; ring
    _ ≤ _ := by
      refine setLIntegral_mono' measurableSet_Ioo fun θ h => ?_
      have c0 := Real.cos_pos_of_mem_Ioo h
      rw [ENNReal.one_le_ofReal]
      exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos (abs_pos.2 c0.ne') (Real.abs_cos_le_one θ) (by linarith)

lemma mixMass_lt_top (hβ1 : β < 1) : mixMass β < ∞ := by
  have h := lintegral_mixDen one_pos β 1 0
  simp only [mul_zero, add_zero, abs_one, Real.one_rpow, ENNReal.ofReal_one, mul_one] at h
  norm_num at h
  rw [← h]
  have := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := 2 - β) (by simp; linarith)
  refine lt_of_le_of_lt (lintegral_mono fun u => ?_) this.lintegral_lt_top
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [mixDen, Real.one_rpow, one_mul, Real.norm_eq_abs, sq_abs, one_pow, add_comm]
  congr 1; ring

end InverseConstants
