/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.SliceBody
public import InverseConstants.PairVolume

/-!
# Comparison of the intersections of two nearby bodies

If `K ⊆ e^s L` and `L ⊆ e^s K`, the relative losses of area at `e^{-r} d` for `K` and at `e^r d` for `L` differ by at most the factor
`e^{4s + 2|r|}`. Hence the product of the pair volumes is close to the square of the integral of the geometric means of the slices.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal Pointwise

namespace InverseConstants

variable {K L : Set Plane} {a r s t : ℝ}

lemma toReal_volume_smul {l : ℝ} (S : Set Plane) : (volume (l • S)).toReal = l ^ 2 * (volume S).toReal := by
  rw [Measure.addHaar_smul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), finrank_euclideanSpace_fin,
    abs_of_nonneg (sq_nonneg _)]

lemma IsBody.covR_smul (hK : IsBody K) {l : ℝ} (hl : 0 < l) (hK' : IsBody (l • K)) (d : Plane) :
    covR (l • K) (l • d) = l ^ 2 * covR K d := by
  rw [← hK'.volume_sliceBody, ← hK.volume_sliceBody, ← toReal_volume_smul]
  congr 2
  ext x
  rw [mem_smul_set_iff_inv_smul_mem₀ hl.ne']
  simp only [sliceBody, mem_ofPred_eq, mem_smul_set_iff_inv_smul_mem₀ hl.ne', smul_add, smul_sub]
  have : l⁻¹ • (1 / 2 : ℝ) • l • d = (1 / 2 : ℝ) • d := by
    rw [smul_smul, smul_smul]; congr 1; field_simp
  rw [this]

lemma IsBody.loss_smul (hK : IsBody K) {l : ℝ} (hl : 0 < l) (hK' : IsBody (l • K)) (d : Plane) :
    loss (l • K) (l • d) = l ^ 2 * loss K d := by
  rw [loss, loss, hK.covR_smul hl hK', toReal_volume_smul]; ring

lemma IsBody.loss_le_of_subset (hK : IsBody K) (hL : IsBody L) (h0 : 0 ≤ s) (h : K ⊆ Real.exp s • L) (d : Plane) {ρ : ℝ}
    (hρ : 0 ≤ ρ) : loss K (ρ • d) ≤ Real.exp (2 * s) * max 1 ρ * loss L d := by
  have hs := Real.exp_pos s
  have hL' := hL.exp_smul s
  have e : ρ • d = Real.exp s • ((Real.exp s)⁻¹ * ρ) • d := by
    rw [smul_smul, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  have h1 : (1 : ℝ) ≤ Real.exp s := Real.one_le_exp h0
  calc loss K (ρ • d) ≤ loss (Real.exp s • L) (ρ • d) := hK.loss_mono hL' h _
    _ = Real.exp s ^ 2 * loss L (((Real.exp s)⁻¹ * ρ) • d) := by rw [e, hL.loss_smul hs hL']
    _ ≤ Real.exp s ^ 2 * (max 1 ρ * loss L d) := by
      refine mul_le_mul_of_nonneg_left ((hL.loss_smul_le d (by positivity)).trans ?_) (by positivity)
      refine mul_le_mul_of_nonneg_right (max_le_max le_rfl ?_) (hL.loss_nonneg _)
      exact mul_le_of_le_one_left hρ (inv_le_one_of_one_le₀ h1)
    _ = _ := by rw [← Real.exp_natCast_mul]; push_cast; ring

lemma IsBody.volume_toReal_pos (hK : IsBody K) : 0 < (volume K).toReal :=
  ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior _ hK.interior_nonempty).ne' hK.volume_ne_top

lemma IsBody.volume_le_of_subset (hL : IsBody L) (h : K ⊆ Real.exp s • L) :
    (volume K).toReal ≤ Real.exp (2 * s) * (volume L).toReal := by
  refine (ENNReal.toReal_mono (hL.exp_smul s).volume_ne_top (measure_mono h)).trans (le_of_eq ?_)
  rw [toReal_volume_smul, ← Real.exp_natCast_mul]; push_cast; ring

/-- The loss of area relative to the area. -/
noncomputable def relLoss (K : Set Plane) (d : Plane) : ℝ := loss K d / (volume K).toReal

lemma IsBody.relLoss_nonneg (hK : IsBody K) (d : Plane) : 0 ≤ relLoss K d := div_nonneg (hK.loss_nonneg d) ENNReal.toReal_nonneg

lemma IsBody.covR_eq (hK : IsBody K) (d : Plane) : covR K d = (volume K).toReal * (1 - relLoss K d) := by
  have := hK.volume_toReal_pos
  rw [relLoss, loss]; field_simp; ring

lemma IsBody.relLoss_le_one (hK : IsBody K) (d : Plane) : relLoss K d ≤ 1 := by
  rw [relLoss, div_le_one hK.volume_toReal_pos, loss]
  linarith [covR_nonneg K d]

lemma IsBody.relLoss_le (hK : IsBody K) (hr : 0 < r) (hb : Metric.closedBall 0 r ⊆ K) {d : Plane} (hd : ‖d‖ ≤ r) :
    relLoss K d ≤ 2 / r * ‖d‖ := by
  rw [relLoss, div_le_iff₀ hK.volume_toReal_pos, loss]
  linarith [hK.le_covR hr hb hd]

lemma IsBody.relLoss_le_of_subset (hK : IsBody K) (hL : IsBody L) (h0 : 0 ≤ s) (h : K ⊆ Real.exp s • L)
    (h' : L ⊆ Real.exp s • K) (d : Plane) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    relLoss K (ρ • d) ≤ Real.exp (4 * s) * max 1 ρ * relLoss L d := by
  have h1 := hK.loss_le_of_subset hL h0 h d hρ
  have h2 := hK.volume_le_of_subset h'
  have k := hK.volume_toReal_pos
  have l := hL.volume_toReal_pos
  have n := hL.loss_nonneg d
  rw [relLoss, relLoss, div_le_iff₀ k]
  refine h1.trans ?_
  have e : Real.exp (4 * s) = Real.exp (2 * s) * Real.exp (2 * s) := by rw [← Real.exp_add]; ring_nf
  rw [e]
  have h3 : loss L d ≤ loss L d / (volume L).toReal * (Real.exp (2 * s) * (volume K).toReal) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ l]; exact mul_le_mul_of_nonneg_left h2 n
  calc _ ≤ Real.exp (2 * s) * max 1 ρ * (loss L d / (volume L).toReal * (Real.exp (2 * s) * (volume K).toReal)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

/-- The geometric mean of the integrals exceeds the integral of the geometric means by a second order term. -/
lemma sqrt_integral_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {F G : α → ℝ} {m : ℝ}
    (hF : Measurable F) (hG : Measurable G) (hF1 : ∀ᵐ x ∂μ, F x ∈ Icc (1 / 2 : ℝ) 1) (hG1 : ∀ᵐ x ∂μ, G x ∈ Icc (1 / 2 : ℝ) 1)
    (hm : ∀ᵐ x ∂μ, |F x - G x| ≤ m) :
    √((∫ x, F x ∂μ) * ∫ x, G x ∂μ) ≤ ∫ x, √(F x * G x) ∂μ + m ^ 2 / 4 * μ.real univ := by
  have iF : Integrable F μ := .of_bound hF.aestronglyMeasurable 1 (hF1.mono fun x hx => by
    rw [Real.norm_of_nonneg (by linarith [hx.1])]; exact hx.2)
  have iG : Integrable G μ := .of_bound hG.aestronglyMeasurable 1 (hG1.mono fun x hx => by
    rw [Real.norm_of_nonneg (by linarith [hx.1])]; exact hx.2)
  have iS : Integrable (fun x => √(F x * G x)) μ := .of_bound (hF.mul hG).sqrt.aestronglyMeasurable 1 (by
    filter_upwards [hF1, hG1] with x hx hy
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]; refine Real.sqrt_le_iff.2 ⟨zero_le_one, ?_⟩
    nlinarith [hx.1, hx.2, hy.1, hy.2])
  have F0 : 0 ≤ ∫ x, F x ∂μ := integral_nonneg_of_ae (hF1.mono fun x hx => by simpa using (by linarith [hx.1] : 0 ≤ F x))
  have G0 : 0 ≤ ∫ x, G x ∂μ := integral_nonneg_of_ae (hG1.mono fun x hx => by simpa using (by linarith [hx.1] : 0 ≤ G x))
  have h1 : √((∫ x, F x ∂μ) * ∫ x, G x ∂μ) ≤ ∫ x, (F x + G x) / 2 ∂μ := by
    rw [integral_div, integral_add iF iG]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [sq_nonneg ((∫ x, F x ∂μ) - ∫ x, G x ∂μ)]
  refine h1.trans ?_
  have h2 : ∫ x, √(F x * G x) ∂μ + m ^ 2 / 4 * μ.real univ = ∫ x, (√(F x * G x) + m ^ 2 / 4) ∂μ := by
    rw [integral_add iS (integrable_const _), integral_const, smul_eq_mul, mul_comm (μ.real univ)]
  rw [h2]
  refine integral_mono_ae ((iF.add iG).div_const 2) (iS.add (integrable_const _)) ?_
  filter_upwards [hF1, hG1, hm] with x hx hy hz
  have hs := sq_abs (F x - G x)
  have hz2 : (F x - G x) ^ 2 ≤ m ^ 2 := by rw [← hs]; exact pow_le_pow_left₀ (abs_nonneg _) hz 2
  have p0 : 1 / 4 ≤ F x * G x := by nlinarith [hx.1, hy.1]
  have p1 : 1 / 2 ≤ √(F x * G x) := Real.le_sqrt_of_sq_le (by linarith)
  have p2 := Real.sq_sqrt (show 0 ≤ F x * G x by linarith)
  show (F x + G x) / 2 ≤ _
  nlinarith [sq_nonneg (F x - G x), hx.1, hy.1]

lemma IsBody.pairVol_scale (K : Set Plane) {l : ℝ} (hl : 0 < l) (a : ℝ) :
    pairVol K (l * a) = l ^ 2 * ∫ d in Metric.closedBall 0 a, covR K (l • d) := by
  have h := Measure.setIntegral_comp_smul_of_pos (volume : Measure Plane) (covR K) (Metric.closedBall 0 a) hl
  rw [finrank_euclideanSpace_fin, smul_closedBall' hl.ne', smul_zero, Real.norm_of_nonneg hl.le, smul_eq_mul] at h
  rw [h, pairVol]; field_simp

/-- **Reduction to slices.** -/
theorem sqrt_pairVol_mul_le (hK : IsBody K) (hL : IsBody L) (hr : 0 < r) (hb : Metric.closedBall 0 r ⊆ K)
    (hb' : Metric.closedBall 0 r ⊆ L) (h0 : 0 ≤ s) (h : K ⊆ Real.exp s • L) (h' : L ⊆ Real.exp s • K)
    (ha : 0 < a) (har : 4 * Real.exp |t| * a ≤ r) :
    √(pairVol K (Real.exp (-t) * a) * pairVol L (Real.exp t * a)) ≤
      (∫ d in Metric.closedBall 0 a, √(covR K (Real.exp (-t) • d) * covR L (Real.exp t • d))) +
      √((volume K).toReal * (volume L).toReal) *
        (((Real.exp (4 * s + 2 * |t|) - 1) * (2 / r * (Real.exp |t| * a))) ^ 2 / 4 * (Real.pi * a ^ 2)) := by
  have k := hK.volume_toReal_pos
  have l := hL.volume_toReal_pos
  have k' := Real.sqrt_nonneg ((volume K).toReal * (volume L).toReal)
  set μ := (volume : Measure Plane).restrict (Metric.closedBall 0 a) with hμ
  have hfin : IsFiniteMeasure μ := ⟨by rw [hμ, Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  have hμu : μ.real univ = Real.pi * a ^ 2 := by
    rw [hμ, measureReal_restrict_apply_univ, measureReal_def, volume_closedBall_toReal ha.le]
  set F : Plane → ℝ := fun d => 1 - relLoss K (Real.exp (-t) • d) with hF
  set G : Plane → ℝ := fun d => 1 - relLoss L (Real.exp t • d) with hG
  have mF : Measurable F := by
    have : Measurable (relLoss K) := (measurable_const.sub hK.measurable_covR).div_const _
    exact measurable_const.sub (this.comp (measurable_const_smul _))
  have mG : Measurable G := by
    have : Measurable (relLoss L) := (measurable_const.sub hL.measurable_covR).div_const _
    exact measurable_const.sub (this.comp (measurable_const_smul _))
  have et : Real.exp t ≤ Real.exp |t| := Real.exp_le_exp.2 (le_abs_self t)
  have et' : Real.exp (-t) ≤ Real.exp |t| := Real.exp_le_exp.2 (neg_le_abs t)
  have small : ∀ d ∈ Metric.closedBall (0 : Plane) a, ∀ ρ, 0 ≤ ρ → ρ ≤ Real.exp |t| → ‖ρ • d‖ ≤ Real.exp |t| * a :=
    fun d hd ρ h1 h2 => by
      rw [mem_closedBall_zero_iff] at hd
      rw [norm_smul, Real.norm_of_nonneg h1]
      exact mul_le_mul h2 hd (norm_nonneg _) (Real.exp_pos _).le
  have E := Real.exp_pos |t|
  have har' : Real.exp |t| * a ≤ r := by nlinarith [mul_pos E ha]
  have half : 2 / r * (Real.exp |t| * a) ≤ 1 / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hr]; linarith
  have bd : ∀ {M : Set Plane}, IsBody M → Metric.closedBall 0 r ⊆ M → ∀ d ∈ Metric.closedBall (0 : Plane) a, ∀ ρ, 0 ≤ ρ →
      ρ ≤ Real.exp |t| → relLoss M (ρ • d) ≤ 2 / r * (Real.exp |t| * a) := fun hM hbM d hd ρ h1 h2 =>
    (hM.relLoss_le hr hbM ((small d hd ρ h1 h2).trans har')).trans
      (mul_le_mul_of_nonneg_left (small d hd ρ h1 h2) (by positivity))
  have hB : ∀ᵐ d ∂μ, d ∈ Metric.closedBall (0 : Plane) a := ae_restrict_mem Metric.isClosed_closedBall.measurableSet
  have hF1 : ∀ᵐ d ∂μ, F d ∈ Icc (1 / 2 : ℝ) 1 := hB.mono fun d hd =>
    ⟨by have := bd hK hb d hd _ (Real.exp_pos (-t)).le et'; simp only [hF]; linarith,
      by have := hK.relLoss_nonneg (Real.exp (-t) • d); simp only [hF]; linarith⟩
  have hG1 : ∀ᵐ d ∂μ, G d ∈ Icc (1 / 2 : ℝ) 1 := hB.mono fun d hd =>
    ⟨by have := bd hL hb' d hd _ (Real.exp_pos t).le et; simp only [hG]; linarith,
      by have := hL.relLoss_nonneg (Real.exp t • d); simp only [hG]; linarith⟩
  have key : ∀ᵐ d ∂μ, |F d - G d| ≤ (Real.exp (4 * s + 2 * |t|) - 1) * (2 / r * (Real.exp |t| * a)) := hB.mono fun d hd => by
    have x1 := bd hK hb d hd _ (Real.exp_pos (-t)).le et'
    have x2 := bd hL hb' d hd _ (Real.exp_pos t).le et
    have y1 := hK.relLoss_le_of_subset hL h0 h h' (Real.exp t • d) (Real.exp_pos (-2 * t)).le
    have y2 := hL.relLoss_le_of_subset hK h0 h' h (Real.exp (-t) • d) (Real.exp_pos (2 * t)).le
    rw [smul_smul, ← Real.exp_add, show -2 * t + t = -t by ring] at y1
    rw [smul_smul, ← Real.exp_add, show 2 * t + -t = t by ring] at y2
    have at0 := abs_nonneg t
    have z1 : max 1 (Real.exp (-2 * t)) ≤ Real.exp (2 * |t|) :=
      max_le (Real.one_le_exp (by linarith)) (Real.exp_le_exp.2 (by linarith [neg_le_abs t]))
    have z2 : max 1 (Real.exp (2 * t)) ≤ Real.exp (2 * |t|) :=
      max_le (Real.one_le_exp (by linarith)) (Real.exp_le_exp.2 (by linarith [le_abs_self t]))
    have n1 := hK.relLoss_nonneg (Real.exp (-t) • d)
    have n2 := hL.relLoss_nonneg (Real.exp t • d)
    have w1 := y1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left z1 (Real.exp_pos _).le) n2)
    have w2 := y2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left z2 (Real.exp_pos _).le) n1)
    rw [← Real.exp_add] at w1 w2
    have e1 : 0 ≤ Real.exp (4 * s + 2 * |t|) - 1 := by linarith [Real.one_le_exp (show 0 ≤ 4 * s + 2 * |t| by positivity)]
    have v1 := mul_le_mul_of_nonneg_left x1 e1
    have v2 := mul_le_mul_of_nonneg_left x2 e1
    rw [abs_le]
    constructor <;> simp only [hF, hG] <;> linarith
  have main := sqrt_integral_mul_le mF mG hF1 hG1 key
  rw [hμu] at main
  have e1 : pairVol K (Real.exp (-t) * a) * pairVol L (Real.exp t * a) =
      ((volume K).toReal * (volume L).toReal) * ((∫ x, F x ∂μ) * ∫ x, G x ∂μ) := by
    rw [IsBody.pairVol_scale K (Real.exp_pos _), IsBody.pairVol_scale L (Real.exp_pos _)]
    simp only [hK.covR_eq, hL.covR_eq, integral_const_mul]
    have : Real.exp (-t) ^ 2 * Real.exp t ^ 2 = 1 := by rw [← mul_pow, ← Real.exp_add]; simp
    calc _ = (Real.exp (-t) ^ 2 * Real.exp t ^ 2) * (((volume K).toReal * (volume L).toReal) * ((∫ x, F x ∂μ) * ∫ x, G x ∂μ)) := by ring
      _ = _ := by rw [this, one_mul]
  have e2 : (∫ d in Metric.closedBall 0 a, √(covR K (Real.exp (-t) • d) * covR L (Real.exp t • d))) =
      √((volume K).toReal * (volume L).toReal) * ∫ x, √(F x * G x) ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun d => ?_)
    simp only [hK.covR_eq, hL.covR_eq]
    rw [← Real.sqrt_mul (by positivity)]
    congr 1; simp only [hF, hG]; ring
  rw [e1, e2, Real.sqrt_mul (by positivity), ← mul_add]
  exact mul_le_mul_of_nonneg_left main k'

end InverseConstants
