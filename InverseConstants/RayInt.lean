/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.RaySlice
public import InverseConstants.PrekopaLeindler
public import InverseConstants.SquareHom
public import InverseConstants.SmallScaleDeficit
public import InverseConstants.LinearImage

/-!
# The integral along a ray

The integral of the areas of the intersections with the translates along a ray, against the density `s ^ (e - 1)`. The
Prékopa–Leindler inequality in the logarithmic length of the translation carries the loss of the areas to these integrals. The double
integral of a power of a norm is a mixture of the integrals along the rays.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal Pointwise

namespace InverseConstants

variable {ι : Type} [Fintype ι] {u : ι → Dir} {α c c' z : ι → ℝ} {i : ι} {d w : Plane} {K L A : Set Plane} {t r e R β : ℝ}

/-- The density of the integral along the ray of `w` in the logarithmic length. -/
noncomputable def rayDens (e : ℝ) (K : Set Plane) (w : Plane) (x : ℝ) : ℝ := Real.exp (e * x) * covR K (Real.exp x • w)

/-- The integral along the ray of `w`. -/
noncomputable def rayInt (e : ℝ) (K : Set Plane) (w : Plane) : ℝ := ∫ x, rayDens e K w x

lemma rayDens_nonneg (e : ℝ) (K : Set Plane) (w : Plane) (x : ℝ) : 0 ≤ rayDens e K w x :=
  mul_nonneg (Real.exp_pos _).le (covR_nonneg _ _)

lemma IsBody.measurable_rayDens (hK : IsBody K) (e : ℝ) (w : Plane) : Measurable (rayDens e K w) :=
  Measurable.mul (by fun_prop) (hK.measurable_covR.comp (by fun_prop))

/-- The intersection is empty for long translations. -/
lemma IsBody.covR_eq_zero (hK : IsBody K) (hR : ∀ x ∈ K, ‖x‖ ≤ R) (hd : 2 * R < ‖d‖) : covR K d = 0 := by
  have : sliceBody K d = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_
    have h1 := hR _ hx.1; have h2 := hR _ hx.2
    have h3 : d = (x + (1 / 2 : ℝ) • d) - (x - (1 / 2 : ℝ) • d) := by module
    have := norm_sub_le (x + (1 / 2 : ℝ) • d) (x - (1 / 2 : ℝ) • d)
    rw [← h3] at this; linarith
  rw [← hK.volume_sliceBody, this]; simp

lemma IsBody.rayDens_le (hK : IsBody K) (hR0 : 0 < R) (hR : ∀ x ∈ K, ‖x‖ ≤ R) (hw : w ≠ 0) (x : ℝ) :
    rayDens e K w x ≤ (Iic (Real.log (2 * R / ‖w‖))).indicator (fun x => Real.exp (e * x) * (volume K).toReal) x := by
  have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
  by_cases h : x ∈ Iic (Real.log (2 * R / ‖w‖))
  · rw [indicator_of_mem h]
    exact mul_le_mul_of_nonneg_left (hK.covR_le _) (Real.exp_pos _).le
  · rw [indicator_of_notMem h, rayDens, hK.covR_eq_zero hR, mul_zero]
    rw [mem_Iic, not_le, Real.log_lt_iff_lt_exp (by positivity), div_lt_iff₀ hw'] at h
    rwa [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]

lemma integrable_exp_indicator (he : 0 < e) (a V : ℝ) : Integrable ((Iic a).indicator fun x => Real.exp (e * x) * V) :=
  IntegrableOn.integrable_indicator (Integrable.mul_const (integrableOn_exp_mul_Iic he a) V) measurableSet_Iic

lemma IsBody.integrable_rayDens (hK : IsBody K) (he : 0 < e) (hw : w ≠ 0) : Integrable (rayDens e K w) := by
  obtain ⟨R, hR0, hR⟩ := hK.exists_norm_le
  refine (integrable_exp_indicator he (Real.log (2 * R / ‖w‖)) (volume K).toReal).mono' (hK.measurable_rayDens e w).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (rayDens_nonneg _ _ _ _)]
  exact hK.rayDens_le hR0 hR hw x

lemma IsBody.bddAbove_rayDens (hK : IsBody K) (he : 0 < e) (hw : w ≠ 0) : BddAbove (range (rayDens e K w)) := by
  obtain ⟨R, hR0, hR⟩ := hK.exists_norm_le
  refine ⟨Real.exp (e * Real.log (2 * R / ‖w‖)) * (volume K).toReal, ?_⟩
  rintro _ ⟨x, rfl⟩
  refine (hK.rayDens_le hR0 hR hw x).trans ?_
  have : 0 ≤ (volume K).toReal := ENNReal.toReal_nonneg
  by_cases h : x ∈ Iic (Real.log (2 * R / ‖w‖))
  · rw [indicator_of_mem h]
    have h : x ≤ Real.log (2 * R / ‖w‖) := h
    gcongr
  · rw [indicator_of_notMem h]; positivity

lemma rayInt_nonneg (e : ℝ) (K : Set Plane) (w : Plane) : 0 ≤ rayInt e K w := integral_nonneg fun x => rayDens_nonneg _ _ _ x

lemma integral_exp_indicator (he : 0 < e) {a : ℝ} (ha : 0 < a) (V : ℝ) :
    ∫ x, (Iic (Real.log a)).indicator (fun x => Real.exp (e * x) * V) x = a ^ e / e * V := by
  rw [integral_indicator measurableSet_Iic, integral_mul_const, integral_exp_mul_Iic he]
  congr 2
  rw [Real.rpow_def_of_pos ha, mul_comm]

/-- The upper bound of the integral along a ray. -/
lemma IsBody.rayInt_le (hK : IsBody K) (he : 0 < e) (hR0 : 0 < R) (hR : ∀ x ∈ K, ‖x‖ ≤ R) (hw : w ≠ 0) :
    rayInt e K w ≤ (2 * R / ‖w‖) ^ e / e * (volume K).toReal := by
  have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
  rw [← integral_exp_indicator he (by positivity)]
  exact integral_mono (hK.integrable_rayDens he hw) (integrable_exp_indicator he _ _) fun x => hK.rayDens_le hR0 hR hw x

lemma IsBody.covR_ge (hK : IsBody K) (hr : 0 < r) (hb : Metric.closedBall 0 r ⊆ K) (hd : ‖d‖ ≤ r) : Real.pi * (r / 2) ^ 2 ≤ covR K d := by
  rw [← hK.volume_sliceBody]
  have h : Metric.closedBall 0 (r / 2) ⊆ sliceBody K d := fun x hx => by
    rw [mem_closedBall_zero_iff] at hx
    have h2 : ‖(1 / 2 : ℝ) • d‖ ≤ r / 2 := by rw [norm_smul]; norm_num; linarith
    exact ⟨hb (mem_closedBall_zero_iff.2 ((norm_add_le _ _).trans (by linarith))),
      hb (mem_closedBall_zero_iff.2 ((norm_sub_le _ _).trans (by linarith)))⟩
  have h1 := ENNReal.toReal_mono (hK.isBody_sliceBody hr hb hd).volume_ne_top (measure_mono h)
  refine le_trans (le_of_eq ?_) h1
  rw [EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)]
  rw [ENNReal.toReal_ofReal Real.pi_pos.le, mul_comm]

/-- The lower bound of the integral along a ray. -/
lemma IsBody.rayInt_ge (hK : IsBody K) (he : 0 < e) (hr : 0 < r) (hb : Metric.closedBall 0 r ⊆ K) (hw : w ≠ 0) :
    (r / ‖w‖) ^ e / e * (Real.pi * (r / 2) ^ 2) ≤ rayInt e K w := by
  have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
  rw [← integral_exp_indicator he (by positivity)]
  refine integral_mono (integrable_exp_indicator he _ _) (hK.integrable_rayDens he hw) fun x => ?_
  by_cases h : x ∈ Iic (Real.log (r / ‖w‖))
  · rw [indicator_of_mem h]
    rw [mem_Iic, Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hw'] at h
    exact mul_le_mul_of_nonneg_left (hK.covR_ge hr hb (by rwa [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le])) (Real.exp_pos _).le
  · rw [indicator_of_notMem h]; exact rayDens_nonneg _ _ _ _

lemma IsBody.rayInt_pos (hK : IsBody K) (he : 0 < e) (hw : w ≠ 0) : 0 < rayInt e K w := by
  obtain ⟨r, hr, hb⟩ := hK.exists_ball
  have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
  exact lt_of_lt_of_le (by positivity) (hK.rayInt_ge he hr hb hw)

lemma IsBody.lintegral_rayDens (hK : IsBody K) (he : 0 < e) (hw : w ≠ 0) :
    ∫⁻ x, ENNReal.ofReal (rayDens e K w x) = ENNReal.ofReal (rayInt e K w) :=
  (ofReal_integral_eq_lintegral_ofReal (hK.integrable_rayDens he hw) (ae_of_all _ (rayDens_nonneg _ _ _))).symm

/-- **The loss of the integrals along a ray.** -/
theorem IsNet.rayInt_mul_le (hBM : LogBrunnMinkowski 1) (H : IsNet α u c) (z : ι → ℝ) {t C : ℝ} (he : 0 < e) (hw : w ≠ 0)
    (ht : t ^ 2 * C ≤ 4) {g : Plane → ℝ} (gm : Measurable g) (g0 : ∀ d, 0 ≤ g d) (gC : ∀ d, g d ≤ C * covR (wulff u c) d)
    (hG : ∀ d, CutOpen u c d → ∀ ρ : ℝ, g d ≤ ∑ i, edgeLen α u (cutC u c d) i * proj (u i) d * (z i - ρ) ^ 2) :
    √(rayInt e (wulff u (lineC c z t)) w * rayInt e (wulff u (lineC c z (-t))) w) ≤
      rayInt e (wulff u c) w - t ^ 2 / 2 * (1 - t ^ 2 * C / 8) * ∫ x, Real.exp (e * x) * g (Real.exp x • w) := by
  have hP := H.isBody
  have h1 := (H.congr (lineC c z t)).isBody
  have h2 := (H.congr (lineC c z (-t))).isBody
  set K := wulff u c with hK
  have iK := hP.integrable_rayDens he hw
  have mg : Measurable fun x : ℝ => Real.exp (e * x) * g (Real.exp x • w) := Measurable.mul (by fun_prop) (gm.comp (by fun_prop))
  have ig : Integrable fun x : ℝ => Real.exp (e * x) * g (Real.exp x • w) := by
    refine (iK.const_mul C).mono' mg.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (g0 _)), rayDens]
    nlinarith [mul_le_mul_of_nonneg_left (gC (Real.exp x • w)) (Real.exp_pos (e * x)).le]
  set h : ℝ → ℝ := fun x => rayDens e K w x - t ^ 2 / 2 * (1 - t ^ 2 * C / 8) * (Real.exp (e * x) * g (Real.exp x • w)) with hh
  have key : ∀ d, 0 ≤ covR K d - t ^ 2 / 2 * (1 - t ^ 2 * C / 8) * g d ∧
      (covR K d - t ^ 2 * g d / 4) ^ 2 / covR K d ≤ covR K d - t ^ 2 / 2 * (1 - t ^ 2 * C / 8) * g d := fun d => by
    have V0 := covR_nonneg K d
    have a1 := gC d
    have a0 := g0 d
    rcases V0.eq_or_lt with hV | hV
    · have : g d = 0 := le_antisymm (by rw [← hV] at a1; linarith) a0
      rw [← hV, this]; simp
    have a2 : (covR K d - t ^ 2 * g d / 4) ^ 2 / covR K d ≤ covR K d - t ^ 2 / 2 * (1 - t ^ 2 * C / 8) * g d := by
      rw [div_le_iff₀ hV]
      have : (t ^ 2 * g d) * (t ^ 2 * g d) ≤ (t ^ 2 * g d) * (t ^ 2 * (C * covR K d)) := by gcongr
      nlinarith
    exact ⟨le_trans (by positivity) a2, a2⟩
  have hn : ∀ x, 0 ≤ h x := fun x => by
    have := mul_nonneg (Real.exp_pos (e * x)).le (key (Real.exp x • w)).1
    simp only [hh, rayDens]; linarith
  have ih : Integrable h := iK.sub (ig.const_mul _)
  have pl := prekopaLeindler (h1.measurable_rayDens e w) (h2.measurable_rayDens e w)
    ((hP.measurable_rayDens e w).sub (mg.const_mul (t ^ 2 / 2 * (1 - t ^ 2 * C / 8)))) (rayDens_nonneg _ _ _) (rayDens_nonneg _ _ _) hn
    (h1.bddAbove_rayDens he hw) (h2.bddAbove_rayDens he hw) fun x y => by
      set m := (x + y) / 2 with hm
      set ρ := (x - y) / 2 with hρ
      have e1 : Real.exp x • w = Real.exp ρ • (Real.exp m • w) := by rw [smul_smul, ← Real.exp_add]; congr 2; rw [hm, hρ]; ring
      have e2 : Real.exp y • w = Real.exp (-ρ) • (Real.exp m • w) := by rw [smul_smul, ← Real.exp_add]; congr 2; rw [hm, hρ]; ring
      have e3 : Real.exp (e * x) * Real.exp (e * y) = Real.exp (e * m) ^ 2 := by
        rw [← Real.exp_add, ← Real.exp_natCast_mul]; congr 1; rw [hm]; push_cast; ring
      set D := Real.exp m • w
      have a1 := gC D
      have a0 := g0 D
      have V0 := covR_nonneg K D
      have b := H.sqrt_covR_le hBM t ρ D (z := z) (g := g D) (by nlinarith [mul_le_mul_of_nonneg_left a1 (sq_nonneg t)]) (fun ho => by
        by_cases t0 : t = 0
        · rw [t0]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
          exact Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (edgeLen_nonneg _) (proj_nonneg _ _)) (sq_nonneg _)
        have := mul_le_mul_of_nonneg_left (hG D ho (ρ / t)) (sq_nonneg t)
        refine this.trans (le_of_eq ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        field_simp)
      have b2 : 0 ≤ (covR K D - t ^ 2 * g D / 4) ^ 2 / covR K D := by positivity
      have b3 := pow_le_pow_left₀ b2 (key D).2 2
      simp only [rayDens]
      rw [e1, e2]
      calc _ = (Real.exp (e * x) * Real.exp (e * y)) * (covR (wulff u (lineC c z t)) (Real.exp ρ • D) *
            covR (wulff u (lineC c z (-t))) (Real.exp (-ρ) • D)) := by ring
        _ ≤ Real.exp (e * m) ^ 2 * (covR K D - t ^ 2 / 2 * (1 - t ^ 2 * C / 8) * g D) ^ 2 := by
            rw [e3]; exact mul_le_mul_of_nonneg_left (b.trans b3) (by positivity)
        _ = _ := by simp only [Pi.sub_apply, rayDens]; ring
  rw [h1.lintegral_rayDens he hw, h2.lintegral_rayDens he hw] at pl
  have eh : ∫⁻ x, ENNReal.ofReal (((rayDens e K w) - (fun x => t ^ 2 / 2 * (1 - t ^ 2 * C / 8) * (Real.exp (e * x) * g (Real.exp x • w))) :
      ℝ → ℝ) x) = ENNReal.ofReal (∫ x, h x) := (ofReal_integral_eq_lintegral_ofReal ih (ae_of_all _ hn)).symm
  have I0 : 0 ≤ ∫ x, h x := integral_nonneg hn
  rw [eh, ← ENNReal.ofReal_mul (rayInt_nonneg _ _ _), ← ENNReal.ofReal_pow I0, ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at pl
  have ev : ∫ x, h x = rayInt e K w - t ^ 2 / 2 * (1 - t ^ 2 * C / 8) * ∫ x, Real.exp (e * x) * g (Real.exp x • w) := by
    rw [hh, integral_sub iK (ig.const_mul _), integral_const_mul]; rfl
  rw [← ev]
  exact Real.sqrt_le_iff.2 ⟨I0, pl⟩

end InverseConstants
