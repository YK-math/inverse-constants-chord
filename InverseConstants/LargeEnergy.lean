/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.SqMain
public import InverseConstants.NetIntegral
public import InverseConstants.HighUniform

/-!
# The lower end for thin bodies: the polygons with a large second variation of the area
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal Pointwise

namespace InverseConstants

variable {ι : Type} [Fintype ι] {u v : ι → Dir} {α c z ε : ι → ℝ} {e w y k : ℝ} {M : ℕ} {K : Set Plane} {T : Plane ≃L[ℝ] Plane}

lemma integrable_wQ_rayInt (hK : IsBody K) (hw : 0 < w) (he : 0 < e) (he1 : e < 1) : Integrable fun r => wQ w e r * rayInt e K (rayP r) := by
  obtain ⟨R, hR⟩ := hK.compact.isBounded.exists_norm_le
  have hR' : ∀ x ∈ K, ‖x‖ ≤ max R 1 := fun x hx => (hR x hx).trans (le_max_left _ _)
  have R0 : 0 < max R 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ((integrable_wQ hw he1).mul_const ((2 * max R 1) ^ e / e * (volume K).toReal)).mono'
    ((continuous_wQ hw).measurable.mul (hK.measurable_rayInt e)).aestronglyMeasurable (ae_of_all _ fun r => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg wQ_nonneg (hK.rayInt_pos he (rayP_ne_zero r)).le)]
  refine mul_le_mul_of_nonneg_left ((hK.rayInt_le he R0 hR' (rayP_ne_zero r)).trans ?_) wQ_nonneg
  have h1 : (2 * max R 1 / ‖rayP r‖) ^ e ≤ (2 * max R 1) ^ e :=
    Real.rpow_le_rpow (by positivity) (div_le_self (by positivity) (one_le_norm_rayP r)) he.le
  gcongr

/-- The chord integral as an integral over the directions. -/
lemma chordInt_eq_ray (hK : IsBody K) (he : 0 < e) (he1 : e < 1) :
    chordInt (1 + e) K = e * (1 + e) * ∫ r, wQ 1 e r * rayInt e K (rayP r) := by
  set S := ContinuousLinearEquiv.refl ℝ Plane with hS
  have im : S '' K = K := by simp [hS]
  have h := chordInt_image (β := 2 - e) (S := S) (A := K) (by linarith) hK.measurableSet (by rw [im]; exact hK)
  have dt : (S : Plane →L[ℝ] Plane).det = 1 := by
    rw [hS]
    change LinearMap.det ((ContinuousLinearMap.id ℝ Plane : Plane →L[ℝ] Plane) : Plane →ₗ[ℝ] Plane) = 1
    simp
  have fac : linFac (2 - e) S = (1 + e) * e / 2 := by rw [linFac, dt]; simp only [abs_one, one_pow, mul_one]; ring
  have ke : ∀ r, ‖S (rayP r)‖ ^ (-(2 - e)) * rayInt (2 - (2 - e)) K (rayP r) = wQ 1 e r * rayInt e K (rayP r) := fun r => by
    rw [show (2 : ℝ) - (2 - e) = e by ring, wQ, show S (rayP r) = rayP r from rfl, norm_rayP, one_pow]
  have I0 : 0 ≤ ∫ r, wQ 1 e r * rayInt e K (rayP r) := integral_nonneg fun r => mul_nonneg wQ_nonneg (hK.rayInt_pos he (rayP_ne_zero r)).le
  rw [im, linEn_eq_ray hK (by linarith) S, fac] at h
  simp only [ke] at h
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_wQ_rayInt hK one_pos he he1)
    (ae_of_all _ fun r => mul_nonneg wQ_nonneg (hK.rayInt_pos he (rayP_ne_zero r)).le), show (3 : ℝ) - (2 - e) = 1 + e by ring,
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul (by positivity)] at h
  have h0 : 0 ≤ chordInt (1 + e) K := (hK.chordInt_pos (q := 1 + e) ⟨by linarith, by linarith⟩).le
  rw [ENNReal.ofReal_eq_ofReal_iff h0 (by positivity)] at h
  rw [h]; ring

lemma wQ_anti (hy : 0 < y) (hy1 : y ≤ 1) (he1 : e < 1) (r : ℝ) : wQ 1 e r ≤ wQ y e r := by
  unfold wQ
  refine Real.rpow_le_rpow_of_nonpos (by positivity) (Real.sqrt_le_sqrt ?_) (by linarith)
  nlinarith

/-- The gain in terms of the second variation of the area. -/
theorem energy_curv [DecidableEq ι] (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (h4 : VolumeLogBrunnMinkowski 4)
    (he : 0 < e) (he1 : e ≤ 1 / 2) (q : Icc (1 : ℝ) 3) (hq : (q : ℝ) = 1 + e) (D : NetData α u c z k) (hM : 0 < M) (hMk : 4 * Real.pi ≤ k * M)
    (HS : IsImage T u v ε) (hy : 0 < y) (hy1 : y ≤ 1) (hT : ∀ r, ‖T (rayP r)‖ = √(r ^ 2 + y ^ 2)) :
    ((2 - e) * (k ^ 4 / 16 * gainConst k M * curv areaFun u c z) - e * (12 * lossConst k + 400000 / k ^ 2)) / (e * (1 + e)) -
        varConst k * e * (4 + curv areaFun u c z) * (momConst 1 * wA y e 1) ≤
      (2 + e) * curv (logChord (ExpLaw.single q).law) v (fun i => c i + ε i) z * (2 ^ e / e * 4 * (y ^ (-(1 - e)) * wI e)) := by
  have hP := D.poly
  have hK := hP.isBody
  have H : IsNet α u c := D.net
  have e1' : e < 1 := by linarith
  have c0 : 0 ≤ curv (logChord (ExpLaw.single q).law) v (fun i => c i + ε i) z := (logFunctional_logChord (ExpLaw.single q) hBM).curv_nonneg (HS.isPolygon hP) z
  have E0 : 0 ≤ curv areaFun u c z := (logFunctional_logChord (ExpLaw.single expOne) hBM).curv_nonneg hP z
  have V0 := D.varConst_nonneg
  have iy := integrable_wQ (w := y) hy e1'
  have i1 := integrable_wQ (w := 1) one_pos e1'
  have my : Measurable fun r => wQ y e r := (continuous_wQ hy).measurable
  have m1 : Measurable fun r => wQ 1 e r := (continuous_wQ one_pos).measurable
  have J0 : ∀ r, 0 < rayInt e (wulff u c) (rayP r) := fun r => hK.rayInt_pos he (rayP_ne_zero r)
  set G := (2 - e) * (k ^ 4 / 16 * gainConst k M * curv areaFun u c z) - e * (12 * lossConst k + 400000 / k ^ 2) with hG
  have ee : 0 < e * (1 + e) := by positivity
  obtain ⟨a, -, ha⟩ := D.exists_var_le hBM he e1'.le 0
  simp only [sub_zero] at ha
  have M0 := ray_curv hBM he e1' q hq hP H D.vel HS (W1 := fun r => wQ y e r - wQ 1 e r) (W2 := fun r => wQ 1 e r) (my.sub m1) m1
    (fun r => sub_nonneg.2 (wQ_anti hy hy1 e1' r)) (fun _ => wQ_nonneg) (fun r => by rw [hT, sub_add_cancel, wQ]) (g := fun _ => 0) (C := 0) le_rfl measurable_const
    (fun _ => le_rfl) (fun d => by simp) (fun d _ ρ => Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (edgeLen_nonneg i) (proj_nonneg _ _)) (sq_nonneg _))
    (G2 := G / (e * (1 + e))) (fun η hη => by
      have hsub : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsGT_le_nhdsNE 0
      filter_upwards [(D.eventually_chordInt hBM h4 hM hMk (q := 1 + e) (by linarith) (by linarith) (mul_pos ee hη)).filter_mono hsub] with t ht
      rw [show 3 - (1 + e) = 2 - e by ring, show 1 + e - 1 = e by ring, ← hG, chordInt_eq_ray hK he e1', chordInt_eq_ray (H.congr _).isBody he e1',
        chordInt_eq_ray (H.congr _).isBody he e1'] at ht
      have := div_le_div_of_nonneg_right ht ee.le
      calc _ = (G - e * (1 + e) * η) / (e * (1 + e)) := by field_simp
        _ ≤ _ := this
        _ = _ := by field_simp) a
  simp only [mul_zero, integral_zero, zero_add] at M0
  have hW : ∀ r, ‖T (rayP r)‖ ^ (-(2 - e)) = wQ y e r := fun r => by rw [hT, wQ]
  simp only [hW] at M0
  set B := varConst k * e * (4 + curv areaFun u c z) with hB
  have B0 : 0 ≤ B := by positivity
  have iB : ∀ W : ℝ → ℝ, Integrable W → Measurable W → (∀ r, 0 ≤ W r) → Integrable fun r => W r * (B * min 1 |r|) := fun W iW mW W0 => by
    refine (iW.mul_const B).mono' (mW.mul (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun r => ?_)
    have h0 : 0 ≤ min 1 |r| := le_min zero_le_one (abs_nonneg _)
    rw [Real.norm_of_nonneg (mul_nonneg (W0 r) (mul_nonneg B0 h0))]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right B0 (min_le_left _ _)) (W0 r)
  have iy1 : Integrable fun r => wQ y e r - wQ 1 e r := iy.sub i1
  have my1 : Measurable fun r => wQ y e r - wQ 1 e r := my.sub m1
  have W0 : ∀ r, 0 ≤ wQ y e r - wQ 1 e r := fun r => sub_nonneg.2 (wQ_anti hy hy1 e1' r)
  have V1 : ∫ r, (wQ y e r - wQ 1 e r) * ((rayD e α u c z (rayP r) - a * rayInt e (wulff u c) (rayP r)) ^ 2 / rayInt e (wulff u c) (rayP r)) ≤
      ∫ r, (wQ y e r - wQ 1 e r) * (B * min 1 |r|) :=
    integral_mono_of_nonneg (ae_of_all _ fun r => mul_nonneg (W0 r) (div_nonneg (sq_nonneg _) (J0 r).le)) (iB _ iy1 my1 W0)
      (ae_of_all _ fun r => mul_le_mul_of_nonneg_left (ha r) (W0 r))
  have V2 : ∫ r, wQ 1 e r * (a ^ 2 * rayInt e (wulff u c) (rayP r) - 2 * a * rayD e α u c z (rayP r)) ≤ ∫ r, wQ 1 e r * (B * min 1 |r|) := by
    by_cases hi : Integrable fun r => wQ 1 e r * (a ^ 2 * rayInt e (wulff u c) (rayP r) - 2 * a * rayD e α u c z (rayP r))
    · refine integral_mono hi (iB _ i1 m1 fun _ => wQ_nonneg) fun r => mul_le_mul_of_nonneg_left (le_trans ?_ (ha r)) wQ_nonneg
      rw [le_div_iff₀ (J0 r)]
      nlinarith [sq_nonneg (rayD e α u c z (rayP r))]
    · rw [integral_undef hi]
      exact integral_nonneg fun r => mul_nonneg wQ_nonneg (mul_nonneg B0 (le_min zero_le_one (abs_nonneg _)))
  have V3 : (∫ r, (wQ y e r - wQ 1 e r) * (B * min 1 |r|)) + ∫ r, wQ 1 e r * (B * min 1 |r|) ≤ B * (momConst 1 * wA y e 1) := by
    rw [← integral_add (iB _ iy1 my1 W0) (iB _ i1 m1 fun _ => wQ_nonneg)]
    have m := integral_moment_le (r₀ := 0) hy hy1 he he1 one_pos le_rfl
    simp only [sub_zero] at m
    calc _ = B * ∫ r, wQ y e r * min 1 |r| := by
          rw [← MeasureTheory.integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun r => ?_)
          simp only; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left m B0
  have J1 : ∀ r, rayInt e (wulff u c) (rayP r) ≤ 2 ^ e / e * 4 := fun r => by
    refine (hK.rayInt_le he one_pos D.le (rayP_ne_zero r)).trans ?_
    have h1 : (2 * 1 / ‖rayP r‖) ^ e ≤ 2 ^ e := by
      refine Real.rpow_le_rpow (by positivity) ?_ he.le
      rw [mul_one]; exact div_le_self zero_le_two (one_le_norm_rayP r)
    have h2 := D.volume_le
    gcongr
  have V4 : ∫ r, wQ y e r * rayInt e (wulff u c) (rayP r) ≤ 2 ^ e / e * 4 * (y ^ (-(1 - e)) * wI e) := by
    calc _ ≤ ∫ r, wQ y e r * (2 ^ e / e * 4) := integral_mono (integrable_wQ_rayInt hK hy he e1') (iy.mul_const _) fun r => mul_le_mul_of_nonneg_left (J1 r) wQ_nonneg
      _ = _ := by rw [MeasureTheory.integral_mul_const, integral_wQ hy]; ring
  have V5 := mul_le_mul_of_nonneg_left V4 (mul_nonneg (by linarith : 0 ≤ 2 + e) c0)
  linarith

end InverseConstants
