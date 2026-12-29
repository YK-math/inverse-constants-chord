/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module


public import InverseConstants.RayTrunc

/-!
# The second variation for a normalized polygon

The inequality along the rays, with the variance estimated. The velocities may be shifted by a constant.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal Pointwise

namespace InverseConstants

variable {ι : Type} [Fintype ι] {u v : ι → Dir} {α c z ε : ι → ℝ} {e w y k ρ : ℝ} {d : Plane} {T : Plane ≃L[ℝ] Plane}

lemma rayD_sub_const (H : IsNet α u c) (hz : ∀ i, |z i| ≤ 2) (hz' : ∀ i, |z i - ρ| ≤ 2) (he : 0 < e) (hw : d ≠ 0) :
    rayD e α u c (fun i => z i - ρ) d = rayD e α u c z d - (2 + e) * ρ * rayInt e (wulff u c) d := by
  have h1 := (H.hasDerivAt_rayInt hz he hw).2
  have h2 := (H.hasDerivAt_rayInt (z := fun i => z i - ρ) hz' he hw).2
  have e1 : (fun t => rayInt e (wulff u (lineC c (fun i => z i - ρ) t)) d) =
      fun t => Real.exp ((2 + e) * (-(ρ * t))) * rayInt e (wulff u (lineC c z t)) d := by
    funext t
    rw [← (H.congr (lineC c z t)).isBody.rayInt_smul, smul_wulff]
    congr 2; funext i; simp only [lineC]; ring
  rw [e1] at h2
  have h3 : HasDerivAt (fun t : ℝ => Real.exp ((2 + e) * (-(ρ * t)))) (Real.exp ((2 + e) * (-(ρ * 0))) * ((2 + e) * (-(ρ * 1)))) 0 :=
    ((((hasDerivAt_id (0 : ℝ)).const_mul ρ).neg).const_mul (2 + e)).exp
  have h4 := h2.unique (h3.mul h1)
  have c0 : lineC c z 0 = c := by funext i; simp [lineC]
  rw [h4, c0]; simp; ring

/-- The inequality along the rays for a normalized polygon. -/
theorem NetData.ray_curv_net [DecidableEq ι] (D : NetData α u c z k) (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q)
    (he : 0 < e) (he1 : e ≤ 1 / 2) (q : Icc (1 : ℝ) 3) (hq : (q : ℝ) = 1 + e) (hz' : ∀ i, |z i - ρ| ≤ 2)
    (HS : IsImage T u v ε) (hy : 0 < y) (hy1 : y ≤ 1) (hT : ∀ r, ‖T (rayP r)‖ = √(r ^ 2 + y ^ 2)) {W1 W2 : ℝ → ℝ} (m1 : Measurable W1)
    (m2 : Measurable W2) (h1 : ∀ r, 0 ≤ W1 r) (h2 : ∀ r, 0 ≤ W2 r) (hW : ∀ r, W1 r + W2 r = wQ y e r)
    {g : Plane → ℝ} {C : ℝ} (hC : 0 ≤ C) (gm : Measurable g) (g0 : ∀ d, 0 ≤ g d) (gC : ∀ d, g d ≤ C * covR (wulff u c) d)
    (hG : ∀ d, CutOpen u c d → ∀ r : ℝ, g d ≤ ∑ i, edgeLen α u (cutC u c d) i * proj (u i) d * (z i - r) ^ 2) {G2 : ℝ}
    (hG2 : ∀ η > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ), G2 - η ≤ (2 * (∫ r, W2 r * rayInt e (wulff u c) (rayP r)) -
      (∫ r, W2 r * rayInt e (wulff u (lineC c (fun i => z i - ρ) t)) (rayP r)) -
      ∫ r, W2 r * rayInt e (wulff u (lineC c (fun i => z i - ρ) (-t))) (rayP r)) / t ^ 2) :
    (∫ r, W1 r * ∫ x, Real.exp (e * x) * g (Real.exp x • rayP r)) + G2 -
        varConst k * e * (4 + curv areaFun u c z) * (momConst 1 * wA y e 1) ≤
      (2 + e) * curv (logChord (ExpLaw.single q).law) v (fun i => c i + ε i) z *
        (2 ^ e / e * (volume (wulff u c)).toReal * (y ^ (-(1 - e)) * wI e)) := by
  have hP := D.poly
  have hK := hP.isBody
  have H : IsNet α u c := D.net
  have e1' : e < 1 := by linarith
  have L := logFunctional_logChord (ExpLaw.single q) hBM
  have c0 : 0 ≤ curv (logChord (ExpLaw.single q).law) v (fun i => c i + ε i) z := L.curv_nonneg (HS.isPolygon hP) z
  have E0 : 0 ≤ curv areaFun u c z := (logFunctional_logChord (ExpLaw.single expOne) hBM).curv_nonneg hP z
  have V0 := D.varConst_nonneg
  have iy := integrable_wQ (w := y) hy e1'
  have J0 : ∀ r, 0 < rayInt e (wulff u c) (rayP r) := fun r => hK.rayInt_pos he (rayP_ne_zero r)
  obtain ⟨a', -, ha'⟩ := D.exists_var_le hBM he e1'.le 0
  simp only [sub_zero] at ha'
  set a := a' - (2 + e) * ρ with ha0
  have ha : ∀ r, (rayD e α u c (fun i => z i - ρ) (rayP r) - a * rayInt e (wulff u c) (rayP r)) ^ 2 / rayInt e (wulff u c) (rayP r) ≤
      varConst k * e * (4 + curv areaFun u c z) * min 1 |r| := fun r => by
    rw [rayD_sub_const H D.vel hz' he (rayP_ne_zero r), ha0]
    convert ha' r using 3
    ring
  have M0 := ray_curv hBM he e1' q hq hP H (z := fun i => z i - ρ) hz' HS m1 m2 h1 h2 (fun r => by rw [hT, hW, wQ]) hC gm g0 gC
    (fun d hd r => by
      refine (hG d hd (ρ + r)).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
      rw [sub_sub]) hG2 a
  rw [L.curv_sub_const (HS.isPolygon hP)] at M0
  have hW' : ∀ r, ‖T (rayP r)‖ ^ (-(2 - e)) = wQ y e r := fun r => by rw [hT, wQ]
  simp only [hW'] at M0
  set B := varConst k * e * (4 + curv areaFun u c z) with hB
  set X : ℝ → ℝ := fun r => rayD e α u c (fun i => z i - ρ) (rayP r) with hX
  set J : ℝ → ℝ := fun r => rayInt e (wulff u c) (rayP r) with hJ
  have B0 : 0 ≤ B := by positivity
  have iW : ∀ W : ℝ → ℝ, Measurable W → (∀ r, 0 ≤ W r) → (∀ r, W r ≤ wQ y e r) → Integrable W := fun W mW W0 Wl =>
    iy.mono' mW.aestronglyMeasurable (ae_of_all _ fun r => by rw [Real.norm_of_nonneg (W0 r)]; exact Wl r)
  have I1 := iW W1 m1 h1 fun r => by rw [← hW]; linarith [h2 r]
  have I2 := iW W2 m2 h2 fun r => by rw [← hW]; linarith [h1 r]
  have iB : ∀ W : ℝ → ℝ, Integrable W → Measurable W → (∀ r, 0 ≤ W r) → Integrable fun r => W r * (B * min 1 |r|) := fun W iW mW W0 => by
    refine (iW.mul_const B).mono' (mW.mul (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun r => ?_)
    have h0 : 0 ≤ min 1 |r| := le_min zero_le_one (abs_nonneg _)
    rw [Real.norm_of_nonneg (mul_nonneg (W0 r) (mul_nonneg B0 h0))]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right B0 (min_le_left _ _)) (W0 r)
  have V1 : ∫ r, W1 r * ((X r - a * J r) ^ 2 / J r) ≤ ∫ r, W1 r * (B * min 1 |r|) :=
    integral_mono_of_nonneg (ae_of_all _ fun r => mul_nonneg (h1 r) (div_nonneg (sq_nonneg _) (J0 r).le)) (iB _ I1 m1 h1)
      (ae_of_all _ fun r => mul_le_mul_of_nonneg_left (ha r) (h1 r))
  have V2 : ∫ r, W2 r * (a ^ 2 * J r - 2 * a * X r) ≤ ∫ r, W2 r * (B * min 1 |r|) := by
    by_cases hi : Integrable fun r => W2 r * (a ^ 2 * J r - 2 * a * X r)
    · refine integral_mono hi (iB _ I2 m2 h2) fun r => mul_le_mul_of_nonneg_left (le_trans ?_ (ha r)) (h2 r)
      rw [le_div_iff₀ (J0 r)]
      nlinarith [sq_nonneg (X r)]
    · rw [integral_undef hi]
      exact integral_nonneg fun r => mul_nonneg (h2 r) (mul_nonneg B0 (le_min zero_le_one (abs_nonneg _)))
  have V3 : (∫ r, W1 r * (B * min 1 |r|)) + ∫ r, W2 r * (B * min 1 |r|) ≤ B * (momConst 1 * wA y e 1) := by
    rw [← integral_add (iB _ I1 m1 h1) (iB _ I2 m2 h2)]
    have m := integral_moment_le (r₀ := 0) hy hy1 he he1 one_pos le_rfl
    simp only [sub_zero] at m
    calc _ = B * ∫ r, wQ y e r * min 1 |r| := by
          rw [← MeasureTheory.integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun r => ?_)
          simp only [← hW]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left m B0
  have J1 : ∀ r, rayInt e (wulff u c) (rayP r) ≤ 2 ^ e / e * (volume (wulff u c)).toReal := fun r => by
    refine (hK.rayInt_le he one_pos D.le (rayP_ne_zero r)).trans ?_
    have h1 : (2 * 1 / ‖rayP r‖) ^ e ≤ 2 ^ e := by
      refine Real.rpow_le_rpow (by positivity) ?_ he.le
      rw [mul_one]; exact div_le_self zero_le_two (one_le_norm_rayP r)
    gcongr
  have V4 : ∫ r, wQ y e r * rayInt e (wulff u c) (rayP r) ≤ 2 ^ e / e * (volume (wulff u c)).toReal * (y ^ (-(1 - e)) * wI e) := by
    calc _ ≤ ∫ r, wQ y e r * (2 ^ e / e * (volume (wulff u c)).toReal) :=
          integral_mono (integrable_wQ_rayInt hK hy he e1') (iy.mul_const _) fun r => mul_le_mul_of_nonneg_left (J1 r) wQ_nonneg
      _ = _ := by rw [MeasureTheory.integral_mul_const, integral_wQ hy]; ring
  have V5 := mul_le_mul_of_nonneg_left V4 (mul_nonneg (by linarith : 0 ≤ 2 + e) c0)
  linarith

/-- The inequality with a gain on a set of directions. -/
theorem NetData.gain_curv [DecidableEq ι] (D : NetData α u c z k) (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q)
    (he : 0 < e) (he1 : e ≤ 1 / 2) (q : Icc (1 : ℝ) 3) (hq : (q : ℝ) = 1 + e) (hz' : ∀ i, |z i - ρ| ≤ 2)
    (HS : IsImage T u v ε) (hy : 0 < y) (hy1 : y ≤ 1) (hT : ∀ r, ‖T (rayP r)‖ = √(r ^ 2 + y ^ 2)) {s σ Q : ℝ} {I : Set ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hI : MeasurableSet I) (hσ : σ = 1 ∨ σ = -1) (hN : ∀ r ∈ I, 4 * s * ‖rayP r‖ ≤ k)
    (h : ∀ r ∈ I, ∀ x, 0 < x → x ≤ s → ∀ η > 0, ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      Q - η ≤ (covDefect u c (fun i => z i - ρ) (x • rayP r) t + covDefect u c (fun i => z i - ρ) (x • rayP (σ * r)) t) / 2) :
    (s ^ e / e * Q - hiConst k s) * (∫ r in I, wQ y e r) - varConst k * e * (4 + curv areaFun u c z) * (momConst 1 * wA y e 1) ≤
      (2 + e) * curv (logChord (ExpLaw.single q).law) v (fun i => c i + ε i) z *
        (2 ^ e / e * (volume (wulff u c)).toReal * (y ^ (-(1 - e)) * wI e)) := by
  have m := measurable_seenW (e := e) (σ := σ) hy hI
  have M := D.ray_curv_net hBM he he1 q hq hz' HS hy hy1 hT (W1 := fun r => wQ y e r - seenW y e σ I r) (W2 := seenW y e σ I)
    ((continuous_wQ hy).measurable.sub m) m (fun r => sub_nonneg.2 (seenW_le r)) seenW_nonneg (fun r => sub_add_cancel _ _) (g := fun _ => 0) (C := 0)
    le_rfl measurable_const (fun _ => le_rfl) (fun d => by simp)
    (fun d _ r => Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (edgeLen_nonneg i) (proj_nonneg _ _)) (sq_nonneg _))
    (G2 := (s ^ e / e * Q - hiConst k s) * (∫ r in I, wQ y e r))
    (fun η hη => (D.eventually_seenW (hBM 1 ⟨le_rfl, by norm_num⟩) hz' he (by linarith) hs hs1 hy hI hσ hN h hη).filter_mono (nhdsGT_le_nhdsNE 0))
  simpa using M

end InverseConstants
