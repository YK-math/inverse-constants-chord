/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.SliceDist

/-!
# The gain of area on the slices

The lower bound for the area applied to the intersections of the bodies with their translates.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal Pointwise

namespace InverseConstants

variable {K L P : Set Plane} {ι : Type} [Fintype ι] {u : ι → Dir} {c z : ι → ℝ} {a k r t ε τ s q κ : ℝ}

/-- The midpoint estimate for the area with the best constant. -/
lemma volume_mul_le_exp (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (hκ : 0 ≤ κ) (hκ1 : κ < 1) (h : Admissible κ K L) :
    (volume K).toReal * (volume L).toReal ≤ (volume (wulff id (interp (logSupp K) (logSupp L) (1 / 2)))).toReal ^ 2 *
      Real.exp (-(bestConst (ExpLaw.single expOne) κ * logDist K L ^ 2 / 2)) := by
  obtain ⟨hK, hL, -, -, -⟩ := id h
  have hM : IsBody (wulff id (interp (logSupp K) (logSupp L) (1 / 2))) :=
    isBody_wulff_id (continuous_interp hK.continuous_logSupp hL.continuous_logSupp _)
  have := bestConst_mul_le hBM (ExpLaw.single expOne) hκ hκ1 h
  change _ ≤ 8 * (areaFun _ - (areaFun K + areaFun L) / 2) at this
  have hp := Real.pi_pos
  have vK := hK.volume_toReal_pos
  have vL := hL.volume_toReal_pos
  have vM := hM.volume_toReal_pos
  rw [areaFun_eq hM, areaFun_eq hK, areaFun_eq hL, Real.log_mul hp.ne' vM.ne', Real.log_mul hp.ne' vK.ne',
    Real.log_mul hp.ne' vL.ne'] at this
  rw [← Real.exp_log vK, ← Real.exp_log vL, ← Real.exp_log vM, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  push_cast; linarith

namespace PolygonData

variable (H : PolygonData u c z k)

include H

omit [Fintype ι] in
lemma le_exp (i : ι) : k ≤ Real.exp (c i) := by
  obtain ⟨y, hy, h⟩ := exists_proj_add (u i) 0 H.k_pos.le
  rw [zero_add, proj_zero, zero_add] at h
  rw [← h]; exact H.ball (by rw [mem_closedBall_zero_iff, hy]) i

lemma mem_sliceBody {d x : Plane} (hd : ‖d‖ ≤ k / 2)
    (hx : ∀ θ, proj θ x ^ 2 ≤ (supp (wulff u fun i => c i - ε * z i) θ - proj θ d / 2) *
      (supp (wulff u fun i => c i + ε * z i) θ - proj θ d / 2)) (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 8) : x ∈ sliceBody (wulff u c) d := by
  have hk := H.k_pos
  have hK := H.isBody_line' ε
  have hL := H.isBody_line ε
  have key : ∀ i, proj (u i) x + proj (u i) d / 2 ≤ Real.exp (c i) := fun i => by
    have pd := (proj_le_norm (u i) d).trans hd
    have pd0 := proj_nonneg (u i) d
    have le := H.le_exp i
    have h1 := hx (u i)
    have bL := hL.le_supp (r := k / 2) (by positivity) (H.ball_line (by linarith) fun i => by have := H.mul_le hε i; linarith) (u i)
    have h2 := h1.trans (mul_le_mul (sub_le_sub_right (supp_wulff_le hK i) _) (sub_le_sub_right (supp_wulff_le hL i) _)
      (by linarith) (by
        have : k / 2 ≤ Real.exp (c i - ε * z i) := (hK.le_supp (r := k / 2) (by positivity) (H.ball_line (by linarith) fun i => by
          have := H.mul_le hε i; linarith) (u i)).trans (supp_wulff_le hK i)
        linarith))
    have e1 : Real.exp (c i - ε * z i) * Real.exp (c i + ε * z i) = Real.exp (c i) ^ 2 := by
      rw [← Real.exp_add, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
    have e2 : 2 * Real.exp (c i) ≤ Real.exp (c i - ε * z i) + Real.exp (c i + ε * z i) := by
      nlinarith [sq_nonneg (Real.exp (c i - ε * z i) - Real.exp (c i + ε * z i)), Real.exp_pos (c i - ε * z i),
        Real.exp_pos (c i + ε * z i), Real.exp_pos (c i)]
    have h3 : proj (u i) x ^ 2 ≤ (Real.exp (c i) - proj (u i) d / 2) ^ 2 := by nlinarith
    linarith [(le_abs_self _).trans (abs_le_of_sq_le_sq h3 (by linarith))]
  constructor <;> intro i
  · refine (proj_add_le _ _ _).trans ?_
    rw [proj_smul, abs_of_pos (by norm_num)]; linarith [key i]
  · rw [sub_eq_add_neg]
    refine (proj_add_le _ _ _).trans ?_
    rw [proj_neg, proj_smul, abs_of_pos (by norm_num)]; linarith [key i]

/-- The product of the areas of the slices. -/
lemma covR_mul_le (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) {d : Plane} (hd : ‖d‖ ≤ k / 2) (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 8) :
    covR (wulff u fun i => c i - ε * z i) d * covR (wulff u fun i => c i + ε * z i) d ≤ covR (wulff u c) d ^ 2 := by
  have hB := H.poly.isBody
  rw [← hB.volume_sliceBody]
  refine InverseConstants.covR_mul_le (hBM 1 (by constructor <;> norm_num)) (H.isBody_line' ε) (H.isBody_line ε) (half_pos H.k_pos)
    (H.ball_line (by linarith) fun i => by have := H.mul_le hε i; linarith)
    (H.ball_line (by linarith) fun i => by have := H.mul_le hε i; linarith) hd hd
    (hB.isBody_sliceBody H.k_pos H.ball (by linarith [H.k_pos])).volume_ne_top fun x hx => H.mem_sliceBody hd hx hε hε1

/-- The gain on the slices with large distance. -/
lemma sqrt_covR_le (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) {γ : ℝ} (hγ : 0 < γ) (hκ : √2 * κ = 1 + √2 * γ) (hκ1 : κ < 1)
    (hε : 0 < ε) (hε1 : ε ≤ 1 / 8) (hRK : Round κ (wulff u fun i => c i - ε * z i)) (hRL : Round κ (wulff u fun i => c i + ε * z i))
    {d : Plane} (hd : 200 * ‖d‖ ≤ k * γ)
    (hD : ε / 2 ≤ logDist (sliceBody (wulff u fun i => c i - ε * z i) d) (sliceBody (wulff u fun i => c i + ε * z i) d)) :
    √(covR (wulff u fun i => c i - ε * z i) d * covR (wulff u fun i => c i + ε * z i) d) ≤
      covR (wulff u c) d * (1 - γ * ε ^ 2 / 256) := by
  have hk := H.k_pos
  have hB := H.poly.isBody
  have hK := H.isBody_line' ε
  have hL := H.isBody_line ε
  have s0 : 0 < √2 := by positivity
  have s2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have s1 : √2 ≤ 3 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have s1' : 1 ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
  have γ1 : γ ≤ 1 := by nlinarith
  have hd2 : ‖d‖ ≤ k / 2 := by nlinarith [norm_nonneg d]
  have k2 : 0 < k / 2 := half_pos hk
  have bK := H.ball_line (ε := ε) (c' := fun i => c i - ε * z i) (by linarith) fun i => by have := H.mul_le hε.le i; linarith
  have bL := H.ball_line (ε := ε) (c' := fun i => c i + ε * z i) (by linarith) fun i => by have := H.mul_le hε.le i; linarith
  have sK := hK.isBody_sliceBody k2 bK hd2
  have sL := hL.isBody_sliceBody k2 bL hd2
  have sP := hB.isBody_sliceBody hk H.ball (d := d) (by linarith)
  set lam := 1 - ‖d‖ / (k / 2) with hlam
  have l1 : lam ≤ 1 := by rw [hlam]; linarith [div_nonneg (norm_nonneg d) k2.le]
  have l2 : 1 - γ / 100 ≤ lam := by
    have : ‖d‖ / (k / 2) ≤ γ / 100 := by rw [div_le_iff₀ k2]; linarith
    linarith
  have κ0 : 0 < κ := pos_of_mul_pos_right (by rw [hκ]; positivity) s0.le
  have κ' : 1 + γ / 2 ≤ √2 * (lam * κ) := by
    have : √2 * (lam * κ) = lam * (1 + √2 * γ) := by rw [← hκ]; ring
    rw [this]
    have g1 : γ ≤ √2 * γ := le_mul_of_one_le_left hγ.le s1'
    calc 1 + γ / 2 ≤ (1 - γ / 100) * (1 + γ) := by nlinarith
      _ ≤ lam * (1 + √2 * γ) := mul_le_mul l2 (by linarith) (by linarith) (by linarith)
  have κ1 : lam * κ < 1 := by nlinarith [mul_le_mul_of_nonneg_right l1 κ0.le]
  have κ2 : 0 ≤ lam * κ := mul_nonneg (by linarith) κ0.le
  have κ3 : 1 ≤ 2 * (lam * κ) ^ 2 := by
    have := one_le_pow₀ (n := 2) (show 1 ≤ √2 * (lam * κ) by linarith)
    rwa [mul_pow, s2] at this
  have B := bestConst_area_ge hBM κ2 κ1
  have B1 : γ / 8 ≤ bestConst (ExpLaw.single expOne) (lam * κ) := by
    refine le_trans ?_ B
    calc γ / 8 = 1 / 4 * (γ / 2) := by ring
      _ ≤ 2 * (lam * κ) ^ 2 / Real.pi * (√2 * (lam * κ) - 1) := by
        refine mul_le_mul ?_ (by linarith) (by linarith) (by positivity)
        rw [le_div_iff₀ Real.pi_pos]; linarith [Real.pi_le_four]
  have adm : Admissible (lam * κ) (sliceBody (wulff u fun i => c i - ε * z i) d) (sliceBody (wulff u fun i => c i + ε * z i) d) :=
    ⟨sK, sL, hK.round_sliceBody k2 bK hd2 κ0.le hRK, hL.round_sliceBody k2 bL hd2 κ0.le hRL, by linarith⟩
  have V := volume_mul_le_exp hBM κ2 κ1 adm
  rw [hK.volume_sliceBody, hL.volume_sliceBody] at V
  have sub : (volume (wulff id (interp (logSupp (sliceBody (wulff u fun i => c i - ε * z i) d))
      (logSupp (sliceBody (wulff u fun i => c i + ε * z i) d)) (1 / 2)))).toReal ≤ covR (wulff u c) d := by
    rw [← hB.volume_sliceBody]
    refine ENNReal.toReal_mono sP.volume_ne_top (measure_mono fun x hx => H.mem_sliceBody hd2 (fun θ => ?_) hε.le hε1)
    refine (sq_proj_le_of_mem_interp sK sL hx θ).trans ?_
    exact mul_le_mul (hK.supp_sliceBody_le k2 bK hd2 θ) (hL.supp_sliceBody_le k2 bL hd2 θ) (sL.supp_pos θ).le
      ((sK.supp_pos θ).le.trans (hK.supp_sliceBody_le k2 bK hd2 θ))
  set x := γ * ε ^ 2 / 64 with hx
  have x0 : 0 ≤ x := by positivity
  have x1 : x ≤ 1 := by
    have : ε ^ 2 ≤ 1 := by nlinarith
    have : γ * ε ^ 2 ≤ 1 * 1 := mul_le_mul γ1 this (sq_nonneg _) zero_le_one
    rw [hx]; linarith
  have E : γ * ε ^ 2 / 64 ≤ bestConst (ExpLaw.single expOne) (lam * κ) *
      logDist (sliceBody (wulff u fun i => c i - ε * z i) d) (sliceBody (wulff u fun i => c i + ε * z i) d) ^ 2 / 2 := by
    have h1 : (ε / 2) ^ 2 ≤ _ := pow_le_pow_left₀ (by positivity) hD 2
    have h2 := mul_le_mul B1 h1 (by positivity) (le_trans (by positivity) B1)
    linarith
  have half : Real.exp (-x / 2) ≤ 1 - x / 4 := by
    have h3 := Real.add_one_le_exp (x / 2)
    have h4 : Real.exp (x / 2) * Real.exp (-x / 2) = 1 := by rw [← Real.exp_add, neg_div]; simp
    have h5 := Real.exp_pos (-x / 2)
    nlinarith
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg (covR_nonneg _ _) (by linarith), ?_⟩
  calc _ ≤ _ := V
    _ ≤ covR (wulff u c) d ^ 2 * Real.exp (-x) := by
      refine mul_le_mul (pow_le_pow_left₀ ENNReal.toReal_nonneg sub 2) (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le (sq_nonneg _)
    _ = (covR (wulff u c) d * Real.exp (-x / 2)) ^ 2 := by
      rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; push_cast; ring
    _ ≤ _ := by
      refine pow_le_pow_left₀ (mul_nonneg (covR_nonneg _ _) (Real.exp_pos _).le) (mul_le_mul_of_nonneg_left ?_ (covR_nonneg _ _)) 2
      rw [hx] at half ⊢; linarith

end PolygonData

end InverseConstants
