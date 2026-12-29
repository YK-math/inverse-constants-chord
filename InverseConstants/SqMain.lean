/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.SqProfile

/-!
# The lower end for thin bodies: the second variation of the polygons with a small second variation of the area
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal Pointwise

namespace InverseConstants

variable {ε : ℝ}

lemma tendsto_sqrt_mul_log : Tendsto (fun κ : ℝ => √κ * -Real.log κ) (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_log_mul_rpow_nhdsGT_zero (r := 1 / 2) (by norm_num)).neg
  rw [neg_zero] at h
  refine h.congr fun κ => ?_
  rw [Real.sqrt_eq_rpow]; ring

-- The estimate of the two cases is long.
set_option maxHeartbeats 1000000 in
/-- **The sharp lower bound for the polygons whose area functional has a small second variation.** -/
theorem exists_curv_ge_small (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (hε : 0 < ε) :
    ∃ s₀ > 0, ∃ κ₀ > 0, ∃ e₀ > 0, ∀ (e : ℝ) (q : Icc (1 : ℝ) 3), (q : ℝ) = 1 + e → 0 < e → e ≤ e₀ → ∀ κ, 0 < κ → κ ≤ κ₀ →
      ∀ (ι : Type) [Fintype ι] (u : ι → Dir) (c z : ι → ℝ), IsPolygon u c → halfOsc z = 1 → Round κ (wulff u c) → √(2 * curv areaFun u c z) ≤ s₀ →
        (2 / Real.pi - ε) * thinLow e κ ≤ curv (logChord (ExpLaw.single q).law) u c z := by
  wlog hε1 : ε ≤ 1 / 2 generalizing ε
  · obtain ⟨s₀, h1, κ₀, h2, e₀, h3, H⟩ := this (ε := 1 / 2) (by norm_num) le_rfl
    refine ⟨s₀, h1, min κ₀ 1, by positivity, e₀, h3, fun e q hq he he0 κ hκ hκ0 ι _ u c z hP hz hr hs => ?_⟩
    refine le_trans (mul_le_mul_of_nonneg_right (by linarith) (thinLow_nonneg he.le hκ.le (hκ0.trans (min_le_right _ _)))) (H e q hq he he0 κ hκ (hκ0.trans (min_le_left _ _)) ι u c z hP hz hr hs)
  have hpi : 1 / 2 ≤ 2 / Real.pi := by
    rw [div_le_div_iff₀ two_pos Real.pi_pos]; linarith [Real.pi_lt_four]
  have hpi1 : 2 / Real.pi ≤ 1 := by rw [div_le_one Real.pi_pos]; exact Real.two_le_pi
  obtain ⟨t, ht, ht1, htε, hB⟩ := exists_bandC (show 0 < ε / 4 by positivity)
  have WI : 0 < wI (1 / 2) := wI_pos (by norm_num)
  have VC : 0 ≤ varConst (1 / 4) := by unfold varConst dirConst netConst; positivity
  set b := t ^ 2 / 2 ^ 15 / (6 * wI (1 / 2)) with hb
  have b0 : 0 < b := by positivity
  have l0 : 0 < Real.log (1 + t ^ 2) := Real.log_pos (by nlinarith)
  have lt0 : 0 ≤ -Real.log t := by linarith [Real.log_nonpos ht.le (by linarith)]
  -- the choice of the ratio
  have KE : ∀ᶠ κ in 𝓝[>] (0 : ℝ), √κ * -Real.log κ < min (t / 8 * Real.log (1 + t ^ 2)) b ∧ κ < t ∧ -Real.log t ≤ ε / 2 / 4 * -Real.log κ := by
    have k1 := tendsto_sqrt_mul_log.eventually_lt_const (show 0 < min (t / 8 * Real.log (1 + t ^ 2)) b by positivity)
    have k2 : ∀ᶠ κ in 𝓝[>] (0 : ℝ), κ < t := by
      filter_upwards [Ioo_mem_nhdsGT ht] with κ h using h.2
    have k3 : Tendsto (fun κ : ℝ => ε / 2 / 4 * -Real.log κ) (𝓝[>] 0) atTop :=
      (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).const_mul_atTop (by positivity)
    filter_upwards [k1, k2, k3.eventually_ge_atTop (-Real.log t)] with κ a1 a2 a3
    exact ⟨a1, a2, a3⟩
  obtain ⟨κ₀, hκ0, KE'⟩ := (mem_nhdsGT_iff_exists_Ioc_subset).1 KE
  obtain ⟨e₁, he1, EB⟩ := (mem_nhdsGT_iff_exists_Ioc_subset).1 hB
  set e₀ := min (min e₁ (1 / 2)) (min (ε / 2 / 4 / (-Real.log t + 1)) (t ^ 2 / 2 ^ 15 / (varConst (1 / 4) * 5 * wI (1 / 2) + 1))) with he0
  refine ⟨t ^ 2 / 8, by positivity, κ₀, hκ0, e₀, by have := he1.out; positivity, fun e q hq he hee κ hκ hκκ ι _ u c z hP hz hr hs => ?_⟩
  classical
  have e2 : e ≤ 1 / 2 := hee.trans ((min_le_left _ _).trans (min_le_right _ _))
  have e3 : e * -Real.log t ≤ ε / 2 / 4 := by
    have h := hee.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by linarith)] at h
    linarith
  have e4 : varConst (1 / 4) * e * 5 * wI (1 / 2) ≤ t ^ 2 / 2 ^ 15 := by
    have h := hee.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have e5 : 2 / Real.pi - ε / 4 ≤ bandC t e := EB ⟨he, hee.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  obtain ⟨k1, k2, k3⟩ := KE' ⟨hκ, hκκ⟩
  have t2 : t ^ 2 ≤ t * (1 / 256) := by rw [sq]; gcongr
  obtain ⟨α', v, c', ε', z', T, μ, A, w, r₀, F, hEa, hEq⟩ := exists_sqFrame hBM hP hz hκ hr (show 0 < t ^ 2 / 8 by positivity) hs (by linarith)
  have hE1 : curv areaFun v c' z' ≤ 1 := by
    rw [hEa]
    have h1 := Real.sqrt_le_iff.1 hs
    nlinarith
  have hcv : curv (logChord (ExpLaw.single q).law) u (fun k => c' k + ε' k) z' = curv (logChord (ExpLaw.single q).law) u c z := by
    rw [show (fun k => c' k + ε' k) = c from funext F.add, hEq]
  have σe : 8 * (t ^ 2 / 8) = t ^ 2 := by ring
  have net := F.net
  rw [σe] at net
  have pe : (0 : ℝ) < 2 ^ e := by positivity
  have we := wI_pos (e := e) (by linarith)
  set X := curv (logChord (ExpLaw.single q).law) u c z with hX
  have X0 : 0 ≤ X := (logFunctional_logChord (ExpLaw.single q) hBM).curv_nonneg hP z
  have M0 := thinLow_nonneg he.le hκ.le (by linarith : κ ≤ 1)
  rcases le_total |r₀| t with hr0 | hr0
  · have R := band_curv hBM he e2 q hq net F.data F.image F.hA F.hw F.hw1 F.hT ht (by linarith) ht ht (by linarith) (by positivity) (le_of_eq (sq t)) hr0 hE1
    rw [hcv] at R
    have hw := F.hw
    have wp : 0 < w ^ (1 - e) := by positivity
    have R1 : bandC t e * (w ^ (1 - e) * (√(t ^ 2 + w ^ 2) ^ e - w ^ e)) ≤ X := by
      rw [wA_eq hw he, Real.rpow_neg hw.le] at R
      rw [bandC, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left R (show 0 ≤ e * w ^ (1 - e) by positivity)
      calc _ = e * w ^ (1 - e) * ((4 * (1 - 2 * (t + t ^ 2)) ^ 2 * (1 - 16 * (2 * t + 2 * t)) * (2 * ((1 - 2 * t) ^ (2 + e) / ((1 + e) * (2 + e)))) -
            varConst (1 / 4) * e * 5 * momConst t) * ((√(t ^ 2 + w ^ 2) ^ e - w ^ e) / e)) := by field_simp
        _ ≤ _ := this
        _ = _ := by field_simp
    have hexp : κ * Real.exp (-t ^ 2) ≤ w := by
      have h := F.hκ
      rw [σe] at h
      calc _ ≤ Real.exp (t ^ 2) * w * Real.exp (-t ^ 2) := by gcongr
        _ = w * (Real.exp (t ^ 2) * Real.exp (-t ^ 2)) := by ring
        _ = w := by rw [← Real.exp_add]; simp
    have cmp := thinLow_compare (ε := ε / 2) he e2 hκ hw F.hw1 ht (by linarith) (by positivity) (by linarith) (Real.exp_pos (-t ^ 2)) (Real.exp_le_one_iff.2 (by nlinarith))
      (by nlinarith [Real.add_one_le_exp (-t ^ 2)]) hexp k2 k3 e3 (k1.le.trans (min_le_left _ _))
    calc _ ≤ ((2 / Real.pi - ε / 4) * (1 - ε / 2)) * thinLow e κ := by
          refine mul_le_mul_of_nonneg_right ?_ M0
          nlinarith
      _ = (2 / Real.pi - ε / 4) * ((1 - ε / 2) * thinLow e κ) := by ring
      _ ≤ (2 / Real.pi - ε / 4) * (w ^ (1 - e) * (√(t ^ 2 + w ^ 2) ^ e - w ^ e)) := mul_le_mul_of_nonneg_left cmp (by linarith)
      _ ≤ bandC t e * (w ^ (1 - e) * (√(t ^ 2 + w ^ 2) ^ e - w ^ e)) := by
          refine mul_le_mul_of_nonneg_right e5 (le_trans ?_ cmp)
          exact mul_nonneg (by linarith) M0
      _ ≤ X := R1
  · have R := tilt_curv hBM he e2 q hq net F.data F.image F.hA F.hw F.hw1 F.hT ht (by linarith) (by positivity) (by linarith) (F.hr.trans (by norm_num)) hr0 hE1
    rw [hcv] at R
    have R1 : t ^ 2 / 2 ^ 15 ≤ (2 + e) * X * (2 ^ e / e * wI (1 / 2)) := by
      have : t ^ 2 / 2 ^ 14 = t ^ 2 / 2 ^ 15 + t ^ 2 / 2 ^ 15 := by ring
      linarith
    have p2 : (2 : ℝ) ^ e ≤ 2 := by
      have := Real.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num) (show e ≤ 1 by linarith)
      rwa [Real.rpow_one] at this
    have R2 : e * b ≤ X := by
      rw [hb, mul_div_assoc', div_le_iff₀ (by positivity)]
      calc _ ≤ e * ((2 + e) * X * (2 ^ e / e * wI (1 / 2))) := mul_le_mul_of_nonneg_left R1 he.le
        _ = ((2 + e) * 2 ^ e) * (X * wI (1 / 2)) := by field_simp
        _ ≤ (3 * 2) * (X * wI (1 / 2)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul (by linarith) p2 pe.le (by norm_num)
        _ = _ := by ring
    calc _ ≤ 1 * thinLow e κ := mul_le_mul_of_nonneg_right (by linarith) M0
      _ ≤ e * (√κ * -Real.log κ) := by rw [one_mul]; exact thinLow_le he.le e2 hκ (by linarith)
      _ ≤ e * b := mul_le_mul_of_nonneg_left (k1.le.trans (min_le_right _ _)) he.le
      _ ≤ X := R2

end InverseConstants
