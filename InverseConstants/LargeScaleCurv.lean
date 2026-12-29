/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.SmallScaleCurv

/-!
# The large scales

The pairs of points with distance larger than the diameter see only the area. This gives the lower bound
`c (q - 1)` times the second variation for the area for the second variation of the exponent `q`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal Pointwise

namespace InverseConstants

variable {K L P : Set Plane} {ι : Type} [Fintype ι] {u : ι → Dir} {c z : ι → ℝ} {a k t ε τ s q : ℝ}

/-- The symmetric second difference tends to the second variation. -/
lemma LogFunctional.tendsto_curv_symm {Φ : Set Plane → ℝ} {η : Set Plane → Measure Dir} (H : LogFunctional Φ η)
    (hP : IsPolygon u c) (z : ι → ℝ) :
    Tendsto (fun ε : ℝ => (2 * Φ (wulff u c) - Φ (wulff u fun i => c i - ε * z i) - Φ (wulff u fun i => c i + ε * z i)) / ε ^ 2)
      (𝓝[>] 0) (𝓝 (curv Φ u c z)) := by
  have ht : TwiceDiffAt (fun t : ℝ => Φ (wulff u fun i => c i + t * z i)) 0 := by
    convert twiceDiffAt_line (H.smooth hP) z 0 using 1
    funext t; congr 2; funext i; simp
  have h1 := (tendsto_symm_diff ht).mono_left (nhdsWithin_mono (0 : ℝ) fun x (hx : x ∈ Ioi 0) => ne_of_gt hx)
  rw [curv]; simpa only [zero_mul, add_zero, neg_mul, ← sub_eq_add_neg] using h1

lemma chordInt_le_sixteen (hK : IsBody K) (hR : ∀ x ∈ K, ‖x‖ ≤ 1) (hq : 1 < q) (hq3 : q < 3) : chordInt q K ≤ 16 * Real.pi := by
  have hp := Real.pi_pos
  refine (chordInt_le hK.measurableSet (by linarith) zero_le_one hR).trans ?_
  have : (2 * 1 : ℝ) ^ q ≤ (2 * 1 : ℝ) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hq3.le
  have e : (2 * 1 : ℝ) ^ (3 : ℝ) = 8 := by rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
  rw [e] at this
  nlinarith

/-- The mass of the scales larger than the diameter. -/
lemma IsBody.le_large_window (hK : IsBody K) (hk : 0 < k) (hb : Metric.closedBall 0 k ⊆ K) (hR : ∀ x ∈ K, ‖x‖ ≤ 1)
    (hq : 1 < q) (hq3 : q < 3) :
    k ^ 4 / 64 * (q - 1) ≤ (∫ s in Ici (Real.log 2), scaleDens q K s) / chordInt q K := by
  have hI := hK.chordInt_pos (q := q) (by constructor <;> linarith)
  have hv := hK.le_volume hk.le hb
  have hp := Real.pi_pos
  have hp3 := Real.pi_gt_three
  have q1 : 0 < q - 1 := sub_pos.2 hq
  have q3 : 0 < 3 - q := sub_pos.2 hq3
  have up := chordInt_le_sixteen hK hR hq hq3
  have e : ∫ s in Ici (Real.log 2), scaleDens q K s = q * (q - 1) / 2 * (volume K).toReal ^ 2 * Real.exp ((q - 3) * Real.log 2) := by
    rw [setIntegral_congr_fun (g := fun s => q * (q - 1) * (3 - q) / 2 * (volume K).toReal ^ 2 * Real.exp ((q - 3) * s))
      measurableSet_Ici fun s hs => ?_, integral_const_mul, integral_Ici_eq_integral_Ioi, integral_exp_mul_Ioi (by linarith)]
    · have : q - 3 ≠ 0 := by linarith
      field_simp; ring
    · have h2 : 2 ≤ Real.exp s := (Real.log_le_iff_le_exp two_pos).1 hs
      show scaleDens q K s = _
      rw [scaleDens, hK.pairVol_eq_sq hR (by linarith)]; ring
  have h2 : 1 / 4 ≤ Real.exp ((q - 3) * Real.log 2) := by
    have : Real.exp (-(2 : ℕ) * Real.log 2) = 1 / 4 := by
      rw [neg_mul, Real.exp_neg, Real.exp_natCast_mul, Real.exp_log two_pos]; norm_num
    rw [← this]
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg (by norm_num)))
    push_cast; linarith
  rw [le_div_iff₀ hI, e]
  have v2 : (Real.pi * k ^ 2) ^ 2 ≤ (volume K).toReal ^ 2 := pow_le_pow_left₀ (by positivity) hv 2
  calc k ^ 4 / 64 * (q - 1) * chordInt q K ≤ k ^ 4 / 64 * (q - 1) * (16 * Real.pi) := by gcongr
    _ ≤ 1 * (q - 1) / 2 * (Real.pi * k ^ 2) ^ 2 * (1 / 4) := by
      have : 0 ≤ k ^ 4 * (q - 1) * Real.pi := by positivity
      nlinarith
    _ ≤ _ := by gcongr

/-- **The second variation for the exponent `q` controls the second variation for the area.** -/
theorem PolygonData.curv_ge_area (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (h4 : VolumeLogBrunnMinkowski 4)
    [DecidableEq ι] (H : PolygonData u c z k) (q : Icc (1 : ℝ) 3) (hq3 : (q : ℝ) < 3) :
    k ^ 4 / 256 * ((q : ℝ) - 1) * curv areaFun u c z ≤ curv (logChord (ExpLaw.single q).law) u c z := by
  have LF := logFunctional_logChord (ExpLaw.single q) hBM
  have LA := logFunctional_logChord (ExpLaw.single expOne) hBM
  rcases eq_or_lt_of_le q.2.1 with h | hq1
  · rw [← h]; simpa using LF.curv_nonneg H.poly z
  have hB := H.poly.isBody
  have hk := H.k_pos
  have Q0 : 0 ≤ curv areaFun u c z := LA.curv_nonneg H.poly z
  have p : 0 < k ^ 4 / 256 * ((q : ℝ) - 1) := mul_pos (by positivity) (by linarith)
  rw [← le_div_iff₀' p]
  refine le_of_forall_lt fun M hM => ?_
  rcases lt_or_ge M 0 with hM0 | hM0
  · exact hM0.trans_le (div_nonneg (LF.curv_nonneg H.poly z) p.le)
  obtain ⟨M', hM1, hM2⟩ := exists_between hM
  refine hM1.trans_le ?_
  have hM' : 0 < M' := hM0.trans_lt hM1
  rw [le_div_iff₀' p]
  refine LF.le_curv H.poly z ?_
  have ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioc 0 (1 / (1 + M')) := Ioc_mem_nhdsGT (by positivity)
  filter_upwards [ev, (LA.tendsto_curv_symm H.poly z).eventually_const_lt hM2] with ε ⟨hε, hε1⟩ hε2
  have hK := H.isBody_line' ε
  have hL := H.isBody_line ε
  have e0 : 0 < ε ^ 2 := by positivity
  rw [lt_div_iff₀ e0] at hε2
  change M' * ε ^ 2 < 2 * areaFun _ - areaFun _ - areaFun _ at hε2
  rw [areaFun_eq hB, areaFun_eq hK, areaFun_eq hL] at hε2
  have vP := hB.volume_toReal_pos
  have vK := hK.volume_toReal_pos
  have vL := hL.volume_toReal_pos
  have hp := Real.pi_pos
  rw [Real.log_mul hp.ne' vP.ne', Real.log_mul hp.ne' vK.ne', Real.log_mul hp.ne' vL.ne'] at hε2
  set VP := (volume (wulff u c)).toReal
  set VK := (volume (wulff u fun i => c i - ε * z i)).toReal
  set VL := (volume (wulff u fun i => c i + ε * z i)).toReal
  set x := M' * ε ^ 2 with hx
  have x0 : 0 < x := by positivity
  have x1 : x ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hε1
    have : ε ≤ 1 := by nlinarith
    rw [hx]; nlinarith
  have vol : VK * VL ≤ (VP * (1 - x / 2)) ^ 2 := by
    have h1 : VK * VL ≤ VP ^ 2 * Real.exp (-(2 * x)) := by
      rw [← Real.exp_log vK, ← Real.exp_log vL, ← Real.exp_log vP, ← Real.exp_add, ← Real.exp_natCast_mul, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      push_cast; linarith
    have h2 : Real.exp (-x) ≤ 1 - x / 2 := by
      have h3 := Real.add_one_le_exp x
      have h4 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
      have h5 := Real.exp_pos (-x)
      nlinarith
    refine h1.trans ?_
    rw [mul_pow, show -(2 * x) = (2 : ℕ) * (-x) by push_cast; ring, Real.exp_natCast_mul]
    gcongr
  have D := deficit_ge_of_scales (J := Ici (Real.log 2)) (η := x / 2) hK hL hB hq1 hq3
    measurableSet_Ici (by linarith) (fun s s' => by
      by_cases hs : (s + s') / 2 ∈ Ici (Real.log 2)
      · have h2 : 2 ≤ Real.exp ((s + s') / 2) := (Real.log_le_iff_le_exp two_pos).1 hs
        rw [indicator_of_mem hs, hB.pairVol_eq_sq H.le (by linarith)]
        calc _ ≤ VK ^ 2 * VL ^ 2 := mul_le_mul (hK.pairVol_le_sq _) (hL.pairVol_le_sq _) (pairVol_nonneg _ _) (by positivity)
          _ = (VK * VL) ^ 2 := by ring
          _ ≤ ((VP * (1 - x / 2)) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) vol 2
          _ ≤ (VP ^ 2 * (1 - x / 2)) ^ 2 := by
            rw [mul_pow VP]
            refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ (by positivity)) 2
            nlinarith
      · rw [indicator_of_notMem hs, sub_zero, mul_one]
        have h1 := pairVol_mul_le h4 hK hL hB (fun x hx => mem_wulff_of_sq_le hK hL hx) (Real.exp_pos s) (Real.exp_pos s')
        rwa [← Real.exp_add, Real.sqrt_eq_rpow, ← Real.exp_mul, show (s + s') * (1 / 2) = (s + s') / 2 by ring] at h1)
  have W := hB.le_large_window hk H.ball H.le hq1 hq3
  simp only [logChord_single]
  have q0 : 0 < (q : ℝ) + 1 := by linarith
  rw [show 2 * (Real.log (chordInt q (wulff u c)) / ((q : ℝ) + 1)) -
      Real.log (chordInt q (wulff u fun i => c i - ε * z i)) / ((q : ℝ) + 1) -
      Real.log (chordInt q (wulff u fun i => c i + ε * z i)) / ((q : ℝ) + 1) =
      (2 * Real.log (chordInt q (wulff u c)) - Real.log (chordInt q (wulff u fun i => c i - ε * z i)) -
      Real.log (chordInt q (wulff u fun i => c i + ε * z i))) / ((q : ℝ) + 1) by ring, le_div_iff₀ q0]
  refine le_trans ?_ D
  rw [show 2 * (x / 2 * ∫ s in Ici (Real.log 2), scaleDens q (wulff u c) s) / chordInt q (wulff u c) =
      x * ((∫ s in Ici (Real.log 2), scaleDens q (wulff u c) s) / chordInt q (wulff u c)) by ring]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left W x0.le)
  have X : 0 ≤ x * (k ^ 4 * ((q : ℝ) - 1)) := mul_nonneg x0.le (mul_nonneg (by positivity) (by linarith))
  calc _ = x * (k ^ 4 * ((q : ℝ) - 1)) / 256 * ((q : ℝ) + 1) := by rw [hx]; ring
    _ ≤ x * (k ^ 4 * ((q : ℝ) - 1)) / 256 * 4 := by gcongr; linarith
    _ = _ := by ring

/-- **The lower bound `c (q - 1) (3 - q)` for all velocities.** -/
theorem curv_ge_endpoint (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (h4 : VolumeLogBrunnMinkowski 4) (hk : 0 < k) :
    ∃ m > 0, ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {u : ι → Dir} {c z : ι → ℝ}, PolygonData u c z k →
      ∀ q : Icc (1 : ℝ) 3, m * (((q : ℝ) - 1) * (3 - q)) ≤ curv (logChord (ExpLaw.single q).law) u c z := by
  obtain ⟨m, hm, h⟩ := curv_ge_of_area_le hBM h4 hk
  refine ⟨min m (k ^ 4 / 4096), by positivity, fun {ι _ _ u c z} H q => ?_⟩
  have q1 : 0 ≤ (q : ℝ) - 1 := by linarith [q.2.1]
  have q3 : 0 ≤ 3 - (q : ℝ) := by linarith [q.2.2]
  have l0 : 0 ≤ ((q : ℝ) - 1) * (3 - q) := mul_nonneg q1 q3
  rcases le_total (curv areaFun u c z) (1 / 8) with hQ | hQ
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) l0).trans (h H hQ q)
  rcases eq_or_lt_of_le q.2.2 with h3 | h3
  · rw [h3]; simpa using (logFunctional_logChord (ExpLaw.single q) hBM).curv_nonneg H.poly z
  refine le_trans ?_ (H.curv_ge_area hBM h4 q h3)
  calc _ ≤ k ^ 4 / 4096 * (((q : ℝ) - 1) * (3 - q)) := mul_le_mul_of_nonneg_right (min_le_right _ _) l0
    _ ≤ k ^ 4 / 4096 * (((q : ℝ) - 1) * 2) := by gcongr; linarith [q.2.1]
    _ = k ^ 4 / 256 * ((q : ℝ) - 1) * (1 / 8) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hQ (mul_nonneg (by positivity) q1)

end InverseConstants
