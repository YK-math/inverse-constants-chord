/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.SmallScaleDeficit

/-!
# The lower bound for velocities with small second variation of the area

The second variation of `log I_q / (q + 1)` is at least `c (q - 1) (3 - q)` if the second variation for the area is at most `1 / 8`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal Pointwise

namespace InverseConstants

variable {K L P : Set Plane} {ι : Type} [Fintype ι] {u : ι → Dir} {c z : ι → ℝ} {a k t ε τ s q : ℝ}

omit [Fintype ι] in
/-- The support form of the containment used for the pair volumes. -/
lemma mem_wulff_of_sq_le (hK : IsBody (wulff u fun i => c i - ε * z i))
    (hL : IsBody (wulff u fun i => c i + ε * z i)) {x : Plane}
    (hx : ∀ θ : ℝ, proj θ x ^ 2 ≤ supp (wulff u fun i => c i - ε * z i) θ * supp (wulff u fun i => c i + ε * z i) θ) :
    x ∈ wulff u c := fun i => by
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (u i)
  have ht : ((t : ℝ) : Dir) = u i := ht
  have h1 := hx t
  rw [ht] at h1
  have h2 := h1.trans (mul_le_mul (supp_wulff_le hK i) (supp_wulff_le hL i) (hL.supp_pos _).le (Real.exp_pos _).le)
  rw [← Real.exp_add, show c i - ε * z i + (c i + ε * z i) = (2 : ℕ) * c i by push_cast; ring, Real.exp_natCast_mul] at h2
  exact (le_abs_self _).trans (abs_le_of_sq_le_sq h2 (Real.exp_pos _).le)

lemma IsBody.half_le_covR (hK : IsBody K) (hk : 0 < k) (hb : Metric.closedBall 0 k ⊆ K) {d : Plane} (hd : 4 * ‖d‖ ≤ k) :
    (volume K).toReal / 2 ≤ covR K d := by
  refine le_trans ?_ (hK.le_covR hk hb (by linarith [norm_nonneg d]))
  rw [div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
  have : 2 / k * ‖d‖ ≤ 1 / 2 := by rw [div_mul_eq_mul_div, div_le_iff₀ hk]; linarith
  linarith

lemma IsBody.le_pairVol (hK : IsBody K) (hk : 0 < k) (hb : Metric.closedBall 0 k ⊆ K) (ha : 0 ≤ a) (hak : 4 * a ≤ k) :
    Real.pi * a ^ 2 * ((volume K).toReal / 2) ≤ pairVol K a := by
  have h := setIntegral_mono_on (f := fun _ => (volume K).toReal / 2) (integrableOn_const
      measure_closedBall_lt_top.ne) (hK.integrableOn_covR a) Metric.isClosed_closedBall.measurableSet fun d hd =>
      hK.half_le_covR hk hb (by rw [mem_closedBall_zero_iff] at hd; linarith)
  rwa [setIntegral_const, smul_eq_mul, Measure.real, volume_closedBall_toReal ha] at h

lemma IsBody.le_volume (hK : IsBody K) (hk : 0 ≤ k) (hb : Metric.closedBall 0 k ⊆ K) :
    Real.pi * k ^ 2 ≤ (volume K).toReal := by
  rw [← volume_closedBall_toReal hk]; exact ENNReal.toReal_mono hK.volume_ne_top (measure_mono hb)

/-- The lower bound for the integral over a window of scales. -/
lemma IsBody.le_window (hK : IsBody K) (hk : 0 < k) (hk1 : k ≤ 1) (hb : Metric.closedBall 0 k ⊆ K) (hR : ∀ x ∈ K, ‖x‖ ≤ 1)
    (hq : 1 < q) (hq3 : q < 3) (hτ : 0 < τ) (hτk : 16 * τ ≤ k) :
    k ^ 2 * τ ^ 2 / 64 * ((q - 1) * (3 - q)) ≤
      (∫ s in Icc (Real.log (2 * τ)) (Real.log (4 * τ)), scaleDens q K s) / chordInt q K := by
  have hI := hK.chordInt_pos (q := q) (by constructor <;> linarith)
  have hv := hK.le_volume hk.le hb
  have hp := Real.pi_pos
  have hp3 := Real.pi_gt_three
  have q1 : 0 < q - 1 := sub_pos.2 hq
  have q3 : 0 < 3 - q := sub_pos.2 hq3
  have up : chordInt q K ≤ 16 * Real.pi := by
    refine (chordInt_le hK.measurableSet (by linarith) zero_le_one hR).trans ?_
    have : (2 * 1 : ℝ) ^ q ≤ (2 * 1 : ℝ) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hq3.le
    have e : (2 * 1 : ℝ) ^ (3 : ℝ) = 8 := by rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
    rw [e] at this
    nlinarith
  obtain ⟨iK, -⟩ := hK.integral_scaleDens hq hq3
  have hlog : Real.log (4 * τ) - Real.log (2 * τ) = Real.log 2 := by
    rw [← Real.log_div (by positivity) (by positivity)]; congr 1; field_simp; norm_num
  have low : ∀ s ∈ Icc (Real.log (2 * τ)) (Real.log (4 * τ)),
      (q - 1) * (3 - q) * (Real.pi ^ 2 * k ^ 2 * τ ^ 2) ≤ scaleDens q K s := fun s hs => by
    have s1 : 2 * τ ≤ Real.exp s := (Real.log_le_iff_le_exp (by positivity)).1 hs.1
    have s2 : Real.exp s ≤ 4 * τ := (Real.le_log_iff_exp_le (by positivity)).1 hs.2
    have h1 := hK.le_pairVol hk hb (Real.exp_pos s).le (by linarith)
    have s0 : s ≤ 0 := Real.exp_le_one_iff.1 (by linarith)
    have h2 : Real.exp ((q - 3) * s) * Real.exp s ^ 2 = Real.exp ((q - 1) * s) := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; push_cast; ring
    have h3 : Real.exp s ^ 2 ≤ Real.exp ((q - 1) * s) := by
      rw [← Real.exp_natCast_mul]; refine Real.exp_le_exp.2 ?_; push_cast; nlinarith
    have h5 : 4 * τ ^ 2 ≤ Real.exp ((q - 1) * s) := by nlinarith
    rw [scaleDens]
    have h4 : 2 * (Real.pi ^ 2 * k ^ 2 * τ ^ 2) ≤ Real.exp ((q - 3) * s) * pairVol K (Real.exp s) := by
      calc 2 * (Real.pi ^ 2 * k ^ 2 * τ ^ 2) = 4 * τ ^ 2 * (Real.pi * (Real.pi * k ^ 2 / 2)) := by ring
        _ ≤ Real.exp ((q - 1) * s) * (Real.pi * ((volume K).toReal / 2)) := by gcongr
        _ = Real.exp ((q - 3) * s) * (Real.pi * Real.exp s ^ 2 * ((volume K).toReal / 2)) := by rw [← h2]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    have h6 : (q - 1) * (3 - q) / 2 ≤ q * (q - 1) * (3 - q) / 2 := by
      have := mul_pos q1 q3; nlinarith
    calc _ = (q - 1) * (3 - q) / 2 * (2 * (Real.pi ^ 2 * k ^ 2 * τ ^ 2)) := by ring
      _ ≤ _ := mul_le_mul h6 h4 (by positivity) (by positivity)
  have h := setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)) iK.integrableOn
    measurableSet_Icc low
  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, hlog, ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num))] at h
  rw [le_div_iff₀ hI]
  have l2 : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have q13 := mul_pos q1 q3
  calc k ^ 2 * τ ^ 2 / 64 * ((q - 1) * (3 - q)) * chordInt q K ≤ k ^ 2 * τ ^ 2 / 64 * ((q - 1) * (3 - q)) * (16 * Real.pi) := by
        gcongr
    _ ≤ 1 / 2 * ((q - 1) * (3 - q) * (Real.pi ^ 2 * k ^ 2 * τ ^ 2)) := by
        have : 0 ≤ k ^ 2 * τ ^ 2 * ((q - 1) * (3 - q)) * Real.pi := by positivity
        nlinarith
    _ ≤ Real.log 2 * ((q - 1) * (3 - q) * (Real.pi ^ 2 * k ^ 2 * τ ^ 2)) := by gcongr
    _ ≤ _ := h

/-- **The lower bound for velocities with small second variation of the area.** -/
theorem curv_ge_of_area_le (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (h4 : VolumeLogBrunnMinkowski 4) (hk : 0 < k) :
    ∃ m > 0, ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {u : ι → Dir} {c z : ι → ℝ}, PolygonData u c z k →
      curv areaFun u c z ≤ 1 / 8 → ∀ q : Icc (1 : ℝ) 3,
        m * (((q : ℝ) - 1) * (3 - q)) ≤ curv (logChord (ExpLaw.single q).law) u c z := by
  set τ := k ^ 5 / (2 * 10 ^ 13) with hτd
  have hτ : 0 < τ := by positivity
  set g := k ^ 3 * τ / 256000 with hg
  have g0 : 0 < g := by positivity
  refine ⟨g * (k ^ 2 * τ ^ 2 / 64) / 2, by positivity, ?_⟩
  intro ι _ _ u c z H hQ q
  have LF := logFunctional_logChord (ExpLaw.single q) hBM
  rcases eq_or_lt_of_le q.2.1 with h | hq1
  · rw [← h]; simpa using LF.curv_nonneg H.poly z
  rcases eq_or_lt_of_le q.2.2 with h | hq3
  · rw [h]; simpa using LF.curv_nonneg H.poly z
  have hB := H.poly.isBody
  have hk1 := H.k_le
  have k5 : k ^ 5 ≤ k := by
    have : k ^ 5 ≤ k ^ 1 := pow_le_pow_of_le_one hk.le hk1 (by norm_num)
    simpa using this
  have hτk : 10 ^ 13 * (2 * τ) ≤ k ^ 5 := by rw [hτd]; field_simp; norm_num
  have k3 : k ^ 3 ≤ 1 := pow_le_one₀ hk.le hk1
  refine LF.le_curv H.poly z ?_
  have ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioc 0 (g / 16) := Ioc_mem_nhdsGT (by positivity)
  filter_upwards [ev] with ε ⟨hε, hε1⟩
  have hK := H.isBody_line' ε
  have hL := H.isBody_line ε
  have g1 : g ≤ 1 := by
    have : k ^ 3 * τ ≤ 1 * 1 := mul_le_mul k3 (by linarith) hτ.le zero_le_one
    rw [hg]; linarith
  have ε2 : ε ^ 2 ≤ 1 := by nlinarith
  have D := deficit_ge_of_scales (J := Icc (Real.log (2 * τ)) (Real.log (4 * τ))) (η := g * ε ^ 2) hK hL hB hq1 hq3
    measurableSet_Icc (by nlinarith) (fun s s' => by
      by_cases hs : (s + s') / 2 ∈ Icc (Real.log (2 * τ)) (Real.log (4 * τ))
      · rw [indicator_of_mem hs]
        set m := (s + s') / 2 with hm
        have s1 : 2 * τ ≤ Real.exp m := (Real.log_le_iff_le_exp (by positivity)).1 hs.1
        have s2 : Real.exp m ≤ 4 * τ := (Real.le_log_iff_exp_le (by positivity)).1 hs.2
        have h1 := H.mul_le_all (τ := Real.exp m / 2) hBM h4 hQ hε (by positivity) (by linarith) (hε1.trans (by
          rw [hg]; gcongr; linarith)) ((s' - s) / 2)
        rw [mul_div_cancel₀ _ (two_ne_zero), ← Real.exp_add, ← Real.exp_add, show -((s' - s) / 2) + m = s by rw [hm]; ring,
          show (s' - s) / 2 + m = s' by rw [hm]; ring] at h1
        refine h1.trans (pow_le_pow_left₀ (mul_nonneg (pairVol_nonneg _ _) ?_) (mul_le_mul_of_nonneg_left ?_ (pairVol_nonneg _ _)) 2)
        · have : k ^ 3 * (Real.exp m / 2) ≤ 1 * 1 := mul_le_mul k3 (by linarith) (by positivity) zero_le_one
          nlinarith [sq_nonneg ε]
        · have : g ≤ k ^ 3 * (Real.exp m / 2) / 256000 := by rw [hg]; gcongr; linarith
          linarith [mul_le_mul_of_nonneg_right this (sq_nonneg ε)]
      · rw [indicator_of_notMem hs, sub_zero, mul_one]
        have h1 := pairVol_mul_le h4 hK hL hB (fun x hx => mem_wulff_of_sq_le hK hL hx) (Real.exp_pos s) (Real.exp_pos s')
        rwa [← Real.exp_add, Real.sqrt_eq_rpow, ← Real.exp_mul, show (s + s') * (1 / 2) = (s + s') / 2 by ring] at h1)
  have W := hB.le_window hk hk1 H.ball H.le hq1 hq3 hτ (by linarith)
  simp only [logChord_single]
  have q0 : 0 < (q : ℝ) + 1 := by linarith
  rw [show 2 * (Real.log (chordInt q (wulff u c)) / ((q : ℝ) + 1)) -
      Real.log (chordInt q (wulff u fun i => c i - ε * z i)) / ((q : ℝ) + 1) -
      Real.log (chordInt q (wulff u fun i => c i + ε * z i)) / ((q : ℝ) + 1) =
      (2 * Real.log (chordInt q (wulff u c)) - Real.log (chordInt q (wulff u fun i => c i - ε * z i)) -
      Real.log (chordInt q (wulff u fun i => c i + ε * z i))) / ((q : ℝ) + 1) by ring, le_div_iff₀ q0]
  refine le_trans ?_ D
  have W2 := mul_le_mul_of_nonneg_left W (show 0 ≤ 2 * (g * ε ^ 2) by positivity)
  have e : 2 * (g * ε ^ 2 * ∫ s in Icc (Real.log (2 * τ)) (Real.log (4 * τ)), scaleDens q (wulff u c) s) / chordInt q (wulff u c) =
      2 * (g * ε ^ 2) * ((∫ s in Icc (Real.log (2 * τ)) (Real.log (4 * τ)), scaleDens q (wulff u c) s) /
        chordInt q (wulff u c)) := by ring
  rw [e]
  refine le_trans ?_ W2
  have l0 : 0 ≤ ((q : ℝ) - 1) * (3 - q) := mul_nonneg (by linarith) (by linarith)
  have X : 0 ≤ g * (k ^ 2 * τ ^ 2 / 64) * (((q : ℝ) - 1) * (3 - q)) * ε ^ 2 := by positivity
  nlinarith

end InverseConstants
