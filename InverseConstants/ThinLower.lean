/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.LargeEnergy

/-!
# The lower end for thin bodies: the lower bounds for the best constant

For exponents `1 + e` close to one and thin bodies the best constant is at least a multiple of `κ ^ (1 - e) * (1 - κ ^ e)`.
The multiple is almost `2 / π` as long as `e * log (1 / κ)` is small.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal Pointwise

namespace InverseConstants

variable {ε E₀ : ℝ}

lemma IsPolygon.add_const {ι : Type} [Fintype ι] {u : ι → Dir} {c : ι → ℝ} (hP : IsPolygon u c) (s : ℝ) : IsPolygon u fun i => c i + s := by
  refine ⟨(isBody_all hP.bounded _).compact.isBounded, fun i => ?_⟩
  obtain ⟨x, h1, h2⟩ := hP.edge i
  refine ⟨Real.exp s • x, fun j hj => ?_, ?_⟩ <;>
    rw [proj_smul, abs_of_pos (Real.exp_pos _), Real.exp_add, mul_comm (Real.exp (c _))]
  · exact mul_le_mul_of_nonneg_left (h1 j hj) (Real.exp_pos _).le
  · exact mul_lt_mul_of_pos_left h2 (Real.exp_pos _)

-- The constants of the estimate are long.
set_option maxHeartbeats 1000000 in
/-- **The lower bound for the polygons whose area functional has a large second variation**, with a constant linear in that variation. -/
theorem exists_curv_ge_large_lin (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (h4 : VolumeLogBrunnMinkowski 4) :
    ∃ m > 0, ∀ E₀ > 0, ∃ e₀ > 0, ∀ (e : ℝ) (q : Icc (1 : ℝ) 3), (q : ℝ) = 1 + e → 0 < e → e ≤ e₀ → ∀ κ, 0 < κ →
      ∀ (ι : Type) [Fintype ι] (u : ι → Dir) (c z : ι → ℝ), IsPolygon u c → halfOsc z = 1 → Round κ (wulff u c) → E₀ ≤ curv areaFun u c z →
        m * E₀ * κ ^ (1 - e) ≤ curv (logChord (ExpLaw.single q).law) u c z := by
  have WI : 0 < wI (1 / 2) := wI_pos (by norm_num)
  set k : ℝ := 1 / 8 with hk
  have hk0 : 0 < k := by norm_num [hk]
  set c1 := k ^ 4 / 16 * gainConst k 128 with hc1
  set c2 := 12 * lossConst k + 400000 / k ^ 2 with hc2
  set c3 := varConst k * (momConst 1 * 2) with hc3
  have c10 : 0 < c1 := by unfold gainConst at hc1; rw [hc1]; positivity
  have c20 : 0 < c2 := by unfold lossConst netConst at hc2; rw [hc2]; positivity
  have c30 : 0 ≤ c3 := by
    have := (momConst_pos (ω := 1) one_pos).le
    unfold varConst dirConst netConst at hc3; rw [hc3]; positivity
  refine ⟨c1 / (48 * wI (1 / 2)), by positivity, fun E₀ hE₀ => ⟨min (1 / 2) (min (c1 / 4 / (c3 + 1)) (c1 * E₀ / 4 / (c2 + 4 * c3))), by positivity,
    fun e q hq he hee κ hκ ι _ u c z hP hz hr hE => ?_⟩⟩
  classical
  have e1 : e ≤ 1 / 2 := hee.trans (min_le_left _ _)
  have e2 : e * c3 ≤ c1 / 4 := by
    have h := hee.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have e3 : e * (c2 + 4 * c3) ≤ c1 * E₀ / 4 := by
    have h := hee.trans ((min_le_right _ _).trans (min_le_right _ _))
    rwa [le_div_iff₀ (by positivity)] at h
  have L := logFunctional_logChord (ExpLaw.single q) hBM
  have LA := logFunctional_logChord (ExpLaw.single expOne) hBM
  -- the normal position
  obtain ⟨b, R, h, hR, hh, hhR, X⟩ := exists_frame hP.isBody hκ hr
  have hy : 0 < h / R := by positivity
  have hy1 : h / R ≤ 1 := (div_le_one hR).2 hhR
  set N := frameMap b R h hR.ne' hh.ne' with hN
  set y := h / R with hyd
  obtain ⟨w, d, I⟩ := exists_isImage N u
  have hQ := I.isPolygon hP
  rw [← I.image_eq c] at X
  obtain ⟨v1, d1, I1⟩ := exists_isImage (shear 0 y hy.ne') w
  have I0 : IsImage (N.trans (shear 0 y hy.ne')) u v1 (fun i => d i + d1 i) := ⟨fun i x => by
    rw [ContinuousLinearEquiv.trans_apply, I1.proj_eq, I.proj_eq, Real.exp_add]; ring⟩
  have cK : curv (logChord (ExpLaw.single q).law) v1 (fun i => c i + d i + d1 i) z = curv (logChord (ExpLaw.single q).law) u c z := by
    have := curv_similar hBM (β := 2 - e) (by linarith) q (by rw [hq]; ring) hP I0 (inv_pos.2 hR) (fun x => norm_shear_frameMap hR hh x hy.ne') z
    simpa only [add_assoc] using this
  have k4 : κ ≤ y := by have := X.div_le_one'; rwa [div_le_one hy] at this
  -- the normalization
  obtain ⟨s, hs⟩ : ∃ s : ℝ, Real.exp s = 1 / 2 := ⟨Real.log (1 / 2), Real.exp_log (by norm_num)⟩
  set c' : ι → ℝ := fun i => c i + d i + s with hc'
  have eW : wulff w c' = (1 / 2 : ℝ) • wulff w (fun i => c i + d i) := by rw [← hs, smul_wulff]
  have P' : IsPolygon w c' := hQ.add_const s
  obtain ⟨a, ha⟩ := exists_shift hz
  set m := ∑ i, weight areaFun w c' i * (z i - a) with hm
  have w0 := LA.weight_nonneg P'
  have w1 : ∑ i, weight areaFun w c' i = 1 := sum_weight_area P'
  have hm1 : |m| ≤ 1 := by
    calc |m| ≤ ∑ i, |weight areaFun w c' i * (z i - a)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, weight areaFun w c' i := Finset.sum_le_sum fun i _ => by
        rw [abs_mul, abs_of_nonneg (w0 i)]; exact mul_le_of_le_one_right (w0 i) (ha i)
      _ = 1 := w1
  choose α hα using fun i => QuotientAddGroup.mk_surjective (w i)
  have D : NetData α w c' (fun i => z i - (a + m)) k :=
    { poly := P'
      ang := hα
      k_pos := hk0
      k_le := by norm_num [hk]
      ball := fun x hx => by
        rw [eW, mem_smul_set_iff_inv_smul_mem₀ (by norm_num)]
        refine X.ball_subset hQ.isBody hκ hy ?_
        rw [mem_closedBall_zero_iff] at hx ⊢
        rw [norm_smul]; norm_num
        rw [hk] at hx; linarith
      le := fun x hx => by
        rw [eW, mem_smul_set_iff_inv_smul_mem₀ (by norm_num)] at hx
        have := X.norm_le hx
        rw [norm_smul] at this; norm_num at this
        linarith
      vel := fun i => by
        rw [← sub_sub]
        exact (abs_sub _ _).trans (by linarith [ha i])
      mean := by
        simp only [← sub_sub]
        simp only [mul_sub _ _ m, Finset.sum_sub_distrib, ← Finset.sum_mul, w1, ← hm]; ring }
  have M := energy_curv hBM h4 he e1 q hq D (M := 128) (by norm_num) (by rw [hk]; push_cast; linarith [Real.pi_le_four]) I1 hy hy1 (fun r => by
    rw [norm_shear]; simp [rayP])
  have cE : curv areaFun w c' (fun i => z i - (a + m)) = curv areaFun u c z := by
    rw [LA.curv_sub_const P', LA.curv_add hQ, I.curv_area hP]
  have cX : curv (logChord (ExpLaw.single q).law) v1 (fun i => c' i + d1 i) (fun i => z i - (a + m)) = curv (logChord (ExpLaw.single q).law) u c z := by
    rw [L.curv_sub_const (I1.isPolygon P'), ← cK, ← L.curv_add (I1.isPolygon hQ) z s]
    congr 1; funext i; simp only [hc']; ring
  rw [cE, cX] at M
  set E := curv areaFun u c z
  rw [← hc1, ← hc2] at M
  set Y := curv (logChord (ExpLaw.single q).law) u c z
  have Y0 : 0 ≤ Y := L.curv_nonneg hP z
  have E0 : 0 < E := hE₀.trans_le hE
  have we := wI_pos (e := e) (by linarith)
  have wm := wI_mono e1 (by norm_num)
  have yp : 0 < y ^ (1 - e) := by positivity
  have A1 : wA y e 1 ≤ 2 / e := by
    rw [wA_eq hy he]
    have h1 : √(1 ^ 2 + y ^ 2) ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith⟩
    have h2 : √(1 ^ 2 + y ^ 2) ^ e ≤ 2 := by
      calc _ ≤ (2 : ℝ) ^ e := Real.rpow_le_rpow (Real.sqrt_nonneg _) h1 he.le
        _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 2 := Real.rpow_one _
    have h3 : 0 < y ^ e := by positivity
    gcongr; linarith
  have p2 : (2 : ℝ) ^ e ≤ 2 := by
    have := Real.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num) (show e ≤ 1 by linarith)
    rwa [Real.rpow_one] at this
  have p2' : (0 : ℝ) < 2 ^ e := by positivity
  have M1 : (2 + e) * Y * (2 ^ e / e * 4 * (y ^ (-(1 - e)) * wI e)) ≤ 24 * wI (1 / 2) * Y / y ^ (1 - e) / e := by
    rw [Real.rpow_neg hy.le]
    calc _ = ((2 + e) * 2 ^ e * wI e) * (4 * Y / y ^ (1 - e) / e) := by field_simp
      _ ≤ (3 * 2 * wI (1 / 2)) * (4 * Y / y ^ (1 - e) / e) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        gcongr; linarith
      _ = _ := by ring
  have M2 : varConst k * e * (4 + E) * (momConst 1 * wA y e 1) ≤ e * c3 * (4 + E) / e := by
    have V0 := D.varConst_nonneg
    have m0 := (momConst_pos (ω := 1) one_pos).le
    calc _ ≤ varConst k * e * (4 + E) * (momConst 1 * (2 / e)) := by gcongr
      _ = _ := by rw [hc3]; field_simp
  have M3 : (c1 * E - e * c2) / e ≤ ((2 - e) * (c1 * E) - e * c2) / (e * (1 + e)) := by
    rw [div_le_div_iff₀ he (by positivity)]
    have t1 : 0 ≤ c1 * E := by positivity
    have : (c1 * E - e * c2) * (1 + e) ≤ (2 - e) * (c1 * E) - e * c2 := by
      have : 0 ≤ e * c2 := by positivity
      nlinarith
    nlinarith
  have M4 : (c1 * E - e * c2) / e - e * c3 * (4 + E) / e ≤ 24 * wI (1 / 2) * Y / y ^ (1 - e) / e := by linarith
  rw [← sub_div, div_le_div_iff_of_pos_right he] at M4
  have M5 : c1 * E₀ / 2 ≤ 24 * wI (1 / 2) * Y / y ^ (1 - e) := by
    have t1 : e * c3 * E ≤ c1 / 4 * E := mul_le_mul_of_nonneg_right e2 E0.le
    have t2 : c1 * E₀ ≤ c1 * E := mul_le_mul_of_nonneg_left hE c10.le
    linarith
  rw [le_div_iff₀ yp] at M5
  have M6 : κ ^ (1 - e) ≤ y ^ (1 - e) := Real.rpow_le_rpow hκ.le k4 (by linarith)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have : c1 * E₀ * κ ^ (1 - e) ≤ c1 * E₀ * y ^ (1 - e) := by gcongr
  linarith

theorem exists_curv_ge_large (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (h4 : VolumeLogBrunnMinkowski 4) (hE₀ : 0 < E₀) :
    ∃ m > 0, ∃ e₀ > 0, ∀ (e : ℝ) (q : Icc (1 : ℝ) 3), (q : ℝ) = 1 + e → 0 < e → e ≤ e₀ → ∀ κ, 0 < κ →
      ∀ (ι : Type) [Fintype ι] (u : ι → Dir) (c z : ι → ℝ), IsPolygon u c → halfOsc z = 1 → Round κ (wulff u c) → E₀ ≤ curv areaFun u c z →
        m * κ ^ (1 - e) ≤ curv (logChord (ExpLaw.single q).law) u c z := by
  obtain ⟨m, hm, h⟩ := exists_curv_ge_large_lin hBM h4
  exact ⟨m * E₀, by positivity, h E₀ hE₀⟩

/-- **The lower end for thin bodies, uniform lower bound.** The volume inequality in dimension four is used for the polygons whose
area functional does not have a small second variation. -/
theorem exists_thinLow_le_bestConst (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (h4 : VolumeLogBrunnMinkowski 4) :
    ∃ m > 0, ∃ κ₀ > 0, ∃ e₀ > 0, ∀ (e : ℝ) (q : Icc (1 : ℝ) 3), (q : ℝ) = 1 + e → 0 ≤ e → e ≤ e₀ → ∀ κ, 0 < κ → κ ≤ κ₀ →
      m * thinLow e κ ≤ bestConst (ExpLaw.single q) κ := by
  obtain ⟨s₀, hs, κ₀, hκ0, e₀, he0, H⟩ := exists_curv_ge_small hBM (ε := 1 / 4) (by norm_num)
  obtain ⟨m, hm, e₁, he1, H'⟩ := exists_curv_ge_large hBM h4 (E₀ := s₀ ^ 2 / 2) (by positivity)
  refine ⟨min (1 / 4) m, by positivity, min κ₀ (1 / 2), by positivity, min (min e₀ e₁) 1, by positivity, fun e q hq he hee κ hκ hκκ => ?_⟩
  have k1 := hκκ.trans (min_le_left _ _)
  have hκ1 : κ < 1 := by linarith [hκκ.trans (min_le_right _ _)]
  have ee0 := hee.trans ((min_le_left _ _).trans (min_le_left _ _))
  have ee1 := hee.trans ((min_le_left _ _).trans (min_le_right _ _))
  have T0 := thinLow_nonneg he hκ.le hκ1.le
  rw [(threeInfima _ hBM hκ.le hκ1).2.2]
  refine le_csInf (nonempty_polygonValues hκ.le hκ1) ?_
  rintro _ ⟨ι, _, u, c, z, hP, hr, hz, rfl⟩
  rcases he.eq_or_lt with rfl | he'
  · rw [thinLow, Real.rpow_zero, sub_self, mul_zero, mul_zero]
    exact (logFunctional_logChord (ExpLaw.single q) hBM).curv_nonneg hP z
  rcases le_or_gt (√(2 * curv areaFun u c z)) s₀ with h | h
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ T0) (H e q hq he' ee0 κ hκ k1 ι u c z hP hz hr.round h)
    have : 1 / 2 ≤ 2 / Real.pi := by rw [div_le_div_iff₀ two_pos Real.pi_pos]; linarith [Real.pi_lt_four]
    linarith [min_le_left (1 / 4) m]
  · have h' := (Real.lt_sqrt hs.le).1 h
    refine le_trans ?_ (H' e q hq he' ee1 κ hκ ι u c z hP hz hr.round (by linarith))
    refine mul_le_mul (min_le_right _ _) ?_ T0 hm.le
    refine mul_le_of_le_one_right (by positivity) ?_
    have : 0 < κ ^ e := by positivity
    linarith

/-- **The lower end for thin bodies, sharp lower bound when `e * log (1 / κ)` is small.** The volume inequality in dimension four is used
for the polygons whose area functional does not have a small second variation. -/
theorem exists_sharp_thinLow_le_bestConst (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (h4 : VolumeLogBrunnMinkowski 4) (hε : 0 < ε) :
    ∃ δ > 0, ∀ (e : ℝ) (q : Icc (1 : ℝ) 3), (q : ℝ) = 1 + e → 0 ≤ e → e ≤ δ → ∀ κ, 0 < κ → κ ≤ δ → e * -Real.log κ ≤ δ →
      (2 / Real.pi - ε) * thinLow e κ ≤ bestConst (ExpLaw.single q) κ := by
  obtain ⟨s₀, hs, κ₀, hκ0, e₀, he0, H⟩ := exists_curv_ge_small hBM hε
  obtain ⟨m, hm, e₁, he1, H'⟩ := exists_curv_ge_large hBM h4 (E₀ := s₀ ^ 2 / 2) (by positivity)
  refine ⟨min (min κ₀ (1 / 2)) (min (min e₀ e₁) m), by positivity, fun e q hq he hee κ hκ hκκ hl => ?_⟩
  have k1 := hκκ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hκ1 : κ < 1 := by linarith [hκκ.trans ((min_le_left _ _).trans (min_le_right _ _))]
  have ee0 := hee.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have ee1 := hee.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have l1 := hl.trans ((min_le_right _ _).trans (min_le_right _ _))
  have T0 := thinLow_nonneg he hκ.le hκ1.le
  rw [(threeInfima _ hBM hκ.le hκ1).2.2]
  refine le_csInf (nonempty_polygonValues hκ.le hκ1) ?_
  rintro _ ⟨ι, _, u, c, z, hP, hr, hz, rfl⟩
  rcases he.eq_or_lt with rfl | he'
  · rw [thinLow, Real.rpow_zero, sub_self, mul_zero, mul_zero]
    exact (logFunctional_logChord (ExpLaw.single q) hBM).curv_nonneg hP z
  rcases le_or_gt (√(2 * curv areaFun u c z)) s₀ with h | h
  · exact H e q hq he' ee0 κ hκ k1 ι u c z hP hz hr.round h
  · have h' := (Real.lt_sqrt hs.le).1 h
    refine le_trans ?_ (H' e q hq he' ee1 κ hκ ι u c z hP hz hr.round (by linarith))
    have hpi1 : 2 / Real.pi ≤ 1 := by rw [div_le_one Real.pi_pos]; exact Real.two_le_pi
    calc _ ≤ 1 * thinLow e κ := mul_le_mul_of_nonneg_right (by linarith) T0
      _ = κ ^ (1 - e) * (1 - κ ^ e) := one_mul _
      _ ≤ κ ^ (1 - e) * m := mul_le_mul_of_nonneg_left ((one_sub_rpow_le hκ e).trans l1) (by positivity)
      _ = _ := mul_comm _ _

end InverseConstants
