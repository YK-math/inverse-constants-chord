/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module


public import InverseConstants.MiddleGain
public import InverseConstants.LowUniform

/-!
# The sharp lower end for thin bodies
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal Pointwise

namespace InverseConstants

variable {ι : Type} {z : ι → ℝ} {k ε E₀ E₁ κ : ℝ}

/-- The normalized polygon of a thin polygon and its image. -/
theorem exists_rayData [Fintype ι] [DecidableEq ι] (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (hκ : 0 < κ) {u : ι → Dir} {c z : ι → ℝ}
    (hP : IsPolygon u c) (hz : halfOsc z = 1) (hr : Round κ (wulff u c)) :
    ∃ (α : ι → ℝ) (w v : ι → Dir) (c' z' ε' : ι → ℝ) (y : ℝ) (T : Plane ≃L[ℝ] Plane), RayData α w v c' z' ε' (1 / 8) y T ∧ halfOsc z' = 1 ∧ κ ≤ y ∧
      (∀ x ∈ wulff w c', (!₂[0, κ / y * x 0] : Plane) ∈ wulff w c') ∧ curv areaFun w c' z' = curv areaFun u c z ∧
      ∀ (e : ℝ) (q : Icc (1 : ℝ) 3), (q : ℝ) = 1 + e → 0 < e →
        curv (logChord (ExpLaw.single q).law) v (fun i => c' i + ε' i) z' = curv (logChord (ExpLaw.single q).law) u c z := by
  have LA := logFunctional_logChord (ExpLaw.single expOne) hBM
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
  have k4 : κ ≤ y := by have := X.div_le_one'; rwa [div_le_one hy] at this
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
  have D : NetData α w c' (fun i => z i - (a + m)) (1 / 8) :=
    { poly := P'
      ang := hα
      k_pos := by norm_num
      k_le := by norm_num
      ball := fun x hx => by
        rw [eW, mem_smul_set_iff_inv_smul_mem₀ (by norm_num)]
        refine X.ball_subset hQ.isBody hκ hy ?_
        rw [mem_closedBall_zero_iff] at hx ⊢
        rw [norm_smul]; norm_num
        linarith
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
  refine ⟨α, w, v1, c', fun i => z i - (a + m), d1, y, shear 0 y hy.ne', ⟨D, I1, hy, hy1, fun r => ?_⟩, ?_, k4, fun x hx => ?_, ?_, fun e q hq he => ?_⟩
  · rw [norm_shear]; simp [rayP]
  · have ne : Nonempty ι := by
      by_contra h
      rw [not_nonempty_iff] at h
      rw [halfOsc, Real.iSup_of_isEmpty, Real.iInf_of_isEmpty] at hz; norm_num at hz
    rw [halfOsc] at hz ⊢
    have e1 := ciSup_sub (Set.finite_range z).bddAbove (a + m)
    have e2 := ciInf_sub (Set.finite_range z).bddBelow (a + m)
    rw [← e1, ← e2]; linarith
  · rw [eW, mem_smul_set_iff_inv_smul_mem₀ (by norm_num)] at hx ⊢
    have h1 := (X.coord _ hx).1
    have h2 := hQ.isBody.convex X.pt3 (hQ.isBody.symm _ X.pt3) (a := (1 + ((1 / 2 : ℝ)⁻¹ • x) 0) / 2) (b := (1 - ((1 / 2 : ℝ)⁻¹ • x) 0) / 2)
      (by linarith [(abs_le.1 h1).1]) (by linarith [(abs_le.1 h1).2]) (by ring)
    convert h2 using 1
    ext i; fin_cases i
    · simp
    · simp; ring
  · rw [LA.curv_sub_const P', LA.curv_add hQ, I.curv_area hP]
  · have L := logFunctional_logChord (ExpLaw.single q) hBM
    have cK : curv (logChord (ExpLaw.single q).law) v1 (fun i => c i + d i + d1 i) z = curv (logChord (ExpLaw.single q).law) u c z := by
      have := curv_similar hBM (β := 2 - e) (by linarith) q (by rw [hq]; ring) hP I0 (inv_pos.2 hR) (fun x => norm_shear_frameMap hR hh x hy.ne') z
      simpa only [add_assoc] using this
    rw [L.curv_sub_const (I1.isPolygon P'), ← cK, ← L.curv_add (I1.isPolygon hQ) z s]
    congr 1; funext i; simp only [hc']; ring

/-- The two sizes of the vertical chord give the power of the ratio. -/
lemma rpow_le_height {y e k : ℝ} (hκ : 0 < κ) (hk : 0 < k) (hk1 : k ≤ 1) (hy : 0 < y) (he : 0 ≤ e) (he1 : e ≤ 1) :
    κ ^ (1 - e) * k ^ e ≤ max (κ / y) k * y ^ (1 - e) := by
  have e1 : k ^ (1 - e) * k ^ e = k := by rw [← Real.rpow_add hk]; simp
  rcases le_total (κ / k) y with h | h
  · calc κ ^ (1 - e) * k ^ e = (κ / k) ^ (1 - e) * (k ^ (1 - e) * k ^ e) := by
          rw [Real.div_rpow hκ.le hk.le]; field_simp
      _ = k * (κ / k) ^ (1 - e) := by rw [e1, mul_comm]
      _ ≤ _ := by gcongr; exact le_max_right _ _
  · have h2 : y ^ e ≤ (κ / k) ^ e := by gcongr
    have ye : 0 < y ^ e := by positivity
    have h3 : κ / y * y ^ (1 - e) = κ / y ^ e := by rw [Real.rpow_sub hy, Real.rpow_one]; field_simp
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    rw [h3, le_div_iff₀ ye]
    calc _ ≤ κ ^ (1 - e) * k ^ e * (κ / k) ^ e := by gcongr
      _ = κ ^ (1 - e) * κ ^ e := by rw [Real.div_rpow hκ.le hk.le]; field_simp
      _ = κ := by rw [← Real.rpow_add hκ]; simp

/-- The losses in the constant. -/
lemma sharp_algebra {P ε ε₀ T K M f : ℝ} (hP0 : 0 < P) (hP1 : P ≤ 1) (ε0 : 0 < ε) (ε2 : ε ≤ 1 / 2) (ε4 : 4 * ε ≤ ε₀) (T0 : 0 ≤ T) (T1 : T ≤ K)
    (g1 : K * (1 - ε) ≤ M) (f1 : 1 - ε ≤ f) : (P - ε₀) * T ≤ P * (1 - ε) * f * ((1 - ε) * M) := by
  have g0 : 0 < 1 - ε := by linarith
  have K0 : 0 ≤ K := T0.trans T1
  have b : 1 - 4 * ε ≤ (1 - ε) * (1 - ε) * ((1 - ε) * (1 - ε)) := by
    have : 1 - 2 * ε ≤ (1 - ε) * (1 - ε) := by nlinarith
    nlinarith
  have c : P - ε₀ ≤ P * ((1 - ε) * (1 - ε) * ((1 - ε) * (1 - ε))) := by
    have : P * (1 - 4 * ε) ≤ P * ((1 - ε) * (1 - ε) * ((1 - ε) * (1 - ε))) := by gcongr
    nlinarith
  calc (P - ε₀) * T ≤ (P * ((1 - ε) * (1 - ε) * ((1 - ε) * (1 - ε)))) * T := mul_le_mul_of_nonneg_right c T0
    _ ≤ (P * ((1 - ε) * (1 - ε) * ((1 - ε) * (1 - ε)))) * K := by gcongr
    _ = (P * (1 - ε) * (1 - ε)) * ((1 - ε) * (K * (1 - ε))) := by ring
    _ ≤ _ := by have f0 : 0 < f := g0.trans_le f1; gcongr

-- The proof distinguishes five regions, each with its own constants.
set_option maxHeartbeats 1000000 in
/-- **The sharp lower end for thin bodies.** The constant `2 / π` holds uniformly in the exponent and in the ratio. -/
theorem thinLowBound_two_div_pi (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (h4 : VolumeLogBrunnMinkowski 4) : ThinLowBound (2 / Real.pi) := by
  intro ε₀ hε₀
  have hpi1 : 2 / Real.pi ≤ 1 := by rw [div_le_one Real.pi_pos]; exact Real.two_le_pi
  have hpi0 : 0 < 2 / Real.pi := by positivity
  obtain ⟨s₀, hs, κ₀, hκ0, e₁, he1, H⟩ := exists_curv_ge_small hBM hε₀
  obtain ⟨m, hm, HL⟩ := exists_curv_ge_large_lin hBM h4
  obtain ⟨e₂, he2, HL⟩ := HL (1 / m) (by positivity)
  set ε := min (ε₀ / 4) (1 / 2) with hε
  have ε0 : 0 < ε := by positivity
  have ε2 : ε ≤ 1 / 2 := min_le_right _ _
  have ε4 : 4 * ε ≤ ε₀ := by have := min_le_left (ε₀ / 4) (1 / 2); linarith
  obtain ⟨n, n0, r₁, r0, e₃, he3, he32, HM⟩ := exists_middle_ge (k := 1 / 8) (E₀ := 1 / m) (E₁ := s₀ ^ 2 / 2) hBM (by norm_num) (by norm_num) (by positivity)
    (by positivity) ε0 ε2
  -- the power of the inner radius
  obtain ⟨e₄, he4, Hk⟩ : ∃ e₄ > (0 : ℝ), ∀ e : ℝ, 0 ≤ e → e ≤ e₄ → 1 - ε ≤ (1 / 8 : ℝ) ^ e := by
    have : Tendsto (fun e : ℝ => (1 / 8 : ℝ) ^ e) (𝓝 0) (𝓝 ((1 / 8 : ℝ) ^ (0 : ℝ))) :=
      (Real.continuousAt_const_rpow (by norm_num)).tendsto
    rw [Real.rpow_zero] at this
    obtain ⟨d, hd, h⟩ := Metric.eventually_nhds_iff.1 (this.eventually (eventually_gt_nhds (show 1 - ε < 1 by linarith)))
    refine ⟨d / 2, by positivity, fun e h0 h1 => (h ?_).le⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]; linarith
  -- the logarithm
  obtain ⟨κ₁, hκ1, Hl⟩ : ∃ κ₁ > 0, ∀ κ, 0 < κ → κ ≤ κ₁ → √κ * -Real.log κ ≤ n := by
    have : Tendsto (fun x : ℝ => Real.log x * x ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := tendsto_log_mul_rpow_nhdsGT_zero (by norm_num)
    obtain ⟨d, hd, h⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 (this.eventually (eventually_gt_nhds (show -n < 0 by linarith)))
    have hd : 0 < d := hd
    refine ⟨d / 2, by positivity, fun κ h0 h1 => ?_⟩
    have := h (show κ ∈ Ioo 0 d from ⟨h0, by linarith⟩)
    have : -n < Real.log κ * κ ^ (1 / 2 : ℝ) := this
    rw [Real.sqrt_eq_rpow]; linarith
  set y₀ := √ε * r₁ with hy0
  have y00 : 0 < y₀ := by positivity
  set C := 2 / Real.pi * (1 / 2) * (r₁ ^ 2 / (r₁ ^ 2 + 1)) * (1 / 2 * (1 / 8) * y₀) with hC
  have C0 : 0 < C := by positivity
  refine ⟨min (min (min κ₀ κ₁) (min (1 / 2) (C ^ 2))) (min (min e₁ e₂) (min e₃ e₄)), by positivity, fun e q hq he hee κ hκ hκκ => ?_⟩
  have k1 := hκκ.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have k2 := hκκ.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have k3 := hκκ.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have k4 := hκκ.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have j1 := hee.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have j2 := hee.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have j3 := hee.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have j4 := hee.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hκ1 : κ < 1 := by linarith
  have e12 : e ≤ 1 / 2 := j3.trans he32
  have T0 := thinLow_nonneg he hκ.le hκ1.le
  have K0 : 0 < κ ^ (1 - e) := by positivity
  have T1 : thinLow e κ ≤ κ ^ (1 - e) := by
    rw [thinLow]; exact mul_le_of_le_one_right K0.le (by linarith [Real.rpow_nonneg hκ.le e])
  rw [(threeInfima _ hBM hκ.le hκ1).2.2]
  refine le_csInf (nonempty_polygonValues hκ.le hκ1) ?_
  rintro _ ⟨ι, _, u, c, z, hP, hr, hz, rfl⟩
  have L := logFunctional_logChord (ExpLaw.single q) hBM
  rcases he.eq_or_lt with rfl | he'
  · rw [thinLow, Real.rpow_zero, sub_self, mul_zero, mul_zero]
    exact L.curv_nonneg hP z
  rcases le_or_gt (√(2 * curv areaFun u c z)) s₀ with h | h
  · exact H e q hq he' j1 κ hκ k1 ι u c z hP hz hr.round h
  have hE1 : s₀ ^ 2 / 2 ≤ curv areaFun u c z := by have := (Real.lt_sqrt hs.le).1 h; linarith
  rcases le_total (1 / m) (curv areaFun u c z) with hE | hE
  · have := HL e q hq he' j2 κ hκ ι u c z hP hz hr.round hE
    rw [mul_one_div_cancel hm.ne', one_mul] at this
    refine le_trans ?_ this
    calc _ ≤ 1 * thinLow e κ := mul_le_mul_of_nonneg_right (by linarith) T0
      _ ≤ _ := by rw [one_mul]; exact T1
  classical
  obtain ⟨α, w, v, c', z', ε', y, T, R, hz', hκy, hvert, cA, cE⟩ := exists_rayData hBM hκ hP hz hr.round
  have y0 := R.y_pos
  have D := R.data
  have hϱ : ∀ x ∈ wulff w c', (!₂[0, max (κ / y) (1 / 8) * x 0] : Plane) ∈ wulff w c' := fun x hx => by
    rcases le_total (κ / y) (1 / 8) with h | h
    · rw [max_eq_right h]
      refine D.ball ?_
      have h1 := (PiLp.norm_apply_le x 0).trans (D.le x hx)
      rw [Real.norm_eq_abs] at h1
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_zero, Real.norm_eq_abs, sq_abs]
      refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
      have := (abs_le.1 h1)
      nlinarith
    · rw [max_eq_left h]; exact hvert x hx
  have M := HM e q hq he' j3 ι α w v c' z' ε' y T R hz' (by rw [cA]; exact hE) (by rw [cA]; exact hE1) (max (κ / y) (1 / 8)) (le_max_right _ _)
    (max_le ((div_le_one y0).2 hκy) (by norm_num)) hϱ
  rw [cE e q hq he'] at M
  rcases M with M | M
  · refine le_trans ?_ M
    calc _ ≤ 1 * thinLow e κ := mul_le_mul_of_nonneg_right (by linarith) T0
      _ ≤ e * (√κ * -Real.log κ) := by rw [one_mul]; exact thinLow_le he e12 hκ hκ1.le
      _ ≤ e * n := by gcongr; exact Hl κ hκ k2
      _ = _ := mul_comm _ _
  refine le_trans ?_ M
  rcases le_or_gt y y₀ with hy | hy
  · -- the thin direction is short after normalization
    have f1 : 1 - ε ≤ r₁ ^ 2 / (r₁ ^ 2 + y ^ 2) := by
      have : y ^ 2 ≤ ε * r₁ ^ 2 := by
        calc y ^ 2 ≤ y₀ ^ 2 := by gcongr
          _ = _ := by rw [hy0, mul_pow, Real.sq_sqrt ε0.le]
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg y, mul_nonneg ε0.le (sq_nonneg y)]
    have f2 := rpow_le_height (k := 1 / 8) hκ (by norm_num) (by norm_num) y0 he (by linarith)
    have f3 := Hk e he j4
    have g0 : 0 < 1 - ε := by linarith
    have g1 : κ ^ (1 - e) * (1 - ε) ≤ max (κ / y) (1 / 8) * y ^ (1 - e) := (by gcongr : _ ≤ κ ^ (1 - e) * (1 / 8 : ℝ) ^ e).trans f2
    have g2 := sharp_algebra (f := r₁ ^ 2 / (r₁ ^ 2 + y ^ 2)) hpi0 hpi1 ε0 ε2 ε4 T0 T1 g1 f1
    rw [mul_assoc (1 - ε)]; exact g2
  · -- the thin direction is not short
    have hy1 := R.y_le
    have s1 : κ ^ (1 - e) ≤ √κ := by
      rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_ge hκ hκ1.le (by linarith)
    have s2 : √κ ≤ C := Real.sqrt_le_iff.2 ⟨C0.le, k4⟩
    have s3 : y₀ ≤ y ^ (1 - e) := by
      refine hy.le.trans ?_
      calc y = y ^ (1 : ℝ) := (Real.rpow_one y).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge y0 hy1 (by linarith)
    have s4 : r₁ ^ 2 / (r₁ ^ 2 + 1) ≤ r₁ ^ 2 / (r₁ ^ 2 + y ^ 2) := by
      gcongr; nlinarith
    have g0 : 1 / 2 ≤ 1 - ε := by linarith
    calc (2 / Real.pi - ε₀) * thinLow e κ ≤ 1 * thinLow e κ := mul_le_mul_of_nonneg_right (by linarith) T0
      _ ≤ C := by rw [one_mul]; exact T1.trans (s1.trans s2)
      _ ≤ _ := by
        rw [hC]
        have : (1 : ℝ) / 8 ≤ max (κ / y) (1 / 8) := le_max_right _ _
        gcongr

end InverseConstants
