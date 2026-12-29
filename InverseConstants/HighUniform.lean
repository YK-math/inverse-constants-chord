/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.ThinCompare
public import InverseConstants.ThinFrame
public import InverseConstants.UpperAsym

@[expose] public section

/-!
# The best constant at exponents close to three, uniformly in the ratio

The lower bound by the rectangles holds with a factor `1 - ε` which does not depend on the ratio.
-/

open Set Filter Topology MeasureTheory

namespace InverseConstants

variable {ι : Type} [Fintype ι] {u : ι → Dir} {c z : ι → ℝ} {K : Set Plane} {κ κ' ε : ℝ}

lemma bestConst_le_curv (P : ExpLaw) (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (hκ : 0 ≤ κ) (hκ1 : κ < 1) (hP : IsPolygon u c)
    (hr : StrictRound κ (wulff u c)) (hz : halfOsc z = 1) : bestConst P κ ≤ curv (logChord P.law) u c z := by
  rw [(threeInfima P hBM hκ hκ1).2.2]
  exact polygonBound_sInf (logFunctional_logChord P hBM) κ hP hr z hz

lemma StrictRound.round (h : StrictRound κ K) : Round κ K := fun θ φ => (h θ φ).le

lemma Round.strict (hK : IsBody K) (h : Round κ K) (h' : κ' < κ) : StrictRound κ' K := fun θ φ =>
  (mul_lt_mul_of_pos_right h' (hK.supp_pos θ)).trans_le (h θ φ)

lemma Round.anti (hK : IsBody K) (h : Round κ K) (h' : κ' ≤ κ) : Round κ' K := fun θ φ =>
  (mul_le_mul_of_nonneg_right h' (hK.supp_pos θ).le).trans (h θ φ)

/-- The elementary part of the estimate for thin polygons. -/
lemma thin_final {y ρ β A B C κ κ' : ℝ} (hy : 0 < y) (hyρ : y ≤ ρ) (hρ1 : ρ ≤ 1) (hκ : 0 < κ) (hβ : 0 < β) (hβ1 : β ≤ 1) (hC : 0 ≤ C)
    (h1 : ρ / 8 ≤ κ') (h2 : ρ * (κ / y) / (1 + ρ ^ 2) ≤ κ') (hB : 0 ≤ B)
    (h : B ≤ (ρ / 8) ^ β / (1 + ρ ^ 2) * ((1 - C * β) * A - 8 * C * β / ρ)) :
    β * B * κ ^ (1 - β) ≤ (y / ρ) ^ (1 - β) * (1 - C * β) * (β * A * κ') - C * β ^ 2 * y ^ (1 - β) := by
  have hρ : 0 < ρ := hy.trans_le hyρ
  have hκ' : 0 < κ' := lt_of_lt_of_le (by positivity) h1
  have b1 : 0 ≤ 1 - β := by linarith
  set D := (1 - C * β) * A - 8 * C * β / ρ with hD
  have p1 : 0 < (ρ / 8) ^ β / (1 + ρ ^ 2) := by positivity
  have D0 : 0 ≤ D := by
    by_contra h'
    have := mul_neg_of_pos_of_neg p1 (not_le.1 h')
    linarith
  have a0 : 0 < (y / ρ) ^ (1 - β) := by positivity
  have e1 : y ^ (1 - β) ≤ (y / ρ) ^ (1 - β) * (8 * κ' / ρ) := by
    have i1 : y ^ (1 - β) ≤ (y / ρ) ^ (1 - β) := Real.rpow_le_rpow hy.le (le_div_self hy.le hρ hρ1) b1
    have i2 : 1 ≤ 8 * κ' / ρ := by rw [le_div_iff₀ hρ]; linarith
    exact i1.trans (le_mul_of_one_le_right a0.le i2)
  have e2 : κ ^ (1 - β) * ((ρ / 8) ^ β / (1 + ρ ^ 2)) ≤ (y / ρ) ^ (1 - β) * κ' := by
    have i1 : (y / ρ) ^ (1 - β) * κ' = (y / ρ * κ') ^ (1 - β) * κ' ^ β := by
      rw [Real.mul_rpow (by positivity) hκ'.le, mul_assoc, ← Real.rpow_add hκ']; simp
    have i2 : κ / (1 + ρ ^ 2) ≤ y / ρ * κ' := by
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h2 (by positivity))
      field_simp
    have i3 : κ ^ (1 - β) / (1 + ρ ^ 2) ≤ (κ / (1 + ρ ^ 2)) ^ (1 - β) := by
      rw [Real.div_rpow hκ.le (by positivity)]
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      calc (1 + ρ ^ 2) ^ (1 - β) ≤ (1 + ρ ^ 2) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by nlinarith) (by linarith)
        _ = _ := Real.rpow_one _
    rw [i1]
    calc _ = κ ^ (1 - β) / (1 + ρ ^ 2) * (ρ / 8) ^ β := by ring
      _ ≤ _ := mul_le_mul (i3.trans (Real.rpow_le_rpow (by positivity) i2 b1)) (Real.rpow_le_rpow (by positivity) h1 hβ.le) (by positivity) (by positivity)
  have k0 : 0 < κ ^ (1 - β) := by positivity
  calc β * B * κ ^ (1 - β) ≤ β * ((ρ / 8) ^ β / (1 + ρ ^ 2) * D) * κ ^ (1 - β) := by gcongr
    _ = β * D * (κ ^ (1 - β) * ((ρ / 8) ^ β / (1 + ρ ^ 2))) := by ring
    _ ≤ β * D * ((y / ρ) ^ (1 - β) * κ') := by gcongr
    _ = (y / ρ) ^ (1 - β) * (1 - C * β) * (β * A * κ') - C * β ^ 2 * ((y / ρ) ^ (1 - β) * (8 * κ' / ρ)) := by rw [hD]; ring
    _ ≤ _ := by
      have := mul_le_mul_of_nonneg_left e1 (by positivity : 0 ≤ C * β ^ 2)
      linarith

/-- The velocity may be assumed to have absolute value at most one. -/
lemma exists_shift (hz : halfOsc z = 1) : ∃ a, ∀ i, |z i - a| ≤ 1 := by
  have : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp [halfOsc] at hz
  obtain ⟨i, j, hi, hj, e⟩ := exists_halfOsc_eq z
  refine ⟨(z i + z j) / 2, fun k => ?_⟩
  rw [hz] at e
  rw [abs_le]; constructor <;> linarith [hi k, hj k]

set_option maxHeartbeats 1000000 in
-- the proof follows several constants at the same time
/-- **The lower bound for small ratios.** -/
theorem exists_high_thin (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (h4 : VolumeLogBrunnMinkowski 4) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ κ₀ > 0, ∃ b₀ > 0, ∀ q : Icc (1 : ℝ) 3, 0 < 3 - (q : ℝ) → 3 - (q : ℝ) ≤ b₀ → ∀ κ, 0 < κ → κ ≤ κ₀ →
      (1 - ε) * ((3 - q) * dPlus (sideRatio κ) * sideRatio κ ^ (3 - (q : ℝ))) ≤ bestConst (ExpLaw.single q) κ := by
  have hpi := Real.pi_gt_three
  have hpi4 := Real.pi_lt_four
  set g := Real.pi / 3 with hg
  have g1 : 1 < g := by rw [hg]; linarith
  have g2 : g < 2 := by rw [hg]; linarith
  have r2 : (1 : ℝ) / 2 ≤ 1 / √2 := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  set δ := ε / 16 with hδ
  have δ0 : 0 < δ := by positivity
  have δ1 : δ ≤ 1 / 16 := by rw [hδ]; linarith
  obtain ⟨κ₁, hκ₁, near⟩ := exists_dPlus_near δ0
  rw [← hg] at near
  set ρ := min (ε / 2) κ₁ with hρd
  have ρ0 : 0 < ρ := by positivity
  have ρε : ρ ≤ ε / 2 := min_le_left _ _
  have ρ1 : ρ ≤ 1 / 2 := by linarith
  have ρκ : ρ ≤ κ₁ := min_le_right _ _
  set v := volume.real (Metric.closedBall (0 : Plane) (1 / 4)) / 2 with hv
  have v0 : 0 < v := by
    have : 0 < volume.real (Metric.closedBall (0 : Plane) (1 / 4)) :=
      ENNReal.toReal_pos (Metric.measure_closedBall_pos _ _ (by norm_num)).ne' measure_closedBall_lt_top.ne
    positivity
  obtain ⟨C, C0, cmp⟩ := exists_thin_compare hBM v0 ρ0 (by linarith)
  obtain ⟨b₂, hb₂, high⟩ := exists_le_bestConst_high hBM h4 (k := (1 - δ) * (ρ / 8)) (ε := δ * ((1 - δ) * (ρ / 8)))
    (by have : 0 < 1 - δ := by linarith
        positivity) (by have : 0 < 1 - δ := by linarith
                        positivity)
  set A := (g - 2 * δ) * (1 - δ) with hA
  set B := (1 - ε) * (g + δ) with hB
  have A1 : g - 4 * δ ≤ A := by rw [hA]; nlinarith
  have B0 : 0 ≤ B := mul_nonneg (by linarith) (by linarith)
  have hF0 : B < A / (1 + ρ ^ 2) := by
    rw [lt_div_iff₀ (by positivity)]
    have h1 : ρ ^ 2 ≤ ε / 4 := by nlinarith
    have h2 : B ≤ g - ε + δ := by rw [hB]; nlinarith
    calc B * (1 + ρ ^ 2) ≤ B * (1 + ε / 4) := by gcongr
      _ < A := by rw [hB] at *; nlinarith
  have hF : ∀ᶠ β : ℝ in 𝓝 0, B < (ρ / 8) ^ β / (1 + ρ ^ 2) * ((1 - C * β) * A - 8 * C * β / ρ) := by
    have c1 : ContinuousAt (fun β : ℝ => (ρ / 8) ^ β / (1 + ρ ^ 2) * ((1 - C * β) * A - 8 * C * β / ρ)) 0 := by
      have : ContinuousAt (fun β : ℝ => (ρ / 8) ^ β) 0 := Real.continuousAt_const_rpow (by positivity)
      fun_prop
    refine c1.eventually (lt_mem_nhds ?_)
    simpa [div_eq_inv_mul] using hF0
  obtain ⟨b₁, hb₁, hF⟩ := Metric.eventually_nhds_iff.1 hF
  refine ⟨min ((ρ / 16) ^ 2) (min κ₁ (1 / 2)), by positivity, min (b₁ / 2) (min b₂ (min (1 / 8) (1 / (C + 1)))), by positivity, ?_⟩
  intro q hβ hβb κ hκ hκ0
  set β := 3 - (q : ℝ) with hβd
  have t1 : β ≤ b₁ / 2 := hβb.trans (min_le_left _ _)
  have t2 : β ≤ b₂ := hβb.trans ((min_le_right _ _).trans (min_le_left _ _))
  have t3 : β ≤ 1 / 8 := hβb.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have t4 : β ≤ 1 / (C + 1) := hβb.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have k1 : κ ≤ (ρ / 16) ^ 2 := hκ0.trans (min_le_left _ _)
  have k2 : κ ≤ κ₁ := hκ0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have k3 : κ ≤ 1 / 2 := hκ0.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hq : (q : ℝ) = 3 - β := by rw [hβd]; ring
  have Cβ : 0 ≤ 1 - C * β := by
    rw [le_div_iff₀ (by positivity)] at t4; nlinarith
  have hFβ := hF (y := β) (by rw [Real.dist_eq, sub_zero, abs_of_pos hβ]; linarith)
  -- the upper bound of the target
  have target : (1 - ε) * (β * dPlus (sideRatio κ) * sideRatio κ ^ β) ≤ β * B * κ ^ (1 - β) := by
    have d1 : dPlus (sideRatio κ) ≤ (g + δ) * κ := by have := (abs_le.1 (near κ hκ k2)).2; linarith
    have H1 : sideRatio κ ≤ κ⁻¹ := by
      rw [sideRatio, Real.sqrt_le_left (by positivity)]; linarith
    have H2 : sideRatio κ ^ β ≤ κ⁻¹ ^ β := Real.rpow_le_rpow (Real.sqrt_nonneg _) H1 hβ.le
    have e : κ ^ (1 - β) = κ * κ⁻¹ ^ β := by
      rw [Real.inv_rpow hκ.le, ← Real.rpow_neg hκ.le, sub_eq_add_neg, Real.rpow_add hκ, Real.rpow_one]
    calc _ ≤ (1 - ε) * (β * ((g + δ) * κ) * κ⁻¹ ^ β) := by
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          exact mul_le_mul (mul_le_mul_of_nonneg_left d1 hβ.le) H2 (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
            (by have : 0 < g + δ := by linarith
                positivity)
      _ = _ := by rw [e, hB]; ring
  refine target.trans ?_
  have hκ1 : κ < 1 := by linarith
  rw [(threeInfima _ hBM hκ.le hκ1).2.2]
  refine le_csInf (nonempty_polygonValues hκ.le hκ1) ?_
  rintro _ ⟨ι, _, u, c, z, hP, hr, hz, rfl⟩
  -- the bound at bodies with a ratio bounded from below
  have HB : ∀ {w : ι → Dir} {c' : ι → ℝ} {κ' : ℝ}, IsPolygon w c' → Round κ' (wulff w c') → ρ / 8 ≤ κ' → κ' ≤ ρ →
      β * A * κ' ≤ curv (logChord (ExpLaw.single q).law) w c' z := fun {w c' κ'} hP' hr' l1 l2 => by
    have p : 0 < κ' := lt_of_lt_of_le (by positivity) l1
    have d : 0 < 1 - δ := by linarith
    have s1 : (1 - δ) * κ' < κ' := by nlinarith
    have s2 : (1 - δ) * κ' ≤ κ₁ := by linarith
    refine le_trans ?_ (bestConst_le_curv (κ := (1 - δ) * κ') _ hBM (by positivity) (by linarith) hP' (hr'.strict hP'.isBody s1) hz)
    refine le_trans ?_ (high q t2 _ (by gcongr) (by linarith))
    have n := (abs_le.1 (near ((1 - δ) * κ') (by positivity) s2)).1
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hβ.le
    have : δ * ((1 - δ) * (ρ / 8)) ≤ δ * ((1 - δ) * κ') := by gcongr
    rw [hA]; nlinarith
  obtain ⟨b, R, h, hR, hh, hhR, X⟩ := exists_frame hP.isBody hκ hr.round
  have hy : 0 < h / R := by positivity
  have hy1 : h / R ≤ 1 := (div_le_one hR).2 hhR
  set N := frameMap b R h hR.ne' hh.ne' with hN
  set y := h / R with hyd
  obtain ⟨w, e, I⟩ := exists_isImage N u
  have hQ := I.isPolygon hP
  rw [← I.image_eq c] at X
  obtain ⟨v1, e1, I1⟩ := exists_isImage (shear 0 y hy.ne') w
  have I0 : IsImage (N.trans (shear 0 y hy.ne')) u v1 (fun i => e i + e1 i) := ⟨fun i x => by
    rw [ContinuousLinearEquiv.trans_apply, I1.proj_eq, I.proj_eq, Real.exp_add]; ring⟩
  have cK : curv (logChord (ExpLaw.single q).law) v1 (fun i => c i + e i + e1 i) z = curv (logChord (ExpLaw.single q).law) u c z := by
    have := curv_similar hBM (by linarith) q hq hP I0 (inv_pos.2 hR) (fun x => norm_shear_frameMap hR hh x hy.ne') z
    simpa only [add_assoc] using this
  rw [← cK]
  have P1 := I1.isPolygon hQ
  have k4 : κ / y ≤ 1 := X.div_le_one'
  rcases le_total y ρ with hyρ | hyρ
  · obtain ⟨v2, e2, I2⟩ := exists_isImage (shear 0 ρ ρ0.ne') w
    have P2 := I2.isPolygon hQ
    have r2 := X.round_image ρ0 (by linarith) hκ hy (by rw [← I2.image_eq]; exact P2.isBody)
    rw [← I2.image_eq] at r2
    have l2 : max (ρ / 8) (ρ * (κ / y) / (1 + ρ ^ 2)) ≤ ρ := by
      refine max_le (by linarith) ?_
      rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg ρ, mul_pos ρ0 (sq_pos_of_pos ρ0)]
    have X2 := HB P2 r2 (le_max_left _ _) l2
    obtain ⟨a, ha⟩ := exists_shift hz
    have L := logFunctional_logChord (ExpLaw.single q) hBM
    have main := cmp q hq hβ t3 hy hyρ hQ (fun x hx => X.norm_le hx) (by
      rw [hv, mul_div_cancel₀ _ (two_ne_zero)]
      exact measureReal_mono (X.ball_subset hQ.isBody hκ hy) hQ.isBody.compact.measure_lt_top.ne) ha I1 I2
    rw [L.curv_sub_const P1, L.curv_sub_const P2] at main
    refine le_trans ?_ main
    refine (thin_final hy hyρ (by linarith) hκ hβ (by linarith) C0 (le_max_left _ _) (le_max_right _ _) B0 hFβ.le).trans ?_
    have a0 : 0 ≤ (y / ρ) ^ (1 - β) * (1 - C * β) := by positivity
    have := mul_le_mul_of_nonneg_left X2 a0
    linarith
  · have r1 := X.round_image hy hy1 hκ hy (by rw [← I1.image_eq]; exact P1.isBody)
    rw [← I1.image_eq] at r1
    have X1 := HB P1 (r1.anti P1.isBody (κ' := ρ / 8) (le_trans (by linarith) (le_max_left _ _))) le_rfl (by linarith)
    refine le_trans ?_ X1
    have s1 : κ ^ (1 - β) ≤ ρ / 16 := by
      calc κ ^ (1 - β) ≤ κ ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hκ hκ1.le (by linarith)
        _ = √κ := (Real.sqrt_eq_rpow κ).symm
        _ ≤ _ := (Real.sqrt_le_left (by positivity)).2 k1
    have s2 : B ≤ A := hF0.le.trans (div_le_self (by linarith) (by nlinarith))
    have A0 : 0 ≤ β * A := mul_nonneg hβ.le (by linarith)
    calc β * B * κ ^ (1 - β) ≤ β * A * (ρ / 16) :=
          mul_le_mul (mul_le_mul_of_nonneg_left s2 hβ.le) s1 (by positivity) A0
      _ ≤ _ := by
        have : 0 ≤ β * A * ρ := mul_nonneg (mul_nonneg hβ.le (by linarith)) ρ0.le
        linarith

end InverseConstants
