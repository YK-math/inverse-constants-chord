/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.LowTail

@[expose] public section

/-!
# The energy of exponent close to one in the coordinates of two edges

The chord integral of exponent `1 + e` is a multiple of an energy of the cell. This energy is of the order `1 / e`.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal Pointwise

namespace InverseConstants

variable {ι : Type} {α c y z p q : ι → ℝ} {i j : ι} {u : ι → Dir} {K A : Set Plane} {s k t κ e θ a b m M H : ℝ}

/-- The energy of a set with the untruncated kernel. -/
noncomputable def gEn (e a b : ℝ) (A : Set Plane) : ℝ≥0∞ := ∫⁻ x in A, ∫⁻ y in A, ENNReal.ofReal (nrm a b 1 (x - y) ^ (e - 2))

/-- The part of the energy cut off at small distances. -/
noncomputable def gTail (e θ a b : ℝ) (A : Set Plane) : ℝ≥0∞ := ∫⁻ d, ENNReal.ofReal (lowRes e θ a b d) * cov A d

lemma lowRes_neg (e θ a b : ℝ) (v : Plane) : lowRes e θ a b (-v) = lowRes e θ a b v := by
  have h1 : qf a b 1 (-v) = qf a b 1 v := by simp only [qf, PiLp.neg_apply]; ring
  have h2 : lowKer e θ a b (-v) = lowKer e θ a b v := by
    rcases eq_or_ne v 0 with rfl | hv
    · rw [neg_zero]
    · rw [lowKer_of_ne hv, lowKer_of_ne (neg_ne_zero.2 hv), h1]
  rw [lowRes, lowRes, h2, nrm_neg]

lemma measurable_nrm_rpow (e a b : ℝ) : Measurable fun v : Plane => ENNReal.ofReal (nrm a b 1 v ^ (e - 2)) :=
  ((continuous_nrm a b 1).measurable.pow_const _).ennreal_ofReal

lemma gEn_eq_cov (hA : MeasurableSet A) (e a b : ℝ) : gEn e a b A = ∫⁻ d, ENNReal.ofReal (nrm a b 1 d ^ (e - 2)) * cov A d :=
  (lintegral_cov_pair hA (measurable_nrm_rpow e a b) fun v => by rw [nrm_neg]).symm

lemma gEn_split (hθ : 0 < θ) (hθ1 : θ ≤ 1) (he : 0 < e) (he1 : e ≤ 1) (F : Frm a b 1 m M) (hA : MeasurableSet A) (hA4 : ∀ y ∈ A, ‖y‖ ≤ 4) :
    gEn e a b A = ENNReal.ofReal (dbl (lowKer e θ a b) A) + gTail e θ a b A := by
  have K := ker_lowKer hθ hθ1 he he1 F
  have hC := kerConst_nonneg (k := 2 / θ ^ 2) (by positivity) F
  have mK : Measurable fun d => ENNReal.ofReal (lowKer e θ a b d) := K.meas.ennreal_ofReal
  have hq : ∀ v, qf a b 1 (-v) = qf a b 1 v := fun v => by simp only [qf, PiLp.neg_apply]; ring
  have ev : ∀ v, lowKer e θ a b (-v) = lowKer e θ a b v := fun v => by
    rcases eq_or_ne v 0 with rfl | hv
    · rw [neg_zero]
    · rw [lowKer_of_ne hv, lowKer_of_ne (neg_ne_zero.2 hv), hq]
  rw [gEn_eq_cov hA, ← lintegral_pair_eq_dbl K.meas K.nonneg hC (fun v => by rw [abs_of_nonneg (K.nonneg v)]; exact K.le v) hA hA4,
    ← lintegral_cov_pair hA mK (fun v => by rw [ev])]
  have m1 : Measurable fun d => ENNReal.ofReal (lowKer e θ a b d) * cov A d := mK.mul (measurable_cov hA)
  rw [gTail, ← lintegral_add_left m1]
  refine lintegral_congr fun d => ?_
  rw [← add_mul, ← ENNReal.ofReal_add (K.nonneg d) (lowRes_nonneg _ _ _ _ _), lowKer_add_lowRes hθ he1 F]

/-- **The chord integral of exponent `1 + e` in the coordinates of two edges.** -/
theorem ofReal_chordInt_gEn (h : Real.sin (α i - α j) ≠ 0) (he : 0 < e) (hK : IsBody K) (hA : MeasurableSet A)
    (hKA : K = formMap α c i j ⁻¹' A) :
    ENNReal.ofReal (chordInt (1 + e) K) = ENNReal.ofReal ((1 + e) * e / 2 * (Real.exp (c j) ^ (e - 2) * formJac α c i j ^ 2)) *
      gEn e (edgeA α c i j) (edgeB α i j) A := by
  have hJ := formJac_pos (c := c) h
  have hE := Real.exp_pos (c j)
  have hm : Measurable (nrm (edgeA α c i j) (edgeB α i j) 1) := (continuous_nrm _ _ _).measurable
  have h1 := hK.ofReal_chordInt_eq (q := 1 + e) (by linarith)
  have n1 : ∀ x y : Plane, ENNReal.ofReal (‖x - y‖ ^ (1 + e - 3)) = ENNReal.ofReal (Real.exp (c j) ^ (e - 2)) *
      ENNReal.ofReal (nrm (edgeA α c i j) (edgeB α i j) 1 (formMap α c i j x - formMap α c i j y) ^ (e - 2)) := fun x y => by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow hE.le (nrm_nonneg _ _ _ _), ← map_sub, ← norm_eq_nrm h]
    congr 2; ring
  rw [lintegral_cov_pair hK.measurableSet (φ := fun v => ENNReal.ofReal (‖v‖ ^ (1 + e - 3))) (by fun_prop) (fun v => by rw [norm_neg]), hKA] at h1
  have m1 : ∀ x : Plane, Measurable fun y => ENNReal.ofReal (nrm (edgeA α c i j) (edgeB α i j) 1 (x - y) ^ (e - 2)) := fun x =>
    ((hm.comp (measurable_const.sub measurable_id)).pow_const _).ennreal_ofReal
  have m2 : Measurable fun x : Plane => ∫⁻ y in A, ENNReal.ofReal (nrm (edgeA α c i j) (edgeB α i j) 1 (x - y) ^ (e - 2)) := by
    have : Measurable (Function.uncurry fun x y : Plane => ENNReal.ofReal (nrm (edgeA α c i j) (edgeB α i j) 1 (x - y) ^ (e - 2))) :=
      ((hm.comp (measurable_fst.sub measurable_snd)).pow_const _).ennreal_ofReal
    exact this.lintegral_prod_right'
  have s1 : ∀ x : Plane, ∫⁻ y in formMap α c i j ⁻¹' A, ENNReal.ofReal (‖x - y‖ ^ (1 + e - 3)) =
      ENNReal.ofReal (Real.exp (c j) ^ (e - 2)) * (ENNReal.ofReal (formJac α c i j) *
        ∫⁻ y in A, ENNReal.ofReal (nrm (edgeA α c i j) (edgeB α i j) 1 (formMap α c i j x - y) ^ (e - 2))) := fun x => by
    simp only [n1]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, setLIntegral_formMap h hA (m1 _)]
  simp only [s1] at h1
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, setLIntegral_formMap h hA m2, ← hKA] at h1
  rw [h1, gEn, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by nlinarith), ← ENNReal.ofReal_mul (by
      have : 0 < 1 + e - 1 := by linarith
      positivity), ← ENNReal.ofReal_mul (by
      have : 0 < 1 + e - 1 := by linarith
      positivity)]
  congr 2; ring

/-- The integral of the kernel over a disk. -/
lemma integral_ball_rpow (he : 0 < e) {r : ℝ} (hr : 0 < r) :
    ∫ d in Metric.closedBall (0 : Plane) r, ‖d‖ ^ (e - 2) = 2 * Real.pi * (r ^ e / e) := by
  have h := integral_fun_norm_addHaar (volume : Measure Plane) (fun y : ℝ => (Iic r).indicator (fun y => y ^ (e - 2)) y)
  have e1 : (fun x : Plane => (Iic r).indicator (fun y : ℝ => y ^ (e - 2)) ‖x‖) = (Metric.closedBall (0 : Plane) r).indicator fun d => ‖d‖ ^ (e - 2) := by
    funext x
    by_cases hx : ‖x‖ ≤ r
    · rw [indicator_of_mem (by exact hx), indicator_of_mem (mem_closedBall_zero_iff.2 hx)]
    · rw [indicator_of_notMem (by exact hx), indicator_of_notMem fun h => hx (mem_closedBall_zero_iff.1 h)]
  rw [e1, integral_indicator Metric.isClosed_closedBall.measurableSet] at h
  have e2 : ∫ y in Ioi (0 : ℝ), y ^ (2 - 1) • (Iic r).indicator (fun y : ℝ => y ^ (e - 2)) y = r ^ e / e := by
    have e3 : ∀ y : ℝ, y ^ (2 - 1) • (Iic r).indicator (fun y : ℝ => y ^ (e - 2)) y = (Iic r).indicator (fun y : ℝ => y * y ^ (e - 2)) y := fun y => by
      by_cases hy : y ∈ Iic r
      · rw [indicator_of_mem hy, indicator_of_mem hy]; simp
      · rw [indicator_of_notMem hy, indicator_of_notMem hy, smul_zero]
    simp only [e3]
    rw [setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic, setIntegral_congr_fun (g := fun y => y ^ (e - 1)) measurableSet_Ioc fun y hy => by
      show y * y ^ (e - 2) = y ^ (e - 1)
      rw [show e - 1 = 1 + (e - 2) by ring, Real.rpow_add hy.1, Real.rpow_one], ← intervalIntegral.integral_of_le hr.le,
      integral_rpow (Or.inl (by linarith))]
    rw [sub_add_cancel, Real.zero_rpow he.ne', sub_zero]
  have e4 : (volume : Measure Plane).real (Metric.ball 0 1) = Real.pi := by
    rw [Measure.real, ← Measure.addHaar_closedBall_eq_addHaar_ball, volume_closedBall_toReal zero_le_one]; ring
  rw [show Module.finrank ℝ Plane = 2 by simp, e2, e4] at h
  rw [h]; simp only [nsmul_eq_mul, smul_eq_mul]; push_cast; ring

namespace Near

/-- The lower bound of the energy. -/
lemma le_gEn (N : Near p q y s) [Fintype ι] (hs : 64 * s ≤ 5) (he : 0 < e) (he1 : e ≤ 1) (F : Frm a b 1 m M) (hM : 1 ≤ M) :
    ENNReal.ofReal (1 / (16 * M ^ 2 * e)) ≤ gEn e a b (pcell p q fun _ => 1) := by
  have hM0 : 0 < M := by linarith
  have hB : IsBody (pcell p q fun _ => (1 : ℝ)) := by simpa using N.isBody_cell (t := 0) (by norm_num)
  have bB : Metric.closedBall 0 (1 / 4) ⊆ pcell p q fun _ => (1 : ℝ) := by simpa using N.ball_subset (t := 0) (by norm_num)
  have hV := (N.volume_zero hs).1
  set S : Set Plane := Metric.closedBall 0 (1 / 16) with hS
  have mS : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  have i : IntegrableOn (fun d : Plane => ‖d‖ ^ (e - 2)) S := by
    have := integrableOn_norm (q := 1 + e) (by linarith) (by norm_num : (0 : ℝ) < 1 / 16)
    rwa [show 1 + e - 3 = e - 2 by ring] at this
  rw [gEn_eq_cov hB.measurableSet]
  have h1 : ∫⁻ d in S, ENNReal.ofReal (M ^ (-2 : ℝ) / 2 * ‖d‖ ^ (e - 2)) ≤
      ∫⁻ d, ENNReal.ofReal (nrm a b 1 d ^ (e - 2)) * cov (pcell p q fun _ => 1) d := by
    refine (setLIntegral_mono' mS fun d hd => ?_).trans (setLIntegral_le_lintegral S _)
    rw [hS, mem_closedBall_zero_iff] at hd
    have h2 := hB.half_le_covR (by norm_num) bB (d := d) (by linarith)
    have h3 : 1 / 2 ≤ covR (pcell p q fun _ => 1) d := by
      have : volume.real (pcell p q fun _ => (1 : ℝ)) = (volume (pcell p q fun _ => (1 : ℝ))).toReal := rfl
      linarith
    rw [← hB.ofReal_covR, ← ENNReal.ofReal_mul (Real.rpow_nonneg (nrm_nonneg _ _ _ _) _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h4 : M ^ (-2 : ℝ) * ‖d‖ ^ (e - 2) ≤ nrm a b 1 d ^ (e - 2) := by
      rcases eq_or_ne d 0 with rfl | hd0
      · rw [norm_zero, Real.zero_rpow (by linarith), mul_zero]; exact Real.rpow_nonneg (nrm_nonneg _ _ _ _) _
      · calc _ ≤ M ^ (e - 2) * ‖d‖ ^ (e - 2) :=
              mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hM (by linarith)) (Real.rpow_nonneg (norm_nonneg _) _)
          _ = (M * ‖d‖) ^ (e - 2) := (Real.mul_rpow hM0.le (norm_nonneg _)).symm
          _ ≤ _ := Real.rpow_le_rpow_of_nonpos ((mul_pos F.hm (norm_pos_iff.2 hd0)).trans_le (F.lo d)) (F.up d) (by linarith)
    calc _ = M ^ (-2 : ℝ) * ‖d‖ ^ (e - 2) * (1 / 2) := by ring
      _ ≤ _ := mul_le_mul h4 h3 (by norm_num) (Real.rpow_nonneg (nrm_nonneg _ _ _ _) _)
  refine le_trans ?_ h1
  have i2 : IntegrableOn (fun d : Plane => M ^ (-2 : ℝ) / 2 * ‖d‖ ^ (e - 2)) S := i.const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal i2 (ae_of_all _ fun d => mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) _)),
    integral_const_mul, integral_ball_rpow he (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h5 : (1 / 16 : ℝ) ≤ (1 / 16) ^ e := by
    have := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 16) (by norm_num) he1
    rwa [Real.rpow_one] at this
  have h6 : M ^ (-2 : ℝ) = 1 / M ^ 2 := by
    rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, one_div]; norm_cast
  rw [h6]
  have h7 := Real.pi_gt_three
  calc 1 / (16 * M ^ 2 * e) = 1 / M ^ 2 / 2 * (2 * 1 * ((1 / 16) / e)) := by field_simp
    _ ≤ 1 / M ^ 2 / 2 * (2 * Real.pi * ((1 / 16) ^ e / e)) := by gcongr; linarith

/-- The upper bound of the energy. -/
lemma gEn_le (N : Near p q y s) (he : 0 < e) (he1 : e ≤ 1) (ha : 0 < a) (hab : 1 + b ^ 2 ≤ a ^ 2) :
    gEn e a b (pcell p q fun _ => 1) ≤ ENNReal.ofReal (8 * Real.pi / (a * e) * (1 + 2 * (a + |b| + 1) * e)) := by
  have hsub := N.cell_subset
  have h1 : gEn e a b (pcell p q fun _ => 1) ≤ lowEn e a b 0 := by
    unfold gEn lowEn
    simp only [stretch_zero, LinearMap.id_coe, id_eq]
    exact (lintegral_mono fun x => lintegral_mono_set hsub).trans (lintegral_mono_set hsub)
  obtain ⟨f1, f2⟩ := lowEn_real he he1 ha hab 0
  refine h1.trans ?_
  rw [← ENNReal.ofReal_toReal f1, f2]
  refine ENNReal.ofReal_le_ofReal ?_
  have hpi := Real.pi_pos
  set B := 1 + 2 * (a + |b| + 1) * e with hB
  have hB0 : 0 < B := by have := abs_nonneg b; positivity
  have h2 : ∫ ω, 8 * lowN e a b ω * lowProf e |angRatio a b ω + 2 * 0| ∂dirMeas ≤ ∫ _, 8 * B * (1 / e) ∂dirMeas := by
    refine integral_mono_ae (lowDen_bound he he1 ha hab 0) (integrable_const _) ?_
    filter_upwards [lowN_bounds he he1 ha hab, lowN_bounds one_pos le_rfl ha hab] with ω g1 g2
    rw [mul_zero, add_zero]
    set v := |angRatio a b ω| with hv
    have n0 : 0 ≤ 4 / (lowP a b ω * |Real.cos ω|) := by
      unfold lowP; positivity
    have k1 : lowN e a b ω * Real.exp (-(e / 2 * v)) = (lowN 1 a b ω * Real.exp (-(1 / 2 * v))) ^ e := by
      rw [lowN, lowN, Real.mul_rpow (Real.rpow_nonneg n0 _) (Real.exp_pos _).le, ← Real.rpow_mul n0, ← Real.exp_mul]
      congr 2 <;> ring
    have x0 : 0 ≤ lowN 1 a b ω * Real.exp (-(1 / 2 * v)) := mul_nonneg (by linarith [g2.1]) (Real.exp_pos _).le
    have k2 : lowN e a b ω * Real.exp (-(e / 2 * v)) ≤ B := by
      rw [k1]
      have h3 := rpow_one_add_le_one_add_mul_self (s := lowN 1 a b ω * Real.exp (-(1 / 2 * v)) - 1) (p := e) (by linarith) he.le he1
      rw [add_sub_cancel] at h3
      have h4 := mul_le_mul_of_nonneg_left g2.2 he.le
      rw [hB]; linarith
    have k3 := lowProf_le he v
    have n1 : 0 ≤ lowN e a b ω := by linarith [g1.1]
    have k4 : 1 / (e * (e + 1)) ≤ 1 / e := one_div_le_one_div_of_le he (by nlinarith)
    calc 8 * lowN e a b ω * lowProf e v ≤ 8 * lowN e a b ω * (Real.exp (-(e / 2 * v)) * (1 / (e * (e + 1)))) := by gcongr
      _ = 8 * (lowN e a b ω * Real.exp (-(e / 2 * v))) * (1 / (e * (e + 1))) := by ring
      _ ≤ 8 * B * (1 / e) := by gcongr
  rw [integral_const, Measure.real, dirMeas_univ, ENNReal.toReal_ofReal hpi.le, smul_eq_mul] at h2
  calc _ ≤ 1 / a * (Real.pi * (8 * B * (1 / e))) := by gcongr
    _ = _ := by field_simp

end Near

end InverseConstants
