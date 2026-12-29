/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.StretchInt
public import InverseConstants.PrekopaLeindler
public import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# Pairs of points at distance at most `a`

`pairVol K a` is the volume of the set of pairs of points of `K` whose distance is at most `a`. For `1 < q < 3` the chord
integral of exponent `q` is a positive combination of these volumes over the scales `a = exp s`. A pointwise inequality between
the volumes at the scales therefore gives, by the Prékopa–Leindler inequality, an inequality between the chord integrals.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace InverseConstants

variable {K L W : Set Plane} {q a b : ℝ}

/-- The volume of the pairs of points of `K` at distance at most `a`. -/
noncomputable def pairVol (K : Set Plane) (a : ℝ) : ℝ := ∫ d in Metric.closedBall 0 a, covR K d

lemma pairVol_nonneg (K : Set Plane) (a : ℝ) : 0 ≤ pairVol K a := integral_nonneg fun d => covR_nonneg K d

lemma IsBody.integrableOn_covR (hK : IsBody K) (a : ℝ) : IntegrableOn (covR K) (Metric.closedBall 0 a) :=
  Measure.integrableOn_of_bounded (M := (volume K).toReal) measure_closedBall_lt_top.ne hK.measurable_covR.aestronglyMeasurable
    (ae_of_all _ fun d => by rw [Real.norm_of_nonneg (covR_nonneg K d)]; exact hK.covR_le d)

lemma IsBody.ofReal_pairVol (hK : IsBody K) (a : ℝ) :
    ENNReal.ofReal (pairVol K a) = ∫⁻ d in Metric.closedBall 0 a, cov K d := by
  rw [pairVol, ofReal_integral_eq_lintegral_ofReal (hK.integrableOn_covR a) (ae_of_all _ fun d => covR_nonneg K d)]
  exact lintegral_congr fun d => hK.ofReal_covR d

lemma IsBody.pairVol_mono (hK : IsBody K) (h : a ≤ b) : pairVol K a ≤ pairVol K b :=
  setIntegral_mono_set (hK.integrableOn_covR b) (ae_of_all _ fun d => covR_nonneg K d)
    (ae_of_all _ (Metric.closedBall_subset_closedBall h))

lemma IsBody.measurable_pairVol (hK : IsBody K) : Measurable (pairVol K) :=
  Monotone.measurable fun _ _ h => hK.pairVol_mono h

lemma volume_closedBall_toReal (ha : 0 ≤ a) : (volume (Metric.closedBall (0 : Plane) a)).toReal = Real.pi * a ^ 2 := by
  rw [EuclideanSpace.volume_closedBall_fin_two]
  simp [ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal Real.pi_pos.le, mul_comm]

lemma IsBody.pairVol_le (hK : IsBody K) (ha : 0 ≤ a) : pairVol K a ≤ Real.pi * a ^ 2 * (volume K).toReal := by
  have h := setIntegral_mono (hK.integrableOn_covR a) (integrableOn_const (C := (volume K).toReal)
    (measure_closedBall_lt_top (x := (0 : Plane)) (r := a)).ne) fun d => hK.covR_le d
  rw [setIntegral_const, smul_eq_mul, Measure.real, volume_closedBall_toReal ha] at h
  exact h

lemma lintegral_cov_univ (hK : MeasurableSet K) : ∫⁻ d, cov K d = volume K ^ 2 := by
  have hm : Measurable (K.indicator (1 : Plane → ℝ≥0∞)) := measurable_one.indicator hK
  simp only [cov]
  rw [lintegral_lintegral_swap]
  · have : ∀ x : Plane, ∫⁻ d, K.indicator (1 : Plane → ℝ≥0∞) x * K.indicator 1 (x + d) = K.indicator 1 x * volume K := fun x => by
      rw [lintegral_const_mul _ (show Measurable fun d => K.indicator (1 : Plane → ℝ≥0∞) (x + d) from hm.comp (measurable_const_add x)),
        lintegral_add_left_eq_self (fun y => K.indicator (1 : Plane → ℝ≥0∞) y) x, lintegral_indicator_one hK]
    simp only [this]
    rw [lintegral_mul_const _ hm, lintegral_indicator_one hK, sq]
  · exact ((hm.comp measurable_snd).mul (hm.comp (measurable_snd.add measurable_fst))).aemeasurable

lemma IsBody.pairVol_le_sq (hK : IsBody K) (a : ℝ) : pairVol K a ≤ (volume K).toReal ^ 2 := by
  rw [← ENNReal.toReal_pow, ← lintegral_cov_univ hK.measurableSet, ← ENNReal.toReal_ofReal (pairVol_nonneg K a), hK.ofReal_pairVol]
  refine ENNReal.toReal_mono ?_ (setLIntegral_le_lintegral _ _)
  rw [lintegral_cov_univ hK.measurableSet]
  exact ENNReal.pow_ne_top hK.volume_ne_top

/-- Beyond the diameter all pairs are counted. -/
lemma IsBody.pairVol_eq_sq (hK : IsBody K) {R : ℝ} (hR : ∀ x ∈ K, ‖x‖ ≤ R) (ha : 2 * R ≤ a) :
    pairVol K a = (volume K).toReal ^ 2 := by
  rw [← ENNReal.toReal_pow, ← lintegral_cov_univ hK.measurableSet, ← ENNReal.toReal_ofReal (pairVol_nonneg K a),
    hK.ofReal_pairVol, setLIntegral_eq_of_support_subset]
  intro d hd
  by_contra h
  refine hd ?_
  rw [mem_closedBall_zero_iff, not_le] at h
  have : ∀ x, K.indicator (1 : Plane → ℝ≥0∞) x * K.indicator 1 (x + d) = 0 := fun x => by
    by_cases h1 : x ∈ K
    · have h2 : x + d ∉ K := fun h2 => by
        have h3 : ‖d‖ ≤ ‖x + d‖ + ‖x‖ := by simpa using norm_sub_le (x + d) x
        linarith [hR _ h1, hR _ h2]
      simp [h2]
    · simp [h1]
  simp [cov, this]

lemma lintegral_exp_scale (hq3 : q < 3) {r : ℝ} (hr : 0 < r) :
    ∫⁻ s, (Ici (Real.log r)).indicator (fun s => ENNReal.ofReal (Real.exp ((q - 3) * s))) s =
      ENNReal.ofReal ((3 - q)⁻¹ * r ^ (q - 3)) := by
  have hq : q - 3 < 0 := by linarith
  rw [lintegral_indicator measurableSet_Ici, setLIntegral_congr Ioi_ae_eq_Ici.symm,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi hq _) (ae_of_all _ fun s => (Real.exp_pos _).le),
    integral_exp_mul_Ioi hq, Real.rpow_def_of_pos hr, mul_comm (Real.log r)]
  congr 1
  rw [← neg_sub q 3, inv_neg]; ring

/-- The chord integral as an integral over the scales. -/
theorem IsBody.ofReal_chordInt_scale (hK : IsBody K) (hq : 1 < q) (hq3 : q < 3) :
    ENNReal.ofReal (chordInt q K) = ENNReal.ofReal (q * (q - 1) * (3 - q) / 2) *
      ∫⁻ s, ENNReal.ofReal (Real.exp ((q - 3) * s) * pairVol K (Real.exp s)) := by
  have hc : 0 ≤ q * (q - 1) / 2 := by have := sub_pos.2 hq; positivity
  have h3 : 0 < 3 - q := sub_pos.2 hq3
  have mc := measurable_cov hK.measurableSet
  have e1 : ∀ s, ENNReal.ofReal (Real.exp ((q - 3) * s) * pairVol K (Real.exp s)) =
      ∫⁻ d, (Metric.closedBall (0 : Plane) (Real.exp s)).indicator (fun d => ENNReal.ofReal (Real.exp ((q - 3) * s)) * cov K d) d :=
    fun s => by
      rw [ENNReal.ofReal_mul (Real.exp_pos _).le, hK.ofReal_pairVol, lintegral_indicator Metric.isClosed_closedBall.measurableSet,
        lintegral_const_mul _ mc]
  have m1 : MeasurableSet {p : ℝ × Plane | ‖p.2‖ ≤ Real.exp p.1} := measurableSet_le (by fun_prop) (by fun_prop)
  simp only [e1]
  rw [lintegral_lintegral_swap]
  · rw [hK.ofReal_chordInt_eq hq, show q * (q - 1) * (3 - q) / 2 = q * (q - 1) / 2 * (3 - q) by ring, ENNReal.ofReal_mul hc, mul_assoc]
    congr 1
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_ne_zero] with d hd
    have hd0 : 0 < ‖d‖ := norm_pos_iff.2 hd
    have e2 : ∀ s, (Metric.closedBall (0 : Plane) (Real.exp s)).indicator
        (fun d => ENNReal.ofReal (Real.exp ((q - 3) * s)) * cov K d) d =
        (Ici (Real.log ‖d‖)).indicator (fun s => ENNReal.ofReal (Real.exp ((q - 3) * s))) s * cov K d := fun s => by
      by_cases h : ‖d‖ ≤ Real.exp s
      · rw [indicator_of_mem (mem_closedBall_zero_iff.2 h), indicator_of_mem ((Real.log_le_iff_le_exp hd0).2 h)]
      · rw [indicator_of_notMem fun h' => h (mem_closedBall_zero_iff.1 h'),
          indicator_of_notMem fun h' => h ((Real.log_le_iff_le_exp hd0).1 h'), zero_mul]
    simp only [e2]
    rw [lintegral_mul_const _ (Measurable.indicator (by fun_prop) measurableSet_Ici), lintegral_exp_scale hq3 hd0, ← mul_assoc,
      ← ENNReal.ofReal_mul h3.le]
    congr 2
    field_simp
  · have : (Function.uncurry fun (s : ℝ) (d : Plane) => (Metric.closedBall (0 : Plane) (Real.exp s)).indicator
        (fun d => ENNReal.ofReal (Real.exp ((q - 3) * s)) * cov K d) d) =
        {p : ℝ × Plane | ‖p.2‖ ≤ Real.exp p.1}.indicator
          fun p => ENNReal.ofReal (Real.exp ((q - 3) * p.1)) * cov K p.2 := by
      ext ⟨s, d⟩
      by_cases h : ‖d‖ ≤ Real.exp s
      · simp only [Function.uncurry]
        rw [indicator_of_mem (mem_closedBall_zero_iff.2 h), indicator_of_mem (by exact h)]
      · simp only [Function.uncurry]
        rw [indicator_of_notMem fun h' => h (mem_closedBall_zero_iff.1 h'), indicator_of_notMem (by exact h)]
    rw [this]
    exact (Measurable.indicator (by fun_prop) m1).aemeasurable

end InverseConstants
