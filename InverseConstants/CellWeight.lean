/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.Cells

/-!
# The area of a cell and the weight of its normal

Lowering the bound of the constraint `i` removes at least the outer part of the cell of `i`. This bounds the area of each cell by
the weight times the area of the polygon. Both families have the same sum, hence they agree.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal Pointwise

namespace InverseConstants

variable {ι : Type} [Fintype ι] [DecidableEq ι] {u : ι → Dir} {c : ι → ℝ}

lemma LogFunctional.sum_weight {Φ : Set Plane → ℝ} {η : Set Plane → Measure Dir} (H : LogFunctional Φ η)
    (hP : IsPolygon u c) : ∑ i, weight Φ u c i = 1 := by
  have h := (H.fderiv_one hP).self_of_nhds
  rw [clm_eq_sum] at h
  simpa [weight] using h

lemma areaFun_eq {K : Set Plane} (hK : IsBody K) : areaFun K = Real.log (Real.pi * (volume K).toReal) / 2 := by
  rw [areaFun, logChord_single, ← hK.chordInt_one]
  show Real.log (chordInt 1 K) / (1 + 1) = _
  norm_num

lemma volume_cell_le (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (hP : IsPolygon u c) (i : ι) :
    (volume (cell u c i)).toReal ≤ weight areaFun u c i * (volume (wulff u c)).toReal := by
  have H := logFunctional_logChord (ExpLaw.single expOne) hBM
  have hB := hP.isBody
  have hv := hB.volume_toReal_pos
  set V := (volume (wulff u c)).toReal with hV
  set A := (volume (cell u c i)).toReal with hA
  have hA0 : 0 ≤ A := ENNReal.toReal_nonneg
  have h1 := (eventually_deriv_line (H.smooth hP) (Pi.single i 1) 0).self_of_nhds
  simp only [sub_self, zero_smul, add_zero, sub_zero] at h1
  have h2 : HasDerivAt (fun t : ℝ => (1 - Real.exp t ^ 2) * A / (2 * V)) (-(A / V)) 0 := by
    have := ((((Real.hasDerivAt_exp 0).pow 2).const_sub 1).mul_const A).div_const (2 * V)
    refine this.congr_deriv ?_
    simp; field_simp
  have h3 := h1.add h2
  have h4 := h3.tendsto_slope.mono_left (nhdsWithin_mono (0 : ℝ) fun x (hx : x ∈ Iio 0) => ne_of_lt hx)
  have h5 : 0 ≤ weight areaFun u c i + -(A / V) := by
    refine ge_of_tendsto h4 ?_
    have ev : ∀ᶠ t : ℝ in 𝓝 0, IsPolygon u (c + t • Pi.single i (1 : ℝ)) := by
      have : Tendsto (fun t : ℝ => c + t • Pi.single i (1 : ℝ)) (𝓝 0) (𝓝 c) := by
        have h : Continuous fun t : ℝ => c + t • Pi.single i (1 : ℝ) := by fun_prop
        simpa using h.tendsto 0
      exact this.eventually hP.eventually
    filter_upwards [ev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht (ht0 : t < 0)
    have hB' := ht.isBody
    have hv' := hB'.volume_toReal_pos
    set V' := (volume (wulff u (c + t • Pi.single i (1 : ℝ)))).toReal with hV'
    have hsub : wulff u (c + t • Pi.single i (1 : ℝ)) ⊆ wulff u c \ cellEnd u c i (Real.exp t) := by
      intro x hx
      refine ⟨wulff_mono (fun j => ?_) hx, fun h => ?_⟩
      · by_cases hj : j = i
        · subst hj; simp [ht0.le]
        · simp [hj]
      · have h6 := hx i
        have h7 : Real.exp t < relProj u c i x := h.2
        refine absurd ((relProj_le_iff i x (Real.exp t)).2 (h6.trans (le_of_eq ?_))) (not_le.2 h7)
        simp [Real.exp_add, mul_comm]
    have hfin : volume (cellEnd u c i (Real.exp t)) ≠ ∞ :=
      ((measure_mono inter_subset_left).trans_lt (volume_cell_ne_top hB i).lt_top).ne
    have h6 : V' ≤ V - (1 - Real.exp t ^ 2) * A := by
      have h7 := ENNReal.toReal_mono (measure_ne_top_of_subset sdiff_subset hB.volume_ne_top) (measure_mono hsub)
      have hs2 : cellEnd u c i (Real.exp t) ⊆ wulff u c := inter_subset_left.trans inter_subset_left
      rw [measure_sdiff hs2 (measurableSet_cellEnd i _).nullMeasurableSet hfin,
        ENNReal.toReal_sub_of_le (measure_mono hs2) hB.volume_ne_top] at h7
      linarith [le_volume_cellEnd hB i (Real.exp_pos t).le]
    have h8 : areaFun (wulff u (c + t • Pi.single i (1 : ℝ))) - areaFun (wulff u c) ≤ (V' / V - 1) / 2 := by
      rw [areaFun_eq hB', areaFun_eq hB, ← sub_div, ← Real.log_div (by positivity) (by positivity),
        mul_div_mul_left _ _ Real.pi_ne_zero]
      linarith [Real.log_le_sub_one_of_pos (div_pos hv' hv)]
    have h9 : V' / V - 1 ≤ -((1 - Real.exp t ^ 2) * A / V) := by
      rw [div_sub_one hv.ne', ← neg_div]; gcongr; linarith
    rw [slope_def_field, sub_zero]
    refine div_nonneg_of_nonpos ?_ ht0.le
    simp only [Pi.add_apply, zero_smul, add_zero, Real.exp_zero]
    have e : (1 - Real.exp t ^ 2) * A / (2 * V) = (1 - Real.exp t ^ 2) * A / V / 2 := by field_simp
    rw [e]; norm_num
    linarith
  have h6 : A / V ≤ weight areaFun u c i := by linarith
  exact (div_le_iff₀ hv).1 h6

/-- **The area of a cell.** -/
theorem volume_cell (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (hP : IsPolygon u c) (i : ι) :
    (volume (cell u c i)).toReal = weight areaFun u c i * (volume (wulff u c)).toReal := by
  have H := logFunctional_logChord (ExpLaw.single expOne) hBM
  have : Nonempty ι := ⟨i⟩
  have h1 := sum_volume_cell hP.isBody
  have h2 : ∑ i, weight areaFun u c i * (volume (wulff u c)).toReal = (volume (wulff u c)).toReal := by
    rw [← Finset.sum_mul, H.sum_weight hP, one_mul]
  exact (Finset.sum_eq_sum_iff_of_le fun i _ => volume_cell_le hBM hP i).1 (h1.trans h2.symm) i (Finset.mem_univ i)

end InverseConstants
