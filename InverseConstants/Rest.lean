/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.PrekopaLeindler
public import InverseConstants.Mixture
public import InverseConstants.Endpoint
public import InverseConstants.Plane

@[expose] public section

/-!
# The concave remainder

On the unit interval, `y ^ q` is a combination of `y ^ 3` and `y` minus an increasing concave function that is bounded by
`(q - 1) (3 - q) / 3`. The integrals of `chord ^ 3` and `chord` depend only on the area. The integral of the remainder over
the lines of a fixed direction is controlled by the Prékopa–Leindler inequality.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal Pointwise

namespace InverseConstants

variable {q y θ s l : ℝ} {K L W : Set Plane}

/-- The remainder. -/
noncomputable def rest (q y : ℝ) : ℝ := q * (q - 1) / 6 * y ^ 3 + q * (3 - q) / 2 * y - y ^ q

lemma rest_zero (hq : 1 ≤ q) : rest q 0 = 0 := by simp [rest, Real.zero_rpow (by linarith : q ≠ 0)]

lemma rest_one : rest q 1 = (q - 1) * (3 - q) / 3 := by simp [rest]; ring

lemma continuous_rest (hq : 1 ≤ q) : Continuous (rest q) := by
  unfold rest
  have : Continuous fun y : ℝ => y ^ q := Real.continuous_rpow_const (by linarith)
  fun_prop

lemma hasDerivAt_rest (hy : 0 < y) :
    HasDerivAt (rest q) (q * (q - 1) / 2 * y ^ 2 + q * (3 - q) / 2 - q * y ^ (q - 1)) y := by
  have h := (((hasDerivAt_pow 3 y).const_mul (q * (q - 1) / 6)).add ((hasDerivAt_id y).const_mul (q * (3 - q) / 2))).sub
    (Real.hasDerivAt_rpow_const (p := q) (Or.inl hy.ne'))
  refine h.congr_deriv ?_
  norm_num; ring

lemma rest_monotone (hq : q ∈ Icc (1 : ℝ) 3) : MonotoneOn (rest q) (Icc 0 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (continuous_rest hq.1).continuousOn ?_ ?_
  · rw [interior_Icc]; exact fun y hy => (hasDerivAt_rest hy.1).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]; intro y hy
    rw [(hasDerivAt_rest hy.1).deriv]
    have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := (q - 1) / 2) (w₂ := (3 - q) / 2) (p₁ := y ^ 2) (p₂ := 1)
      (by linarith [hq.1]) (by linarith [hq.2]) (sq_nonneg y) zero_le_one (by ring)
    rw [Real.one_rpow, mul_one, ← Real.rpow_natCast y 2, ← Real.rpow_mul hy.1.le] at h
    have e : ((2 : ℕ) : ℝ) * ((q - 1) / 2) = q - 1 := by push_cast; ring
    rw [e, Real.rpow_natCast] at h
    have := mul_le_mul_of_nonneg_left h (by linarith [hq.1] : 0 ≤ q)
    linarith

lemma rest_concave (hq : q ∈ Icc (1 : ℝ) 3) : ConcaveOn ℝ (Icc 0 1) (rest q) := by
  have hd : ∀ y ∈ Ioo (0 : ℝ) 1, deriv (rest q) =ᶠ[𝓝 y]
      fun y => q * (q - 1) / 2 * y ^ 2 + q * (3 - q) / 2 - q * y ^ (q - 1) := fun y hy => by
    filter_upwards [Ioi_mem_nhds hy.1] with x hx
    exact (hasDerivAt_rest hx).deriv
  have hd2 : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun y => q * (q - 1) / 2 * y ^ 2 + q * (3 - q) / 2 - q * y ^ (q - 1))
      (q * (q - 1) * (y - y ^ (q - 1 - 1))) y := fun y hy => by
    have h := (((hasDerivAt_pow 2 y).const_mul (q * (q - 1) / 2)).add_const (q * (3 - q) / 2)).sub
      ((Real.hasDerivAt_rpow_const (p := q - 1) (Or.inl hy.1.ne')).const_mul q)
    refine h.congr_deriv ?_
    norm_num; ring
  refine concaveOn_of_deriv2_nonpos (convex_Icc 0 1) (continuous_rest hq.1).continuousOn ?_ ?_ ?_
  · rw [interior_Icc]; exact fun y hy => (hasDerivAt_rest hy.1).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    exact fun y hy => ((hd2 y hy).differentiableAt.congr_of_eventuallyEq (hd y hy)).differentiableWithinAt
  · rw [interior_Icc]; intro y hy
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_def, id]
    rw [(hd y hy).deriv_eq, (hd2 y hy).deriv]
    have : y ^ (1 : ℝ) ≤ y ^ (q - 1 - 1) := Real.rpow_le_rpow_of_exponent_ge hy.1 hy.2.le (by linarith [hq.2])
    rw [Real.rpow_one] at this
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith [hq.1]) (by linarith [hq.1])) (by linarith)

lemma rest_nonneg (hq : q ∈ Icc (1 : ℝ) 3) (hy : y ∈ Icc (0 : ℝ) 1) : 0 ≤ rest q y := by
  rw [← rest_zero hq.1]; exact rest_monotone hq (by simp) hy hy.1

lemma rest_le (hq : q ∈ Icc (1 : ℝ) 3) (hy : y ∈ Icc (0 : ℝ) 1) : rest q y ≤ (q - 1) * (3 - q) / 3 := by
  rw [← rest_one]; exact rest_monotone hq hy (by simp) hy.2

lemma rest_mul_le (hq : q ∈ Icc (1 : ℝ) 3) (hy : 0 ≤ y) (hl : 1 ≤ l) (hly : l * y ≤ 1) : rest q (l * y) ≤ l * rest q y := by
  have l0 : 0 < l := by linarith
  have h := (rest_concave hq).2 (left_mem_Icc.2 zero_le_one) (⟨by positivity, hly⟩ : l * y ∈ Icc (0 : ℝ) 1)
    (sub_nonneg.2 (inv_le_one_of_one_le₀ hl)) (inv_nonneg.2 l0.le) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, rest_zero hq.1] at h
  rw [inv_mul_cancel_left₀ l0.ne', inv_mul_le_iff₀ l0] at h
  exact h

lemma rest_add_le (hq : q ∈ Icc (1 : ℝ) 3) {x z : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hz : z ∈ Icc (0 : ℝ) 1) (h : x + y ≤ 2 * z) : rest q x + rest q y ≤ 2 * rest q z := by
  have h1 := (rest_concave hq).2 hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h1
  have h2 := rest_monotone hq (⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩ : 1 / 2 * x + 1 / 2 * y ∈ Icc (0 : ℝ) 1) hz
    (by linarith)
  linarith

/-! ### The remainder on the lines of a direction -/

/-- The integral of the remainder over the lines of a fixed direction. -/
noncomputable def restInt (q : ℝ) (K : Set Plane) (θ : ℝ) : ℝ := ∫ s, rest q (chord K θ s)

lemma chord_mem (hR : ∀ x ∈ K, ‖x‖ ≤ 1 / 2) (θ s : ℝ) : chord K θ s ∈ Icc (0 : ℝ) 1 :=
  ⟨chord_nonneg _ _ _, by have := chord_le (by norm_num) hR θ s; linarith⟩

lemma measurable_rest_chord (hK : MeasurableSet K) (hq : 1 ≤ q) : Measurable fun p : ℝ × ℝ => rest q (chord K p.1 p.2) :=
  (continuous_rest hq).measurable.comp (measurable_chord hK)

lemma measurable_rest_line (hK : MeasurableSet K) (hq : 1 ≤ q) (θ : ℝ) : Measurable fun s : ℝ => rest q (chord K θ s) := by
  have h1 : Measurable fun s : ℝ => (θ, s) := measurable_prodMk_left
  have h2 := (measurable_rest_chord hK hq).comp h1
  simpa only [Function.comp_def] using h2

lemma rest_chord_le (hq : q ∈ Icc (1 : ℝ) 3) (hR : ∀ x ∈ K, ‖x‖ ≤ 1 / 2) (p : ℝ × ℝ) :
    rest q (chord K p.1 p.2) ≤ (univ ×ˢ Icc (-(1 / 2)) (1 / 2)).indicator (fun _ => (q - 1) * (3 - q) / 3) p := by
  by_cases h : p.2 ∈ Icc (-(1 / 2) : ℝ) (1 / 2)
  · rw [indicator_of_mem (by simpa using h)]
    exact rest_le hq (chord_mem hR _ _)
  · rw [indicator_of_notMem (by simpa using h), chord_eq_zero hR _ (by rw [mem_Icc, ← abs_le, not_le] at h; exact h),
      rest_zero hq.1]

lemma integrable_rest (hq : q ∈ Icc (1 : ℝ) 3) (hK : MeasurableSet K) (hR : ∀ x ∈ K, ‖x‖ ≤ 1 / 2) (θ : ℝ) :
    Integrable fun s => rest q (chord K θ s) := by
  have hb : Integrable ((Icc (-(1 / 2) : ℝ) (1 / 2)).indicator fun _ => (q - 1) * (3 - q) / 3) :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const measure_Icc_lt_top.ne)
  refine hb.mono' (measurable_rest_line hK hq.1 θ).aestronglyMeasurable (ae_of_all _ fun s => ?_)
  rw [Real.norm_of_nonneg (rest_nonneg hq (chord_mem hR _ _))]
  refine (rest_chord_le hq hR (θ, s)).trans (le_of_eq ?_)
  by_cases h : s ∈ Icc (-(1 / 2) : ℝ) (1 / 2)
  · rw [indicator_of_mem h, indicator_of_mem (by simpa using h)]
  · rw [indicator_of_notMem h, indicator_of_notMem (by simpa using h)]

lemma restInt_nonneg (hq : q ∈ Icc (1 : ℝ) 3) (hR : ∀ x ∈ K, ‖x‖ ≤ 1 / 2) (θ : ℝ) : 0 ≤ restInt q K θ :=
  integral_nonneg fun _ => rest_nonneg hq (chord_mem hR _ _)

lemma restInt_mono (hq : q ∈ Icc (1 : ℝ) 3) (hK : MeasurableSet K) (hL : MeasurableSet L) (h : K ⊆ L)
    (hR : ∀ x ∈ L, ‖x‖ ≤ 1 / 2) (θ : ℝ) : restInt q K θ ≤ restInt q L θ :=
  integral_mono (integrable_rest hq hK (fun x hx => hR x (h hx)) θ) (integrable_rest hq hL hR θ) fun _ =>
    rest_monotone hq (chord_mem (fun x hx => hR x (h hx)) _ _) (chord_mem hR _ _) (chord_mono h hR _ _)

lemma restInt_smul_le (hq : q ∈ Icc (1 : ℝ) 3) (hK : MeasurableSet K) (hl : 1 ≤ l) (hR : ∀ x ∈ l • K, ‖x‖ ≤ 1 / 2)
    (θ : ℝ) : restInt q (l • K) θ ≤ l ^ 2 * restInt q K θ := by
  have l0 : 0 < l := by linarith
  have hRK : ∀ x ∈ K, ‖x‖ ≤ 1 / 2 := fun x hx => by
    have := hR _ (smul_mem_smul_set hx)
    rw [norm_smul, Real.norm_of_nonneg l0.le] at this
    nlinarith [norm_nonneg x]
  have hi := integrable_rest hq hK hRK θ
  calc restInt q (l • K) θ ≤ ∫ s, l * (fun s => rest q (chord K θ s)) (l⁻¹ * s) := by
        refine integral_mono (integrable_rest hq (hK.const_smul₀ l) hR θ)
          ((hi.comp_mul_left' (inv_ne_zero l0.ne')).const_mul l) fun s => ?_
        have h1 := chord_smul l0 K θ s
        have h2 := chord_mem hR θ s
        dsimp only
        rw [h1] at h2 ⊢
        exact rest_mul_le hq (chord_nonneg _ _ _) hl h2.2
    _ = _ := by
        rw [integral_const_mul, Measure.integral_comp_mul_left (fun s => rest q (chord K θ s)), inv_inv, abs_of_pos l0, smul_eq_mul, restInt]
        ring

/-- The midpoint inequality for chords. -/
lemma chord_add_le (hK : IsBody K) (hL : IsBody L) (hW : IsBody W) (h : ∀ x ∈ K, ∀ y ∈ L, (1 / 2 : ℝ) • (x + y) ∈ W)
    {a b : ℝ} (ha : chord K θ a ≠ 0) (hb : chord L θ b ≠ 0) : chord K θ a + chord L θ b ≤ 2 * chord W θ ((a + b) / 2) := by
  have ne : ∀ {K : Set Plane} {a : ℝ}, chord K θ a ≠ 0 → ({τ | linePt θ a τ ∈ K} : Set ℝ).Nonempty := fun {K a} h => by
    by_contra h0
    rw [not_nonempty_iff_eq_empty] at h0
    exact h (by rw [chord, h0]; simp)
  obtain ⟨R, hR0, hR⟩ := hW.exists_norm_le
  obtain ⟨R1, -, hR1⟩ := hK.exists_norm_le
  obtain ⟨R2, -, hR2⟩ := hL.exists_norm_le
  have := volume_midpoint_le (S := {τ | linePt θ ((a + b) / 2) τ ∈ W}) (hK.isCompact_chord_set θ a).measurableSet
    (hL.isCompact_chord_set θ b).measurableSet (ne ha) (ne hb) (fun x hx y hy => by
      have h1 := h _ hx _ hy
      have : (1 / 2 : ℝ) • (linePt θ a x + linePt θ b y) = linePt θ ((a + b) / 2) ((x + y) / 2) := by
        ext i; fin_cases i
        · simp [linePt_zero]; ring
        · simp [linePt_one]; ring
      rw [this] at h1; exact h1)
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (chord_set_ne_top hR θ ((a + b) / 2))) this
  rw [ENNReal.toReal_add (chord_set_ne_top hR1 θ a) (chord_set_ne_top hR2 θ b), ENNReal.toReal_mul] at h2
  simpa [chord] using h2

/-- The remainder integral is midpoint logarithmically concave. -/
lemma restInt_mul_le (hq : q ∈ Icc (1 : ℝ) 3) (hK : IsBody K) (hL : IsBody L) (hW : IsBody W)
    (h : ∀ x ∈ K, ∀ y ∈ L, (1 / 2 : ℝ) • (x + y) ∈ W) (hRK : ∀ x ∈ K, ‖x‖ ≤ 1 / 2) (hRL : ∀ x ∈ L, ‖x‖ ≤ 1 / 2)
    (hR : ∀ x ∈ W, ‖x‖ ≤ 1 / 2) (θ : ℝ) : restInt q K θ * restInt q L θ ≤ restInt q W θ ^ 2 := by
  have hm : ∀ {K : Set Plane}, IsBody K → Measurable fun s => rest q (chord K θ s) := fun hK =>
    measurable_rest_line hK.measurableSet hq.1 θ
  have hb : ∀ {K : Set Plane}, (∀ x ∈ K, ‖x‖ ≤ 1 / 2) → BddAbove (range fun s => rest q (chord K θ s)) := fun hR =>
    ⟨(q - 1) * (3 - q) / 3, by rintro _ ⟨s, rfl⟩; exact rest_le hq (chord_mem hR _ _)⟩
  have n : ∀ {K : Set Plane}, (∀ x ∈ K, ‖x‖ ≤ 1 / 2) → ∀ s, 0 ≤ rest q (chord K θ s) := fun hR s =>
    rest_nonneg hq (chord_mem hR _ _)
  have key := prekopaLeindler (hm hK) (hm hL) (hm hW) (n hRK) (n hRL) (n hR) (hb hRK) (hb hRL) (fun x y => by
    by_cases hx : chord K θ x = 0
    · rw [hx, rest_zero hq.1, zero_mul]; positivity
    by_cases hy : chord L θ y = 0
    · rw [hy, rest_zero hq.1, mul_zero]; positivity
    have h1 := rest_add_le hq (chord_mem hRK _ _) (chord_mem hRL _ _) (chord_mem hR _ _) (chord_add_le hK hL hW h hx hy)
    nlinarith [n hRK x, n hRL y, n hR ((x + y) / 2), sq_nonneg (rest q (chord K θ x) - rest q (chord L θ y))])
  have e : ∀ {K : Set Plane}, IsBody K → (∀ x ∈ K, ‖x‖ ≤ 1 / 2) →
      ∫⁻ s, ENNReal.ofReal (rest q (chord K θ s)) = ENNReal.ofReal (restInt q K θ) := fun hK hR =>
    (ofReal_integral_eq_lintegral_ofReal (integrable_rest hq hK.measurableSet hR θ) (ae_of_all _ (n hR))).symm
  rw [e hK hRK, e hL hRL, e hW hR, ← ENNReal.ofReal_mul (restInt_nonneg hq hRK θ),
    ← ENNReal.ofReal_pow (restInt_nonneg hq hR θ)] at key
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 key

end InverseConstants
