/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module


public import InverseConstants.AreaForm
public import InverseConstants.NetDefect
public import InverseConstants.Round
public import InverseConstants.SliceCompare

@[expose] public section

/-!
# The area formula for arbitrary bodies

The quadratic form of a positive Lipschitz function is at most the area of its Wulff shape, and the quadratic form of the support
function of a body is its area.
-/

open Set Filter Topology MeasureTheory
open scoped NNReal Pointwise

namespace InverseConstants

variable {K L : Set Plane}

lemma continuous_of_coe {F : Dir → ℝ} (h : Continuous fun t : ℝ => F (t : Dir)) : Continuous F := continuous_coinduced_dom.2 h

/-- **The quadratic form is at most the area of the Wulff shape.** -/
theorem angForm_exp_le {F : Dir → ℝ} (hF : PerLip fun t : ℝ => F (t : Dir)) :
    angForm (fun t : ℝ => Real.exp (F (t : Dir))) ≤ (volume (wulff id F)).toReal := by
  have hc : Continuous F := continuous_of_coe hF.continuous
  have hB := isBody_wulff_id hc
  have key : ∀ e > 0, angForm (fun t : ℝ => Real.exp (F (t : Dir))) ≤ Real.exp e ^ 2 * (volume (wulff id F)).toReal := fun e he => by
    obtain ⟨S, -, hS⟩ := exists_net_subset hc hc he ∅
    have hS := hS 0 (by simp)
    have e0 : interp F F 0 = F := by funext; simp [interp]
    rw [e0] at hS
    have hb : Bornology.IsBounded (net S F) := (hB.exp_smul e).compact.isBounded.subset hS
    obtain ⟨S₀, -, h3, h4⟩ := exists_reduced S F hb
    choose α hα using fun i : S₀ => QuotientAddGroup.mk_surjective (i : Dir)
    replace hα : ∀ k : S₀, (α k : Dir) = (k : Dir) := hα
    have H : IsNet α (fun i : S₀ => (i : Dir)) (fun i : S₀ => F i) := IsNet.of_polygon h4 hα
    refine (H.angForm_le hF.exp).trans ?_
    have h5 : ∑ i, edgeLen α (fun i : S₀ => (i : Dir)) (fun i : S₀ => F i) i *
        (Real.exp (F (α i : Dir)) ^ 2 / supp (wulff (fun i : S₀ => (i : Dir)) fun i : S₀ => F i) (i : Dir)) = (volume (net S₀ F)).toReal := by
      rw [← H.area_eq, H.sum_mul_exp]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := h4.logSupp_eq i
      rw [← h4.isBody.exp_logSupp, this, hα i, sq, mul_div_assoc, div_self (Real.exp_pos _).ne', mul_one]
    rw [h5, h3, ← toReal_volume_smul]
    exact ENNReal.toReal_mono (hB.exp_smul e).volume_ne_top (measure_mono hS)
  have hl : Tendsto (fun e : ℝ => Real.exp e ^ 2 * (volume (wulff id F)).toReal) (𝓝[>] 0) (𝓝 (volume (wulff id F)).toReal) := by
    have h : Continuous fun e : ℝ => Real.exp e ^ 2 * (volume (wulff id F)).toReal := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hl (by filter_upwards [self_mem_nhdsWithin] with e he; exact key e he)

/-- At a direction where the support function is differentiable, its values are bounded below by those of the support point. -/
lemma IsBody.supp_add_ge (hK : IsBody K) {θ : ℝ} (hθ : DifferentiableAt ℝ (fun t : ℝ => supp K (t : Dir)) θ) (t : ℝ) :
    supp K (θ : Dir) * Real.cos t + deriv (fun t : ℝ => supp K (t : Dir)) θ * Real.sin t ≤ supp K ((θ + t : ℝ) : Dir) := by
  obtain ⟨x, hx, h⟩ : ∃ x ∈ K, inner ℝ (unitVec θ) x = supp K (θ : Dir) := by
    obtain ⟨x, hx, h⟩ := hK.exists_supp_eq (θ : Dir)
    rw [proj_coe_eq] at h
    rcases abs_choice (inner ℝ (unitVec θ) x) with h1 | h1
    · exact ⟨x, hx, by rw [← h, h1]⟩
    · exact ⟨-x, hK.symm x hx, by rw [inner_neg_right, ← h, h1]⟩
  obtain ⟨s, τ, rfl⟩ := exists_linePt θ x
  have hs : s = supp K (θ : Dir) := by rw [inner_unitVec_linePt] at h; simpa using h
  have hd : HasDerivAt (fun a : ℝ => supp K (a : Dir) - inner ℝ (unitVec a) (linePt θ s τ))
      (deriv (fun t : ℝ => supp K (t : Dir)) θ - τ) θ := by
    refine hθ.hasDerivAt.sub ?_
    simp only [inner_unitVec_linePt]
    have h1 : HasDerivAt (fun a : ℝ => a - θ) 1 θ := (hasDerivAt_id θ).sub_const θ
    have h2 := (h1.cos.const_mul s).add (h1.sin.const_mul τ)
    convert h2 using 1
    simp
  have low : ∀ a : ℝ, inner ℝ (unitVec a) (linePt θ s τ) ≤ supp K (a : Dir) := fun a => by
    have h1 := hK.proj_le_supp hx (a : Dir)
    rw [proj_coe_eq] at h1
    exact (le_abs_self _).trans h1
  have hmin : IsLocalMin (fun a : ℝ => supp K (a : Dir) - inner ℝ (unitVec a) (linePt θ s τ)) θ :=
    Eventually.of_forall fun a => by
      dsimp only
      rw [h, sub_self]
      linarith [low a]
  have h0 := hmin.hasDerivAt_eq_zero hd
  have := low (θ + t)
  rw [inner_unitVec_linePt, add_sub_cancel_left] at this
  rw [← hs, sub_eq_zero.1 h0]
  exact this

/-- Pointwise convergence of support functions implies convergence of the derivatives where they exist. -/
lemma tendsto_deriv_supp {P : ℕ → Set Plane} (hK : IsBody K) (hP : ∀ n, IsBody (P n))
    (h : ∀ θ, Tendsto (fun n => supp (P n) θ) atTop (𝓝 (supp K θ))) {θ : ℝ} (hθ : DifferentiableAt ℝ (fun t : ℝ => supp K (t : Dir)) θ)
    (hn : ∀ n, DifferentiableAt ℝ (fun t : ℝ => supp (P n) (t : Dir)) θ) :
    Tendsto (fun n => deriv (fun t : ℝ => supp (P n) (t : Dir)) θ) atTop (𝓝 (deriv (fun t : ℝ => supp K (t : Dir)) θ)) := by
  set d := deriv (fun t : ℝ => supp K (t : Dir)) θ with hd
  set N : ℝ → ℝ := fun t => supp K ((θ + t : ℝ) : Dir) - supp K (θ : Dir) * Real.cos t with hN
  have dN : ∀ s : ℝ, HasDerivAt (fun t => s * Real.sin t - N t) (s - d) 0 := fun s => by
    have h1 : HasDerivAt (fun t : ℝ => supp K ((θ + t : ℝ) : Dir)) d 0 := by
      have : HasDerivAt (fun t : ℝ => supp K (t : Dir)) d (θ + 0) := by rw [add_zero]; exact hθ.hasDerivAt
      simpa using this.comp_const_add θ 0
    have h2 := ((Real.hasDerivAt_sin 0).const_mul s).sub (h1.sub ((Real.hasDerivAt_cos 0).const_mul (supp K (θ : Dir))))
    convert h2 using 1
    simp
  have lim : ∀ t, Tendsto (fun n => supp (P n) ((θ + t : ℝ) : Dir) - supp (P n) (θ : Dir) * Real.cos t) atTop (𝓝 (N t)) := fun t =>
    (h _).sub ((h _).mul_const _)
  have ge := fun n t => (hP n).supp_add_ge (hn n) t
  have slope : ∀ s : ℝ, Tendsto (fun t => t⁻¹ * (s * Real.sin t - N t)) (𝓝[≠] 0) (𝓝 (s - d)) := fun s => by
    have := (hasDerivAt_iff_tendsto_slope_zero.1 (dN s))
    simpa [hN] using this
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- above
  obtain ⟨t, ht1, ht2, ht3⟩ : ∃ t, 0 < t ∧ t < 1 ∧ 0 < (d + ε) * Real.sin t - N t := by
    have h1 := ((slope (d + ε)).mono_left (nhdsWithin_mono 0 fun x (hx : (0 : ℝ) < x) => hx.ne' : 𝓝[>] (0 : ℝ) ≤ _)).eventually
      (eventually_gt_nhds (by linarith : (0 : ℝ) < d + ε - d))
    obtain ⟨t, h2, h3⟩ := (h1.and (Ioo_mem_nhdsGT one_pos)).exists
    exact ⟨t, h3.1, h3.2, (mul_pos_iff_of_pos_left (inv_pos.2 h3.1)).1 h2⟩
  obtain ⟨r, hr1, hr2, hr3⟩ : ∃ r, r < 0 ∧ -1 < r ∧ 0 < (d - ε) * Real.sin r - N r := by
    have h1 := ((slope (d - ε)).mono_left (nhdsWithin_mono 0 fun x (hx : x < (0 : ℝ)) => hx.ne : 𝓝[<] (0 : ℝ) ≤ _)).eventually
      (eventually_lt_nhds (by linarith : d - ε - d < 0))
    obtain ⟨t, h2, h3⟩ := (h1.and (Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 0))).exists
    refine ⟨t, h3.2, h3.1, ?_⟩
    by_contra hcon
    push Not at hcon
    exact absurd h2 (not_lt.2 (mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.2 h3.2.le) hcon))
  have st : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht1 (by linarith [Real.pi_gt_three])
  have sr : Real.sin r < 0 := Real.sin_neg_of_neg_of_neg_pi_lt hr1 (by linarith [Real.pi_gt_three])
  have a1 := (lim t).eventually (eventually_lt_nhds (sub_pos.1 ht3))
  have a2 := (lim r).eventually (eventually_lt_nhds (sub_pos.1 hr3))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (a1.and a2)
  refine ⟨n₀, fun n hn' => ?_⟩
  obtain ⟨b1, b2⟩ := hn₀ n hn'
  have g1 := ge n t
  have g2 := ge n r
  rw [Real.dist_eq, abs_lt]
  constructor
  · have : deriv (fun t : ℝ => supp (P n) (t : Dir)) θ * Real.sin r < (d - ε) * Real.sin r := by linarith
    by_contra hcon
    have := mul_le_mul_of_nonpos_right (show deriv (fun t : ℝ => supp (P n) (t : Dir)) θ ≤ d - ε by linarith) sr.le
    linarith
  · have : deriv (fun t : ℝ => supp (P n) (t : Dir)) θ * Real.sin t < (d + ε) * Real.sin t := by linarith
    have := lt_of_mul_lt_mul_right this st.le
    linarith

/-- The derivative of the support function is bounded by the support function itself. -/
lemma IsBody.abs_deriv_supp_le (hK : IsBody K) {R : ℝ} (hR : ∀ θ, supp K θ ≤ R) (θ : ℝ) : |deriv (fun t : ℝ => supp K (t : Dir)) θ| ≤ R := by
  have h0 : 0 ≤ R := (hK.supp_pos 0).le.trans (hR 0)
  by_cases hθ : DifferentiableAt ℝ (fun t : ℝ => supp K (t : Dir)) θ
  · have h1 := hK.supp_add_ge hθ (Real.pi / 2)
    have h2 := hK.supp_add_ge hθ (-(Real.pi / 2))
    rw [Real.cos_neg, Real.sin_neg] at h2
    rw [Real.cos_pi_div_two, Real.sin_pi_div_two] at h1 h2
    rw [abs_le]
    constructor
    · linarith [hR ((θ + -(Real.pi / 2) : ℝ) : Dir)]
    · linarith [hR ((θ + Real.pi / 2 : ℝ) : Dir)]
  · rw [deriv_zero_of_not_differentiableAt hθ, abs_zero]; exact h0

/-- **The area formula.** -/
theorem IsBody.angForm_supp (hK : IsBody K) : angForm (fun t : ℝ => supp K (t : Dir)) = (volume K).toReal := by
  obtain ⟨m, hm, hmK⟩ := hK.exists_le_supp
  refine le_antisymm ?_ ?_
  · have h := angForm_exp_le (F := logSupp K) (hK.perLip_supp.log hm fun θ => hmK _)
    simp only [hK.exp_logSupp, hK.wulff_logSupp] at h
    exact h
  -- outer polygons
  have hc := hK.continuous_logSupp
  have poly : ∀ n : ℕ, ∃ P : Set Plane, IsBody P ∧ K ⊆ P ∧ P ⊆ Real.exp (1 / ((n : ℝ) + 1)) • K ∧
      angForm (fun t : ℝ => supp P (t : Dir)) = (volume P).toReal := fun n => by
    obtain ⟨S, -, hS⟩ := exists_net_subset hc hc (e := 1 / ((n : ℝ) + 1)) (by positivity) ∅
    have hS := hS 0 (by simp)
    have e0 : interp (logSupp K) (logSupp K) 0 = logSupp K := by funext; simp [interp]
    rw [e0, hK.wulff_logSupp] at hS
    have hb : Bornology.IsBounded (net S (logSupp K)) := (hK.exp_smul _).compact.isBounded.subset hS
    obtain ⟨S₀, -, h3, h4⟩ := exists_reduced S (logSupp K) hb
    choose α hα using fun i : S₀ => QuotientAddGroup.mk_surjective (i : Dir)
    replace hα : ∀ k : S₀, (α k : Dir) = (k : Dir) := hα
    have H : IsNet α (fun i : S₀ => (i : Dir)) (fun i : S₀ => logSupp K i) := IsNet.of_polygon h4 hα
    refine ⟨net S (logSupp K), ?_, ?_, hS, ?_⟩
    · rw [← h3]; exact h4.isBody
    · have := wulff_subset_net S (logSupp K); rwa [hK.wulff_logSupp] at this
    · rw [← h3]; exact H.angForm_supp
  choose P hP hKP hPK hA using poly
  have e1 : ∀ n θ, supp (P n) θ ≤ Real.exp (1 / ((n : ℝ) + 1)) * supp K θ := fun n θ => by
    refine (hP n).supp_le fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := hPK n hx
    change proj θ (Real.exp _ • y) ≤ _
    rw [proj_smul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hK.proj_le_supp hy θ) (Real.exp_pos _).le
  have hlim0 : Tendsto (fun n : ℕ => Real.exp (1 / ((n : ℝ) + 1))) atTop (𝓝 1) := by
    have := (Real.continuous_exp.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [Real.exp_zero] at this
    exact this
  have hlim : ∀ θ, Tendsto (fun n => supp (P n) θ) atTop (𝓝 (supp K θ)) := fun θ => by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun n => supp_mono hK (hP n) (hKP n) θ) fun n => e1 n θ
    simpa using hlim0.mul_const (supp K θ)
  obtain ⟨M, M0, hM⟩ := hK.perLip_supp.bdd
  have hM' : ∀ θ, supp K θ ≤ M := fun θ => by
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
    exact (le_abs_self _).trans (hM t)
  have ex : ∀ n : ℕ, Real.exp (1 / ((n : ℝ) + 1)) ≤ 3 := fun n => by
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
    exact (Real.exp_le_exp.2 h1).trans (by linarith [Real.exp_one_lt_d9])
  have hPM : ∀ n θ, supp (P n) θ ≤ 3 * M := fun n θ => (e1 n θ).trans (mul_le_mul (ex n) (hM' θ) (hK.supp_pos θ).le (by norm_num))
  have dct : Tendsto (fun n => angForm (fun t : ℝ => supp (P n) (t : Dir))) atTop (𝓝 (angForm fun t : ℝ => supp K (t : Dir))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 2 * (3 * M) ^ 2) ?_ ?_ intervalIntegrable_const ?_
    · refine Eventually.of_forall fun n => ?_
      exact (((hP n).perLip_supp.continuous.measurable.pow_const 2).sub ((measurable_deriv _).pow_const 2)).aestronglyMeasurable
    · refine Eventually.of_forall fun n => ae_of_all _ fun θ _ => ?_
      have h1 := hPM n (θ : Dir)
      have h2 := ((hP n).supp_pos (θ : Dir)).le
      have h3 := abs_le.1 ((hP n).abs_deriv_supp_le (hPM n) θ)
      have h4 : deriv (fun t : ℝ => supp (P n) (t : Dir)) θ ^ 2 ≤ (3 * M) ^ 2 := sq_le_sq' h3.1 h3.2
      have h5 := pow_le_pow_left₀ h2 h1 2
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith [sq_nonneg (supp (P n) (θ : Dir)), sq_nonneg (deriv (fun t : ℝ => supp (P n) (t : Dir)) θ)]
    · filter_upwards [hK.perLip_supp.ae_diff, ae_all_iff.2 fun n => (hP n).perLip_supp.ae_diff] with θ h1 h2 _
      exact ((hlim _).pow 2).sub ((tendsto_deriv_supp hK hP hlim h1 h2).pow 2)
  refine ge_of_tendsto dct (Eventually.of_forall fun n => ?_)
  rw [hA n]
  exact ENNReal.toReal_mono (hP n).volume_ne_top (measure_mono (hKP n))

end InverseConstants
