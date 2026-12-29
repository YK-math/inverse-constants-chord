module

public import InverseConstants.Endpoint

@[expose] public section

/-!
# Faces of planar bodies

For almost every direction the face of a planar body is a point. Consequently the chords of `a • K` that miss the
interior of `K` are short for `a` near `1`, and their contribution to the chord integral is of smaller order.
-/

open Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal NNReal

namespace InverseConstants

lemma inner_unitVec_linePt (a θ s τ : ℝ) :
    inner ℝ (unitVec a) (linePt θ s τ) = s * Real.cos (a - θ) + τ * Real.sin (a - θ) := by
  rw [linePt, inner_add_right, inner_smul_right, inner_smul_right, inner_unitVec, inner_unitVec, ← sub_sub,
    Real.cos_sub_pi_div_two]

lemma proj_coe_eq (a : ℝ) (x : Plane) : proj (a : Dir) x = |inner ℝ (unitVec a) x| := by
  obtain ⟨s, τ, rfl⟩ := exists_linePt a x
  rw [proj_linePt_self, inner_unitVec_linePt]; simp

lemma norm_unitVec_sub_le (a b : ℝ) : ‖unitVec a - unitVec b‖ ≤ |a - b| := by
  refine abs_le_of_sq_le_sq' ?_ (abs_nonneg _) |>.2
  rw [sq_abs, @norm_sub_sq_real, norm_unitVec, norm_unitVec, inner_unitVec]
  linarith [Real.one_sub_sq_div_two_le_cos (x := a - b)]

variable {K : Set Plane}

lemma IsBody.lipschitz_supp (hK : IsBody K) : ∃ R : ℝ≥0, LipschitzWith R fun t : ℝ => supp K (t : Dir) := by
  obtain ⟨R, hR⟩ := hK.compact.isBounded.exists_norm_le
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0 (interior_subset hK.zero_mem_interior))
  refine ⟨R.toNNReal, LipschitzWith.of_le_add_mul _ fun a b => ?_⟩
  obtain ⟨x, hx, hx'⟩ := hK.exists_supp_eq (a : Dir)
  rw [← hx', proj_coe_eq]
  have h1 := hK.proj_le_supp hx (b : Dir)
  rw [proj_coe_eq] at h1
  have h2 : |inner ℝ (unitVec a) x| ≤ |inner ℝ (unitVec b) x| + |inner ℝ (unitVec a - unitVec b) x| := by
    rw [inner_sub_left]
    have := abs_add_le (inner ℝ (unitVec b) x) (inner ℝ (unitVec a) x - inner ℝ (unitVec b) x)
    rwa [add_sub_cancel] at this
  have h3 : |inner ℝ (unitVec a - unitVec b) x| ≤ |a - b| * R :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul (norm_unitVec_sub_le a b) (hR x hx) (norm_nonneg _) (abs_nonneg _))
  rw [Real.dist_eq, Real.coe_toNNReal R hR0]
  linarith

/-- The face in direction `θ` is a point. -/
def PointFace (K : Set Plane) (θ : ℝ) : Prop := ∀ x ∈ K, ∀ y ∈ K, inner ℝ (unitVec θ) x = supp K (θ : Dir) →
  inner ℝ (unitVec θ) y = supp K (θ : Dir) → x = y

lemma IsBody.ae_pointFace (hK : IsBody K) : ∀ᵐ θ : ℝ, PointFace K θ := by
  obtain ⟨R, hR⟩ := hK.lipschitz_supp
  filter_upwards [hR.ae_differentiableAt_real] with θ hθ
  have key : ∀ x ∈ K, inner ℝ (unitVec θ) x = supp K (θ : Dir) →
      x = linePt θ (supp K (θ : Dir)) (_root_.deriv (fun t : ℝ => supp K (t : Dir)) θ) := fun x hx h => by
    obtain ⟨s, τ, rfl⟩ := exists_linePt θ x
    have hs : s = supp K (θ : Dir) := by rw [inner_unitVec_linePt] at h; simpa using h
    have hd : HasDerivAt (fun a : ℝ => supp K (a : Dir) - inner ℝ (unitVec a) (linePt θ s τ))
        (_root_.deriv (fun t : ℝ => supp K (t : Dir)) θ - τ) θ := by
      refine hθ.hasDerivAt.sub ?_
      simp only [inner_unitVec_linePt]
      have h1 : HasDerivAt (fun a : ℝ => a - θ) 1 θ := (hasDerivAt_id θ).sub_const θ
      have h2 := (h1.cos.const_mul s).add (h1.sin.const_mul τ)
      convert h2 using 1
      simp
    have hmin : IsLocalMin (fun a : ℝ => supp K (a : Dir) - inner ℝ (unitVec a) (linePt θ s τ)) θ :=
      Eventually.of_forall fun a => by
        have h1 := hK.proj_le_supp hx (a : Dir)
        rw [proj_coe_eq] at h1
        dsimp only
        rw [h, sub_self]
        linarith [le_abs_self (inner ℝ (unitVec a) (linePt θ s τ))]
    have h0 := hmin.hasDerivAt_eq_zero hd
    rw [hs, sub_eq_zero.1 h0]
  intro x hx y hy h1 h2
  rw [key x hx h1, key y hy h2]

lemma IsBody.smul (hK : IsBody K) {a : ℝ} (ha : 0 < a) : IsBody (a • K) := by
  have h1 : a • K = wulff id fun θ => logSupp K θ + Real.log a := by
    rw [← smul_wulff, hK.wulff_logSupp, Real.exp_log ha]
  rw [h1]; exact isBody_wulff_id (hK.continuous_logSupp.add continuous_const)

lemma IsBody.chord_neg (hK : IsBody K) (θ s : ℝ) : chord K θ (-s) = chord K θ s := by
  by_cases h : ∃ τ, linePt θ s τ ∈ K
  · have h' : ∃ τ, linePt θ (-s) τ ∈ K := by
      obtain ⟨τ, hτ⟩ := h; exact ⟨-τ, by rw [← neg_linePt]; exact hK.symm _ hτ⟩
    rw [hK.chord_eq h, hK.chord_eq h', neg_neg, add_comm]
  · have h' : ¬ ∃ τ, linePt θ (-s) τ ∈ K := by
      rintro ⟨τ, hτ⟩
      exact h ⟨-τ, by have := hK.symm _ hτ; rwa [neg_linePt, neg_neg] at this⟩
    push Not at h h'
    simp [chord, h, h']

lemma norm_linePt_sub (θ s τ τ' : ℝ) : ‖linePt θ s τ - linePt θ s τ'‖ = |τ - τ'| := by
  have : linePt θ s τ - linePt θ s τ' = (τ - τ') • along θ := by simp [linePt, along, sub_smul]
  rw [this, norm_smul, norm_along, mul_one, Real.norm_eq_abs]

/-- Near a point face the chords of slightly larger bodies are short. -/
lemma IsBody.eventually_chord_le (hK : IsBody K) {θ : ℝ} (hθ : PointFace K θ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in 𝓝 (1 : ℝ), ∀ s, supp K (θ : Dir) ≤ |s| → chord (a • K) θ s ≤ ε := by
  set h := supp K (θ : Dir) with hh
  -- the points of `K` near the supporting line are close to each other
  have hδ : ∃ δ > 0, ∀ x ∈ K, ∀ y ∈ K, h - δ ≤ inner ℝ (unitVec θ) x → h - δ ≤ inner ℝ (unitVec θ) y → ‖x - y‖ < ε / 2 := by
    by_contra! hcon
    have hin : ∀ x ∈ K, inner ℝ (unitVec θ) x ≤ h := fun x hx => by
      have := hK.proj_le_supp hx (θ : Dir); rw [proj_coe_eq] at this; exact (le_abs_self _).trans this
    choose x hx y hy h1 h2 h3 using fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) (by positivity)
    obtain ⟨z, hz, φ, hφ, hlim⟩ := (hK.compact.prod hK.compact).tendsto_subseq (x := fun n => (x n, y n)) fun n =>
      ⟨hx n, hy n⟩
    have hx' : Tendsto (fun n => x (φ n)) atTop (𝓝 z.1) := (continuous_fst.tendsto z).comp hlim
    have hy' : Tendsto (fun n => y (φ n)) atTop (𝓝 z.2) := (continuous_snd.tendsto z).comp hlim
    have ht : Tendsto (fun n => h - 1 / (((φ n : ℕ) : ℝ) + 1)) atTop (𝓝 h) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
      simpa using this.const_sub h
    have a1 : inner ℝ (unitVec θ) z.1 = h := le_antisymm (hin _ hz.1)
      (le_of_tendsto_of_tendsto' ht (tendsto_const_nhds.inner hx') fun n => h1 _)
    have a2 : inner ℝ (unitVec θ) z.2 = h := le_antisymm (hin _ hz.2)
      (le_of_tendsto_of_tendsto' ht (tendsto_const_nhds.inner hy') fun n => h2 _)
    have a3 : ε / 2 ≤ ‖z.1 - z.2‖ := ge_of_tendsto' (hx'.sub hy').norm fun n => h3 _
    rw [hθ _ hz.1 _ hz.2 a1 a2, sub_self, norm_zero] at a3
    linarith
  obtain ⟨δ, hδ0, hδ⟩ := hδ
  have hhp : 0 < h := hK.supp_pos _
  have e1 : ∀ᶠ a in 𝓝 (1 : ℝ), h - δ < h / a := by
    have : ContinuousAt (fun a : ℝ => h / a) 1 := continuousAt_const.div continuousAt_id one_ne_zero
    refine this.tendsto.eventually (lt_mem_nhds ?_)
    simp only [div_one]; linarith
  filter_upwards [e1, lt_mem_nhds (zero_lt_one' ℝ), gt_mem_nhds (one_lt_two (α := ℝ))] with a h1 ha0 ha2
  have pos : ∀ s, h ≤ s → chord (a • K) θ s ≤ ε := fun s hs => by
    have hb := hK.smul ha0
    by_cases hne : ∃ τ, linePt θ s τ ∈ a • K
    · have m1 := hb.top_mem hne
      have m2 : linePt θ s (-top (a • K) θ (-s)) ∈ a • K := by
        have : ∃ τ, linePt θ (-s) τ ∈ a • K := by
          obtain ⟨τ, hτ⟩ := hne; exact ⟨-τ, by rw [← neg_linePt]; exact hb.symm _ hτ⟩
        have := hb.symm _ (hb.top_mem this); rwa [neg_linePt, neg_neg] at this
      rw [mem_smul_set_iff_inv_smul_mem₀ ha0.ne', smul_linePt] at m1 m2
      have hin : ∀ τ, h - δ ≤ inner ℝ (unitVec θ) (linePt θ (a⁻¹ * s) τ) := fun τ => by
        rw [inner_unitVec_linePt, sub_self, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero, ← div_eq_inv_mul]
        exact h1.le.trans (div_le_div_of_nonneg_right hs ha0.le)
      have h3 := hδ _ m1 _ m2 (hin _) (hin _)
      rw [norm_linePt_sub, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 ha0), sub_neg_eq_add, ← hb.chord_eq hne,
        abs_of_nonneg (chord_nonneg _ _ _), ← div_eq_inv_mul, div_lt_iff₀ ha0] at h3
      nlinarith
    · push Not at hne
      simp [chord, hne, hε.le]
  intro s hs
  rcases le_total 0 s with h0 | h0
  · exact pos s (by rwa [abs_of_nonneg h0] at hs)
  · rw [← (hK.smul ha0).chord_neg]; exact pos (-s) (by rwa [abs_of_nonpos h0] at hs)

/-- The contribution of the lines that miss the interior of `K`. -/
lemma IsBody.outer_le (hK : IsBody K) {θ a q m : ℝ} (ha : 1 ≤ a) (hq : 0 < q) (hm0 : 0 ≤ m)
    (hm : ∀ s, supp K (θ : Dir) ≤ |s| → chord (a • K) θ s ≤ m) :
    ∫ s in {s | supp K (θ : Dir) ≤ |s|}, chord (a • K) θ s ^ q ≤ 2 * ((a - 1) * supp K (θ : Dir)) * m ^ q := by
  set h := supp K (θ : Dir) with hh
  have ha0 : 0 < a := by linarith
  have hb := hK.smul ha0
  have hhp : 0 < h := hK.supp_pos _
  have hz : ∀ s, a * h < |s| → chord (a • K) θ s = 0 := fun s hs => by
    have : ∀ τ, linePt θ s τ ∉ a • K := fun τ hτ => by
      rw [mem_smul_set_iff_inv_smul_mem₀ ha0.ne', smul_linePt] at hτ
      have := hK.proj_le_supp hτ (θ : Dir)
      rw [proj_linePt_self, abs_mul, abs_of_pos (inv_pos.2 ha0), ← div_eq_inv_mul, div_le_iff₀ ha0] at this
      linarith
    simp [chord, this]
  have hS : MeasurableSet {s : ℝ | h ≤ |s|} := measurableSet_le measurable_const measurable_norm
  set T := Icc (-(a * h)) (-h) ∪ Icc h (a * h) with hT
  have hTm : MeasurableSet T := measurableSet_Icc.union measurableSet_Icc
  have hTv : volume.real T ≤ 2 * ((a - 1) * h) := by
    refine (measureReal_union_le _ _).trans ?_
    rw [Real.volume_real_Icc, Real.volume_real_Icc]
    have : 0 ≤ (a - 1) * h := mul_nonneg (by linarith) hhp.le
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]; linarith
  have hTt : volume T ≠ ∞ := (measure_union_lt_top measure_Icc_lt_top measure_Icc_lt_top).ne
  calc ∫ s in {s | h ≤ |s|}, chord (a • K) θ s ^ q ≤ ∫ s in {s | h ≤ |s|}, T.indicator (fun _ => m ^ q) s := by
        refine integral_mono_of_nonneg (ae_of_all _ fun s => Real.rpow_nonneg (chord_nonneg _ _ _) _)
          (((integrable_indicator_iff hTm).2 (integrableOn_const hTt)).integrableOn) ?_
        filter_upwards [ae_restrict_mem hS] with s hs
        by_cases hsT : s ∈ T
        · rw [indicator_of_mem hsT]
          exact Real.rpow_le_rpow (chord_nonneg _ _ _) (hm s hs) hq.le
        · rw [indicator_of_notMem hsT, hz s ?_, Real.zero_rpow hq.ne']
          by_contra hcon
          have h2 := abs_le.1 (not_lt.1 hcon)
          refine hsT ?_
          rcases le_total 0 s with h0 | h0
          · right; rw [abs_of_nonneg h0] at hs; exact ⟨hs, h2.2⟩
          · left; rw [abs_of_nonpos h0] at hs; exact ⟨h2.1, by linarith⟩
    _ ≤ ∫ s, T.indicator (fun _ => m ^ q) s := by
        refine setIntegral_le_integral ((integrable_indicator_iff hTm).2 (integrableOn_const hTt)) (ae_of_all _ fun s => ?_)
        exact indicator_nonneg (fun _ _ => Real.rpow_nonneg hm0 _) s
    _ = volume.real T * m ^ q := by rw [integral_indicator hTm, setIntegral_const, smul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hTv (Real.rpow_nonneg hm0 _)

end InverseConstants
