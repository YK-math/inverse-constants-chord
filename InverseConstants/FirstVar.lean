module

public import InverseConstants.Corner
public import InverseConstants.Face

@[expose] public section

/-!
# The first variation of the chord integrals

We compute the right derivative of `t ↦ chordInt q (wulff u (c + t * V ∘ u))` for nonnegative `V`. The derivative is an
integral over all lines that meet the interior: the upper end point of a chord moves with speed `speed K p * V φ`, where
`φ` is the outer normal at the end point.
-/

open Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal NNReal

namespace InverseConstants

variable {K L : Set Plane}

/-- The speed of the upper end point for the dilations of `K`. -/
noncomputable def speed (K : Set Plane) (p : ℝ × ℝ) : ℝ := supp K (normal K p) / proj (normal K p) (along p.1)

/-- The reflection of lines at the origin. -/
def refl (p : ℝ × ℝ) : ℝ × ℝ := (p.1, -p.2)

/-- All undirected lines. -/
noncomputable def strip : Set (ℝ × ℝ) := Ioc 0 Real.pi ×ˢ univ

/-- The undirected lines that meet the interior of `K`. -/
noncomputable def lines (K : Set Plane) : Set (ℝ × ℝ) := strip ∩ cross K

lemma measurableSet_strip : MeasurableSet strip := measurableSet_Ioc.prod MeasurableSet.univ

lemma IsBody.measurableSet_lines (hK : IsBody K) : MeasurableSet (lines K) := measurableSet_strip.inter hK.measurableSet_cross

lemma refl_refl (p : ℝ × ℝ) : refl (refl p) = p := by simp [refl]

lemma refl_mem_cross {p : ℝ × ℝ} : refl p ∈ cross K ↔ p ∈ cross K := by simp [refl, cross]

lemma refl_preimage_lines : refl ⁻¹' lines K = lines K := by ext p; simp [lines, strip, refl, cross]

lemma measurePreserving_refl : MeasurePreserving refl :=
  (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)

lemma measurableEmbedding_refl : MeasurableEmbedding refl :=
  measurePreserving_refl.measurable.measurableEmbedding fun p q h => by rw [← refl_refl p, h, refl_refl]

lemma integral_refl (f : ℝ × ℝ → ℝ) : ∫ p in lines K, f (refl p) = ∫ p in lines K, f p := by
  have := measurePreserving_refl.setIntegral_preimage_emb measurableEmbedding_refl f (lines K)
  rwa [refl_preimage_lines] at this

lemma integrableOn_refl {f : ℝ × ℝ → ℝ} (h : IntegrableOn f (lines K)) : IntegrableOn (fun p => f (refl p)) (lines K) := by
  have := (measurePreserving_refl.integrableOn_comp_preimage measurableEmbedding_refl (f := f) (s := lines K)).2 h
  rwa [refl_preimage_lines] at this

lemma IsBody.normal_pos (hK : IsBody K) {p : ℝ × ℝ} (hp : p ∈ cross K) : 0 < proj (normal K p) (along p.1) :=
  ((hK.isNormal_normal hp).growth hK hp).1

lemma IsBody.speed_nonneg (hK : IsBody K) {p : ℝ × ℝ} (hp : p ∈ cross K) : 0 ≤ speed K p :=
  div_nonneg (hK.supp_pos _).le (hK.normal_pos hp).le

lemma continuous_proj_along : Continuous fun q : Dir × ℝ => proj q.1 (along q.2) := by
  have h : Continuous fun q : Dir × ℝ => (q.1, along q.2) :=
    continuous_fst.prodMk (continuous_unitVec.comp (continuous_snd.add continuous_const))
  exact continuous_proj.comp h

lemma IsBody.aemeasurable_supp_normal (hK : IsBody K) :
    AEMeasurable (fun p => supp K (normal K p)) (volume.restrict (cross K)) :=
  hK.continuous_supp.measurable.comp_aemeasurable hK.aemeasurable_normal

lemma IsBody.aemeasurable_proj_normal (hK : IsBody K) :
    AEMeasurable (fun p => proj (normal K p) (along p.1)) (volume.restrict (cross K)) := by
  have h3 : AEMeasurable (fun p : ℝ × ℝ => (normal K p, p.1)) (volume.restrict (cross K)) :=
    hK.aemeasurable_normal.prodMk measurable_fst.aemeasurable
  let G : Dir × ℝ → ℝ := fun q => proj q.1 (along q.2)
  have hg : Measurable G := continuous_proj_along.measurable
  have h4 : (fun p => proj (normal K p) (along p.1)) = fun p => G (normal K p, p.1) := rfl
  rw [h4]
  clear_value G
  exact hg.comp_aemeasurable h3

lemma IsBody.aemeasurable_speed (hK : IsBody K) : AEMeasurable (speed K) (volume.restrict (cross K)) := by
  unfold speed
  exact hK.aemeasurable_supp_normal.div hK.aemeasurable_proj_normal

lemma restrict_lines_le : volume.restrict (lines K) ≤ volume.restrict (cross K) :=
  Measure.restrict_mono inter_subset_right le_rfl

/-- A chord grows at most like the chord of a dilate. -/
lemma IsBody.top_sub_le (hK : IsBody K) (hL : IsBody L) (hKL : K ⊆ L) {r : ℝ} (hr : L ⊆ Real.exp r • K) {p : ℝ × ℝ}
    (hp : p ∈ cross K) : top L p.1 p.2 - top K p.1 p.2 ≤ (Real.exp r - 1) * speed K p := by
  have h := (hK.isNormal_normal hp).top_sub_le hK hL hKL hp (b := Real.exp r * supp K (normal K p)) fun x hx => by
    obtain ⟨y, hy, rfl⟩ := hr hx
    simp only [proj_smul, abs_of_pos (Real.exp_pos r)]
    exact mul_le_mul_of_nonneg_left (hK.proj_le_supp hy _) (Real.exp_pos _).le
  refine h.trans (le_of_eq ?_)
  rw [speed]; ring

lemma IsBody.chord_sub_eq (hK : IsBody K) (hL : IsBody L) (hKL : K ⊆ L) {p : ℝ × ℝ} (hp : p ∈ cross K) :
    chord L p.1 p.2 - chord K p.1 p.2 = (top L p.1 p.2 - top K p.1 p.2) +
      (top L (refl p).1 (refl p).2 - top K (refl p).1 (refl p).2) := by
  have h := hK.exists_mem hp
  rw [hK.chord_eq h, hL.chord_eq (by obtain ⟨τ, hτ⟩ := h; exact ⟨τ, hKL hτ⟩)]
  simp only [refl]; ring

lemma IsBody.chord_sub_le (hK : IsBody K) (hL : IsBody L) (hKL : K ⊆ L) {r : ℝ} (hr : L ⊆ Real.exp r • K) {p : ℝ × ℝ}
    (hp : p ∈ cross K) : chord L p.1 p.2 - chord K p.1 p.2 ≤ (Real.exp r - 1) * (speed K p + speed K (refl p)) := by
  rw [hK.chord_sub_eq hL hKL hp, mul_add]
  exact add_le_add (hK.top_sub_le hL hKL hr hp) (hK.top_sub_le hL hKL hr (refl_mem_cross.2 hp))

section Variation

variable {ι : Type*} [TopologicalSpace ι] [CompactSpace ι] {u : ι → Dir} {c : ι → ℝ} {V : Dir → ℝ}

lemma ae_regular (hK : IsBody K) : ∀ᵐ p : ℝ × ℝ, p ∉ corner K ∧ refl p ∉ corner K :=
  hK.ae_notMem_corner.and (measurePreserving_refl.quasiMeasurePreserving.ae hK.ae_notMem_corner)

/-- The right derivative of a chord. -/
lemma tendsto_chord (hu : Continuous u) (hc : Continuous c) (hV : Continuous V) (hV0 : ∀ φ, 0 ≤ V φ)
    (hb : ∀ t : ℝ, IsBody (wulff u fun i => c i + t * V (u i))) (hK : K = wulff u c) {p : ℝ × ℝ} (hp : p ∈ cross K)
    (h1 : p ∉ corner K) (h2 : refl p ∉ corner K) :
    Tendsto (fun t : ℝ => (chord (wulff u fun i => c i + t * V (u i)) p.1 p.2 - chord K p.1 p.2) / t) (𝓝[>] 0)
      (𝓝 (speed K p * V (normal K p) + speed K (refl p) * V (normal K (refl p)))) := by
  have hKb : IsBody K := by have := hb 0; simp only [zero_mul, add_zero] at this; rwa [hK]
  have hp' : refl p ∈ cross K := refl_mem_cross.2 hp
  have t1 := tendsto_top hu hc hV hV0 hb hK hp (hKb.isNormal_normal hp) fun ψ hψ => hKb.eq_normal hp h1 hψ
  have t2 := tendsto_top hu hc hV hV0 hb hK hp' (hKb.isNormal_normal hp') fun ψ hψ => hKb.eq_normal hp' h2 hψ
  have h := t1.add t2
  rw [mul_div_right_comm, mul_div_right_comm] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [hKb.chord_sub_eq (hb t) (by
    rw [hK]; exact wulff_mono fun i => by have := mul_nonneg (le_of_lt ht) (hV0 (u i)); linarith) hp, add_div]

end Variation

/-- The speed of the end points is integrable. -/
lemma IsBody.integrableOn_speed (hK : IsBody K) : IntegrableOn (speed K) (lines K) := by
  obtain ⟨R, hR0, hR⟩ := hK.exists_norm_le
  have hmeas : AEMeasurable (speed K) (volume.restrict (lines K)) := hK.aemeasurable_speed.mono_measure restrict_lines_le
  have hnn : 0 ≤ᵐ[volume.restrict (lines K)] speed K := by
    filter_upwards [ae_restrict_mem hK.measurableSet_lines] with p hp using hK.speed_nonneg hp.2
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal hnn]
  set s : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hs
  have hs0 : ∀ n, 0 < s n := fun n => by positivity
  have hslim : Tendsto s atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall hs0⟩
  have hsub : ∀ n, K ⊆ Real.exp (s n) • K := fun n => by
    conv_lhs => rw [← hK.wulff_logSupp]
    conv_rhs => rw [← hK.wulff_logSupp]
    rw [smul_wulff]; exact wulff_mono fun i => by linarith [hs0 n]
  have hb : ∀ n, IsBody (Real.exp (s n) • K) := fun n => hK.smul (Real.exp_pos _)
  have hRn : ∀ n, ∀ x ∈ Real.exp (s n) • K, ‖x‖ ≤ Real.exp (s n) * R := by
    rintro n _ ⟨x, hx, rfl⟩
    simp only [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (hR x hx) (Real.exp_pos _).le
  have i0 : IntegrableOn (fun p : ℝ × ℝ => chord K p.1 p.2) strip := by
    have := integrableOn_chord hK.measurableSet one_pos hR0.le hR
    simp only [Real.rpow_one] at this; exact this
  have i1 : ∀ n, IntegrableOn (fun p : ℝ × ℝ => chord (Real.exp (s n) • K) p.1 p.2) strip := fun n => by
    have := integrableOn_chord (hb n).measurableSet one_pos (by positivity) (hRn n)
    simp only [Real.rpow_one] at this; exact this
  have i2 : ∀ n, IntegrableOn (fun p : ℝ × ℝ => (chord (Real.exp (s n) • K) p.1 p.2 - chord K p.1 p.2) / s n) strip :=
    fun n => ((i1 n).sub i0).div_const _
  have hnnq : ∀ n (p : ℝ × ℝ), 0 ≤ (chord (Real.exp (s n) • K) p.1 p.2 - chord K p.1 p.2) / s n := fun n p =>
    div_nonneg (sub_nonneg.2 (chord_mono (hsub n) (hRn n) _ _)) (hs0 n).le
  have hint : ∀ n, ∫⁻ p in strip, ENNReal.ofReal ((chord (Real.exp (s n) • K) p.1 p.2 - chord K p.1 p.2) / s n) =
      ENNReal.ofReal ((Real.exp (2 * s n) - 1) / s n * chordInt 1 K) := fun n => by
    rw [← ofReal_integral_eq_lintegral_ofReal (i2 n) (ae_of_all _ (hnnq n)), integral_div,
      integral_sub (i1 n) i0]
    have e1 := chordInt_smul (Real.exp_pos (s n)) K hK.measurableSet one_pos hR0.le hR
    have e2 : ∀ L : Set Plane, ∫ p in strip, chord L p.1 p.2 = chordInt 1 L := fun L => by simp [chordInt, strip]
    rw [e2, e2, e1, ← Real.exp_mul]
    congr 1
    rw [show s n * (1 + 1) = 2 * s n by ring]; ring
  have hlim : Tendsto (fun n => ENNReal.ofReal ((Real.exp (2 * s n) - 1) / s n * chordInt 1 K)) atTop
      (𝓝 (ENNReal.ofReal (2 * chordInt 1 K))) := by
    refine (ENNReal.continuous_ofReal.tendsto _).comp (Tendsto.mul_const _ ?_)
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (2 * t)) 2 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).exp
    refine (h1.tendsto_slope_zero_right.comp hslim).congr fun n => ?_
    simp [div_eq_inv_mul]
  have hpt : ∀ᵐ p ∂volume.restrict (lines K), ENNReal.ofReal (speed K p) ≤
      liminf (fun n => ENNReal.ofReal ((chord (Real.exp (s n) • K) p.1 p.2 - chord K p.1 p.2) / s n)) atTop := by
    filter_upwards [ae_restrict_mem hK.measurableSet_lines, ae_restrict_of_ae (ae_regular hK)] with p hp hr
    have e : ∀ t : ℝ, wulff id (fun i => logSupp K i + t * (fun _ : Dir => (1 : ℝ)) (id i)) = Real.exp t • K := fun t => by
      conv_rhs => rw [← hK.wulff_logSupp]
      rw [smul_wulff]; simp
    have h := tendsto_chord (u := id) (c := logSupp K) (V := fun _ => 1) continuous_id hK.continuous_logSupp
      continuous_const (fun _ => zero_le_one) (fun t => by rw [e]; exact hK.smul (Real.exp_pos _)) hK.wulff_logSupp.symm
      hp.2 hr.1 hr.2
    have h' : (fun t : ℝ => (chord (wulff id fun i => logSupp K i + t * (fun _ : Dir => (1 : ℝ)) (id i)) p.1 p.2 -
        chord K p.1 p.2) / t) = fun t : ℝ => (chord (Real.exp t • K) p.1 p.2 - chord K p.1 p.2) / t := by
      funext t; rw [e]
    rw [h', mul_one, mul_one] at h
    have h2 := ((ENNReal.continuous_ofReal.tendsto _).comp (h.comp hslim)).liminf_eq
    refine le_trans ?_ (le_of_eq h2.symm)
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (hK.speed_nonneg (refl_mem_cross.2 hp.2)))
  calc ∫⁻ p in lines K, ENNReal.ofReal (speed K p)
      ≤ ∫⁻ p in lines K, liminf (fun n => ENNReal.ofReal ((chord (Real.exp (s n) • K) p.1 p.2 - chord K p.1 p.2) / s n))
          atTop := lintegral_mono_ae hpt
    _ ≤ liminf (fun n => ∫⁻ p in lines K, ENNReal.ofReal ((chord (Real.exp (s n) • K) p.1 p.2 - chord K p.1 p.2) / s n))
          atTop := lintegral_liminf_le fun n =>
        (((measurable_chord (hb n).measurableSet).sub (measurable_chord hK.measurableSet)).div_const _).ennreal_ofReal
    _ ≤ liminf (fun n => ENNReal.ofReal ((Real.exp (2 * s n) - 1) / s n * chordInt 1 K)) atTop := by
        refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
        rw [← hint n]
        exact lintegral_mono_set inter_subset_left
    _ = ENNReal.ofReal (2 * chordInt 1 K) := hlim.liminf_eq
    _ < ∞ := ENNReal.ofReal_lt_top

end InverseConstants
