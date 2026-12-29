module

public import InverseConstants.FirstVar

@[expose] public section

/-!
# The right derivative of the chord integral
-/

open Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal NNReal

namespace InverseConstants

variable {K L : Set Plane}

lemma restrict_strip : (volume : Measure (ℝ × ℝ)).restrict strip = (volume.restrict (Ioc 0 Real.pi)).prod volume := by
  rw [strip, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]

/-- The Bernoulli bound for differences of powers. -/
lemma rpow_sub_le {x y q : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) (hq : 1 ≤ q) : x ^ q - y ^ q ≤ q * x ^ (q - 1) * (x - y) := by
  rcases (hy.trans hyx).eq_or_lt with h | hx
  · have : y = 0 := le_antisymm (h ▸ hyx) hy
    rw [← h, this]; simp
  have h1 := one_add_mul_self_le_rpow_one_add (s := y / x - 1) (by have := div_nonneg hy hx.le; linarith) hq
  rw [add_sub_cancel, Real.div_rpow hy hx.le, le_div_iff₀ (Real.rpow_pos_of_pos hx _)] at h1
  have h2 : x ^ q = x ^ (q - 1) * x := by rw [← Real.rpow_add_one hx.ne', sub_add_cancel]
  have h3 : (1 + q * (y / x - 1)) * x ^ q = x ^ q + q * x ^ (q - 1) * (y - x) := by
    rw [h2]; field_simp
  linarith

lemma exp_sub_one_div_le {t M : ℝ} (hM : 0 ≤ M) (ht : 0 < t) (ht1 : t ≤ 1) : (Real.exp (t * M) - 1) / t ≤ M * Real.exp M := by
  rw [div_le_iff₀ ht]
  have h1 := Real.add_one_le_exp (-(t * M))
  have h2 : Real.exp (t * M) ≤ Real.exp M := Real.exp_le_exp.2 (by nlinarith)
  have h3 : Real.exp (-(t * M)) * Real.exp (t * M) = 1 := by rw [← Real.exp_add]; simp
  have h4 : 0 ≤ t * M := by positivity
  nlinarith [Real.exp_pos (t * M)]

/-- The lines that miss the interior of `K` contribute a term of smaller order. -/
lemma IsBody.tendsto_outer (hK : IsBody K) {q M : ℝ} (hq : 1 ≤ q) (hM : 0 ≤ M) :
    Tendsto (fun t : ℝ => (∫ p in strip \ cross K, chord (Real.exp (t * M) • K) p.1 p.2 ^ q) / t) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨R, hR0, hR⟩ := hK.exists_norm_le
  have hq0 : 0 < q := by linarith
  have hb : ∀ t : ℝ, IsBody (Real.exp (t * M) • K) := fun t => hK.smul (Real.exp_pos _)
  have hRt : ∀ t : ℝ, ∀ x ∈ Real.exp (t * M) • K, ‖x‖ ≤ Real.exp (t * M) * R := by
    rintro t _ ⟨x, hx, rfl⟩
    simp only [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (hR x hx) (Real.exp_pos _).le
  have hsR : ∀ θ : ℝ, supp K (θ : Dir) ≤ R := fun θ => hK.supp_le fun x hx => (proj_le_norm _ _).trans (hR x hx)
  set J : ℝ → ℝ → ℝ := fun t θ => ∫ s in {s | supp K (θ : Dir) ≤ |s|}, chord (Real.exp (t * M) • K) θ s ^ q with hJ
  have hS : ∀ θ : ℝ, MeasurableSet {s : ℝ | supp K (θ : Dir) ≤ |s|} := fun θ => measurableSet_le measurable_const measurable_norm
  have hind : ∀ t, IntegrableOn ((cross K)ᶜ.indicator fun p : ℝ × ℝ => chord (Real.exp (t * M) • K) p.1 p.2 ^ q) strip :=
    fun t => (integrableOn_chord (hb t).measurableSet hq0 (by positivity) (hRt t)).indicator hK.measurableSet_cross.compl
  have hJ2 : ∀ t θ, ∫ s, (cross K)ᶜ.indicator (fun p : ℝ × ℝ => chord (Real.exp (t * M) • K) p.1 p.2 ^ q) (θ, s) = J t θ :=
    fun t θ => by
      show _ = ∫ s in {s | supp K (θ : Dir) ≤ |s|}, chord (Real.exp (t * M) • K) θ s ^ q
      rw [← integral_indicator (hS θ)]
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      change (cross K)ᶜ.indicator (fun p : ℝ × ℝ => chord (Real.exp (t * M) • K) p.1 p.2 ^ q) (θ, s) = _
      by_cases h : supp K (θ : Dir) ≤ |s|
      · rw [indicator_of_mem (show (θ, s) ∈ (cross K)ᶜ from not_lt.2 h),
          indicator_of_mem (show s ∈ {s : ℝ | supp K (θ : Dir) ≤ |s|} from h)]
      · rw [indicator_of_notMem (show (θ, s) ∉ (cross K)ᶜ from fun h' => h (not_lt.1 h')),
          indicator_of_notMem (show s ∉ {s : ℝ | supp K (θ : Dir) ≤ |s|} from h)]
  have hJint : ∀ t, ∫ p in strip \ cross K, chord (Real.exp (t * M) • K) p.1 p.2 ^ q = ∫ θ in Ioc 0 Real.pi, J t θ :=
    fun t => by
      have h := hind t
      rw [IntegrableOn, restrict_strip] at h
      rw [Set.sdiff_eq, ← setIntegral_indicator hK.measurableSet_cross.compl, restrict_strip, integral_prod _ h]
      simp only [hJ2]
  have hJm : ∀ t, AEStronglyMeasurable (J t) (volume.restrict (Ioc 0 Real.pi)) := fun t => by
    have h := hind t
    rw [IntegrableOn, restrict_strip] at h
    have := h.integral_prod_left.aestronglyMeasurable
    simp only [hJ2] at this; exact this
  have hJ0 : ∀ t θ, 0 ≤ J t θ := fun t θ => integral_nonneg fun s => Real.rpow_nonneg (chord_nonneg _ _ _) _
  have hexp1 : ∀ {t : ℝ}, 0 < t → 1 ≤ Real.exp (t * M) := fun ht => Real.one_le_exp (by positivity)
  have hJle : ∀ {t θ m : ℝ}, 0 < t → t ≤ 1 → 0 ≤ m →
      (∀ s, supp K (θ : Dir) ≤ |s| → chord (Real.exp (t * M) • K) θ s ≤ m) →
      J t θ / t ≤ 2 * (M * Real.exp M) * R * m ^ q := fun {t θ m} ht ht1 hm0 hm => by
    have h1 := hK.outer_le (hexp1 ht) hq0 hm0 hm
    have h2 := exp_sub_one_div_le hM ht ht1
    have h3 := hsR θ
    have h4 := (hK.supp_pos (θ : Dir)).le
    have h5 : 0 ≤ m ^ q := Real.rpow_nonneg hm0 _
    have h6 : 0 ≤ (Real.exp (t * M) - 1) / t := div_nonneg (sub_nonneg.2 (hexp1 ht)) ht.le
    calc J t θ / t ≤ 2 * ((Real.exp (t * M) - 1) * supp K (θ : Dir)) * m ^ q / t := div_le_div_of_nonneg_right h1 ht.le
      _ = 2 * ((Real.exp (t * M) - 1) / t * supp K (θ : Dir)) * m ^ q := by ring
      _ ≤ 2 * ((M * Real.exp M) * R) * m ^ q := by gcongr
      _ = _ := by ring
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hone : ∀ᶠ t : ℝ in 𝓝[>] 0, t ≤ 1 :=
    ((ge_mem_nhds (zero_lt_one' ℝ)).filter_mono nhdsWithin_le_nhds)
  have hmain : Tendsto (fun t : ℝ => ∫ θ in Ioc 0 Real.pi, J t θ / t) (𝓝[>] 0) (𝓝 (∫ _ in Ioc 0 Real.pi, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ => 2 * (M * Real.exp M) * R * (2 * (Real.exp M * R)) ^ q) ?_ ?_ (integrable_const _) ?_
    · exact Eventually.of_forall fun t => by simp only [div_eq_mul_inv]; exact (hJm t).mul_const _
    · filter_upwards [hpos, hone] with t ht ht1
      refine ae_of_all _ fun θ => ?_
      rw [Real.norm_of_nonneg (div_nonneg (hJ0 t θ) ht.le)]
      refine hJle ht ht1 (by positivity) fun s _ => (chord_le (by positivity) (hRt t) θ s).trans ?_
      have : Real.exp (t * M) ≤ Real.exp M := Real.exp_le_exp.2 (by nlinarith)
      gcongr
    · filter_upwards [ae_restrict_of_ae hK.ae_pointFace] with θ hθ
      rw [Metric.tendsto_nhds]
      intro ε hε
      set C := 2 * (M * Real.exp M) * R with hC
      have hC0 : 0 ≤ C := by positivity
      set m := min 1 (ε / (2 * (C + 1))) with hm
      have hm0 : 0 < m := by positivity
      have hcont : Tendsto (fun t : ℝ => Real.exp (t * M)) (𝓝[>] 0) (𝓝 1) := by
        have : Continuous fun t : ℝ => Real.exp (t * M) := by fun_prop
        have h := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        simpa using h
      filter_upwards [hpos, hone, hcont.eventually (hK.eventually_chord_le hθ hm0)] with t ht ht1 hch
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (hJ0 t θ) ht.le)]
      refine (hJle ht ht1 hm0.le hch).trans_lt ?_
      have h1 : m ^ q ≤ m := by
        have := Real.rpow_le_rpow_of_exponent_ge hm0 (min_le_left _ _) hq
        rwa [Real.rpow_one] at this
      calc C * m ^ q ≤ C * (ε / (2 * (C + 1))) := mul_le_mul_of_nonneg_left (h1.trans (min_le_right _ _)) hC0
        _ < ε := by rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]; nlinarith
  rw [integral_zero] at hmain
  refine hmain.congr fun t => ?_
  rw [hJint, integral_div]

section Main

variable {ι : Type*} [TopologicalSpace ι] [CompactSpace ι] {u : ι → Dir} {c : ι → ℝ} {V : Dir → ℝ}

/-- The integrand of the first variation. -/
noncomputable def rate (q : ℝ) (K : Set Plane) (V : Dir → ℝ) (p : ℝ × ℝ) : ℝ :=
  2 * q * chord K p.1 p.2 ^ (q - 1) * (speed K p * V (normal K p))

lemma IsBody.integrableOn_speed_mul (hK : IsBody K) (hV : Continuous V) :
    IntegrableOn (fun p => speed K p * V (normal K p)) (lines K) := by
  obtain ⟨M, hM⟩ := (isCompact_range hV.norm).bddAbove
  exact hK.integrableOn_speed.mul_bdd (c := M)
    ((hV.measurable.comp_aemeasurable hK.aemeasurable_normal).mono_measure restrict_lines_le).aestronglyMeasurable
    (ae_of_all _ fun p => hM (mem_range_self _))

lemma IsBody.integrableOn_pow_mul (hK : IsBody K) {q : ℝ} (hq : 1 ≤ q) {f : ℝ × ℝ → ℝ} (hf : IntegrableOn f (lines K)) :
    IntegrableOn (fun p => q * chord K p.1 p.2 ^ (q - 1) * f p) (lines K) := by
  obtain ⟨R, hR0, hR⟩ := hK.exists_norm_le
  refine hf.bdd_mul (c := q * (2 * R) ^ (q - 1))
    (((measurable_chord hK.measurableSet).pow_const _).const_mul q).aestronglyMeasurable (ae_of_all _ fun p => ?_)
  have h0 := chord_nonneg K p.1 p.2
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h0 (chord_le hR0.le hR _ _) (by linarith)) (by linarith)

lemma IsBody.integral_rate (hK : IsBody K) {q : ℝ} (hq : 1 ≤ q) (hV : Continuous V) :
    ∫ p in lines K, q * chord K p.1 p.2 ^ (q - 1) *
      (speed K p * V (normal K p) + speed K (refl p) * V (normal K (refl p))) = ∫ p in lines K, rate q K V p := by
  have i1 := hK.integrableOn_pow_mul hq (hK.integrableOn_speed_mul hV)
  have i2 := hK.integrableOn_pow_mul hq (integrableOn_refl (hK.integrableOn_speed_mul hV))
  have e : ∫ p in lines K, q * chord K p.1 p.2 ^ (q - 1) * (speed K (refl p) * V (normal K (refl p))) =
      ∫ p in lines K, q * chord K p.1 p.2 ^ (q - 1) * (speed K p * V (normal K p)) := by
    rw [← integral_refl fun p => q * chord K p.1 p.2 ^ (q - 1) * (speed K p * V (normal K p))]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [refl]
    rw [hK.chord_neg]
  simp only [mul_add]
  rw [integral_add i1 i2, e, ← two_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [rate]; ring

/-- The right derivative of the chord integral for nonnegative variations. -/
theorem tendsto_chordInt (hu : Continuous u) (hc : Continuous c) (hV : Continuous V) (hV0 : ∀ φ, 0 ≤ V φ)
    (hb : ∀ t : ℝ, IsBody (wulff u fun i => c i + t * V (u i))) (hK : K = wulff u c) {q : ℝ} (hq : 1 ≤ q) :
    Tendsto (fun t : ℝ => (chordInt q (wulff u fun i => c i + t * V (u i)) - chordInt q K) / t) (𝓝[>] 0)
      (𝓝 (∫ p in lines K, rate q K V p)) := by
  have hKb : IsBody K := by have := hb 0; simp only [zero_mul, add_zero] at this; rwa [hK]
  have hq0 : 0 < q := by linarith
  set L : ℝ → Set Plane := fun t => wulff u fun i => c i + t * V (u i) with hL
  obtain ⟨M, hM⟩ := (isCompact_range hV).bddAbove
  have hM' : ∀ φ, V φ ≤ M := fun φ => hM (mem_range_self φ)
  have hM0 : 0 ≤ M := (hV0 0).trans (hM' 0)
  have hKL : ∀ {t : ℝ}, 0 < t → K ⊆ L t := fun {t} ht => by
    rw [hK]; exact wulff_mono fun i => by have := mul_nonneg ht.le (hV0 (u i)); linarith
  have hLK : ∀ {t : ℝ}, 0 < t → L t ⊆ Real.exp (t * M) • K := fun {t} ht => by
    rw [hK, smul_wulff]; exact wulff_mono fun i => by
      have := mul_le_mul_of_nonneg_left (hM' (u i)) ht.le; linarith
  obtain ⟨R, hR0, hR⟩ := hKb.exists_norm_le
  have hb2 : ∀ t : ℝ, IsBody (Real.exp (t * M) • K) := fun t => hKb.smul (Real.exp_pos _)
  have hRt : ∀ {t : ℝ}, 0 < t → t ≤ 1 → ∀ x ∈ Real.exp (t * M) • K, ‖x‖ ≤ Real.exp M * R := by
    rintro t ht ht1 _ ⟨x, hx, rfl⟩
    simp only [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul (Real.exp_le_exp.2 (by nlinarith)) (hR x hx) (norm_nonneg _) (Real.exp_pos _).le
  have hRL : ∀ {t : ℝ}, 0 < t → t ≤ 1 → ∀ x ∈ L t, ‖x‖ ≤ Real.exp M * R := fun ht ht1 x hx =>
    hRt ht ht1 x (hLK ht hx)
  have hR' : 0 ≤ Real.exp M * R := by positivity
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hone : ∀ᶠ t : ℝ in 𝓝[>] 0, t ≤ 1 := (ge_mem_nhds (zero_lt_one' ℝ)).filter_mono nhdsWithin_le_nhds
  have iK : IntegrableOn (fun p : ℝ × ℝ => chord K p.1 p.2 ^ q) strip := integrableOn_chord hKb.measurableSet hq0 hR0.le hR
  have iL : ∀ {t : ℝ}, 0 < t → t ≤ 1 → IntegrableOn (fun p : ℝ × ℝ => chord (L t) p.1 p.2 ^ q) strip := fun ht ht1 =>
    integrableOn_chord (hb _).measurableSet hq0 hR' (hRL ht ht1)
  have iQ : ∀ {t : ℝ}, 0 < t → t ≤ 1 →
      IntegrableOn (fun p : ℝ × ℝ => (chord (L t) p.1 p.2 ^ q - chord K p.1 p.2 ^ q) / t) strip := fun ht ht1 =>
    ((iL ht ht1).sub iK).div_const _
  have hmono : ∀ {t : ℝ}, 0 < t → t ≤ 1 → ∀ p : ℝ × ℝ, chord K p.1 p.2 ≤ chord (L t) p.1 p.2 := fun ht ht1 p =>
    chord_mono (hKL ht) (hRL ht ht1) _ _
  -- the lines through the interior
  have inner : Tendsto (fun t : ℝ => ∫ p in lines K, (chord (L t) p.1 p.2 ^ q - chord K p.1 p.2 ^ q) / t) (𝓝[>] 0)
      (𝓝 (∫ p in lines K, rate q K V p)) := by
    rw [← hKb.integral_rate hq hV]
    have hsp := hKb.integrableOn_speed.add (integrableOn_refl hKb.integrableOn_speed)
    refine tendsto_integral_filter_of_dominated_convergence
      (fun p => q * (2 * (Real.exp M * R)) ^ (q - 1) * (M * Real.exp M) * (speed K p + speed K (refl p))) ?_ ?_
      (hsp.const_mul _) ?_
    · exact Eventually.of_forall fun t => ((((measurable_chord (hb t).measurableSet).pow_const q).sub
        ((measurable_chord hKb.measurableSet).pow_const q)).div_const t).aestronglyMeasurable
    · filter_upwards [hpos, hone] with t ht ht1
      filter_upwards [ae_restrict_mem hKb.measurableSet_lines] with p hp
      have h0 := chord_nonneg K p.1 p.2
      have h1 := hmono ht ht1 p
      have h2 := rpow_sub_le h0 h1 hq
      have h3 := hKb.chord_sub_le (hb t) (hKL ht) (hLK ht) hp.2
      have h4 := exp_sub_one_div_le hM0 ht ht1
      have h5 := add_nonneg (hKb.speed_nonneg hp.2) (hKb.speed_nonneg (refl_mem_cross.2 hp.2))
      have h6 : chord (L t) p.1 p.2 ^ (q - 1) ≤ (2 * (Real.exp M * R)) ^ (q - 1) :=
        Real.rpow_le_rpow (h0.trans h1) (chord_le hR' (hRL ht ht1) _ _) (by linarith)
      have h7 : 0 ≤ Real.exp (t * M) - 1 := sub_nonneg.2 (Real.one_le_exp (by positivity))
      rw [Real.norm_of_nonneg (div_nonneg (sub_nonneg.2 (Real.rpow_le_rpow h0 h1 hq0.le)) ht.le)]
      calc _ ≤ q * chord (L t) p.1 p.2 ^ (q - 1) * (chord (L t) p.1 p.2 - chord K p.1 p.2) / t :=
            div_le_div_of_nonneg_right h2 ht.le
        _ ≤ q * (2 * (Real.exp M * R)) ^ (q - 1) * ((Real.exp (t * M) - 1) * (speed K p + speed K (refl p))) / t := by
            have := sub_nonneg.2 h1
            gcongr
        _ = q * (2 * (Real.exp M * R)) ^ (q - 1) * ((Real.exp (t * M) - 1) / t) * (speed K p + speed K (refl p)) := by ring
        _ ≤ _ := by gcongr
    · filter_upwards [ae_restrict_mem hKb.measurableSet_lines, ae_restrict_of_ae (ae_regular hKb)] with p hp hr
      have h := tendsto_chord hu hc hV hV0 hb hK hp.2 hr.1 hr.2
      set D := speed K p * V (normal K p) + speed K (refl p) * V (normal K (refl p))
      have hL0 : L 0 = K := by simp [hL, hK]
      have hd : HasDerivWithinAt (fun t => chord (L t) p.1 p.2) D (Ioi 0) 0 := by
        rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
        refine h.congr fun t => ?_
        rw [slope_def_field, sub_zero, hL0]
      have hd2 := hd.rpow_const (p := q) (Or.inr hq)
      rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at hd2
      simp only [hL0] at hd2
      have e : D * q * chord K p.1 p.2 ^ (q - 1) = q * chord K p.1 p.2 ^ (q - 1) * D := by ring
      rw [e] at hd2
      refine hd2.congr fun t => ?_
      rw [slope_def_field, sub_zero, hL0]
  -- the other lines
  have outer : Tendsto (fun t : ℝ => ∫ p in strip \ cross K, (chord (L t) p.1 p.2 ^ q - chord K p.1 p.2 ^ q) / t) (𝓝[>] 0)
      (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hKb.tendsto_outer hq hM0) ?_ ?_
    · filter_upwards [hpos, hone] with t ht ht1
      exact integral_nonneg fun p => div_nonneg
        (sub_nonneg.2 (Real.rpow_le_rpow (chord_nonneg _ _ _) (hmono ht ht1 p) hq0.le)) ht.le
    · filter_upwards [hpos, hone] with t ht ht1
      rw [← integral_div]
      refine integral_mono ((iQ ht ht1).mono_set sdiff_subset)
        (((integrableOn_chord (hb2 t).measurableSet hq0 hR' (hRt ht ht1)).mono_set sdiff_subset).div_const _) fun p => ?_
      refine div_le_div_of_nonneg_right ?_ ht.le
      have h1 := Real.rpow_nonneg (chord_nonneg K p.1 p.2) q
      have h2 := Real.rpow_le_rpow (chord_nonneg (L t) p.1 p.2) (chord_mono (hLK ht) (hRt ht ht1) p.1 p.2) hq0.le
      linarith
  have h := inner.add outer
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [hpos, hone] with t ht ht1
  rw [lines, integral_inter_add_sdiff hKb.measurableSet_cross (iQ ht ht1), integral_div, integral_sub (iL ht ht1) iK]
  rfl

end Main

end InverseConstants
