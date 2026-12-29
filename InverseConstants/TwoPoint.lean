module

public import InverseConstants.Plane

@[expose] public section

/-!
# The two-point form of the chord integrals

For `1 < q ≤ 3` the chord integral of a planar body is `q (q - 1) / 2` times the integral of `|x - y| ^ (q - 3)` over pairs of points.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace InverseConstants

variable {K : Set Plane} {q : ℝ}

/-- The area of the intersection of `K` with its translate by `-d`. -/
noncomputable def cov (K : Set Plane) (d : Plane) : ℝ≥0∞ := ∫⁻ x, K.indicator 1 x * K.indicator 1 (x + d)

/-- The integral of `φ (|τ - σ|) |τ - σ|` over the pairs of points of an interval of length `ℓ`. -/
noncomputable def pairInt (φ : ℝ → ℝ≥0∞) (ℓ : ℝ) : ℝ≥0∞ :=
  ∫⁻ τ in Icc 0 ℓ, ∫⁻ r, φ |r| * ENNReal.ofReal |r| * (Icc 0 ℓ).indicator 1 (τ + r)

lemma pairInt_shift (φ : ℝ → ℝ≥0∞) (a b : ℝ) :
    ∫⁻ τ in Icc a b, ∫⁻ r, φ |r| * ENNReal.ofReal |r| * (Icc a b).indicator 1 (τ + r) = pairInt φ (b - a) := by
  have hp := (measurePreserving_add_right (volume : Measure ℝ) a).setLIntegral_comp_preimage_emb
    (measurableEmbedding_addRight a) (fun τ => ∫⁻ r, φ |r| * ENNReal.ofReal |r| * (Icc a b).indicator 1 (τ + r)) (Icc a b)
  rw [← hp, pairInt]
  have e : (fun x => x + a) ⁻¹' Icc a b = Icc 0 (b - a) := by ext; simp [le_sub_iff_add_le]
  rw [e]
  refine lintegral_congr fun τ => lintegral_congr fun r => ?_
  congr 1
  have : (τ + r ∈ Icc 0 (b - a)) ↔ (τ + a + r ∈ Icc a b) := by
    simp only [mem_Icc]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  by_cases h : τ + r ∈ Icc 0 (b - a)
  · rw [indicator_of_mem h, indicator_of_mem (this.1 h)]; rfl
  · rw [indicator_of_notMem h, indicator_of_notMem fun h' => h (this.2 h')]

lemma IsBody.pairInt_chord (hK : IsBody K) (φ : ℝ → ℝ≥0∞) (θ s : ℝ) :
    pairInt φ (chord K θ s) = ∫⁻ τ, K.indicator 1 (linePt θ s τ) *
      ∫⁻ r, φ |r| * ENNReal.ofReal |r| * K.indicator 1 (linePt θ s τ + r • along θ) := by
  simp only [← linePt_add]
  by_cases h : ∃ τ, linePt θ s τ ∈ K
  · have e := hK.chord_set_eq h
    have e' : ∀ τ, K.indicator (1 : Plane → ℝ≥0∞) (linePt θ s τ) =
        (Icc (-top K θ (-s)) (top K θ s)).indicator 1 τ := fun τ => by rw [← e]; rfl
    simp only [e']
    rw [hK.chord_eq h, show top K θ s + top K θ (-s) = top K θ s - -top K θ (-s) by ring, ← pairInt_shift,
      ← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr fun τ => ?_
    by_cases hτ : τ ∈ Icc (-top K θ (-s)) (top K θ s)
    · rw [indicator_of_mem hτ, indicator_of_mem hτ]; simp
    · rw [indicator_of_notMem hτ, indicator_of_notMem hτ]; simp
  · push Not at h
    have h0 : chord K θ s = 0 := by simp [chord, h]
    simp only [h0, pairInt, Icc_self]
    rw [setLIntegral_measure_zero _ _ (by simp)]
    simp [h]

/-- The integral of a function of the distance over the pairs of points of `K`, computed along the chords. -/
theorem IsBody.lintegral_cov (hK : IsBody K) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ d, φ ‖d‖ * cov K d = ∫⁻ θ in Ioc 0 Real.pi, ∫⁻ s, pairInt φ (chord K θ s) := by
  set F : Plane → ℝ≥0∞ := K.indicator 1 with hF
  have hm : Measurable F := measurable_one.indicator hK.measurableSet
  have hal : Continuous along := continuous_unitVec.comp (continuous_id.add continuous_const)
  have hn : ∀ θ r, ‖r • along θ‖ = |r| := fun θ r => by rw [norm_smul, along, norm_unitVec, mul_one, Real.norm_eq_abs]
  have m3 : Measurable fun x : (ℝ × Plane) × ℝ => φ |x.2| * ENNReal.ofReal |x.2| * F (x.1.2 + x.2 • along x.1.1) := by
    refine ((hφ.comp measurable_snd.abs).mul measurable_snd.abs.ennreal_ofReal).mul (hm.comp ?_)
    exact (continuous_fst.snd.add (continuous_snd.smul (hal.comp continuous_fst.fst))).measurable
  have m2 : Measurable fun x : ℝ × Plane => F x.2 * ∫⁻ r, φ |r| * ENNReal.ofReal |r| * F (x.2 + r • along x.1) :=
    (hm.comp measurable_snd).mul m3.lintegral_prod_right'
  have m5 : Measurable fun x : Plane × Plane => φ ‖x.2‖ * F (x.1 + x.2) :=
    (hφ.comp measurable_snd.norm).mul (hm.comp (measurable_fst.add measurable_snd))
  have m6 : ∀ x, Measurable fun d : Plane => φ ‖d‖ * F (x + d) := fun x =>
    (hφ.comp measurable_norm).mul (hm.comp (measurable_const_add x))
  have e1 : ∀ θ, ∫⁻ s, pairInt φ (chord K θ s) =
      ∫⁻ x, F x * ∫⁻ r, φ |r| * ENNReal.ofReal |r| * F (x + r • along θ) := fun θ => by
    simp only [hK.pairInt_chord]
    exact lintegral_linePt θ (F := fun x => F x * ∫⁻ r, φ |r| * ENNReal.ofReal |r| * F (x + r • along θ))
      (m2.comp measurable_prodMk_left)
  have e2 : ∀ x, ∫⁻ θ in Ioc 0 Real.pi, F x * ∫⁻ r, φ |r| * ENNReal.ofReal |r| * F (x + r • along θ) =
      F x * ∫⁻ d, φ ‖d‖ * F (x + d) := by
    intro x
    have m4 : Measurable fun θ => ∫⁻ r, φ |r| * ENNReal.ofReal |r| * F (x + r • along θ) :=
      m3.lintegral_prod_right'.comp (measurable_id.prodMk measurable_const)
    have h := lintegral_along (F := fun d => φ ‖d‖ * F (x + d)) (m6 x)
    simp only [hn] at h
    rw [lintegral_const_mul _ m4, ← h]
    congr 1
    refine lintegral_congr fun θ => lintegral_congr fun r => ?_
    ring
  simp only [e1]
  rw [lintegral_lintegral_swap m2.aemeasurable]
  simp only [e2]
  have e3 : ∀ x, F x * ∫⁻ d, φ ‖d‖ * F (x + d) = ∫⁻ d, F x * (φ ‖d‖ * F (x + d)) := fun x =>
    (lintegral_const_mul _ (m6 x)).symm
  simp only [e3]
  rw [lintegral_lintegral_swap ((hm.comp measurable_fst).mul m5).aemeasurable]
  refine lintegral_congr fun d => ?_
  have m7 : Measurable fun x : Plane => F x * F (x + d) := hm.mul (hm.comp (measurable_add_const d))
  rw [cov, ← hF, ← lintegral_const_mul _ m7]
  refine lintegral_congr fun x => ?_
  ring

lemma pairInt_rpow (hq : 1 < q) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    ENNReal.ofReal (q * (q - 1) / 2) * pairInt (fun r => ENNReal.ofReal (r ^ (q - 3))) ℓ = ENNReal.ofReal (ℓ ^ q) := by
  have h1 : ∀ τ ∈ Icc 0 ℓ, ∫⁻ r, ENNReal.ofReal (|r| ^ (q - 3)) * ENNReal.ofReal |r| * (Icc 0 ℓ).indicator 1 (τ + r) =
      ENNReal.ofReal ((τ ^ (q - 1) + (ℓ - τ) ^ (q - 1)) / (q - 1)) := by
    intro τ hτ
    have e : ∀ᵐ r : ℝ, ENNReal.ofReal (|r| ^ (q - 3)) * ENNReal.ofReal |r| * (Icc 0 ℓ).indicator 1 (τ + r) =
        (Icc (-τ) (ℓ - τ)).indicator (fun r => ENNReal.ofReal (|r| ^ (q - 2))) r := by
      filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with r hr
      have hr0 : 0 < |r| := abs_pos.2 hr
      rw [← ENNReal.ofReal_mul (by positivity)]
      have : |r| ^ (q - 3) * |r| = |r| ^ (q - 2) := by
        nth_rewrite 2 [← Real.rpow_one |r|]
        rw [← Real.rpow_add hr0]; congr 1; ring
      rw [this]
      by_cases h : r ∈ Icc (-τ) (ℓ - τ)
      · rw [indicator_of_mem h, indicator_of_mem (by constructor <;> linarith [h.1, h.2])]; simp
      · rw [indicator_of_notMem h, indicator_of_notMem fun h' => h (by constructor <;> linarith [h'.1, h'.2])]; simp
    have hi : ∀ a b : ℝ, IntervalIntegrable (fun r : ℝ => |r| ^ (q - 2)) volume a b := fun a b => by
      have hp : ∀ c : ℝ, 0 ≤ c → IntervalIntegrable (fun r : ℝ => |r| ^ (q - 2)) volume 0 c := fun c hc => by
        refine (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < q - 2)).congr fun r hr => ?_
        rw [uIoc_of_le hc] at hr
        simp only [abs_of_pos hr.1]
      have hn : ∀ c : ℝ, IntervalIntegrable (fun r : ℝ => |r| ^ (q - 2)) volume 0 c := fun c => by
        rcases le_total 0 c with h | h
        · exact hp c h
        · have := (hp (-c) (by linarith)).comp_sub_left 0
          simpa using this
      exact (hn a).symm.trans (hn b)
    rw [lintegral_congr_ae e, lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [hτ.1, hτ.2])).1 (hi _ _))
      (ae_of_all _ fun r => Real.rpow_nonneg (abs_nonneg r) _), integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [hτ.1, hτ.2])]
    congr 1
    have hc : ∀ c : ℝ, 0 ≤ c → ∫ r in (0 : ℝ)..c, |r| ^ (q - 2) = c ^ (q - 1) / (q - 1) := fun c hc => by
      have : ∫ r in (0 : ℝ)..c, |r| ^ (q - 2) = ∫ r in (0 : ℝ)..c, r ^ (q - 2) :=
        intervalIntegral.integral_congr fun r hr => by
          rw [uIcc_of_le hc] at hr; simp only [abs_of_nonneg hr.1]
      rw [this, integral_rpow (Or.inl (by linarith)), show q - 2 + 1 = q - 1 by ring, Real.zero_rpow (by linarith), sub_zero]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-τ) 0) (hi 0 _), hc _ (by linarith [hτ.2])]
    have := intervalIntegral.integral_comp_neg (a := 0) (b := τ) fun r : ℝ => |r| ^ (q - 2)
    simp only [abs_neg, neg_zero] at this
    rw [← this, hc _ hτ.1]
    ring
  have i1 : IntervalIntegrable (fun τ : ℝ => τ ^ (q - 1)) volume 0 ℓ := intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have i2 : IntervalIntegrable (fun τ : ℝ => (ℓ - τ) ^ (q - 1)) volume 0 ℓ := by
    have := i1.comp_sub_left ℓ
    simpa using this.symm
  rw [pairInt, setLIntegral_congr_fun measurableSet_Icc h1, ← ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hℓ).1 ((i1.add i2).div_const _))
    ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun τ hτ => div_nonneg (add_nonneg (Real.rpow_nonneg hτ.1 _)
      (Real.rpow_nonneg (by linarith [hτ.2]) _)) (by linarith))), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hℓ, ← ENNReal.ofReal_mul (div_nonneg (mul_nonneg (by linarith) (by linarith)) zero_le_two)]
  congr 1
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add i1 i2,
    intervalIntegral.integral_comp_sub_left (fun r : ℝ => r ^ (q - 1)), sub_self, sub_zero,
    integral_rpow (Or.inl (by linarith)), show q - 1 + 1 = q by ring, Real.zero_rpow (by linarith), sub_zero]
  have : q - 1 ≠ 0 := by linarith
  have : q ≠ 0 := by linarith
  field_simp; ring

/-- The two-point form of the chord integral. -/
theorem IsBody.ofReal_chordInt_eq (hK : IsBody K) (hq : 1 < q) :
    ENNReal.ofReal (chordInt q K) =
      ENNReal.ofReal (q * (q - 1) / 2) * ∫⁻ d, ENNReal.ofReal (‖d‖ ^ (q - 3)) * cov K d := by
  rw [hK.ofReal_chordInt (by linarith), hK.lintegral_cov (φ := fun r => ENNReal.ofReal (r ^ (q - 3))) (by fun_prop),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun θ => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun s => (pairInt_rpow hq (chord_nonneg _ _ _)).symm

end InverseConstants
