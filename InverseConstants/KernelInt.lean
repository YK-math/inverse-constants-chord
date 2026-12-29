module

public import InverseConstants.ChordAverage
public import InverseConstants.InterpEnergy

@[expose] public section

/-!
# The truncated kernel of the disk form
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace InverseConstants

variable {Z : C(Dir, ℝ)} {w : ℝ → ℝ} {q η μ : ℝ}

/-- The kernel for the direction `θ` at the boundary angle `φ`, without the directions close to `φ`. -/
noncomputable def nearKer (q η μ : ℝ) (Z : C(Dir, ℝ)) (φ θ : ℝ) : ℝ≥0∞ :=
  (nearDir η φ)ᶜ.indicator
    (fun θ => ENNReal.ofReal ((2 * |Real.sin (θ - φ)|) ^ (q - 3) * ((Z (φ : Dir) - Z ((2 * θ - φ : ℝ) : Dir)) ^ 2 - μ))) θ

lemma continuous_dir (Z : C(Dir, ℝ)) : Continuous fun x : ℝ => Z (x : Dir) :=
  Z.continuous.comp (AddCircle.continuous_mk' Real.pi)

lemma measurable_nearKer : Measurable fun p : ℝ × ℝ => nearKer q η μ Z p.1 p.2 := by
  have hZ := continuous_dir Z
  have h1 : Continuous fun p : ℝ × ℝ => (Z (p.1 : Dir) - Z ((2 * p.2 - p.1 : ℝ) : Dir)) ^ 2 - μ :=
    (((hZ.comp continuous_fst).sub (hZ.comp (by fun_prop : Continuous fun p : ℝ × ℝ => 2 * p.2 - p.1))).pow 2).sub continuous_const
  have h2 : Measurable fun p : ℝ × ℝ => (2 * |Real.sin (p.2 - p.1)|) ^ (q - 3) := by fun_prop
  have hs : MeasurableSet {p : ℝ × ℝ | ¬ |Real.sin (p.2 - p.1)| < η} :=
    (measurableSet_lt (f := fun p : ℝ × ℝ => |Real.sin (p.2 - p.1)|) (by fun_prop) measurable_const).compl
  exact Measurable.indicator (f := fun p : ℝ × ℝ => ENNReal.ofReal ((2 * |Real.sin (p.2 - p.1)|) ^ (q - 3) *
    ((Z (p.1 : Dir) - Z ((2 * p.2 - p.1 : ℝ) : Dir)) ^ 2 - μ))) (h2.mul h1.measurable).ennreal_ofReal hs

/-- The positive part has at least the integral. -/
lemma ofReal_integral_le_lintegral {s : Set ℝ} (f : ℝ → ℝ) :
    ENNReal.ofReal (∫ x in s, f x) ≤ ∫⁻ x in s, ENNReal.ofReal (f x) := by
  by_cases hf : Integrable f (volume.restrict s)
  · refine ENNReal.ofReal_le_of_le_toReal ?_
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf]
    linarith [ENNReal.toReal_nonneg (a := ∫⁻ x in s, ENNReal.ofReal (-f x))]
  · rw [integral_undef hf, ENNReal.ofReal_zero]; exact zero_le

lemma measurable_nearKer_shift : Measurable fun p : ℝ × ℝ => nearKer q η μ Z p.1 (p.2 + p.1) := by
  have h : Measurable fun p : ℝ × ℝ => (p.1, p.2 + p.1) := by fun_prop
  have := (measurable_nearKer (q := q) (η := η) (μ := μ) (Z := Z)).comp h
  exact this

lemma coe_add_pi (x : ℝ) : ((x + Real.pi : ℝ) : Dir) = (x : Dir) := coe_eq_iff_dir.2 ⟨1, by simp⟩

lemma nearKer_add_pi (φ θ : ℝ) : nearKer q η μ Z φ (θ + Real.pi) = nearKer q η μ Z φ θ := by
  have e1 : |Real.sin (θ + Real.pi - φ)| = |Real.sin (θ - φ)| := by
    rw [show θ + Real.pi - φ = θ - φ + Real.pi by ring, Real.sin_add_pi, abs_neg]
  have e2 : ((2 * (θ + Real.pi) - φ : ℝ) : Dir) = ((2 * θ - φ : ℝ) : Dir) := coe_eq_iff_dir.2 ⟨2, by push_cast; ring⟩
  unfold nearKer
  by_cases h : θ ∈ (nearDir η φ)ᶜ
  · have h' : θ + Real.pi ∈ (nearDir η φ)ᶜ := by simpa only [nearDir, mem_compl_iff, mem_ofPred_eq, e1] using h
    rw [indicator_of_mem h, indicator_of_mem h', e1, e2]
  · have h' : θ + Real.pi ∉ (nearDir η φ)ᶜ := by simpa only [nearDir, mem_compl_iff, mem_ofPred_eq, e1] using h
    rw [indicator_of_notMem h, indicator_of_notMem h']

lemma nearKer_add_pi_left (φ θ : ℝ) : nearKer q η μ Z (φ + Real.pi) θ = nearKer q η μ Z φ θ := by
  have e1 : |Real.sin (θ - (φ + Real.pi))| = |Real.sin (θ - φ)| := by
    rw [show θ - (φ + Real.pi) = θ - φ - Real.pi by ring, Real.sin_sub_pi, abs_neg]
  have e2 : ((2 * θ - (φ + Real.pi) : ℝ) : Dir) = ((2 * θ - φ : ℝ) : Dir) := coe_eq_iff_dir.2 ⟨-1, by push_cast; ring⟩
  unfold nearKer
  by_cases h : θ ∈ (nearDir η φ)ᶜ
  · have h' : θ ∈ (nearDir η (φ + Real.pi))ᶜ := by simpa only [nearDir, mem_compl_iff, mem_ofPred_eq, e1] using h
    rw [indicator_of_mem h, indicator_of_mem h', e1, e2, coe_add_pi]
  · have h' : θ ∉ (nearDir η (φ + Real.pi))ᶜ := by simpa only [nearDir, mem_compl_iff, mem_ofPred_eq, e1] using h
    rw [indicator_of_notMem h, indicator_of_notMem h']

lemma pi_mul_mean (f : Dir → ℝ) : Real.pi * mean f = ∫ x in Ioc 0 Real.pi, f (x : Dir) := by
  have h := AddCircle.integral_preimage Real.pi 0 f
  rw [zero_add] at h
  rw [h, mean, AddCircle.volume_eq_smul_haarAddCircle, integral_smul_measure, ENNReal.toReal_ofReal Real.pi_pos.le, smul_eq_mul]

/-- The powers of the chords of the unit disk away from the diagonal. -/
lemma rpow_sin_le (hq : 1 ≤ q) (hq3 : q ≤ 3) (hη : 0 < η) (hη2 : η ≤ 1 / 2) {x : ℝ} (h : 2 * η ≤ x) :
    x ^ (q - 3) ≤ 1 / (4 * η ^ 2) := by
  have h1 : x ^ (q - 3) ≤ (2 * η) ^ (q - 3) := Real.rpow_le_rpow_of_nonpos (by linarith) h (by linarith)
  have h2 : (2 * η) ^ (q - 3) ≤ (2 * η) ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge (by linarith) (by linarith) (by linarith)
  refine h1.trans (h2.trans (le_of_eq ?_))
  rw [Real.rpow_neg (by linarith), Real.rpow_two]; field_simp; ring

lemma sq_circDist_two_mul (t : ℝ) : circDist (2 * t) = 2 * Real.sin t := by
  rw [circDist, mul_div_cancel_left₀ _ (two_ne_zero (α := ℝ))]

/-- The kernel times the mean square of the difference is bounded. -/
lemma HasRate.kernel_le (h : HasRate Z w) {t : ℝ} (ht : 0 ≤ Real.sin t) :
    (2 * Real.sin t) ^ (q - 3) * diffSq Z (2 * t) ≤ (2 * Real.sin t) ^ (q - 1) * energy w := by
  have h1 := h.diffSq_le (2 * t)
  rw [sq_circDist_two_mul] at h1
  rcases ht.eq_or_lt with h0 | h0
  · rw [← h0] at h1 ⊢
    have : diffSq Z (2 * t) = 0 := le_antisymm (by simpa using h1) (diffSq_nonneg _ _)
    rw [this, mul_zero]
    have := energy_nonneg w
    positivity
  · refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq ?_)
    rw [← mul_assoc, ← Real.rpow_two, ← Real.rpow_add (by positivity)]; congr 2; ring

/-- The integral over the boundary angle for a fixed increment. -/
lemma le_lintegral_diff (t : ℝ) :
    ENNReal.ofReal (Real.pi * (diffSq Z (2 * t) - μ)) ≤
      ∫⁻ φ in Ioc 0 Real.pi, ENNReal.ofReal ((Z (φ : Dir) - Z ((φ + 2 * t : ℝ) : Dir)) ^ 2 - μ) := by
  have hZ := continuous_dir Z
  have hc : Continuous fun φ : ℝ => (Z (φ : Dir) - Z ((φ + 2 * t : ℝ) : Dir)) ^ 2 :=
    (hZ.sub (hZ.comp (by fun_prop : Continuous fun φ : ℝ => φ + 2 * t))).pow 2
  have hi : IntegrableOn (fun φ : ℝ => (Z (φ : Dir) - Z ((φ + 2 * t : ℝ) : Dir)) ^ 2) (Ioc 0 Real.pi) :=
    (hc.continuousOn.integrableOn_Icc (a := 0) (b := Real.pi)).mono_set Ioc_subset_Icc_self
  have e : Real.pi * (diffSq Z (2 * t) - μ) =
      ∫ φ in Ioc 0 Real.pi, ((Z (φ : Dir) - Z ((φ + 2 * t : ℝ) : Dir)) ^ 2 - μ) := by
    rw [integral_sub hi (integrable_const _), mul_sub, diffSq, pi_mul_mean]
    simp [Real.pi_pos.le]
  rw [e]
  exact ofReal_integral_le_lintegral _

/-- The kernel as a function of the increment. -/
lemma nearKer_shift (φ t : ℝ) : nearKer q η μ Z φ (t + φ) = (nearDir η 0)ᶜ.indicator
    (fun t => ENNReal.ofReal ((2 * |Real.sin t|) ^ (q - 3)) *
      ENNReal.ofReal ((Z (φ : Dir) - Z ((φ + 2 * t : ℝ) : Dir)) ^ 2 - μ)) t := by
  have m : t + φ ∈ (nearDir η φ)ᶜ ↔ t ∈ (nearDir η 0)ᶜ := by
    simp only [nearDir, mem_compl_iff, mem_ofPred_eq, add_sub_cancel_right, sub_zero]
  unfold nearKer
  by_cases ht : t ∈ (nearDir η 0)ᶜ
  · rw [indicator_of_mem ht, indicator_of_mem (m.2 ht), add_sub_cancel_right, ENNReal.ofReal_mul (by positivity),
      show 2 * (t + φ) - φ = φ + 2 * t by ring]
  · rw [indicator_of_notMem ht, indicator_of_notMem (mt m.1 ht)]

lemma lintegral_nearKer_eq : ∫⁻ φ in Ioc 0 Real.pi, ∫⁻ θ in Ioc 0 Real.pi, nearKer q η μ Z φ θ =
    ∫⁻ t in Ioc 0 Real.pi, ∫⁻ φ in Ioc 0 Real.pi, nearKer q η μ Z φ (t + φ) := by
  have s1 : ∀ φ, ∫⁻ θ in Ioc 0 Real.pi, nearKer q η μ Z φ θ = ∫⁻ t in Ioc 0 Real.pi, nearKer q η μ Z φ (t + φ) := fun φ => by
    have h1 := lintegral_shift (fun θ => nearKer q η μ Z φ θ) 0 Real.pi φ
    have h2 := lintegral_periodic Real.pi_pos (g := fun θ => nearKer q η μ Z φ θ) (fun θ => nearKer_add_pi φ θ) 0 φ
    rw [zero_add] at h1 h2
    rw [h1, h2, add_comm Real.pi φ]
  have mk : Measurable (Function.uncurry fun φ t : ℝ => nearKer q η μ Z φ (t + φ)) :=
    measurable_nearKer_shift
  rw [lintegral_congr s1, lintegral_lintegral_swap mk.aemeasurable]

/-- The lower bound for a fixed increment. -/
lemma HasRate.low_nearKer (h : HasRate Z w) (hq : 1 ≤ q) (hq3 : q ≤ 3) (hη : 0 < η) (hη2 : η ≤ 1 / 2) (hμ : 0 ≤ μ) {t : ℝ}
    (ht : t ∈ Ioc 0 Real.pi) :
    ENNReal.ofReal (Real.pi * ((2 * Real.sin t) ^ (q - 3) * diffSq Z (2 * t) - (nearDir η 0).indicator 1 t * energy w -
      μ / (4 * η ^ 2))) ≤ ∫⁻ φ in Ioc 0 Real.pi, nearKer q η μ Z φ (t + φ) := by
  have hp := Real.pi_pos
  have hen := energy_nonneg w
  have hs : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le ht.2
  have hμ' : 0 ≤ μ / (4 * η ^ 2) := by positivity
  simp only [nearKer_shift]
  by_cases hn : t ∈ nearDir η 0
  · refine le_of_eq_of_le (ENNReal.ofReal_of_nonpos ?_) zero_le
    refine mul_nonpos_of_nonneg_of_nonpos hp.le ?_
    rw [indicator_of_mem hn, Pi.one_apply, one_mul]
    have hn : |Real.sin (t - 0)| < η := hn
    rw [sub_zero, abs_of_nonneg hs] at hn
    have h1 := h.kernel_le (q := q) hs
    have h2 : (2 * Real.sin t) ^ (q - 1) ≤ 1 := Real.rpow_le_one (by linarith) (by linarith) (by linarith)
    nlinarith
  · have hn' : t ∈ (nearDir η 0)ᶜ := hn
    simp only [indicator_of_mem hn', indicator_of_notMem hn, zero_mul, sub_zero]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, abs_of_nonneg hs]
    have hn : ¬ |Real.sin (t - 0)| < η := hn
    rw [sub_zero, abs_of_nonneg hs, not_lt] at hn
    have h1 := rpow_sin_le hq hq3 hη hη2 (by linarith : 2 * η ≤ 2 * Real.sin t)
    refine le_trans ?_ (mul_le_mul_right (le_lintegral_diff t) _)
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 := mul_le_mul_of_nonneg_right h1 hμ
    have h3 : 1 / (4 * η ^ 2) * μ = μ / (4 * η ^ 2) := by ring
    nlinarith

/-- The integral of the truncated kernel. -/
theorem HasRate.le_lintegral_nearKer (h : HasRate Z w) (hq : 1 ≤ q) (hq3 : q ≤ 3) (hη : 0 < η) (hη2 : η ≤ 1 / 2) (hμ : 0 ≤ μ) :
    ENNReal.ofReal (Real.pi * ((∫ t in (0 : ℝ)..(2 * Real.pi), circDist t ^ (q - 3) * diffSq Z t) / 2 -
      Real.pi * η * energy w - Real.pi * (μ / (4 * η ^ 2)))) ≤
      ∫⁻ φ in Ioc 0 Real.pi, ∫⁻ θ in Ioc 0 Real.pi, nearKer q η μ Z φ θ := by
  have hp := Real.pi_pos
  have hen := energy_nonneg w
  rw [lintegral_nearKer_eq]
  have mS : MeasurableSet (nearDir η 0) := measurableSet_nearDir η 0
  generalize hS : nearDir η 0 = S at *
  set g : ℝ → ℝ := fun t => Real.pi * ((2 * Real.sin t) ^ (q - 3) * diffSq Z (2 * t) - S.indicator 1 t * energy w - μ / (4 * η ^ 2)) with hg
  have low : ∀ t ∈ Ioc 0 Real.pi, ENNReal.ofReal (g t) ≤ ∫⁻ φ in Ioc 0 Real.pi, nearKer q η μ Z φ (t + φ) := fun t ht => by
    subst hS; exact h.low_nearKer hq hq3 hη hη2 hμ ht
  refine le_trans ?_ (setLIntegral_mono_ae' measurableSet_Ioc (ae_of_all _ low))
  -- the integral of the lower bound
  have ij : IntervalIntegrable (fun t => (2 * Real.sin t) ^ (q - 3) * diffSq Z (2 * t)) volume 0 Real.pi := by
    have := (h.intervalIntegrable hq).comp_mul_left (c := 2)
    simpa [sq_circDist_two_mul] using this
  have ej : ∫ t in Ioc 0 Real.pi, (2 * Real.sin t) ^ (q - 3) * diffSq Z (2 * t) =
      (∫ t in (0 : ℝ)..(2 * Real.pi), circDist t ^ (q - 3) * diffSq Z t) / 2 := by
    have := intervalIntegral.integral_comp_mul_left (a := 0) (b := Real.pi) (fun t => circDist t ^ (q - 3) * diffSq Z t) (two_ne_zero (α := ℝ))
    simp only [sq_circDist_two_mul, mul_zero, smul_eq_mul] at this
    rw [← intervalIntegral.integral_of_le hp.le, this]; ring
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hp.le] at ij
  have ii : IntegrableOn (S.indicator (1 : ℝ → ℝ)) (Ioc 0 Real.pi) := (integrable_const (1 : ℝ)).indicator mS
  have vol : ∫ t in Ioc 0 Real.pi, S.indicator (1 : ℝ → ℝ) t ≤ Real.pi * η := by
    rw [integral_indicator_one mS, Measure.real, Measure.restrict_apply mS]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hS ▸ volume_nearDir_le 0)
  have ig : ∫ t in Ioc 0 Real.pi, g t = Real.pi * ((∫ t in (0 : ℝ)..(2 * Real.pi), circDist t ^ (q - 3) * diffSq Z t) / 2 -
      (∫ t in Ioc 0 Real.pi, S.indicator (1 : ℝ → ℝ) t) * energy w - Real.pi * (μ / (4 * η ^ 2))) := by
    have ii' : IntegrableOn (fun t => S.indicator (1 : ℝ → ℝ) t * energy w) (Ioc 0 Real.pi) := ii.mul_const _
    have i3 : IntegrableOn (fun t => (2 * Real.sin t) ^ (q - 3) * diffSq Z (2 * t) - S.indicator (1 : ℝ → ℝ) t * energy w)
        (Ioc 0 Real.pi) := ij.sub ii'
    simp only [hg]
    rw [integral_const_mul, integral_sub i3 (integrable_const _), integral_sub ij ii', ej, integral_mul_const]
    simp [hp.le]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (ofReal_integral_le_lintegral g)
  rw [ig]
  refine mul_le_mul_of_nonneg_left ?_ hp.le
  nlinarith [mul_le_mul_of_nonneg_right vol hen]

end InverseConstants
