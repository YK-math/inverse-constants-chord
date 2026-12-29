module

public import InverseConstants.Moments
public import InverseConstants.Defs

@[expose] public section

/-!
# The coefficients of the disk form determine the law of the exponent

For an exponent `q ∈ [1, 3]` and a frequency `j` let `diskCoeff j q` be the weight of the frequency `j` in the limit of the second
variation at the disk. The averages of the coefficients of the frequencies `2, 6, 10, …` determine a law on `[1, 3]`, up to the
way in which the mass of the two end points is divided.
-/

open Set Filter Topology MeasureTheory

namespace InverseConstants

/-- The increments of the coefficients: `(q - 1)` times a moment of a beta distribution. -/
noncomputable def diskIncr (i : ℕ) (q : ℝ) : ℝ :=
  (q - 1) * ∏ k ∈ Finset.range i, ((3 - q) / 2 + k) / ((1 + q) / 2 + k)

/-- The coefficient of the frequency `j`. -/
noncomputable def diskCoeff (j : ℕ) (q : ℝ) : ℝ := (j : ℝ) ^ 2 - 2 + ∑ i ∈ Finset.Ico 1 j, diskIncr i q

lemma continuousOn_diskIncr (i : ℕ) : ContinuousOn (diskIncr i) (Icc 1 3) := by
  unfold diskIncr
  refine (by fun_prop : ContinuousOn (fun q : ℝ => q - 1) _).mul (continuousOn_finsetProd _ fun k _ => ?_)
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun q hq => ?_
  have := hq.1
  positivity

lemma diskIncr_nonneg (i : ℕ) {q : ℝ} (hq : q ∈ Icc (1 : ℝ) 3) : 0 ≤ diskIncr i q := by
  have h1 := hq.1
  have h2 := hq.2
  refine mul_nonneg (by linarith) (Finset.prod_nonneg fun k _ => div_nonneg ?_ ?_)
  · have : (0 : ℝ) ≤ k := k.cast_nonneg
    linarith
  · positivity

lemma diskIncr_le (i : ℕ) {q : ℝ} (hq : q ∈ Icc (1 : ℝ) 3) : diskIncr i q ≤ 2 := by
  have h1 := hq.1
  have h2 := hq.2
  have hk : ∀ k : ℕ, (0 : ℝ) ≤ k := fun k => k.cast_nonneg
  have : ∏ k ∈ Finset.range i, ((3 - q) / 2 + k) / ((1 + q) / 2 + k) ≤ 1 :=
    Finset.prod_le_one₀ (fun k _ => div_nonneg (by linarith [hk k]) (by linarith [hk k]))
      fun k _ => (div_le_one (by linarith [hk k])).2 (by linarith)
  unfold diskIncr
  nlinarith

lemma diskIncr_end {i : ℕ} (hi : 1 ≤ i) {q : ℝ} (hq : q = 1 ∨ q = 3) : diskIncr i q = 0 := by
  rcases hq with rfl | rfl
  · simp [diskIncr]
  · unfold diskIncr
    rw [Finset.prod_eq_zero (Finset.mem_range.2 hi) (by norm_num), mul_zero]

lemma continuousOn_diskCoeff (j : ℕ) : ContinuousOn (diskCoeff j) (Icc 1 3) :=
  continuousOn_const.add (continuousOn_finsetSum _ fun i _ => continuousOn_diskIncr i)

lemma diskCoeff_end (j : ℕ) {q : ℝ} (hq : q = 1 ∨ q = 3) : diskCoeff j q = (j : ℝ) ^ 2 - 2 := by
  unfold diskCoeff
  rw [Finset.sum_eq_zero fun i hi => diskIncr_end (Finset.mem_Ico.1 hi).1 hq, add_zero]

lemma integrable_of_continuousOn {ν : Measure ℝ} [IsFiniteMeasure ν] (h : ∀ᵐ q ∂ν, q ∈ Icc (1 : ℝ) 3) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 1 3)) : Integrable f ν := by
  have := hf.integrableOn_compact (μ := ν) isCompact_Icc
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem h] at this

/-! ### The kernel -/

/-- The formula for the weight in front of the beta kernel. -/
noncomputable def diskWeightAux (q : ℝ) : ℝ :=
  (q - 1) ^ 2 * ((3 - q) / 2) * Real.Gamma ((1 + q) / 2) / (Real.Gamma ((5 - q) / 2) * Real.Gamma q)

/-- The weight in front of the beta kernel, extended by zero outside `[1, 3]`. It is positive between the end points and vanishes at
both of them. -/
noncomputable def diskWeight : ℝ → ℝ := (Icc 1 3).indicator diskWeightAux

lemma continuousOn_diskWeightAux : ContinuousOn diskWeightAux (Icc 1 3) := by
  have hG : ∀ {f : ℝ → ℝ}, Continuous f → (∀ q ∈ Icc (1 : ℝ) 3, 0 < f q) →
      ContinuousOn (fun q => Real.Gamma (f q)) (Icc 1 3) := by
    intro f hf h q hq
    refine ContinuousAt.continuousWithinAt (ContinuousAt.comp (g := Real.Gamma) ?_ hf.continuousAt)
    exact (Real.differentiableAt_Gamma fun m => by have := h q hq; have : (0 : ℝ) ≤ m := m.cast_nonneg; linarith).continuousAt
  have h1 := hG (f := fun q => (1 + q) / 2) (by fun_prop) fun q hq => by have := hq.1; positivity
  have h2 := hG (f := fun q => (5 - q) / 2) (by fun_prop) fun q hq => by linarith [hq.2]
  have h3 := hG (f := fun q => q) (by fun_prop) fun q hq => by linarith [hq.1]
  refine ContinuousOn.div ((ContinuousOn.mul (by fun_prop) (by fun_prop)).mul h1) (h2.mul h3) fun q hq => ?_
  exact (mul_pos (Real.Gamma_pos_of_pos (by linarith [hq.2])) (Real.Gamma_pos_of_pos (by linarith [hq.1]))).ne'

lemma diskWeight_eq {q : ℝ} (hq : q ∈ Icc (1 : ℝ) 3) : diskWeight q = diskWeightAux q := indicator_of_mem hq _

lemma continuousOn_diskWeight : ContinuousOn diskWeight (Icc 1 3) :=
  continuousOn_diskWeightAux.congr fun _ hq => diskWeight_eq hq

lemma diskWeight_pos {q : ℝ} (hq : q ∈ Ioo (1 : ℝ) 3) : 0 < diskWeight q := by
  have h1 := hq.1
  have h2 := hq.2
  have := Real.Gamma_pos_of_pos (by linarith : 0 < (1 + q) / 2)
  have := Real.Gamma_pos_of_pos (by linarith : 0 < (5 - q) / 2)
  have := Real.Gamma_pos_of_pos (by linarith : 0 < q)
  have := mul_pos (pow_pos (by linarith : 0 < q - 1) 2) (by linarith : 0 < (3 - q) / 2)
  rw [diskWeight_eq ⟨h1.le, h2.le⟩, diskWeightAux]
  positivity

lemma diskWeight_end {q : ℝ} (hq : q = 1 ∨ q = 3) : diskWeight q = 0 := by
  rw [diskWeight_eq (by rcases hq with rfl | rfl <;> norm_num)]
  rcases hq with rfl | rfl <;> simp [diskWeightAux]

lemma diskWeight_nonneg (q : ℝ) : 0 ≤ diskWeight q := by
  by_cases hq : q ∈ Icc (1 : ℝ) 3
  · rcases eq_or_lt_of_le hq.1 with h | h
    · exact (diskWeight_end (Or.inl h.symm)).ge
    rcases eq_or_lt_of_le hq.2 with h' | h'
    · exact (diskWeight_end (Or.inr h')).ge
    exact (diskWeight_pos ⟨h, h'⟩).le
  · exact (indicator_of_notMem hq _).ge

lemma measurable_diskWeight : Measurable diskWeight := by
  classical
  have := continuousOn_diskWeightAux.measurable_piecewise (g := fun _ => (0 : ℝ)) continuousOn_const measurableSet_Icc
  rwa [show (fun _ : ℝ => (0 : ℝ)) = 0 from rfl, piecewise_eq_indicator] at this

/-- The kernel: the weight times the density `x ^ ((3 - q) / 2 - 1) * (1 - x) ^ (q - 2)`. -/
noncomputable def diskKer (q x : ℝ) : ℝ := diskWeight q * (x ^ ((3 - q) / 2 - 1) * (1 - x) ^ (q - 1 - 1))

lemma measurable_diskKer : Measurable fun p : ℝ × ℝ => diskKer p.1 p.2 := by
  have := measurable_diskWeight
  unfold diskKer
  fun_prop

lemma diskKer_nonneg (q : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 0 ≤ diskKer q x :=
  mul_nonneg (diskWeight_nonneg q) (mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg (by linarith [hx.2]) _))

lemma Gamma_add_nat {a : ℝ} (ha : 0 < a) (i : ℕ) :
    Real.Gamma (i + a) = Real.Gamma a * ∏ k ∈ Finset.range i, (a + k) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have : (0 : ℝ) ≤ i := i.cast_nonneg
    rw [Finset.prod_range_succ, ← mul_assoc, ← ih, show ((i + 1 : ℕ) : ℝ) + a = (i + a) + 1 by push_cast; ring,
      Real.Gamma_add_one (by positivity)]
    ring

lemma lintegral_beta {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ (α - 1) * (1 - x) ^ (β - 1)) = ENNReal.ofReal (ProbabilityTheory.beta α β) := by
  have h := ProbabilityTheory.lintegral_betaPDF_eq_one hα hβ
  have hb := ProbabilityTheory.beta_pos hα hβ
  rw [ProbabilityTheory.lintegral_betaPDF] at h
  simp only [mul_assoc, ENNReal.ofReal_mul (one_div_pos.2 hb).le] at h
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h
  calc _ = ENNReal.ofReal (ProbabilityTheory.beta α β) * (ENNReal.ofReal (1 / ProbabilityTheory.beta α β) *
        ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ (α - 1) * (1 - x) ^ (β - 1))) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hb.le, mul_one_div_cancel hb.ne', ENNReal.ofReal_one, one_mul]
    _ = _ := by rw [h, mul_one]

lemma lintegral_diskKer {i : ℕ} (hi : 1 ≤ i) {q : ℝ} (hq : q ∈ Icc (1 : ℝ) 3) :
    ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ i * diskKer q x) = ENNReal.ofReal (diskIncr i q) := by
  by_cases he : q = 1 ∨ q = 3
  · simp [diskKer, diskWeight_end he, diskIncr_end hi he]
  push Not at he
  have h1 : 1 < q := lt_of_le_of_ne hq.1 (Ne.symm he.1)
  have h3 : q < 3 := lt_of_le_of_ne hq.2 he.2
  have ha : 0 < (3 - q) / 2 := by linarith
  have hc : 0 < (1 + q) / 2 := by linarith
  have hw := diskWeight_pos ⟨h1, h3⟩
  have e : ∀ x ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ i * diskKer q x) =
      ENNReal.ofReal (diskWeight q) * ENNReal.ofReal (x ^ ((i + (3 - q) / 2) - 1) * (1 - x) ^ (q - 1 - 1)) := by
    intro x hx
    rw [← ENNReal.ofReal_mul hw.le, diskKer, add_sub_assoc, Real.rpow_add hx.1, Real.rpow_natCast]
    congr 1; ring
  rw [setLIntegral_congr_fun measurableSet_Ioo e, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_beta (by positivity) (by linarith), ← ENNReal.ofReal_mul hw.le]
  congr 1
  rw [ProbabilityTheory.beta, show (i : ℝ) + (3 - q) / 2 + (q - 1) = i + (1 + q) / 2 by ring, Gamma_add_nat ha, Gamma_add_nat hc,
    diskIncr, Finset.prod_div_distrib, diskWeight_eq hq, diskWeightAux, show (5 - q) / 2 = (3 - q) / 2 + 1 by ring, Real.Gamma_add_one ha.ne']
  have g : Real.Gamma q = (q - 1) * Real.Gamma (q - 1) := by
    rw [← Real.Gamma_add_one (by linarith)]; congr 1; ring
  have g1 := Real.Gamma_pos_of_pos ha
  have g2 := Real.Gamma_pos_of_pos hc
  have g3 := Real.Gamma_pos_of_pos (by linarith : 0 < q - 1)
  have g4 : 0 < ∏ k ∈ Finset.range i, ((1 + q) / 2 + (k : ℝ)) := Finset.prod_pos fun k _ => by positivity
  have g5 : q - 1 ≠ 0 := by linarith
  have g6 : 3 - q ≠ 0 := by linarith
  rw [g]
  field_simp

/-! ### The transform of a law -/

/-- The law multiplied by the weight. -/
noncomputable def weighted (ν : Measure ℝ) : Measure ℝ := ν.withDensity fun q => ENNReal.ofReal (diskWeight q)

lemma isFiniteMeasure_weighted (ν : Measure ℝ) [IsFiniteMeasure ν] : IsFiniteMeasure (weighted ν) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 3)).exists_bound_of_continuousOn continuousOn_diskWeight
  refine isFiniteMeasure_withDensity_ofReal (HasFiniteIntegral.of_bounded (C := max C 0) (ae_of_all _ fun q => ?_))
  by_cases hq : q ∈ Icc (1 : ℝ) 3
  · exact (hC q hq).trans (le_max_left _ _)
  · rw [diskWeight, indicator_of_notMem hq, norm_zero]; exact le_max_right _ _

lemma weighted_mem {ν : Measure ℝ} (h : ∀ᵐ q ∂ν, q ∈ Icc (1 : ℝ) 3) : ∀ᵐ q ∂(weighted ν), q ∈ Icc (1 : ℝ) 3 :=
  (withDensity_absolutelyContinuous _ _).ae_le h

/-- The kernel integrated against a law. -/
noncomputable def diskH (ν : Measure ℝ) (x : ℝ) : ENNReal := ∫⁻ q, ENNReal.ofReal (diskKer q x) ∂ν

lemma measurable_diskH (ν : Measure ℝ) [SFinite ν] : Measurable (diskH ν) :=
  (measurable_diskKer.ennreal_ofReal.comp measurable_swap).lintegral_prod_right'

lemma lintegral_diskH {ν : Measure ℝ} [IsFiniteMeasure ν] (h : ∀ᵐ q ∂ν, q ∈ Icc (1 : ℝ) 3) {i : ℕ} (hi : 1 ≤ i) :
    ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ i) * diskH ν x = ENNReal.ofReal (∫ q, diskIncr i q ∂ν) := by
  have e : ∀ x ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ i) * diskH ν x = ∫⁻ q, ENNReal.ofReal (x ^ i * diskKer q x) ∂ν := by
    intro x hx
    rw [diskH, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun q => (ENNReal.ofReal_mul (pow_nonneg hx.1.le i)).symm
  rw [setLIntegral_congr_fun measurableSet_Ioo e, lintegral_lintegral_swap,
    lintegral_congr_ae (h.mono fun q hq => lintegral_diskKer hi hq),
    ofReal_integral_eq_lintegral_ofReal (integrable_of_continuousOn h (continuousOn_diskIncr i))
      (h.mono fun q hq => diskIncr_nonneg i hq)]
  refine Measurable.aemeasurable (Measurable.ennreal_ofReal ?_)
  exact (measurable_fst.pow_const i).mul (measurable_diskKer.comp measurable_swap)

/-- The variable in which the transform of a law is a Laplace transform. -/
noncomputable def diskVar (x : ℝ) : ℝ := Real.log (1 - x) - Real.log x / 2

lemma diskKer_eq (q : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    diskKer q x = diskWeight q * (Real.exp (Real.log x / 2 - 2 * Real.log (1 - x)) * Real.exp (diskVar x * q)) := by
  rw [diskKer, Real.rpow_def_of_pos hx.1, Real.rpow_def_of_pos (by linarith [hx.2] : 0 < 1 - x), ← Real.exp_add, ← Real.exp_add,
    diskVar]
  congr 2; ring

lemma integrable_exp_weighted {ν : Measure ℝ} [IsFiniteMeasure ν] (h : ∀ᵐ q ∂ν, q ∈ Icc (1 : ℝ) 3) (t : ℝ) :
    Integrable (fun q => Real.exp (t * q)) (weighted ν) := by
  have := isFiniteMeasure_weighted ν
  exact integrable_of_continuousOn (weighted_mem h) (by fun_prop)

lemma diskH_eq {ν : Measure ℝ} [IsFiniteMeasure ν] (h : ∀ᵐ q ∂ν, q ∈ Icc (1 : ℝ) 3) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    diskH ν x = ENNReal.ofReal (Real.exp (Real.log x / 2 - 2 * Real.log (1 - x))) *
      ENNReal.ofReal (∫ q, Real.exp (diskVar x * q) ∂(weighted ν)) := by
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_exp_weighted h _) (ae_of_all _ fun q => (Real.exp_pos _).le),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, weighted,
    lintegral_withDensity_eq_lintegral_mul _ measurable_diskWeight.ennreal_ofReal (by fun_prop), diskH]
  refine lintegral_congr fun q => ?_
  rw [Pi.mul_apply, diskKer_eq q hx, ENNReal.ofReal_mul (diskWeight_nonneg q), ENNReal.ofReal_mul (Real.exp_pos _).le]

lemma continuous_transform {ν : Measure ℝ} [IsFiniteMeasure ν] (h : ∀ᵐ q ∂ν, q ∈ Icc (1 : ℝ) 3) :
    Continuous fun t => ∫ q, Real.exp (t * q) ∂(weighted ν) :=
  ProbabilityTheory.continuous_mgf (X := id) fun t => integrable_exp_weighted h t

lemma exists_diskVar (t : ℝ) : ∃ x ∈ Ioo (0 : ℝ) 1, diskVar x = t := by
  have hT := Real.exp_pos (-t)
  set T := Real.exp (-t) with hTd
  have hr : 0 ≤ 1 + 4 * T ^ 2 := by positivity
  have hs := Real.sq_sqrt hr
  have hs0 := Real.sqrt_nonneg (1 + 4 * T ^ 2)
  set r := √(1 + 4 * T ^ 2)
  have hd : 0 < 1 + r := by linarith
  have hy : 0 < 2 * T / (1 + r) := by positivity
  set y := 2 * T / (1 + r) with hyd
  have e : y * (1 + r) = 2 * T := div_mul_cancel₀ _ hd.ne'
  have hq : 1 - y ^ 2 = y / T := by
    rw [hyd]; field_simp; nlinarith
  have h1 : 0 < 1 - y ^ 2 := hq ▸ div_pos hy hT
  refine ⟨y ^ 2, ⟨by positivity, by linarith⟩, ?_⟩
  rw [diskVar, hq, Real.log_div hy.ne' hT.ne', Real.log_pow, hTd, Real.log_exp]
  push_cast; ring

/-! ### Uniqueness -/

/-- The factor which collects four consecutive moments. -/
noncomputable def diskFactor (x : ℝ) : ℝ := ∑ i ∈ Finset.Ico 2 6, x ^ i

lemma diskFactor_pos {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < diskFactor x :=
  Finset.sum_pos (fun i _ => pow_pos hx.1 i) ⟨2, by simp⟩

lemma measurable_diskFactor : Measurable diskFactor := by unfold diskFactor; fun_prop

lemma lintegral_factor {ν : Measure ℝ} [IsFiniteMeasure ν] (h : ∀ᵐ q ∂ν, q ∈ Icc (1 : ℝ) 3) (m : ℕ) :
    ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal ((x ^ 4) ^ m) * (ENNReal.ofReal (diskFactor x) * diskH ν x) =
      ENNReal.ofReal (∑ i ∈ Finset.Ico 2 6, ∫ q, diskIncr (4 * m + i) q ∂ν) := by
  have e : ∀ x ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal ((x ^ 4) ^ m) * (ENNReal.ofReal (diskFactor x) * diskH ν x) =
      ∑ i ∈ Finset.Ico 2 6, ENNReal.ofReal (x ^ (4 * m + i)) * diskH ν x := by
    intro x hx
    have := hx.1.le
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), diskFactor, Finset.mul_sum,
      ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [pow_add, pow_mul]
  rw [setLIntegral_congr_fun measurableSet_Ioo e, lintegral_finsetSum _ fun i _ => by
      have := measurable_diskH ν; fun_prop,
    ENNReal.ofReal_sum_of_nonneg fun i _ => integral_nonneg_of_ae (h.mono fun q hq => diskIncr_nonneg _ hq)]
  exact Finset.sum_congr rfl fun i hi => lintegral_diskH h (by have := (Finset.mem_Ico.1 hi).1; omega)

theorem restrict_eq_of_incr {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμ : ∀ᵐ q ∂μ, q ∈ Icc (1 : ℝ) 3)
    (hν : ∀ᵐ q ∂ν, q ∈ Icc (1 : ℝ) 3)
    (h : ∀ m : ℕ, ∑ i ∈ Finset.Ico 2 6, ∫ q, diskIncr (4 * m + i) q ∂μ = ∑ i ∈ Finset.Ico 2 6, ∫ q, diskIncr (4 * m + i) q ∂ν) :
    μ.restrict (Ioo 1 3) = ν.restrict (Ioo 1 3) := by
  -- the densities on the unit interval
  set V : Measure ℝ := volume.restrict (Ioo 0 1) with hV
  set D : Measure ℝ → ℝ → ENNReal := fun ν x => ENNReal.ofReal (diskFactor x) * diskH ν x with hD
  have hDm : ∀ (ν : Measure ℝ) [IsFiniteMeasure ν], Measurable (D ν) := fun ν _ =>
    measurable_diskFactor.ennreal_ofReal.mul (measurable_diskH ν)
  have hDi : ∀ (ν : Measure ℝ) [IsFiniteMeasure ν], (∀ᵐ q ∂ν, q ∈ Icc (1 : ℝ) 3) → ∫⁻ x, D ν x ∂V ≠ ⊤ := by
    intro ν _ hν
    have := lintegral_factor hν 0
    simp only [pow_zero, ENNReal.ofReal_one, one_mul] at this
    rw [hV, hD, this]; exact ENNReal.ofReal_ne_top
  have hF : ∀ (ν : Measure ℝ) [IsFiniteMeasure ν], (∀ᵐ q ∂ν, q ∈ Icc (1 : ℝ) 3) → IsFiniteMeasure (V.withDensity (D ν)) :=
    fun ν _ hν => isFiniteMeasure_withDensity (hDi ν hν)
  have hS : ∀ ν, ∀ᵐ x ∂(V.withDensity (D ν)), x ∈ Ioo (0 : ℝ) 1 := fun ν =>
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioo)
  have hM : ∀ (ν : Measure ℝ) [IsFiniteMeasure ν], (∀ᵐ q ∂ν, q ∈ Icc (1 : ℝ) 3) → ∀ m : ℕ,
      ∫ x, (x ^ 4) ^ m ∂(V.withDensity (D ν)) =
        (ENNReal.ofReal (∑ i ∈ Finset.Ico 2 6, ∫ q, diskIncr (4 * m + i) q ∂ν)).toReal := by
    intro ν _ hν m
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => by positivity) (by fun_prop),
      lintegral_withDensity_eq_lintegral_mul _ (hDm ν) (by fun_prop), ← lintegral_factor hν m]
    congr 1
    exact lintegral_congr fun x => mul_comm _ _
  have := hF μ hμ
  have := hF ν hν
  have E1 : V.withDensity (D μ) = V.withDensity (D ν) := by
    refine ext_of_moments (S := Ioo 0 1) (φ := fun x => x ^ 4) (ψ := fun y => √√y) (c := 0) (d := 1) (hS μ) (hS ν) (by fun_prop)
      (fun x hx => ⟨by positivity, pow_le_one₀ hx.1.le hx.2.le⟩) (by fun_prop) (fun x hx => ?_) fun m => by
        rw [hM μ hμ, hM ν hν, h m]
    show √√(x ^ 4) = x
    rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity), Real.sqrt_sq hx.1.le]
  have E2 := (withDensity_eq_iff (hDm μ).aemeasurable (hDm ν).aemeasurable (hDi μ hμ)).1 E1
  -- the Laplace transforms agree
  have hcv : ContinuousOn diskVar (Ioo 0 1) := by
    unfold diskVar
    have h1 : ContinuousOn (fun x : ℝ => Real.log (1 - x)) (Ioo 0 1) :=
      ContinuousOn.log (by fun_prop) fun x hx => (sub_pos.2 hx.2).ne'
    have h2 : ContinuousOn (fun x : ℝ => Real.log x) (Ioo 0 1) := ContinuousOn.log (by fun_prop) fun x hx => hx.1.ne'
    exact h1.sub (h2.div_const 2)
  have E3 : EqOn (fun x => ∫ q, Real.exp (diskVar x * q) ∂(weighted μ)) (fun x => ∫ q, Real.exp (diskVar x * q) ∂(weighted ν))
      (Ioo 0 1) := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_Ioo ((continuous_transform hμ).comp_continuousOn hcv)
      ((continuous_transform hν).comp_continuousOn hcv)
    filter_upwards [E2, ae_restrict_mem measurableSet_Ioo] with x hx hxm
    have h1 : ENNReal.ofReal (diskFactor x) ≠ 0 := by simpa using diskFactor_pos hxm
    have h2 : ENNReal.ofReal (Real.exp (Real.log x / 2 - 2 * Real.log (1 - x))) ≠ 0 := by simpa using Real.exp_pos _
    simp only [hD] at hx
    rw [ENNReal.mul_right_inj h1 ENNReal.ofReal_ne_top, diskH_eq hμ hxm, diskH_eq hν hxm,
      ENNReal.mul_right_inj h2 ENNReal.ofReal_ne_top] at hx
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun q => (Real.exp_pos _).le)
      (integral_nonneg fun q => (Real.exp_pos _).le)).1 hx
  have := isFiniteMeasure_weighted μ
  have := isFiniteMeasure_weighted ν
  have E4 : weighted μ = weighted ν := by
    refine ext_of_moments (S := Icc 1 3) (φ := Real.exp) (ψ := Real.log) (c := Real.exp 1) (d := Real.exp 3)
      (weighted_mem hμ) (weighted_mem hν) (by fun_prop)
      (fun x (hx : x ∈ Icc (1 : ℝ) 3) => ⟨Real.exp_le_exp.2 hx.1, Real.exp_le_exp.2 hx.2⟩)
      (ContinuousOn.log continuousOn_id fun y hy => ((Real.exp_pos 1).trans_le hy.1).ne') (fun x _ => Real.log_exp x) fun n => ?_
    obtain ⟨x, hx, hxn⟩ := exists_diskVar n
    have := E3 hx
    simp only [hxn] at this
    simpa only [← Real.exp_natCast_mul] using this
  -- remove the weight
  have R : ∀ ν : Measure ℝ, ν.restrict (Ioo 1 3) = ((weighted ν).restrict (Ioo 1 3)).withDensity
      fun q => (ENNReal.ofReal (diskWeight q))⁻¹ := by
    intro ν
    rw [weighted, restrict_withDensity measurableSet_Ioo]
    exact (withDensity_inv_same measurable_diskWeight.ennreal_ofReal
      ((ae_restrict_mem measurableSet_Ioo).mono fun q hq => by simpa using diskWeight_pos hq)
      (ae_of_all _ fun q => ENNReal.ofReal_ne_top)).symm
  rw [R μ, R ν, E4]

/-! ### Laws -/

/-- The average of the coefficient of the frequency `j`. -/
noncomputable def ExpLaw.diskC (P : ExpLaw) (j : ℕ) : ℝ := ∫ q, diskCoeff j q ∂P.law

lemma ExpLaw.diskC_eq (P : ExpLaw) (j : ℕ) :
    P.diskC j = (j : ℝ) ^ 2 - 2 + ∑ i ∈ Finset.Ico 1 j, ∫ q, diskIncr i q ∂P.law := by
  have := P.prob
  have hi := fun i => integrable_of_continuousOn P.mem (continuousOn_diskIncr i)
  unfold ExpLaw.diskC diskCoeff
  rw [integral_add (integrable_const _) (integrable_finsetSum _ fun i _ => hi i), integral_finsetSum _ fun i _ => hi i]
  simp

/-- **Separation of the laws.** Two laws of the exponent have the same coefficients at the frequencies `2, 6, 10, …` if and only if
they agree between the end points. -/
theorem lawSeparation (P Q : ExpLaw) :
    (∀ m : ℕ, P.diskC (4 * m + 2) = Q.diskC (4 * m + 2)) ↔ P.law.restrict (Ioo 1 3) = Q.law.restrict (Ioo 1 3) := by
  have := P.prob
  have := Q.prob
  constructor
  · intro h
    refine restrict_eq_of_incr P.mem Q.mem fun m => ?_
    have key : ∀ P : ExpLaw, ∑ i ∈ Finset.Ico 2 6, ∫ q, diskIncr (4 * m + i) q ∂P.law =
        P.diskC (4 * (m + 1) + 2) - P.diskC (4 * m + 2) - (((4 * (m + 1) + 2 : ℕ) : ℝ) ^ 2 - ((4 * m + 2 : ℕ) : ℝ) ^ 2) := by
      intro P
      rw [P.diskC_eq, P.diskC_eq, Finset.sum_Ico_add (fun i => ∫ q, diskIncr i q ∂P.law) 2 6 (4 * m),
        show 4 * (m + 1) + 2 = 6 + 4 * m by ring, show 4 * m + 2 = 2 + 4 * m by ring,
        ← Finset.sum_Ico_consecutive (fun i => ∫ q, diskIncr i q ∂P.law) (by omega : 1 ≤ 2 + 4 * m)
          (by omega : 2 + 4 * m ≤ 6 + 4 * m)]
      ring
    rw [key P, key Q, h m, h (m + 1)]
  · intro h m
    have key : ∀ P : ExpLaw, ∀ i ∈ Finset.Ico 1 (4 * m + 2), ∫ q, diskIncr i q ∂P.law =
        ∫ q in Ioo 1 3, diskIncr i q ∂P.law := by
      intro P i hi
      refine (setIntegral_eq_integral_of_ae_compl_eq_zero (P.mem.mono fun q hq hn => ?_)).symm
      refine diskIncr_end (Finset.mem_Ico.1 hi).1 ?_
      by_contra hc
      push Not at hc
      exact hn ⟨lt_of_le_of_ne hq.1 (Ne.symm hc.1), lt_of_le_of_ne hq.2 hc.2⟩
    rw [P.diskC_eq, Q.diskC_eq, Finset.sum_congr rfl (key P), Finset.sum_congr rfl (key Q), h]

end InverseConstants
