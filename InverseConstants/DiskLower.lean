module

public import InverseConstants.DiskGreen
public import InverseConstants.DiskKernel

@[expose] public section

/-!
# The lower bound for the averaged disk form

A velocity is a continuous function `Z` on the directions which has a square integrable right derivative `w`. By Parseval's identity the
disk form of the exponent `q` is at least every partial sum of `∑ |p n| ^ 2 * diskCoeff (2 |n|) q`, where `p n` are the Fourier
coefficients. The Cauchy–Schwarz inequality and `ExpLaw.green_le` give the lower bound `diskValue P` for the averaged form.
-/

open Set Filter Topology MeasureTheory
open AddCircle (haarAddCircle)

namespace InverseConstants

/-- `w` is the right derivative of `Z` and square integrable. -/
structure HasRate (Z : C(Dir, ℝ)) (w : ℝ → ℝ) : Prop where
  deriv : ∀ x ∈ Ioo 0 Real.pi, HasDerivWithinAt (fun x : ℝ => Z (x : Dir)) (w x) (Ioi x) x
  memLp : MemLp w 2 (volume.restrict (Ioc 0 Real.pi))

/-- The mean of a function over the directions. -/
noncomputable def mean (f : Dir → ℝ) : ℝ := ∫ x, f x ∂haarAddCircle

/-- The complex-valued version of a velocity. -/
noncomputable def toC (Z : C(Dir, ℝ)) : C(Dir, ℂ) := ⟨fun x => (Z x : ℂ), Complex.continuous_ofReal.comp Z.continuous⟩

/-- The Fourier coefficients of a velocity. -/
noncomputable def coef (Z : C(Dir, ℝ)) (n : ℤ) : ℂ := AddCircle.fourierCoeff (toC Z) n

lemma hasSum_sq_coef (F : C(Dir, ℂ)) : HasSum (fun n => ‖AddCircle.fourierCoeff F n‖ ^ 2) (∫ x, ‖F x‖ ^ 2 ∂haarAddCircle) := by
  have h := AddCircle.hasSum_sq_fourierCoeff (ContinuousMap.toLp (E := ℂ) 2 haarAddCircle ℂ F)
  simp only [AddCircle.fourierCoeff_toLp] at h
  have e : ∫ x, ‖F x‖ ^ 2 ∂haarAddCircle = ∫ x, ‖ContinuousMap.toLp (E := ℂ) 2 haarAddCircle ℂ F x‖ ^ 2 ∂haarAddCircle :=
    integral_congr_ae ((ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) haarAddCircle F).mono fun x hx => by
      dsimp only; rw [hx])
  rw [e]
  exact h

variable {Z : C(Dir, ℝ)} {w : ℝ → ℝ}

lemma hasSum_coef_sq (Z : C(Dir, ℝ)) : HasSum (fun n => ‖coef Z n‖ ^ 2) (mean fun x => Z x ^ 2) := by
  have h := hasSum_sq_coef (toC Z)
  simpa [toC, mean, coef] using h

lemma coef_zero (Z : C(Dir, ℝ)) : coef Z 0 = (mean Z : ℝ) := by
  simp only [coef, AddCircle.fourierCoeff, neg_zero, AddCircle.fourier_zero, one_smul, toC, ContinuousMap.coe_mk, mean]
  exact integral_ofReal

/-- The translated velocity. -/
noncomputable def shift (Z : C(Dir, ℝ)) (t : ℝ) : C(Dir, ℝ) := ⟨fun x => Z x - Z (x + (t : Dir)), by fun_prop⟩

lemma fourierCoeff_shift (Z : C(Dir, ℝ)) (t : ℝ) (n : ℤ) : coef (shift Z t) n = (1 - AddCircle.fourier n (t : Dir)) * coef Z n := by
  have h1 : Integrable (fun x : Dir => AddCircle.fourier (-n) x • toC Z x) haarAddCircle :=
    ((map_continuous (AddCircle.fourier (-n))).smul (map_continuous (toC Z))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2 : Integrable (fun x : Dir => AddCircle.fourier (-n) x • toC Z (x + (t : Dir))) haarAddCircle :=
    ((map_continuous (AddCircle.fourier (-n))).smul ((map_continuous (toC Z)).comp (continuous_id.add continuous_const))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h3 : ∫ x : Dir, AddCircle.fourier (-n) x • toC Z (x + (t : Dir)) ∂haarAddCircle = AddCircle.fourier n (t : Dir) * coef Z n := by
    rw [← integral_add_right_eq_self (μ := (haarAddCircle : Measure Dir)) (fun x => AddCircle.fourier (-n) x • toC Z (x + (t : Dir))) (-(t : Dir)),
      coef, AddCircle.fourierCoeff, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have e : AddCircle.fourier (-n) (x + -(t : Dir)) = AddCircle.fourier (-n) x * AddCircle.fourier n (t : Dir) := by
      rw [AddCircle.fourier_apply, AddCircle.fourier_apply, AddCircle.fourier_apply, smul_add, AddCircle.toCircle_add, neg_smul_neg]
      rfl
    simp only [neg_add_cancel_right, smul_eq_mul]
    rw [e]
    ring
  rw [sub_mul, one_mul, ← h3, coef, coef, AddCircle.fourierCoeff, AddCircle.fourierCoeff, ← integral_sub h1 h2]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp [toC, shift, mul_sub]

lemma fourier_coe_eq (n : ℤ) (t : ℝ) : AddCircle.fourier n (t : Dir) = Complex.exp ((2 * n * t : ℝ) * Complex.I) := by
  rw [AddCircle.fourier_coe_apply]
  congr 1
  have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  push_cast
  field_simp

lemma norm_sub_exp_sq (a b : ℝ) : ‖Complex.exp (a * Complex.I) - Complex.exp (b * Complex.I)‖ ^ 2 = 2 * (1 - Real.cos (a - b)) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_sub]
  nlinarith [Real.sin_sq_add_cos_sq a, Real.sin_sq_add_cos_sq b]

lemma hasSum_shift (Z : C(Dir, ℝ)) (t : ℝ) :
    HasSum (fun n : ℤ => 2 * (1 - Real.cos (2 * n * t)) * ‖coef Z n‖ ^ 2) (mean fun x => (Z x - Z (x + (t : Dir))) ^ 2) := by
  have h := hasSum_coef_sq (shift Z t)
  refine h.congr_fun fun n => ?_
  rw [fourierCoeff_shift, norm_mul, mul_pow, fourier_coe_eq]
  have := norm_sub_exp_sq 0 (2 * n * t)
  rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero, zero_sub, Real.cos_neg] at this
  rw [this]

lemma mean_eq (f : Dir → ℝ) : mean f = Real.pi⁻¹ * ∫ x in (0 : ℝ)..Real.pi, f (x : Dir) := by
  have h := AddCircle.intervalIntegral_preimage Real.pi 0 f
  rw [zero_add] at h
  rw [mean, AddCircle.integral_haarAddCircle, h, smul_eq_mul]

lemma HasRate.hasSum (h : HasRate Z w) :
    HasSum (fun n : ℤ => 4 * (n : ℝ) ^ 2 * ‖coef Z n‖ ^ 2) (Real.pi⁻¹ * ∫ x in (0 : ℝ)..Real.pi, w x ^ 2) := by
  have hpi := Real.pi_pos
  have hc : Continuous fun x : ℝ => (Z (x : Dir) : ℂ) := by
    have := AddCircle.continuous_mk' Real.pi
    exact Complex.continuous_ofReal.comp (Z.continuous.comp this)
  have m1 : MemLp (fun x => (w x : ℂ)) 2 (volume.restrict (Ioc 0 Real.pi)) := h.memLp.ofReal
  have i1 : IntervalIntegrable (fun x => (w x : ℂ)) volume 0 Real.pi := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpi.le]
    exact m1.integrable one_le_two
  have hP := AddCircle.hasSum_sq_fourierCoeffOn hpi m1
  have e0 : ∀ n, coef Z n = AddCircle.fourierCoeffOn hpi (fun x : ℝ => (Z (x : Dir) : ℂ)) n := fun n => by
    rw [AddCircle.fourierCoeffOn_eq_integral, coef, AddCircle.fourierCoeff_eq_intervalIntegral _ _ 0]
    simp [toC]
  have e1 : ∀ n : ℤ, 4 * (n : ℝ) ^ 2 * ‖coef Z n‖ ^ 2 = ‖AddCircle.fourierCoeffOn hpi (fun x => (w x : ℂ)) n‖ ^ 2 := by
    intro n
    by_cases hn : n = 0
    · subst hn
      have hz : AddCircle.fourierCoeffOn hpi (fun x => (w x : ℂ)) 0 = 0 := by
        rw [AddCircle.fourierCoeffOn_eq_integral]
        have hI := intervalIntegral.integral_eq_sub_of_hasDeriv_right (f := fun x : ℝ => (Z (x : Dir) : ℂ)) (f' := fun x => (w x : ℂ))
          (a := 0) (b := Real.pi) hc.continuousOn (fun x hx => ?_) i1
        · have hp : ((Real.pi : ℝ) : Dir) = ((0 : ℝ) : Dir) := by rw [AddCircle.coe_period]; rfl
          simp only [neg_zero, AddCircle.fourier_zero, one_smul, hI, hp, sub_self, smul_zero]
        · rw [min_eq_left hpi.le, max_eq_right hpi.le] at hx
          exact (h.deriv x hx).ofReal_comp
      rw [hz]; simp
    · have hD := AddCircle.fourierCoeffOn_of_hasDeriv_right (f := fun x : ℝ => (Z (x : Dir) : ℂ)) (f' := fun x => (w x : ℂ)) hpi hn
        hc.continuousOn (fun x hx => ?_) i1
      · have hp : ((Real.pi : ℝ) : Dir) = ((0 : ℝ) : Dir) := by rw [AddCircle.coe_period]; rfl
        rw [e0, hD, hp, sub_self, mul_zero, zero_sub, Complex.ofReal_zero, sub_zero]
        have : (n : ℝ) ≠ 0 := Int.cast_ne_zero.2 hn
        simp only [norm_mul, norm_div, norm_neg, norm_one, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, Complex.norm_intCast,
          Real.norm_eq_abs, abs_of_pos hpi]
        field_simp
        rw [sq_abs]
        ring
      · rw [min_eq_left hpi.le, max_eq_right hpi.le] at hx
        exact (h.deriv x hx).ofReal_comp
  have h2 := hP.congr_fun e1
  have e2 : (Real.pi - 0)⁻¹ • ∫ x in (0 : ℝ)..Real.pi, ‖(w x : ℂ)‖ ^ 2 = Real.pi⁻¹ * ∫ x in (0 : ℝ)..Real.pi, w x ^ 2 := by
    simp
  rwa [e2] at h2

/-- The mean square of the rate. -/
noncomputable def energy (w : ℝ → ℝ) : ℝ := Real.pi⁻¹ * ∫ x in (0 : ℝ)..Real.pi, w x ^ 2

/-- The variance of a velocity. -/
noncomputable def vari (Z : C(Dir, ℝ)) : ℝ := (mean fun x => Z x ^ 2) - mean Z ^ 2

/-- The mean square of the difference with a translate. -/
noncomputable def diffSq (Z : C(Dir, ℝ)) (t : ℝ) : ℝ := mean fun x => (Z x - Z (x + (t : Dir))) ^ 2

/-- The disk form of a velocity on the directions. -/
noncomputable def dirForm (q : ℝ) (Z : C(Dir, ℝ)) (w : ℝ → ℝ) : ℝ :=
  energy w - (q + 1) * vari Z + (q - 1) / (2 * circInt q 1) * ∫ t in (0 : ℝ)..(2 * Real.pi), circDist t ^ (q - 3) * diffSq Z t

lemma one_sub_cos_nat_mul_le (n : ℕ) (x : ℝ) : 1 - Real.cos (n * x) ≤ (n : ℝ) ^ 2 * (1 - Real.cos x) := by
  have h := abs_sin_nat_mul_le n (x / 2)
  have h1 := Real.sin_sq_eq_half_sub (n * (x / 2))
  have h2 := Real.sin_sq_eq_half_sub (x / 2)
  rw [show 2 * ((n : ℝ) * (x / 2)) = n * x by ring] at h1
  rw [show 2 * (x / 2) = x by ring] at h2
  have h3 := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [mul_pow, sq_abs, sq_abs, h1, h2] at h3
  linarith

lemma cos_natAbs (n : ℤ) (t : ℝ) : Real.cos (2 * n * t) = Real.cos ((2 * n.natAbs : ℕ) * t) := by
  have h : ((2 * n.natAbs : ℕ) : ℝ) = 2 * |(n : ℝ)| := by
    push_cast; rw [Nat.cast_natAbs, Int.cast_abs]
  rw [h]
  rcases abs_choice (n : ℝ) with h | h <;> rw [h]
  rw [show 2 * -(n : ℝ) * t = -(2 * n * t) by ring, Real.cos_neg]

lemma circDist_sq (t : ℝ) : circDist t ^ 2 = 2 * (1 - Real.cos t) := by
  have h2 := Real.sin_sq_eq_half_sub (t / 2)
  rw [show 2 * (t / 2) = t by ring] at h2
  rw [circDist, mul_pow, h2]; ring

lemma HasRate.diffSq_le (h : HasRate Z w) (t : ℝ) : diffSq Z t ≤ circDist t ^ 2 * energy w := by
  refine hasSum_le (fun n => ?_) (hasSum_shift Z t) (h.hasSum.mul_left (circDist t ^ 2))
  have h1 := one_sub_cos_nat_mul_le (2 * n.natAbs) t
  have h2 : ((2 * n.natAbs : ℕ) : ℝ) ^ 2 = 4 * (n : ℝ) ^ 2 := by
    push_cast; rw [Nat.cast_natAbs, Int.cast_abs, mul_pow, sq_abs]; norm_num
  rw [h2] at h1
  rw [cos_natAbs, circDist_sq]
  nlinarith [sq_nonneg ‖coef Z n‖, mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖coef Z n‖)]

lemma diffSq_nonneg (Z : C(Dir, ℝ)) (t : ℝ) : 0 ≤ diffSq Z t := integral_nonneg fun _ => sq_nonneg _

lemma energy_nonneg (w : ℝ → ℝ) : 0 ≤ energy w :=
  mul_nonneg (inv_nonneg.2 Real.pi_pos.le) (intervalIntegral.integral_nonneg Real.pi_pos.le fun _ _ => sq_nonneg _)

lemma continuous_diffSq (Z : C(Dir, ℝ)) : Continuous (diffSq Z) := by
  obtain ⟨C, hC⟩ := (isCompact_range (map_continuous Z)).isBounded.exists_norm_le
  have hC' : ∀ x, |Z x| ≤ C := fun x => hC _ (mem_range_self x)
  refine continuous_of_dominated (bound := fun _ => (2 * C) ^ 2) (fun t => ?_) (fun t => ae_of_all _ fun x => ?_) (integrable_const _)
    (ae_of_all _ fun x => ?_)
  · exact (by fun_prop : Continuous fun x : Dir => (Z x - Z (x + (t : Dir))) ^ 2).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine sq_le_sq' ?_ ?_ <;> linarith [abs_le.1 (hC' x), abs_le.1 (hC' (x + (t : Dir)))]
  · have := AddCircle.continuous_mk' Real.pi
    exact ((continuous_const.sub (Z.continuous.comp (continuous_const.add this))).pow 2)

lemma HasRate.intervalIntegrable (h : HasRate Z w) {q : ℝ} (hq : 1 ≤ q) :
    IntervalIntegrable (fun t => circDist t ^ (q - 3) * diffSq Z t) volume 0 (2 * Real.pi) := by
  have hi := (intervalIntegrable_circDist (r := q - 1) (by linarith)).mul_const (energy w)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)] at hi ⊢
  refine hi.mono' (((continuous_circDist.measurable.pow_const _).mul (continuous_diffSq Z).measurable).aestronglyMeasurable) ?_
  refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht => ?_
  have hp := circDist_pos ht
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hp.le _) (diffSq_nonneg Z t)), show q - 1 = (q - 3) + (2 : ℕ) by push_cast; ring,
    Real.rpow_add_natCast hp.ne', mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.diffSq_le t) (Real.rpow_nonneg hp.le _)

/-- The disk form is at least every partial sum over the frequencies. -/
lemma HasRate.sum_le_dirForm (h : HasRate Z w) {q : ℝ} (hq : q ∈ Icc (1 : ℝ) 3) {F : Finset ℤ} (hF : (0 : ℤ) ∉ F) :
    ∑ n ∈ F, diskCoeff (2 * n.natAbs) q * ‖coef Z n‖ ^ 2 ≤ dirForm q Z w := by
  have hq1 := hq.1
  have hq3 := hq.2
  -- the local part
  have hv : HasSum (fun n : ℤ => if n = 0 then 0 else ‖coef Z n‖ ^ 2) (vari Z) := by
    have h1 := (hasSum_coef_sq Z).sub (hasSum_ite_eq (0 : ℤ) (mean Z ^ 2))
    refine h1.congr_fun fun n => ?_
    by_cases hn : n = 0
    · subst hn
      simp [coef_zero, sq_abs]
    · simp [hn]
  have hl := h.hasSum.sub (hv.mul_left (q + 1))
  have h1 : ∑ n ∈ F, (4 * (n : ℝ) ^ 2 - (q + 1)) * ‖coef Z n‖ ^ 2 ≤ energy w - (q + 1) * vari Z := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun n hn => ?_)) (sum_le_hasSum F (fun n _ => ?_) hl)
    · rw [ite_eq_right (fun h0 : n = 0 => hF (h0 ▸ hn))]; ring
    · by_cases hn : n = 0
      · simp [hn]
      · rw [ite_eq_right hn, ← sub_mul]
        refine mul_nonneg ?_ (sq_nonneg _)
        have : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
          have := Int.one_le_abs hn
          have h2 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast this
          rw [← sq_abs]; nlinarith
        linarith
  have hna : ∀ n : ℤ, ((2 * n.natAbs : ℕ) : ℝ) ^ 2 = 4 * (n : ℝ) ^ 2 := fun n => by
    push_cast; rw [Nat.cast_natAbs, Int.cast_abs, mul_pow, sq_abs]; norm_num
  rcases eq_or_lt_of_le hq1 with h0 | h0
  · refine le_trans (le_of_eq (Finset.sum_congr rfl fun n _ => ?_)) (h1.trans (le_of_eq ?_))
    · rw [diskCoeff_end _ (Or.inl h0.symm), hna, ← h0]; norm_num
    · rw [dirForm, ← h0]; simp
  -- the kernel part
  have hc := circInt_one_pos h0
  have h2 : ∑ n ∈ F, 2 * circInt q (2 * n.natAbs) * ‖coef Z n‖ ^ 2 ≤ ∫ t in (0 : ℝ)..(2 * Real.pi), circDist t ^ (q - 3) * diffSq Z t := by
    have e : ∀ n ∈ F, IntervalIntegrable (fun t => circDist t ^ (q - 3) * (1 - Real.cos ((2 * n.natAbs : ℕ) * t)) * (2 * ‖coef Z n‖ ^ 2))
        volume 0 (2 * Real.pi) := fun n _ => (intervalIntegrable_circ h0 _).mul_const _
    have e2 : ∑ n ∈ F, 2 * circInt q (2 * n.natAbs) * ‖coef Z n‖ ^ 2 =
        ∫ t in (0 : ℝ)..(2 * Real.pi), ∑ n ∈ F, circDist t ^ (q - 3) * (1 - Real.cos ((2 * n.natAbs : ℕ) * t)) * (2 * ‖coef Z n‖ ^ 2) := by
      rw [intervalIntegral.integral_finsetSum e]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [intervalIntegral.integral_mul_const, circInt]; ring
    rw [e2]
    refine intervalIntegral.integral_mono_on_of_le_Ioo (by positivity) (by simpa only [Finset.sum_fn] using IntervalIntegrable.sum F e) (h.intervalIntegrable hq1) fun t ht => ?_
    have h3 := sum_le_hasSum F (fun n _ => mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.2 (Real.cos_le_one _))) (sq_nonneg _)) (hasSum_shift Z t)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg (circDist_pos ht).le _))
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [cos_natAbs]; ring
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (q - 1) / (2 * circInt q 1))
  refine le_trans (le_of_eq ?_) (add_le_add h1 h3)
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn0 : n ≠ 0 := fun h => hF (h ▸ hn)
  rw [diskCoeff_eq_circInt h0 (by have := Int.natAbs_pos.2 hn0; omega), hna]
  field_simp

lemma HasRate.summable_coef (h : HasRate Z w) : Summable fun n => coef Z n := by
  refine Summable.of_norm_bounded_eventually (g := fun n : ℤ => 4 * (n : ℝ) ^ 2 * ‖coef Z n‖ ^ 2 + 1 / (n : ℝ) ^ 2)
    (h.hasSum.summable.add (Real.summable_one_div_int_pow.2 one_lt_two)) ?_
  filter_upwards [(Set.finite_singleton (0 : ℤ)).compl_mem_cofinite] with n hn
  have h1 : (0 : ℝ) < (n : ℝ) ^ 2 := by
    have : (n : ℝ) ≠ 0 := Int.cast_ne_zero.2 hn
    positivity
  have h2 : 4 * (n : ℝ) ^ 2 * ‖coef Z n‖ ^ 2 + 1 / (n : ℝ) ^ 2 - 4 * ‖coef Z n‖ =
      (2 * (n : ℝ) ^ 2 * ‖coef Z n‖ - 1) ^ 2 / (n : ℝ) ^ 2 := by
    have h4 := h1.ne'
    generalize (n : ℝ) ^ 2 = N at h4 ⊢
    field_simp
    ring
  have h3 : 0 ≤ (2 * (n : ℝ) ^ 2 * ‖coef Z n‖ - 1) ^ 2 / (n : ℝ) ^ 2 := by positivity
  linarith [norm_nonneg (coef Z n)]

/-- The Fourier series of the difference of two values. -/
lemma HasRate.hasSum_sub (h : HasRate Z w) (a b : ℝ) :
    HasSum (fun n : ℤ => coef Z n * (AddCircle.fourier n (a : Dir) - AddCircle.fourier n (b : Dir))) ((Z a - Z b : ℝ) : ℂ) := by
  have h1 := AddCircle.hasSum_fourier_series_apply_of_summable (f := toC Z) h.summable_coef
  have h2 := (h1 (a : Dir)).sub (h1 (b : Dir))
  simp only [smul_eq_mul, ← mul_sub] at h2
  have e : (toC Z (a : Dir) - toC Z (b : Dir) : ℂ) = ((Z a - Z b : ℝ) : ℂ) := by simp [toC]
  rw [e] at h2
  exact h2

lemma ExpLaw.diskC_two_mul (P : ExpLaw) {n : ℤ} (hn : n ≠ 0) : ∃ m : ℕ, n.natAbs = m + 1 ∧ P.diskC (2 * n.natAbs) = P.evenC m := by
  have h := Int.natAbs_pos.2 hn
  exact ⟨n.natAbs - 1, by omega, by rw [evenC]; congr 2; omega⟩

/-- The sum over all frequencies which bounds the difference of two values. -/
lemma ExpLaw.sum_green_le (P : ExpLaw) (τ : ℝ) {F : Finset ℤ} (hF : (0 : ℤ) ∉ F) :
    ∑ n ∈ F, 2 * (1 - Real.cos (2 * n * τ)) / P.diskC (2 * n.natAbs) ≤ 4 * (diskValue P)⁻¹ := by
  set f : ℤ → ℝ := fun n => if n = 0 then 0 else 2 * (1 - Real.cos (2 * n * τ)) / P.diskC (2 * n.natAbs) with hf
  have h0 : ∀ n, 0 ≤ f n := fun n => by
    simp only [hf]
    split_ifs with hn
    · exact le_rfl
    · obtain ⟨m, -, e⟩ := P.diskC_two_mul hn
      rw [e]
      exact div_nonneg (mul_nonneg zero_le_two (sub_nonneg.2 (Real.cos_le_one _))) (P.evenC_pos m).le
  have hb : ∀ x : ℝ, |1 - Real.cos x| ≤ 2 := fun x => by
    rw [abs_of_nonneg (by linarith [Real.cos_le_one x])]; linarith [Real.neg_one_le_cos x]
  have hs := ((P.summable_evenC_mul (f := fun m : ℕ => 1 - Real.cos ((2 * (m + 1) : ℕ) * τ)) fun m => hb _).hasSum).mul_left 2
  have h1 : HasSum (fun m : ℕ => f (m + 1)) (2 * ∑' m, (1 - Real.cos ((2 * (m + 1) : ℕ) * τ)) / P.evenC m) := by
    refine hs.congr_fun fun m => ?_
    have hn : ((m : ℤ) + 1) ≠ 0 := by omega
    have ha : ((m : ℤ) + 1).natAbs = m + 1 := by omega
    simp only [hf]
    rw [ite_eq_right hn, cos_natAbs, ha, evenC, mul_div_assoc]
  have h2 : HasSum (fun m : ℕ => f (-((m : ℤ) + 1))) (2 * ∑' m, (1 - Real.cos ((2 * (m + 1) : ℕ) * τ)) / P.evenC m) := by
    refine hs.congr_fun fun m => ?_
    have hn : (-((m : ℤ) + 1)) ≠ 0 := by omega
    have ha : (-((m : ℤ) + 1)).natAbs = m + 1 := by omega
    simp only [hf]
    rw [ite_eq_right hn, cos_natAbs, ha, evenC, mul_div_assoc]
  have h3 := h1.of_add_one_of_neg_add_one h2
  have hz : f 0 = 0 := by simp [hf]
  rw [hz, add_zero] at h3
  have h4 := sum_le_hasSum F (fun n _ => h0 n) h3
  have e : ∑ n ∈ F, f n = ∑ n ∈ F, 2 * (1 - Real.cos (2 * n * τ)) / P.diskC (2 * n.natAbs) :=
    Finset.sum_congr rfl fun n hn => by
      simp only [hf]; rw [ite_eq_right fun h : n = 0 => hF (h ▸ hn)]
  rw [e] at h4
  have h5 := P.green_le τ
  rw [diskValue, inv_inv]
  linarith

/-- **The lower bound for the disk form.** If the integrable function `g` bounds the disk forms of a velocity from above, then the mean
of `g` is at least `diskValue P` times the square of half of every difference of two values of the velocity. -/
theorem HasRate.diskValue_le (h : HasRate Z w) (P : ExpLaw) {g : ℝ → ℝ} (hg : Integrable g P.law)
    (hle : ∀ᵐ q ∂P.law, dirForm q Z w ≤ g q) (a b : ℝ) : diskValue P * ((Z a - Z b) / 2) ^ 2 ≤ ∫ q, g q ∂P.law := by
  have hL := diskValue_pos P
  -- the partial sums of the energy
  have h1 : ∀ F : Finset ℤ, (0 : ℤ) ∉ F → ∑ n ∈ F, P.diskC (2 * n.natAbs) * ‖coef Z n‖ ^ 2 ≤ ∫ q, g q ∂P.law := fun F hF => by
    have hi : ∀ n ∈ F, Integrable (fun q => diskCoeff (2 * n.natAbs) q * ‖coef Z n‖ ^ 2) P.law := fun n _ =>
      (integrable_diskCoeff P _).mul_const _
    have e : ∑ n ∈ F, P.diskC (2 * n.natAbs) * ‖coef Z n‖ ^ 2 =
        ∫ q, ∑ n ∈ F, diskCoeff (2 * n.natAbs) q * ‖coef Z n‖ ^ 2 ∂P.law := by
      rw [integral_finsetSum _ hi]
      exact Finset.sum_congr rfl fun n _ => by rw [integral_mul_const, ExpLaw.diskC]
    rw [e]
    refine integral_mono_ae (integrable_finsetSum _ hi) hg ?_
    filter_upwards [P.mem, hle] with q hq h2
    exact (h.sum_le_dirForm hq hF).trans h2
  have hG : 0 ≤ ∫ q, g q ∂P.law := by simpa using h1 ∅ (by simp)
  -- the partial sums of the Fourier series
  have h2 : ∀ F : Finset ℤ, ‖∑ n ∈ F, coef Z n * (AddCircle.fourier n (a : Dir) - AddCircle.fourier n (b : Dir))‖ ^ 2 ≤
      (∫ q, g q ∂P.law) * (4 * (diskValue P)⁻¹) := fun F => by
    have hF0 : (0 : ℤ) ∉ F.erase 0 := by simp
    have e : ∑ n ∈ F, coef Z n * (AddCircle.fourier n (a : Dir) - AddCircle.fourier n (b : Dir)) =
        ∑ n ∈ F.erase 0, coef Z n * (AddCircle.fourier n (a : Dir) - AddCircle.fourier n (b : Dir)) := by
      refine (Finset.sum_erase F ?_).symm
      simp
    rw [e]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (F.erase 0) (f := fun n => P.diskC (2 * n.natAbs) * ‖coef Z n‖ ^ 2)
      (g := fun n => 2 * (1 - Real.cos (2 * n * (a - b))) / P.diskC (2 * n.natAbs)) (fun n hn => ?_) (fun n hn => ?_) fun n hn => ?_).trans
      (mul_le_mul (h1 _ hF0) (P.sum_green_le (a - b) hF0) (Finset.sum_nonneg fun n hn => ?_) hG)
    all_goals
      obtain ⟨m, -, em⟩ := P.diskC_two_mul (Finset.ne_of_mem_erase hn)
      have hc := P.evenC_pos m
      rw [em]
    · positivity
    · exact div_nonneg (mul_nonneg zero_le_two (sub_nonneg.2 (Real.cos_le_one _))) hc.le
    · rw [norm_mul, mul_pow, fourier_coe_eq, fourier_coe_eq, norm_sub_exp_sq, ← mul_sub]
      refine le_of_eq ?_
      field_simp
    · exact div_nonneg (mul_nonneg zero_le_two (sub_nonneg.2 (Real.cos_le_one _))) hc.le
  have h3 := le_of_tendsto' (((h.hasSum_sub a b).norm).pow 2) h2
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs] at h3
  have h4 := mul_le_mul_of_nonneg_left h3 hL.le
  have h5 : diskValue P * ((∫ q, g q ∂P.law) * (4 * (diskValue P)⁻¹)) = 4 * ∫ q, g q ∂P.law := by field_simp
  rw [h5] at h4
  linarith

end InverseConstants
