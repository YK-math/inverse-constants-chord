/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.NetLength

/-!
# The energy of a finite combination of support functions

The polar form is minus the integral of the Lagrangian. By Parseval's formula the derivative controls the oscillation with constant
one quarter, and this gives a lower bound for minus the polar form modulo one linear functional.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal Pointwise

namespace InverseConstants

/-- **Wirtinger's inequality** for functions with a derivative outside a countable set. -/
lemma wirtinger_off {f f' : ℝ → ℝ} {a b M : ℝ} (hab : a < b) {s : Set ℝ} (hs : s.Countable) (hf : Continuous f)
    (hd : ∀ x ∉ s, HasDerivAt f (f' x) x) (hm : Measurable f') (hM : ∀ x, |f' x| ≤ M) (hp : f b = f a) :
    ∫ x in a..b, f x ^ 2 ≤ (∫ x in a..b, f x) ^ 2 / (b - a) + ((b - a) / (2 * Real.pi)) ^ 2 * ∫ x in a..b, f' x ^ 2 := by
  have h0 : 0 < b - a := sub_pos.2 hab
  have : Fact (0 < b - a) := ⟨h0⟩
  have pi := Real.pi_pos
  set F : ℝ → ℂ := fun x => (f x : ℂ) with hF
  set G : ℝ → ℂ := fun x => (f' x : ℂ) with hG
  have cF : Continuous F := Complex.continuous_ofReal.comp hf
  have mG : Measurable G := Complex.measurable_ofReal.comp hm
  have bG : ∀ x, ‖G x‖ ≤ M := fun x => by simpa [hG] using hM x
  have LF : MemLp F 2 (volume.restrict (Ioc a b)) := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn cF.continuousOn
    exact MemLp.of_bound cF.aestronglyMeasurable C ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun x hx => hC x (Ioc_subset_Icc_self hx)))
  have LG : MemLp G 2 (volume.restrict (Ioc a b)) := MemLp.of_bound mG.aestronglyMeasurable M (ae_of_all _ bG)
  have SF := AddCircle.hasSum_sq_fourierCoeffOn hab LF
  have SG := AddCircle.hasSum_sq_fourierCoeffOn hab LG
  have c0 : AddCircle.fourierCoeffOn hab F 0 = ((b - a)⁻¹ * ∫ x in a..b, f x : ℝ) := by
    rw [AddCircle.fourierCoeffOn_eq_integral]
    simp [hF, intervalIntegral.integral_ofReal]
  have ibp : ∀ n : ℤ, AddCircle.fourierCoeffOn hab G n = (2 * Real.pi * Complex.I * n / (b - a : ℝ)) * AddCircle.fourierCoeffOn hab F n := by
    intro n
    have cE : Continuous fun x : ℝ => (AddCircle.fourier (-n) (x : AddCircle (b - a)) : ℂ) := (map_continuous _).comp (AddCircle.continuous_mk' _)
    have iF : IntervalIntegrable (fun x : ℝ => (AddCircle.fourier (-n) (x : AddCircle (b - a)) : ℂ) * F x) volume a b := (cE.mul cF).intervalIntegrable _ _
    have iG : IntervalIntegrable (fun x : ℝ => (AddCircle.fourier (-n) (x : AddCircle (b - a)) : ℂ) * G x) volume a b := by
      have : IntervalIntegrable G volume a b := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le]
        exact LG.integrable (by norm_num)
      exact this.continuousOn_mul cE.continuousOn
    have key := integral_eq_of_hasDerivAt_off_countable_of_le
      (fun x : ℝ => (AddCircle.fourier (-n) (x : AddCircle (b - a)) : ℂ) * F x)
      (fun x : ℝ => -(2 * Real.pi * Complex.I * n / (b - a : ℝ)) * ((AddCircle.fourier (-n) (x : AddCircle (b - a)) : ℂ) * F x)
        + (AddCircle.fourier (-n) (x : AddCircle (b - a)) : ℂ) * G x) hab.le hs (cE.mul cF).continuousOn (fun x hx => by
          have h1 := AddCircle.hasDerivAt_fourier_neg (b - a) n x
          have h2 : HasDerivAt F (G x) x := (hd x hx.2).ofReal_comp
          convert h1.mul h2 using 1; ring) ((iF.const_mul _).add iG)
    rw [intervalIntegral.integral_add (iF.const_mul _) iG, intervalIntegral.integral_const_mul] at key
    have e : ((b : ℝ) : AddCircle (b - a)) = (a : ℝ) := by
      have := AddCircle.coe_add_period (b - a) a
      rwa [add_sub_cancel] at this
    have e2 : F b = F a := by simp only [hF, hp]
    rw [e, e2, sub_self] at key
    rw [AddCircle.fourierCoeffOn_eq_integral, AddCircle.fourierCoeffOn_eq_integral]
    simp only [smul_eq_mul, Complex.real_smul]
    linear_combination (((1 / (b - a) : ℝ)) : ℂ) * key
  have le : ∀ n : ℤ, ‖AddCircle.fourierCoeffOn hab F n‖ ^ 2 ≤ (if n = 0 then ((b - a)⁻¹ * ∫ x in a..b, f x) ^ 2 else 0) +
      ((b - a) / (2 * Real.pi)) ^ 2 * ‖AddCircle.fourierCoeffOn hab G n‖ ^ 2 := by
    intro n
    split_ifs with hn
    · rw [hn, c0, Complex.norm_real, Real.norm_eq_abs, sq_abs]; exact le_add_of_nonneg_right (by positivity)
    · have n1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
      have e : ‖AddCircle.fourierCoeffOn hab G n‖ = 2 * Real.pi * |(n : ℝ)| / (b - a) * ‖AddCircle.fourierCoeffOn hab F n‖ := by
        rw [ibp, norm_mul, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
          Complex.norm_intCast, Real.norm_of_nonneg pi.le, Real.norm_of_nonneg h0.le]
        norm_num
      rw [zero_add, ← mul_pow, e]
      have : (b - a) / (2 * Real.pi) * (2 * Real.pi * |(n : ℝ)| / (b - a) * ‖AddCircle.fourierCoeffOn hab F n‖) =
          |(n : ℝ)| * ‖AddCircle.fourierCoeffOn hab F n‖ := by field_simp
      rw [this]
      exact pow_le_pow_left₀ (norm_nonneg _) (le_mul_of_one_le_left (norm_nonneg _) n1) 2
  have fin := hasSum_le le SF ((hasSum_ite_eq (0 : ℤ) (((b - a)⁻¹ * ∫ x in a..b, f x) ^ 2)).add (SG.mul_left (((b - a) / (2 * Real.pi)) ^ 2)))
  have nF : ∀ x, ‖F x‖ ^ 2 = f x ^ 2 := fun x => by simp [hF]
  have nG : ∀ x, ‖G x‖ ^ 2 = f' x ^ 2 := fun x => by simp [hG]
  simp only [nF, nG, smul_eq_mul] at fin
  have := mul_le_mul_of_nonneg_left fin h0.le
  rw [← mul_assoc, mul_inv_cancel₀ h0.ne', one_mul] at this
  refine this.trans (le_of_eq ?_)
  field_simp

variable {ι : Type} [Fintype ι] {u : ι → Dir} {α c x y : ι → ℝ} {k : ℝ}

lemma countable_sin_zero (a : ℝ) : {θ : ℝ | Real.sin (a - θ) = 0}.Countable := by
  refine (countable_range fun n : ℤ => a - n * Real.pi).mono fun θ h => ?_
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h
  exact ⟨n, by simp only; linarith⟩

lemma countable_bad (α : ι → ℝ) : {θ : ℝ | ∃ i, Real.sin (α i - θ) = 0}.Countable := by
  rw [ofPred_exists]; exact countable_iUnion fun i => countable_sin_zero _

lemma measurable_sg : Measurable sg := Measurable.ite measurableSet_Ioi measurable_const measurable_const

lemma continuous_wid : Continuous (wid α x) := by unfold wid; fun_prop

lemma measurable_wid1 : Measurable (wid1 α x) := by
  unfold wid1
  have : ∀ i, Measurable fun θ => sg (Real.sin (α i - θ)) := fun i => measurable_sg.comp (by fun_prop)
  exact ((Finset.measurable_sum _ fun i _ => ((this i).mul (by fun_prop)).const_mul _).const_mul _).neg

lemma abs_sg (t : ℝ) : |sg t| = 1 := by rcases sg_eq t with h | h <;> rw [h] <;> norm_num

lemma abs_wid1_le (θ : ℝ) : |wid1 α x θ| ≤ 2⁻¹ * ∑ i, |x i| := by
  rw [wid1, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
  gcongr
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_mul, abs_sg, one_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

lemma wid_pi : wid α x Real.pi = wid α x 0 := by
  unfold wid; congr 1; refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.sin_sub_pi, abs_neg, sub_zero]

lemma integral_abs_sin_sub (a : ℝ) : ∫ θ in (0 : ℝ)..Real.pi, |Real.sin (a - θ)| = 2 := by
  have p : Function.Periodic (fun θ : ℝ => |Real.sin (a - θ)|) Real.pi := fun θ => by
    simp only; rw [show a - (θ + Real.pi) = a - θ - Real.pi by ring, Real.sin_sub_pi, abs_neg]
  have h := p.intervalIntegral_add_eq 0 a
  rw [zero_add] at h
  have h2 := intervalIntegral.integral_comp_add_left (fun θ => |Real.sin (a - θ)|) a (a := 0) (b := Real.pi)
  rw [add_zero] at h2
  rw [h, ← h2]
  have h3 : ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ = 2 := by rw [integral_sin, Real.cos_zero, Real.cos_pi]; norm_num
  rw [← h3]
  refine intervalIntegral.integral_congr fun θ hθ => ?_
  rw [uIcc_of_le Real.pi_pos.le] at hθ
  rw [show a - (a + θ) = -θ by ring, Real.sin_neg, abs_neg, abs_of_nonneg (Real.sin_nonneg_of_mem_Icc hθ)]

lemma integral_wid : ∫ θ in (0 : ℝ)..Real.pi, wid α x θ = ∑ i, x i := by
  unfold wid
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul, integral_abs_sin_sub]
    rw [← Finset.sum_mul]; ring
  · intro i _; exact Continuous.intervalIntegrable (by fun_prop) _ _

lemma sign_eq_sg {t : ℝ} (h : t ≠ 0) : Real.sign t = sg t := by
  unfold sg
  rcases lt_or_gt_of_ne h with h | h
  · rw [Real.sign_of_neg h, ite_eq_right h.le.not_gt]
  · rw [Real.sign_of_pos h, ite_eq_left h]

lemma intervalIntegrable_sign_ker (a b s t : ℝ) :
    IntervalIntegrable (fun θ => Real.sign (Real.sin (a - θ)) * Real.sign (Real.sin (b - θ)) * Real.cos (a + b - 2 * θ)) volume s t := by
  have ms : Measurable Real.sign := Measurable.ite measurableSet_Iio measurable_const (Measurable.ite measurableSet_Ioi measurable_const measurable_const)
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := 1) measure_Ioc_lt_top.ne ?_ (ae_of_all _ fun θ => ?_)
  · exact (((ms.comp (by fun_prop)).mul (ms.comp (by fun_prop))).mul (by fun_prop)).aestronglyMeasurable
  · have s1 : ∀ t : ℝ, |Real.sign t| ≤ 1 := fun t => by
      rcases Real.sign_apply_eq t with h | h | h <;> rw [h] <;> norm_num
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc _ ≤ (1 : ℝ) * 1 * 1 := by
          gcongr
          · exact s1 _
          · exact s1 _
          · exact Real.abs_cos_le_one _
      _ = 1 := by norm_num

lemma integral_sign_ker (a b : ℝ) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.sign (Real.sin (a - θ)) * Real.sign (Real.sin (b - θ)) * Real.cos (a + b - 2 * θ) = -(2 * |Real.sin (a - b)|) := by
  have p : Function.Periodic (fun θ : ℝ => Real.sign (Real.sin (a - θ)) * Real.sign (Real.sin (b - θ)) * Real.cos (a + b - 2 * θ)) Real.pi :=
    fun θ => by
      simp only
      rw [show a - (θ + Real.pi) = a - θ - Real.pi by ring, show b - (θ + Real.pi) = b - θ - Real.pi by ring,
        show a + b - 2 * (θ + Real.pi) = a + b - 2 * θ - 2 * Real.pi by ring, Real.sin_sub_pi, Real.sin_sub_pi, Real.cos_sub_two_pi,
        Real.sign_neg, Real.sign_neg]; ring
  have h := p.intervalIntegral_add_eq 0 b
  rw [zero_add] at h
  have pi := Real.pi_pos
  rw [h]
  have hc : Continuous fun θ => |Real.sin (a - θ)| * Real.cos (θ - b) := by fun_prop
  have key := integral_eq_of_hasDerivAt_off_countable_of_le (fun θ => |Real.sin (a - θ)| * Real.cos (θ - b))
    (fun θ => Real.sign (Real.sin (a - θ)) * Real.sign (Real.sin (b - θ)) * Real.cos (a + b - 2 * θ)) (a := b) (b := b + Real.pi)
    (by linarith) (countable_sin_zero a) hc.continuousOn (fun θ hθ => ?_) ?_
  · rw [key]
    simp only [add_sub_cancel_left, Real.cos_pi, sub_self, Real.cos_zero]
    rw [show a - (b + Real.pi) = a - b - Real.pi by ring, Real.sin_sub_pi, abs_neg]; ring
  · have h1 : Real.sin (a - θ) ≠ 0 := hθ.2
    have h2 : 0 < Real.sin (θ - b) := Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1.1]) (by linarith [hθ.1.2])
    have h3 : Real.sin (b - θ) < 0 := by rw [← neg_sub, Real.sin_neg]; linarith
    have d1 := hasDerivAt_abs_sin h1
    have d2 : HasDerivAt (fun θ => Real.cos (θ - b)) (-Real.sin (θ - b)) θ := by
      simpa using ((hasDerivAt_id θ).sub_const b).cos
    convert d1.mul d2 using 1
    rw [sign_eq_sg h1, Real.sign_of_neg h3, ← sg_mul_self (Real.sin (a - θ)),
      show a + b - 2 * θ = (a - θ) - (θ - b) by ring, Real.cos_sub]
    ring
  · exact intervalIntegrable_sign_ker _ _ _ _

lemma intervalIntegrable_wid1_mul : IntervalIntegrable (fun θ => wid1 α x θ * wid1 α y θ) volume 0 Real.pi := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le]
  refine Measure.integrableOn_of_bounded (M := (2⁻¹ * ∑ i, |x i|) * (2⁻¹ * ∑ i, |y i|)) measure_Ioc_lt_top.ne
    (measurable_wid1.mul measurable_wid1).aestronglyMeasurable (ae_of_all _ fun θ => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (abs_wid1_le θ) (abs_wid1_le θ) (abs_nonneg _) (by positivity)

lemma intervalIntegrable_wid_mul : IntervalIntegrable (fun θ => wid α x θ * wid α y θ) volume 0 Real.pi :=
  (continuous_wid.mul continuous_wid).intervalIntegrable _ _

/-- The polar form is minus the integral of the Lagrangian. -/
lemma integral_energy : ∫ θ in (0 : ℝ)..Real.pi, (wid1 α x θ * wid1 α y θ - wid α x θ * wid α y θ) = -pol α x y := by
  have e : ∀ᵐ θ : ℝ, wid1 α x θ * wid1 α y θ - wid α x θ * wid α y θ = ∑ i, ∑ j, (4⁻¹ * x i * y j) *
      (Real.sign (Real.sin (α i - θ)) * Real.sign (Real.sin (α j - θ)) * Real.cos (α i + α j - 2 * θ)) := by
    filter_upwards [ae_all_iff.2 fun i => (countable_sin_zero (α i)).ae_notMem volume] with θ h
    have a : wid1 α x θ * wid1 α y θ = ∑ i, ∑ j, (4⁻¹ * x i * y j) *
        (sg (Real.sin (α i - θ)) * Real.cos (α i - θ) * (sg (Real.sin (α j - θ)) * Real.cos (α j - θ))) := by
      rw [wid1, wid1, neg_mul_neg, mul_mul_mul_comm, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    have b : wid α x θ * wid α y θ = ∑ i, ∑ j, (4⁻¹ * x i * y j) * (|Real.sin (α i - θ)| * |Real.sin (α j - θ)|) := by
      rw [wid, wid, mul_mul_mul_comm, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [a, b, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sign_eq_sg (h i), sign_eq_sg (h j), ← sg_mul_self (Real.sin (α i - θ)), ← sg_mul_self (Real.sin (α j - θ)),
      show α i + α j - 2 * θ = (α i - θ) + (α j - θ) by ring, Real.cos_add]
    ring
  rw [intervalIntegral.integral_congr_ae (e.mono fun θ h _ => h)]
  have ii : ∀ i j, IntervalIntegrable (fun θ => Real.sign (Real.sin (α i - θ)) * Real.sign (Real.sin (α j - θ)) * Real.cos (α i + α j - 2 * θ))
      volume 0 Real.pi := fun i j => intervalIntegrable_sign_ker _ _ _ _
  have is : ∀ i ∈ Finset.univ, IntervalIntegrable (fun θ => ∑ j, (4⁻¹ * x i * y j) *
      (Real.sign (Real.sin (α i - θ)) * Real.sign (Real.sin (α j - θ)) * Real.cos (α i + α j - 2 * θ))) volume 0 Real.pi := fun i _ => by
    have h := IntervalIntegrable.sum Finset.univ fun j _ => (ii i j).const_mul (4⁻¹ * x i * y j)
    convert h using 1
    ext θ; rw [Finset.sum_apply]
  rw [intervalIntegral.integral_finsetSum is]
  rw [pol, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_finsetSum fun j _ => (ii i j).const_mul _, wid, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_const_mul, integral_sign_ker, ← neg_sub (α j) (α i), Real.sin_neg, abs_neg]
  ring

lemma wirtinger_wid : ∫ θ in (0 : ℝ)..Real.pi, wid α x θ ^ 2 ≤ (∑ i, x i) ^ 2 / Real.pi + 4⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, wid1 α x θ ^ 2 := by
  have h := wirtinger_off Real.pi_pos (countable_bad α) (continuous_wid (α := α) (x := x)) (f' := wid1 α x)
    (fun θ h => hasDerivAt_wid fun i hi => h ⟨i, hi⟩) measurable_wid1 abs_wid1_le wid_pi
  rw [integral_wid, sub_zero] at h
  convert h using 3
  field_simp; norm_num

/-- The derivative energy, the polar form and the total length. -/
lemma energy_le : 3 / 4 * (∫ θ in (0 : ℝ)..Real.pi, wid1 α x θ ^ 2) + pol α x x ≤ (∑ i, x i) ^ 2 / Real.pi := by
  have h := wirtinger_wid (α := α) (x := x)
  have e := integral_energy (α := α) (x := x) (y := x)
  rw [intervalIntegral.integral_sub intervalIntegrable_wid1_mul intervalIntegrable_wid_mul] at e
  simp only [← pow_two] at e
  linarith

lemma derivEnergy_nonneg : 0 ≤ ∫ θ in (0 : ℝ)..Real.pi, wid1 α x θ ^ 2 :=
  intervalIntegral.integral_nonneg Real.pi_pos.le fun _ _ => sq_nonneg _

lemma neg_pol_le_energy : -pol α x x ≤ ∫ θ in (0 : ℝ)..Real.pi, wid1 α x θ ^ 2 := by
  rw [← integral_energy (α := α) (x := x) (y := x), intervalIntegral.integral_sub intervalIntegrable_wid1_mul intervalIntegrable_wid_mul]
  simp only [← pow_two]
  have : 0 ≤ ∫ θ in (0 : ℝ)..Real.pi, wid α x θ ^ 2 := intervalIntegral.integral_nonneg Real.pi_pos.le fun _ _ => sq_nonneg _
  linarith

lemma pol_self_add_smul (t : ℝ) : pol α (x + t • y) (x + t • y) = pol α x x + 2 * t * pol α x y + t ^ 2 * pol α y y := by
  rw [pol_add_right, pol_smul_right, pol_symm (x := x + t • y), pol_symm (x := x + t • y), pol_add_right, pol_add_right, pol_smul_right, pol_smul_right,
    pol_symm (x := y) (y := x)]
  ring

/-- Cauchy--Schwarz for the form without its constant part. -/
lemma cross_sq_le : ((∑ i, x i) * (∑ i, y i) / Real.pi - pol α x y) ^ 2 ≤
    ((∑ i, x i) ^ 2 / Real.pi - pol α x x) * ((∑ i, y i) ^ 2 / Real.pi - pol α y y) := by
  have h : ∀ t : ℝ, 0 ≤ ((∑ i, y i) ^ 2 / Real.pi - pol α y y) * (t * t) + (2 * ((∑ i, x i) * (∑ i, y i) / Real.pi - pol α x y)) * t
      + ((∑ i, x i) ^ 2 / Real.pi - pol α x x) := fun t => by
    have a := energy_le (α := α) (x := x + t • y)
    have b := derivEnergy_nonneg (α := α) (x := x + t • y)
    rw [pol_self_add_smul] at a
    have c : ∑ i, (x + t • y) i = (∑ i, x i) + t * ∑ i, y i := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum]
    rw [c] at a
    have e : ((∑ i, x i) + t * ∑ i, y i) ^ 2 / Real.pi = (∑ i, x i) ^ 2 / Real.pi + 2 * t * ((∑ i, x i) * (∑ i, y i) / Real.pi)
        + t ^ 2 * ((∑ i, y i) ^ 2 / Real.pi) := by ring
    linarith
  have d := discrim_le_zero h
  unfold discrim at d
  nlinarith

/-- **The lower bound for the energy.** -/
lemma le_neg_pol {v : ℝ} (hv : 0 < v) (h : v * ((∑ i, x i) ^ 2 / Real.pi) ≤ pol α x x) (hx : 0 < (∑ i, x i) ^ 2 / Real.pi) :
    3 / 8 * v * (∫ θ in (0 : ℝ)..Real.pi, wid1 α y θ ^ 2) - (1 + 2 / v) / ((∑ i, x i) ^ 2 / Real.pi) * pol α x y ^ 2 ≤ -pol α y y := by
  have cs := cross_sq_le (α := α) (x := x) (y := y)
  have a := energy_le (α := α) (x := y)
  have b := derivEnergy_nonneg (α := α) (x := y)
  set S := (∑ i, x i) ^ 2 / Real.pi
  set R := (∑ i, y i) ^ 2 / Real.pi with hR
  set J := ∫ θ in (0 : ℝ)..Real.pi, wid1 α y θ ^ 2
  set m := (∑ i, x i) * (∑ i, y i) / Real.pi with hm
  set B := pol α x y
  set E := R - pol α y y with hE
  have mm : m ^ 2 = S * R := by simp only [hm, hR, S]; ring
  have E0 : 3 / 4 * J ≤ E := by linarith
  have E1 : 0 ≤ E := by linarith
  have cs' : (m - B) ^ 2 ≤ (1 - v) * S * E := cs.trans (mul_le_mul_of_nonneg_right (by linarith) E1)
  have young : m ^ 2 ≤ (1 + v / 2) * (m - B) ^ 2 + (1 + 2 / v) * B ^ 2 := by
    have : (1 + v / 2) * (m - B) ^ 2 + (1 + 2 / v) * B ^ 2 - m ^ 2 = (v / 2) * ((m - B) - 2 / v * B) ^ 2 := by field_simp; ring
    nlinarith [mul_nonneg (half_pos hv).le (sq_nonneg ((m - B) - 2 / v * B))]
  have key : S * R ≤ (1 - v / 2) * (S * E) + (1 + 2 / v) * B ^ 2 := by
    rw [← mm]; refine young.trans ?_
    have h1 : (1 + v / 2) * (m - B) ^ 2 ≤ (1 + v / 2) * ((1 - v) * S * E) := by gcongr
    have h2 : (0 : ℝ) ≤ S * E * v ^ 2 := by positivity
    nlinarith
  have : R ≤ (1 - v / 2) * E + (1 + 2 / v) / S * B ^ 2 := by
    rw [← mul_le_mul_iff_right₀ hx]; refine key.trans (le_of_eq ?_); field_simp
  nlinarith

end InverseConstants
