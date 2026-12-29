/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.SquareLog
public import InverseConstants.BoxHigh

@[expose] public section

/-!
# Pairs of points of the square and functions of the ratio of the coordinates
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace InverseConstants

/-- The distribution of the difference of two points of the interval. -/
lemma lintegral_diff_Icc {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ s in Icc (-1 : ℝ) 1, ∫⁻ s' in Icc (-1 : ℝ) 1, φ (s - s') = ∫⁻ a, ENNReal.ofReal (2 - |a|) * φ a := by
  set I : Set ℝ := Icc (-1) 1 with hI
  have mI : MeasurableSet I := measurableSet_Icc
  have m1 : Measurable (I.indicator (1 : ℝ → ℝ≥0∞)) := measurable_one.indicator mI
  have e1 : ∀ s, ∫⁻ s' in I, φ (s - s') = ∫⁻ a, I.indicator 1 (s - a) * φ a := fun s => by
    rw [← lintegral_indicator mI, ← lintegral_sub_left_eq_self _ s]
    refine lintegral_congr fun a => ?_
    by_cases h : s - a ∈ I
    · rw [indicator_of_mem h, indicator_of_mem h, sub_sub_cancel]; simp
    · rw [indicator_of_notMem h, indicator_of_notMem h]; simp
  simp only [e1]
  rw [lintegral_lintegral_swap (Measurable.aemeasurable (by unfold Function.uncurry; exact (m1.comp (by fun_prop)).mul (hφ.comp measurable_snd)))]
  refine lintegral_congr fun a => ?_
  have m2 : Measurable fun s => I.indicator (1 : ℝ → ℝ≥0∞) (s - a) := m1.comp (by fun_prop : Measurable fun s : ℝ => s - a)
  rw [lintegral_mul_const _ m2]
  congr 1
  have e2 : (fun s => I.indicator (1 : ℝ → ℝ≥0∞) (s - a)) = (Icc (a - 1) (a + 1)).indicator 1 := by
    ext s
    have : s - a ∈ I ↔ s ∈ Icc (a - 1) (a + 1) := by
      rw [hI, mem_Icc, mem_Icc]; constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
    by_cases h : s - a ∈ I
    · rw [indicator_of_mem h, indicator_of_mem (this.1 h)]; rfl
    · rw [indicator_of_notMem h, indicator_of_notMem fun h' => h (this.2 h')]
  rw [e2, lintegral_indicator_one measurableSet_Icc, Measure.restrict_apply measurableSet_Icc, hI, Icc_inter_Icc, Real.volume_Icc]
  congr 1
  rcases abs_cases a with ⟨e, h⟩ | ⟨e, h⟩ <;> rw [e]
  · rw [sup_of_le_left (by linarith), inf_of_le_right (by linarith)]; ring
  · rw [sup_of_le_right (by linarith), inf_of_le_left (by linarith)]; ring

lemma lintegral_even {f : ℝ → ℝ≥0∞} (he : ∀ x, f (-x) = f x) : ∫⁻ x, f x = 2 * ∫⁻ x in Ioi (0 : ℝ), f x := by
  rw [← lintegral_add_compl f (measurableSet_Ioi (a := (0 : ℝ))), compl_Ioi, two_mul]
  congr 1
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb (measurableEmbedding_neg) f (Iio 0)
  rw [← restrict_Iio_eq_restrict_Iic, ← h]
  simp only [he]
  congr 2
  ext x; simp

/-- The substitution by an exponential. -/
lemma lintegral_exp_sub {a : ℝ} (ha : 0 < a) (g : ℝ → ℝ≥0∞) :
    ∫⁻ b in Ioi (0 : ℝ), g b = ∫⁻ x, ENNReal.ofReal (a * Real.exp (-x)) * g (a * Real.exp (-x)) := by
  have d : ∀ x ∈ (univ : Set ℝ), HasDerivWithinAt (fun x => a * Real.exp (-x)) (-(a * Real.exp (-x))) univ x := fun x _ => by
    have := (((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).const_mul a).hasDerivWithinAt (s := univ)
    refine this.congr_deriv ?_; ring
  have im : (fun x : ℝ => a * Real.exp (-x)) '' univ = Ioi 0 := by
    ext b
    constructor
    · rintro ⟨x, -, rfl⟩; exact mul_pos ha (Real.exp_pos _)
    · intro hb
      refine ⟨-Real.log (b / a), mem_univ _, ?_⟩
      simp only [neg_neg]
      rw [Real.exp_log (div_pos hb ha)]; field_simp
  have inj : InjOn (fun x : ℝ => a * Real.exp (-x)) univ := fun x _ y _ h => by
    have := Real.exp_injective (mul_left_cancel₀ ha.ne' h); linarith
  rw [← im, lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ d inj, setLIntegral_univ]
  refine lintegral_congr fun x => ?_
  rw [abs_neg, abs_of_pos (mul_pos ha (Real.exp_pos _))]

lemma lintegral_cubic {y T : ℝ} (hy : 0 < y) (hT : 0 ≤ T) (hT2 : T ≤ 2) (hTy : T * y ≤ 2) (h : T = 2 ∨ T * y = 2) :
    ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (2 - a) * (ENNReal.ofReal (a * y) * ENNReal.ofReal (2 - a * y)) =
      ENNReal.ofReal (2 * y * T ^ 2 - 2 / 3 * (y + y ^ 2) * T ^ 3 + y ^ 2 * T ^ 4 / 4) := by
  have z : ∀ a ∈ Ioi T, ENNReal.ofReal (2 - a) * (ENNReal.ofReal (a * y) * ENNReal.ofReal (2 - a * y)) = 0 := fun a ha => by
    have ha' : T < a := ha
    rcases h with h | h
    · rw [ENNReal.ofReal_of_nonpos (by linarith : 2 - a ≤ 0), zero_mul]
    · rw [ENNReal.ofReal_of_nonpos (by nlinarith : 2 - a * y ≤ 0), mul_zero, mul_zero]
  have un : Ioi (0 : ℝ) = Ioc 0 T ∪ Ioi T := (Ioc_union_Ioi_eq_Ioi hT).symm
  rw [un, lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl), setLIntegral_congr_fun measurableSet_Ioi z, lintegral_zero, add_zero]
  set f : ℝ → ℝ := fun a => (2 - a) * (a * y * (2 - a * y)) with hf
  have fc : Continuous f := by simp only [hf]; fun_prop
  have e : ∫ a in Ioc 0 T, f a = 2 * y * T ^ 2 - 2 / 3 * (y + y ^ 2) * T ^ 3 + y ^ 2 * T ^ 4 / 4 := by
    rw [← intervalIntegral.integral_of_le hT]
    have d : ∀ a, HasDerivAt (fun a => 2 * y * a ^ 2 - 2 / 3 * (y + y ^ 2) * a ^ 3 + y ^ 2 / 4 * a ^ 4) (f a) a := fun a => by
      refine ((((hasDerivAt_pow 2 a).const_mul (2 * y)).sub ((hasDerivAt_pow 3 a).const_mul (2 / 3 * (y + y ^ 2)))).add
        ((hasDerivAt_pow 4 a).const_mul (y ^ 2 / 4))).congr_deriv ?_
      simp only [hf]; push_cast; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a _ => d a) (fc.intervalIntegrable _ _)]; ring
  have nn : ∀ a ∈ Ioc 0 T, 0 ≤ 2 - a ∧ 0 ≤ a * y ∧ 0 ≤ 2 - a * y := fun a ha =>
    ⟨by linarith [ha.2], mul_nonneg ha.1.le hy.le, by nlinarith [ha.2]⟩
  rw [← e, ofReal_integral_eq_lintegral_ofReal ((fc.intervalIntegrable 0 T).1)]
  · refine setLIntegral_congr_fun measurableSet_Ioc fun a ha => ?_
    obtain ⟨h1, h2, h3⟩ := nn a ha
    simp only [hf]
    rw [ENNReal.ofReal_mul h1, ENNReal.ofReal_mul h2]
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
    obtain ⟨h1, h2, h3⟩ := nn a ha
    exact mul_nonneg h1 (mul_nonneg h2 h3)

lemma lintegral_profile (x : ℝ) :
    ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (2 - a) * (ENNReal.ofReal (a * Real.exp (-x)) * ENNReal.ofReal (2 - a * Real.exp (-x))) =
      ENNReal.ofReal (8 / 3 * profile 2 x) := by
  rw [profile_two]
  have hy := Real.exp_pos (-x)
  rcases le_total 0 x with h | h
  · have h1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    rw [lintegral_cubic hy zero_le_two le_rfl (by linarith) (Or.inl rfl), abs_of_nonneg h,
      show -(2 * x) = -x + -x by ring, Real.exp_add]
    congr 1; ring
  · have h1 : Real.exp x ≤ 1 := Real.exp_le_one_iff.2 h
    have hE : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    rw [lintegral_cubic (T := 2 * Real.exp x) hy (by positivity) (by linarith) (by nlinarith) (Or.inr (by linear_combination 2 * hE)),
      abs_of_nonpos h, neg_neg, show -(2 * -x) = x + x by ring, Real.exp_add]
    congr 1
    set E := Real.exp x
    set E' := Real.exp (-x)
    linear_combination (8 * E - 16 / 3 * (E ^ 2 + E * (E * E' + 1)) + 4 * E ^ 2 * (E * E' + 1)) * hE

/-- **Pairs of points of the square and a function of the ratio of the coordinates of the difference.** -/
theorem lintegral_sq_ratio {F : ℝ → ℝ → ℝ≥0∞} {Ψ : ℝ → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) (hΨ : Measurable Ψ)
    (e0 : ∀ a b, F (-a) b = F a b) (e1 : ∀ a b, F a (-b) = F a b) (h : ∀ a > 0, ∀ b > 0, F a b = Ψ (Real.log (a / b))) :
    ∫⁻ x in unitSq, ∫⁻ y in unitSq, F (x 0 - y 0) (x 1 - y 1) = ∫⁻ x, ENNReal.ofReal (32 / 3 * profile 2 x) * Ψ x := by
  have hF' : ∀ {α : Type} [MeasurableSpace α] {f g : α → ℝ}, Measurable f → Measurable g → Measurable fun z => F (f z) (g z) :=
    fun hf hg => hF.comp (hf.prodMk hg)
  set Φ : ℝ → ℝ≥0∞ := fun a => ∫⁻ b, ENNReal.ofReal (2 - |b|) * F a b with hΦ
  have mΦ : Measurable Φ := Measurable.lintegral_prod_right' (f := fun p : ℝ × ℝ => ENNReal.ofReal (2 - |p.2|) * F p.1 p.2)
    ((by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (2 - |p.2|)).mul hF)
  set I : Set ℝ := Icc (-1) 1 with hI
  have s1 : ∫⁻ x in unitSq, ∫⁻ y in unitSq, F (x 0 - y 0) (x 1 - y 1) = ∫⁻ s in I, ∫⁻ t in I, ∫⁻ s' in I, ∫⁻ t' in I, F (s - s') (t - t') := by
    have m3 : Measurable fun p : (ℝ × ℝ) × ℝ => ∫⁻ t' in I, F (p.1.1 - p.2) (p.1.2 - t') :=
      Measurable.lintegral_prod_right' (f := fun q : ((ℝ × ℝ) × ℝ) × ℝ => F (q.1.1.1 - q.1.2) (q.1.1.2 - q.2)) (hF' (by fun_prop) (by fun_prop))
    rw [← lintegral_unitSq (F := fun s t => ∫⁻ s' in I, ∫⁻ t' in I, F (s - s') (t - t')) m3.lintegral_prod_right']
    refine lintegral_congr fun x => ?_
    exact lintegral_unitSq (F := fun s' t' => F (x 0 - s') (x 1 - t')) (hF' (by fun_prop) (by fun_prop))
  have s2 : ∀ s, ∫⁻ t in I, ∫⁻ s' in I, ∫⁻ t' in I, F (s - s') (t - t') = ∫⁻ s' in I, Φ (s - s') := fun s => by
    rw [lintegral_lintegral_swap]
    · exact lintegral_congr fun s' => lintegral_diff_Icc (φ := F (s - s')) (hF' measurable_const measurable_id)
    · exact (Measurable.lintegral_prod_right' (f := fun q : (ℝ × ℝ) × ℝ => F (s - q.1.2) (q.1.1 - q.2)) (hF' (by fun_prop) (by fun_prop))).aemeasurable
  rw [s1]
  simp only [s2]
  rw [lintegral_diff_Icc mΦ, lintegral_even fun a => by simp only [hΦ, e0, abs_neg]]
  have s3 : ∀ a ∈ Ioi (0 : ℝ), ENNReal.ofReal (2 - |a|) * Φ a = ∫⁻ x, 2 * (ENNReal.ofReal (2 - a) *
      (ENNReal.ofReal (a * Real.exp (-x)) * ENNReal.ofReal (2 - a * Real.exp (-x)))) * Ψ x := fun a ha => by
    have ha' : (0 : ℝ) < a := ha
    rw [abs_of_pos ha', hΦ]
    simp only
    rw [lintegral_even fun b => by simp only [e1, abs_neg], lintegral_exp_sub ha',
      ← lintegral_const_mul' _ _ (by norm_num), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x => ?_
    have hp := mul_pos ha' (Real.exp_pos (-x))
    rw [h a ha _ hp, abs_of_pos hp, show Real.log (a / (a * Real.exp (-x))) = x by
      rw [← div_div, div_self ha'.ne', Real.log_div one_ne_zero (Real.exp_pos _).ne', Real.log_one, Real.log_exp]; ring]
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioi s3, lintegral_lintegral_swap (Measurable.aemeasurable (by
      unfold Function.uncurry; exact Measurable.mul (by fun_prop) (hΨ.comp measurable_snd))), ← lintegral_const_mul' _ _ (by norm_num)]
  refine lintegral_congr fun x => ?_
  rw [lintegral_mul_const _ (by fun_prop), lintegral_const_mul' _ _ (by norm_num), lintegral_profile, ← mul_assoc, ← mul_assoc]
  congr 1
  rw [show (2 : ℝ≥0∞) * 2 = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

end InverseConstants
