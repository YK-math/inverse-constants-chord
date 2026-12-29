/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.LogAngle
public import InverseConstants.Plane

@[expose] public section

/-!
# The logarithmic energy of the square in the direction of a linear form: the integral

The double integral over the square of the logarithm of a linear form is computed by four elementary integrations.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace InverseConstants

/-- The square with half side one. -/
def unitSq : Set Plane := {x | |x 0| ≤ 1 ∧ |x 1| ≤ 1}

lemma measurePreserving_coords : MeasurePreserving (fun x : Plane => (x 0, x 1)) :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

lemma measurable_coords : Measurable (fun x : Plane => (x 0, x 1)) := measurePreserving_coords.measurable

lemma isClosed_unitSq : IsClosed unitSq := by
  have : unitSq = {x : Plane | |x 0| ≤ 1} ∩ {x : Plane | |x 1| ≤ 1} := rfl
  rw [this]
  exact (isClosed_le (by fun_prop) continuous_const).inter (isClosed_le (by fun_prop) continuous_const)

lemma lintegral_unitSq {F : ℝ → ℝ → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    ∫⁻ x in unitSq, F (x 0) (x 1) = ∫⁻ s in Icc (-1 : ℝ) 1, ∫⁻ t in Icc (-1 : ℝ) 1, F s t := by
  have e : unitSq = (fun x : Plane => (x 0, x 1)) ⁻¹' (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
    ext x; simp only [unitSq, mem_ofPred_eq, mem_preimage, mem_prod, mem_Icc, abs_le]
  have h := lintegral_prod (μ := volume.restrict (Icc (-1 : ℝ) 1)) (ν := volume.restrict (Icc (-1 : ℝ) 1)) (Function.uncurry F)
    hF.aemeasurable
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at h
  rw [e]
  exact (measurePreserving_coords.setLIntegral_comp_preimage (measurableSet_Icc.prod measurableSet_Icc) hF).trans h

/-- One integration. -/
lemma lintegral_step {g : ℝ → ℝ} {z c M I : ℝ} (hi : IntervalIntegrable (fun t => g (z - c * t)) volume (-1) 1)
    (hI : ∫ t in (-1 : ℝ)..1, g (z - c * t) = I) (hM : ∀ t ∈ Icc (-1 : ℝ) 1, g (z - c * t) ≤ M) :
    ∫⁻ t in Icc (-1 : ℝ) 1, ENNReal.ofReal (M - g (z - c * t)) = ENNReal.ofReal (2 * M - I) ∧ I ≤ 2 * M := by
  have h1 : (-1 : ℝ) ≤ 1 := by norm_num
  have i2 := (intervalIntegrable_iff_integrableOn_Icc_of_le h1).1 (intervalIntegrable_const (c := M) |>.sub hi)
  have e : ∫ t in Icc (-1 : ℝ) 1, (M - g (z - c * t)) = 2 * M - I := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h1, intervalIntegral.integral_sub intervalIntegrable_const hi,
      hI, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have h0 : 0 ≤ᵐ[volume.restrict (Icc (-1 : ℝ) 1)] fun t => M - g (z - c * t) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using sub_nonneg.2 (hM t ht)
  refine ⟨?_, ?_⟩
  · rw [← e, ofReal_integral_eq_lintegral_ofReal i2 h0]
  · have := integral_nonneg_of_ae h0
    rw [e] at this; linarith

lemma integral_step {g G : ℝ → ℝ} (hG : ∀ x, HasDerivAt G (g x) x) (hg : Continuous g) (z : ℝ) {c : ℝ} (hc : c ≠ 0) :
    ∫ t in (-1 : ℝ)..1, g (z - c * t) = (G (z + c) - G (z - c)) / c := by
  rw [intervalIntegral.integral_comp_sub_mul _ hc, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hG x)
    (hg.intervalIntegrable _ _)]
  simp only [mul_one, mul_neg, sub_neg_eq_add, smul_eq_mul]
  ring

/-- The iterated antiderivatives of the logarithm. -/
noncomputable def lg₁ (x : ℝ) : ℝ := x * Real.log x - x
/-- The second antiderivative. -/
noncomputable def lg₂ (x : ℝ) : ℝ := x ^ 2 / 2 * Real.log x - 3 / 4 * x ^ 2
/-- The third antiderivative. -/
noncomputable def lg₃ (x : ℝ) : ℝ := x ^ 3 / 6 * Real.log x - 11 / 36 * x ^ 3
/-- The fourth antiderivative. -/
noncomputable def lg₄ (x : ℝ) : ℝ := x ^ 4 / 24 * Real.log x - 25 / 288 * x ^ 4

lemma hasDerivAt_lg₂ (x : ℝ) : HasDerivAt lg₂ (lg₁ x) x := by
  have h := ((hasDerivAt_pow_mul_log 0 x).const_mul (1 / 2)).sub ((hasDerivAt_pow 2 x).const_mul (3 / 4))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  · unfold lg₁; push_cast; ring
  · simp only [lg₂, Pi.sub_apply]; ring

lemma hasDerivAt_lg₃ (x : ℝ) : HasDerivAt lg₃ (lg₂ x) x := by
  have h := ((hasDerivAt_pow_mul_log 1 x).const_mul (1 / 6)).sub ((hasDerivAt_pow 3 x).const_mul (11 / 36))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  · unfold lg₂; push_cast; ring
  · simp only [lg₃, Pi.sub_apply]; ring

lemma hasDerivAt_lg₄ (x : ℝ) : HasDerivAt lg₄ (lg₃ x) x := by
  have h := ((hasDerivAt_pow_mul_log 2 x).const_mul (1 / 24)).sub ((hasDerivAt_pow 4 x).const_mul (25 / 288))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  · unfold lg₃; push_cast; ring
  · simp only [lg₄, Pi.sub_apply]; ring

lemma continuous_lg₁ : Continuous lg₁ := Real.continuous_mul_log.sub continuous_id
lemma continuous_lg₂ : Continuous lg₂ := continuous_iff_continuousAt.2 fun x => (hasDerivAt_lg₂ x).continuousAt
lemma continuous_lg₃ : Continuous lg₃ := continuous_iff_continuousAt.2 fun x => (hasDerivAt_lg₃ x).continuousAt

lemma lg₄_neg (x : ℝ) : lg₄ (-x) = lg₄ x := by unfold lg₄; rw [Real.log_neg_eq_log]; ring

/-- The energy of the square for the form with coefficients `a` and `b`. -/
noncomputable def formEnergy (a b : ℝ) : ℝ :=
  (2 * lg₄ (2 * (a + b)) + 2 * lg₄ (2 * (a - b)) - 4 * lg₄ (2 * a) - 4 * lg₄ (2 * b)) / (a ^ 2 * b ^ 2)

/-- **The energy of the square.** -/
theorem lintegral_form {a b M : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hM : ∀ s ∈ Icc (-2 : ℝ) 2, ∀ t ∈ Icc (-2 : ℝ) 2, Real.log (a * s + b * t) ≤ M) :
    ∫⁻ x in unitSq, ∫⁻ y in unitSq, ENNReal.ofReal (M - Real.log (a * (x 0 - y 0) + b * (x 1 - y 1))) =
      ENNReal.ofReal (16 * M - formEnergy a b) ∧ formEnergy a b ≤ 16 * M := by
  have sub2 : ∀ {s t : ℝ}, s ∈ Icc (-1 : ℝ) 1 → t ∈ Icc (-1 : ℝ) 1 → s - t ∈ Icc (-2 : ℝ) 2 := fun {s t} hs ht =>
    ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
  -- the first integration
  set p₁ : ℝ → ℝ := fun z => (lg₁ (z + b) - lg₁ (z - b)) / b with hp₁
  set q₂ : ℝ → ℝ := fun z => (lg₂ (z + b) - lg₂ (z - b)) / b with hq₂
  set p₂ : ℝ → ℝ := fun z => (q₂ (z + a) - q₂ (z - a)) / a with hp₂
  set q₃ : ℝ → ℝ := fun z => ((lg₃ (z + a + b) - lg₃ (z + a - b)) / b - (lg₃ (z - a + b) - lg₃ (z - a - b)) / b) / a with hq₃
  set p₃ : ℝ → ℝ := fun z => (q₃ (z + b) - q₃ (z - b)) / b with hp₃
  set r₄ : ℝ → ℝ := fun z => ((lg₄ (z + a + b) - lg₄ (z + a - b)) / b - (lg₄ (z - a + b) - lg₄ (z - a - b)) / b) / a with hr₄
  set q₄ : ℝ → ℝ := fun z => (r₄ (z + b) - r₄ (z - b)) / b with hq₄
  have c₁ : Continuous p₁ := by have := continuous_lg₁; simp only [hp₁]; fun_prop
  have cq₂ : Continuous q₂ := by have := continuous_lg₂; simp only [hq₂]; fun_prop
  have c₂ : Continuous p₂ := by simp only [hp₂]; fun_prop
  have cq₃ : Continuous q₃ := by have := continuous_lg₃; simp only [hq₃]; fun_prop
  have c₃ : Continuous p₃ := by simp only [hp₃]; fun_prop
  have d₂ : ∀ z, HasDerivAt q₂ (p₁ z) z := fun z =>
    (((hasDerivAt_lg₂ _).comp_add_const z b).sub ((hasDerivAt_lg₂ _).comp_sub_const z b)).div_const b
  have sh : ∀ {G g : ℝ → ℝ} (_ : ∀ x, HasDerivAt G (g x) x) (z u v : ℝ), HasDerivAt (fun z => G (z + u + v)) (g (z + u + v)) z :=
    fun {G g} h z u v => by
      have := (h (z + (u + v))).comp_add_const z (u + v)
      simpa only [add_assoc] using this
  have d₃ : ∀ z, HasDerivAt q₃ (p₂ z) z := fun z => by
    have h := ((((sh hasDerivAt_lg₃ z a b).sub (sh hasDerivAt_lg₃ z a (-b))).div_const b).sub
      (((sh hasDerivAt_lg₃ z (-a) b).sub (sh hasDerivAt_lg₃ z (-a) (-b))).div_const b)).div_const a
    simpa only [← sub_eq_add_neg, Pi.sub_apply] using h
  have dr : ∀ z, HasDerivAt r₄ (q₃ z) z := fun z => by
    have h := ((((sh hasDerivAt_lg₄ z a b).sub (sh hasDerivAt_lg₄ z a (-b))).div_const b).sub
      (((sh hasDerivAt_lg₄ z (-a) b).sub (sh hasDerivAt_lg₄ z (-a) (-b))).div_const b)).div_const a
    simpa only [← sub_eq_add_neg, Pi.sub_apply] using h
  have d₄ : ∀ z, HasDerivAt q₄ (p₃ z) z := fun z =>
    (((dr _).comp_add_const z b).sub ((dr _).comp_sub_const z b)).div_const b
  have ml : Measurable Real.log := Real.measurable_log
  -- the inner integrals
  have s1 : ∀ z, (∀ t ∈ Icc (-1 : ℝ) 1, Real.log (z - b * t) ≤ M) →
      ∫⁻ t in Icc (-1 : ℝ) 1, ENNReal.ofReal (M - Real.log (z - b * t)) = ENNReal.ofReal (2 * M - p₁ z) ∧ p₁ z ≤ 2 * M := fun z hz => by
    refine lintegral_step (g := Real.log) (z := z) (c := b) ?_ ?_ hz
    · have := (intervalIntegral.intervalIntegrable_log' (a := z + b) (b := z - b)).comp_sub_left z |>.comp_mul_left (c := b)
      have e1 : (z - (z + b)) / b = -1 := by field_simp; ring
      have e2 : (z - (z - b)) / b = 1 := by field_simp; ring
      rwa [e1, e2] at this
    · rw [intervalIntegral.integral_comp_sub_mul _ hb, integral_log]
      simp only [hp₁, lg₁, mul_one, mul_neg, sub_neg_eq_add, smul_eq_mul]
      ring
  have s2 : ∀ x ∈ unitSq, ∫⁻ y in unitSq, ENNReal.ofReal (M - Real.log (a * (x 0 - y 0) + b * (x 1 - y 1))) =
      ENNReal.ofReal (4 * M - p₂ (a * x 0 + b * x 1)) ∧ p₂ (a * x 0 + b * x 1) ≤ 4 * M := fun x hx => by
    have hx0 := abs_le.1 hx.1
    have hx1 := abs_le.1 hx.2
    have hz : ∀ s ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, Real.log (a * x 0 + b * x 1 - a * s - b * t) ≤ M := fun s hs t ht => by
      have := hM _ (sub2 hx0 hs) _ (sub2 hx1 ht)
      convert this using 2; ring
    have h2 := lintegral_step (g := p₁) (z := a * x 0 + b * x 1) (c := a) (M := 2 * M)
      ((c₁.comp (by fun_prop : Continuous fun t : ℝ => a * x 0 + b * x 1 - a * t)).intervalIntegrable _ _)
      (integral_step d₂ c₁ _ ha) fun s hs => (s1 _ (hz s hs)).2
    refine ⟨?_, by linarith [h2.2]⟩
    rw [lintegral_unitSq (F := fun s t => ENNReal.ofReal (M - Real.log (a * (x 0 - s) + b * (x 1 - t))))
      (by unfold Function.uncurry; fun_prop), show 4 * M - p₂ (a * x 0 + b * x 1) = 2 * (2 * M) - p₂ (a * x 0 + b * x 1) by ring, ← h2.1]
    refine setLIntegral_congr_fun measurableSet_Icc fun s hs => ?_
    simp only
    rw [← (s1 _ (hz s hs)).1]
    refine lintegral_congr fun t => ?_
    congr 3; ring
  have hsq : ∀ s ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, p₂ (a * s + b * t) ≤ 4 * M := fun s hs t ht =>
    (s2 !₂[s, t] ⟨abs_le.2 hs, abs_le.2 ht⟩).2
  have neg_mem : ∀ {s : ℝ}, s ∈ Icc (-1 : ℝ) 1 → -s ∈ Icc (-1 : ℝ) 1 := fun {s} hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hb' : -b ≠ 0 := neg_ne_zero.2 hb
  have ha' : -a ≠ 0 := neg_ne_zero.2 ha
  have s3 : ∀ s ∈ Icc (-1 : ℝ) 1, ∫⁻ t in Icc (-1 : ℝ) 1, ENNReal.ofReal (4 * M - p₂ (a * s + b * t)) =
      ENNReal.ofReal (8 * M - p₃ (a * s)) ∧ p₃ (a * s) ≤ 8 * M := fun s hs => by
    have h := lintegral_step (g := p₂) (z := a * s) (c := -b) (M := 4 * M)
      ((c₂.comp (by fun_prop : Continuous fun t : ℝ => a * s - -b * t)).intervalIntegrable _ _)
      (integral_step d₃ c₂ _ hb') fun t ht => by have := hsq s hs t ht; convert this using 2; ring
    have e : (q₃ (a * s + -b) - q₃ (a * s - -b)) / -b = p₃ (a * s) := by
      simp only [hp₃, sub_neg_eq_add, ← sub_eq_add_neg]; rw [div_neg, ← neg_div, neg_sub]
    rw [e] at h
    refine ⟨?_, by linarith [h.2]⟩
    rw [show 8 * M - p₃ (a * s) = 2 * (4 * M) - p₃ (a * s) by ring, ← h.1]
    refine lintegral_congr fun t => ?_
    congr 3; ring
  have s4 := lintegral_step (g := p₃) (z := 0) (c := -a) (M := 8 * M)
      ((c₃.comp (by fun_prop : Continuous fun t : ℝ => 0 - -a * t)).intervalIntegrable _ _)
      (integral_step d₄ c₃ _ ha') fun t ht => by have := (s3 t ht).2; convert this using 2; ring
  have e4 : (q₄ (0 + -a) - q₄ (0 - -a)) / -a = formEnergy a b := by
    have n := lg₄_neg
    have n1 : lg₄ (-a - a - b - b) = lg₄ (2 * (a + b)) := by rw [← n]; congr 1; ring
    have n2 : lg₄ (-a - a) = lg₄ (2 * a) := by rw [← n]; congr 1; ring
    have n3 : lg₄ (-a - a + b + b) = lg₄ (2 * (a - b)) := by rw [← n]; congr 1; ring
    have n4 : lg₄ (-b - b) = lg₄ (2 * b) := by rw [← n]; congr 1; ring
    have m1 : lg₄ (a + a + b + b) = lg₄ (2 * (a + b)) := by congr 1; ring
    have m2 : lg₄ (a + a - b - b) = lg₄ (2 * (a - b)) := by congr 1; ring
    have m3 : lg₄ (a + a) = lg₄ (2 * a) := by congr 1; ring
    have m4 : lg₄ (b + b) = lg₄ (2 * b) := by congr 1; ring
    have m0 : lg₄ 0 = 0 := by simp [lg₄]
    simp only [hq₄, hr₄, formEnergy]
    have t1 : (0 + -a + b + a + b) = b + b := by ring
    have t2 : (0 + -a + b + a - b) = 0 := by ring
    have t3 : (0 + -a + b - a + b) = -a - a + b + b := by ring
    have t4 : (0 + -a + b - a - b) = -a - a := by ring
    have t5 : (0 + -a - b + a + b) = 0 := by ring
    have t6 : (0 + -a - b + a - b) = -b - b := by ring
    have t7 : (0 + -a - b - a + b) = -a - a := by ring
    have t8 : (0 + -a - b - a - b) = -a - a - b - b := by ring
    have t9 : (0 - -a + b + a + b) = a + a + b + b := by ring
    have u1 : (0 - -a + b + a - b) = a + a := by ring
    have u2 : (0 - -a + b - a + b) = b + b := by ring
    have u3 : (0 - -a + b - a - b) = 0 := by ring
    have u4 : (0 - -a - b + a + b) = a + a := by ring
    have u5 : (0 - -a - b + a - b) = a + a - b - b := by ring
    have u6 : (0 - -a - b - a + b) = 0 := by ring
    have u7 : (0 - -a - b - a - b) = -b - b := by ring
    rw [t1, t2, t3, t4, t5, t6, t7, t8, t9, u1, u2, u3, u4, u5, u6, u7, n1, n2, n3, n4, m1, m2, m3, m4, m0]
    field_simp
    ring
  rw [e4] at s4
  refine ⟨?_, by linarith [s4.2]⟩
  rw [setLIntegral_congr_fun isClosed_unitSq.measurableSet fun x hx => (s2 x hx).1,
    lintegral_unitSq (F := fun s t => ENNReal.ofReal (4 * M - p₂ (a * s + b * t))) (by unfold Function.uncurry; fun_prop),
    setLIntegral_congr_fun measurableSet_Icc fun s hs => (s3 s hs).1,
    show 16 * M - formEnergy a b = 2 * (8 * M) - formEnergy a b by ring, ← s4.1]
  refine lintegral_congr fun t => ?_
  congr 3; ring

/-- The energy in terms of the logarithmic ratio. -/
lemma formEnergy_eq {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    formEnergy a b = 8 * Real.log (a * b) + 16 * gfun (Real.log |a / b|) + 16 * (Real.log 2 - 25 / 12) := by
  -- reduction to positive coefficients
  have pos : ∀ a b : ℝ, 0 < a → 0 < b →
      formEnergy a b = 8 * Real.log (a * b) + 16 * gfun (Real.log (a / b)) + 16 * (Real.log 2 - 25 / 12) := fun a b ha hb => by
    set v := Real.log (a / b) with hv
    set g := Real.exp ((Real.log a + Real.log b) / 2) with hg
    have hg0 : 0 < g := Real.exp_pos _
    have hv' : v = Real.log a - Real.log b := Real.log_div ha.ne' hb.ne'
    have ea : a = g * Real.exp (v / 2) := by
      rw [hg, ← Real.exp_add, hv', show (Real.log a + Real.log b) / 2 + (Real.log a - Real.log b) / 2 = Real.log a by ring, Real.exp_log ha]
    have eb : b = g * Real.exp (-(v / 2)) := by
      rw [hg, ← Real.exp_add, hv', show (Real.log a + Real.log b) / 2 + -((Real.log a - Real.log b) / 2) = Real.log b by ring, Real.exp_log hb]
    have e1 : a + b = g * cc v := by rw [ea, eb]; unfold cc; rw [Real.cosh_eq]; ring
    have e2 : a - b = g * ss v := by rw [ea, eb]; unfold ss; rw [Real.sinh_eq]; ring
    have hc := cc_pos v
    have l1 : Real.log (2 * (a + b)) = Real.log 2 + Real.log g + Real.log (cc v) := by
      rw [e1, Real.log_mul two_ne_zero (by positivity), Real.log_mul hg0.ne' hc.ne']; ring
    have l2 : ss v ^ 4 * Real.log (2 * (a - b)) = ss v ^ 4 * (Real.log 2 + Real.log g + Real.log (ss v)) := by
      rcases eq_or_ne (ss v) 0 with h | h
      · rw [h]; simp
      · rw [e2, Real.log_mul two_ne_zero (by positivity), Real.log_mul hg0.ne' h]; ring
    have lg : Real.log g = (Real.log a + Real.log b) / 2 := by rw [hg, Real.log_exp]
    have l3 : Real.log (2 * a) = Real.log 2 + Real.log g + v / 2 := by rw [Real.log_mul two_ne_zero ha.ne', lg, hv']; ring
    have l4 : Real.log (2 * b) = Real.log 2 + Real.log g - v / 2 := by rw [Real.log_mul two_ne_zero hb.ne', lg, hv']; ring
    have l5 : Real.log (a * b) = 2 * Real.log g := by rw [Real.log_mul ha.ne' hb.ne', lg]; ring
    set X := Real.exp (v / 2) with hX
    set Y := Real.exp (-(v / 2)) with hY
    have hXY : X * Y = 1 := by rw [hX, hY, ← Real.exp_add]; simp
    have cX : cc v = X + Y := by unfold cc; rw [Real.cosh_eq]; ring
    have sX : ss v = X - Y := by unfold ss; rw [Real.sinh_eq]; ring
    have hab : a ^ 2 * b ^ 2 = g ^ 4 := by
      rw [ea, eb, show (g * X) ^ 2 * (g * Y) ^ 2 = g ^ 4 * (X * Y) ^ 2 by ring, hXY]; ring
    unfold formEnergy lg₄
    rw [l1, l3, l4, l5, hab, div_eq_iff (by positivity)]
    have m2 : (2 * (a - b)) ^ 4 / 24 * Real.log (2 * (a - b)) = 16 * g ^ 4 / 24 * (ss v ^ 4 * (Real.log 2 + Real.log g + Real.log (ss v))) := by
      rw [← l2, e2]; ring
    rw [m2, e1, e2, ea, eb]
    unfold gfun
    set lc := Real.log (cc v)
    set ls := Real.log (ss v)
    rw [cX, sX]
    have hY' : Y = X⁻¹ := (inv_eq_of_mul_eq_one_right hXY).symm
    have hX0 : X ≠ 0 := (Real.exp_pos _).ne'
    rw [hY']
    field_simp
    ring
  have key : ∀ a b : ℝ, formEnergy |a| |b| = formEnergy a b := fun a b => by
    unfold formEnergy
    have n := lg₄_neg
    rcases abs_choice a with h | h <;> rcases abs_choice b with h' | h' <;> rw [h, h']
    · rw [show 2 * (a + -b) = 2 * (a - b) by ring, show 2 * (a - -b) = 2 * (a + b) by ring, show 2 * -b = -(2 * b) by ring, n, neg_sq]; ring
    · rw [show 2 * (-a + b) = -(2 * (a - b)) by ring, show 2 * (-a - b) = -(2 * (a + b)) by ring, show 2 * -a = -(2 * a) by ring, n, n, n, neg_sq]; ring
    · rw [show 2 * (-a + -b) = -(2 * (a + b)) by ring, show 2 * (-a - -b) = -(2 * (a - b)) by ring, show 2 * -a = -(2 * a) by ring,
        show 2 * -b = -(2 * b) by ring, n, n, n, n, neg_sq, neg_sq]
  rw [← key, pos _ _ (abs_pos.2 ha) (abs_pos.2 hb), ← abs_mul, ← abs_div, Real.log_abs]

end InverseConstants
