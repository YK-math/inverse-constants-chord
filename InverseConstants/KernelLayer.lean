/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.StretchSecond

@[expose] public section

/-!
# Potentials of thin layers

The potential of the kernel `‖x‖ ^ (-1 / 2)` over the layer between two dilates of a star body is at most a multiple of
the thickness of the layer.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal Pointwise

namespace InverseConstants

/-- The integral of the power of the norm over the disk of radius `8`. -/
noncomputable def ballInt (q : ℝ) : ℝ := ∫ d in Metric.closedBall (0 : Plane) 8, ‖d‖ ^ (q - 3)

variable {q : ℝ} {A K : Set Plane} {x : Plane}

lemma ballInt_nonneg (q : ℝ) : 0 ≤ ballInt q := integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _

lemma sub_mem_ball {y : Plane} (hx : ‖x‖ ≤ 4) (hy : ‖y‖ ≤ 4) : ‖x - y‖ ≤ 8 := (norm_sub_le _ _).trans (by linarith)

/-- The kernel moved to `x` is integrable over bounded sets. -/
lemma integrableOn_kernel (hq : 1 < q) (hA : MeasurableSet A) (hA4 : ∀ y ∈ A, ‖y‖ ≤ 4) (hx : ‖x‖ ≤ 4) :
    IntegrableOn (fun y => ‖x - y‖ ^ (q - 3)) A ∧ ∫ y in A, ‖x - y‖ ^ (q - 3) ≤ ballInt q := by
  have h1 : Integrable ((Metric.closedBall (0 : Plane) 8).indicator fun d => ‖d‖ ^ (q - 3)) :=
    (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2 (integrableOn_norm hq (by norm_num))
  have h2 := h1.comp_sub_left x
  have e : ∀ y ∈ A, (Metric.closedBall (0 : Plane) 8).indicator (fun d => ‖d‖ ^ (q - 3)) (x - y) = ‖x - y‖ ^ (q - 3) := fun y hy =>
    indicator_of_mem (mem_closedBall_zero_iff.2 (sub_mem_ball hx (hA4 y hy))) _
  refine ⟨(h2.integrableOn (s := A)).congr_fun e hA, ?_⟩
  have h3 := setIntegral_le_integral (s := A) h2 (ae_of_all _ fun y => indicator_nonneg (fun d _ => Real.rpow_nonneg (norm_nonneg d) _) _)
  rw [← setIntegral_congr_fun hA e, ballInt, ← integral_indicator Metric.isClosed_closedBall.measurableSet]
  refine h3.trans (le_of_eq ?_)
  exact integral_sub_left_eq_self ((Metric.closedBall (0 : Plane) 8).indicator fun d => ‖d‖ ^ (q - 3)) volume x

/-- The Lipschitz bound of the kernel `r ^ (-1 / 2)`. -/
lemma abs_rpow_sub_le {a b : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) :
    |a ^ ((5 / 2 : ℝ) - 3) - b ^ ((5 / 2 : ℝ) - 3)| ≤ |a - b| * (a ^ ((3 / 2 : ℝ) - 3) + b ^ ((3 / 2 : ℝ) - 3)) := by
  have key : ∀ a b : ℝ, 0 < a → a ≤ b →
      |a ^ ((5 / 2 : ℝ) - 3) - b ^ ((5 / 2 : ℝ) - 3)| ≤ |a - b| * a ^ ((3 / 2 : ℝ) - 3) := fun a b ha hab => by
    have hb := ha.trans_le hab
    have h1 : b ^ ((5 / 2 : ℝ) - 3) ≤ a ^ ((5 / 2 : ℝ) - 3) := Real.rpow_le_rpow_of_nonpos ha hab (by norm_num)
    have h2 : a ^ ((5 / 2 : ℝ) - 3) = a * a ^ ((3 / 2 : ℝ) - 3) := by
      rw [show (5 / 2 : ℝ) - 3 = ((3 / 2 : ℝ) - 3) + 1 by norm_num, Real.rpow_add_one ha.ne', mul_comm]
    have h3 : b ^ ((5 / 2 : ℝ) - 3) = b ^ ((1 / 2 : ℝ)) * b⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hb]; norm_num
    have h4 : a ^ ((5 / 2 : ℝ) - 3) = a ^ ((1 / 2 : ℝ)) * a⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add ha]; norm_num
    have h5 : a ^ ((1 / 2 : ℝ)) ≤ b ^ ((1 / 2 : ℝ)) := Real.rpow_le_rpow ha.le hab (by norm_num)
    have h6 : a ^ ((1 / 2 : ℝ)) * b⁻¹ ≤ b ^ ((5 / 2 : ℝ) - 3) := by
      rw [h3]; exact mul_le_mul_of_nonneg_right h5 (inv_pos.2 hb).le
    have h7 : a ^ ((3 / 2 : ℝ) - 3) = a ^ ((1 / 2 : ℝ)) * a⁻¹ * a⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add ha, ← Real.rpow_add ha]; norm_num
    have h8 : 0 < a ^ ((1 / 2 : ℝ)) := Real.rpow_pos_of_pos ha _
    rw [abs_of_nonneg (sub_nonneg.2 h1), abs_of_nonpos (by linarith), h7, h4]
    calc a ^ ((1 / 2 : ℝ)) * a⁻¹ - b ^ ((5 / 2 : ℝ) - 3) ≤ a ^ ((1 / 2 : ℝ)) * a⁻¹ - a ^ ((1 / 2 : ℝ)) * b⁻¹ := by linarith
      _ = (b - a) * (a ^ ((1 / 2 : ℝ)) * a⁻¹ * b⁻¹) := by field_simp
      _ ≤ (b - a) * (a ^ ((1 / 2 : ℝ)) * a⁻¹ * a⁻¹) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (inv_anti₀ ha hab) (by positivity)) (by linarith)
      _ = _ := by ring
  have key0 : ∀ b : ℝ, 0 ≤ b → b ^ ((5 / 2 : ℝ) - 3) ≤ b * b ^ ((3 / 2 : ℝ) - 3) := fun b hb => by
    rcases hb.eq_or_lt with rfl | hb
    · rw [Real.zero_rpow (by norm_num), zero_mul]
    · rw [show (5 / 2 : ℝ) - 3 = ((3 / 2 : ℝ) - 3) + 1 by norm_num, Real.rpow_add_one hb.ne', mul_comm]
  rcases ha0.eq_or_lt with rfl | ha
  · rw [Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num), zero_sub, zero_sub, abs_neg, abs_neg, zero_add,
      abs_of_nonneg hb0, abs_of_nonneg (Real.rpow_nonneg hb0 _)]
    exact key0 b hb0
  rcases hb0.eq_or_lt with rfl | hb
  · rw [Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num), sub_zero, sub_zero, add_zero,
      abs_of_nonneg ha0, abs_of_nonneg (Real.rpow_nonneg ha0 _)]
    exact key0 a ha0
  have pa : 0 < a ^ ((3 / 2 : ℝ) - 3) := Real.rpow_pos_of_pos ha _
  have pb : 0 < b ^ ((3 / 2 : ℝ) - 3) := Real.rpow_pos_of_pos hb _
  rcases le_total a b with h | h
  · exact (key a b ha h).trans (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _))
  · rw [abs_sub_comm, abs_sub_comm a b]
    exact (key b a hb h).trans (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _))

/-- The dilate of the set `K` by the factor `exp r`. -/
def dil (K : Set Plane) (r : ℝ) : Set Plane := {y | Real.exp (-r) • y ∈ K}

lemma measurableSet_dil (hK : MeasurableSet K) (r : ℝ) : MeasurableSet (dil K r) :=
  (measurable_id.const_smul (Real.exp (-r))) hK

lemma norm_le_of_dil (hK2 : ∀ y ∈ K, ‖y‖ ≤ 2) {r : ℝ} (hr : r ≤ 5 / 8) {y : Plane} (hy : y ∈ dil K r) : ‖y‖ ≤ 4 := by
  have h := hK2 _ hy
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h
  have : Real.exp r ≤ 2 := by
    refine (Real.exp_le_exp.2 (hr.trans (by linarith [Real.log_two_gt_d9]))).trans (Real.exp_log two_pos).le
  linarith

lemma setIntegral_dil (f : Plane → ℝ) (r : ℝ) :
    ∫ y in dil K r, f y = Real.exp (2 * r) * ∫ y in K, f (Real.exp r • y) := by
  have h := Measure.setIntegral_comp_smul (μ := (volume : Measure Plane)) f (s := K) (Real.exp_ne_zero r)
  have e : Real.exp r • K = dil K r := by
    ext y
    rw [mem_smul_set_iff_inv_smul_mem₀ (Real.exp_ne_zero r), ← Real.exp_neg]; rfl
  rw [h, e, finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc, abs_of_pos (by positivity), ← Real.exp_natCast_mul]
  push_cast
  rw [mul_inv_cancel₀ (Real.exp_ne_zero _), one_mul]

lemma integrableOn_dil {f : Plane → ℝ} {r : ℝ} (hK : MeasurableSet K) (hf : IntegrableOn f (dil K r)) :
    IntegrableOn (fun y => f (Real.exp r • y)) K := by
  rw [← integrable_indicator_iff (measurableSet_dil hK r), ← integrable_comp_smul_iff volume _ (Real.exp_ne_zero r)] at hf
  rw [← integrable_indicator_iff hK]
  refine hf.congr (ae_of_all _ fun y => ?_)
  have e : Real.exp r • y ∈ dil K r ↔ y ∈ K := by
    change Real.exp (-r) • Real.exp r • y ∈ K ↔ _
    rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
  by_cases h : y ∈ K
  · simp only [indicator_of_mem h, indicator_of_mem (e.2 h)]
  · simp only [indicator_of_notMem h, indicator_of_notMem (mt e.1 h)]

/-- **The potential of a thin layer.** -/
theorem layer_le (hK : MeasurableSet K) (hK2 : ∀ y ∈ K, ‖y‖ ≤ 2) (hx : ‖x‖ ≤ 4) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 5 / 8) :
    (∫ y in dil K ε, ‖x - y‖ ^ ((5 / 2 : ℝ) - 3)) - ∫ y in dil K (-ε), ‖x - y‖ ^ ((5 / 2 : ℝ) - 3) ≤
      (9 * ballInt (5 / 2) + 64 * ballInt (3 / 2)) * ε := by
  have m : ∀ r, MeasurableSet (dil K r) := measurableSet_dil hK
  have n1 : ∀ y ∈ dil K ε, ‖y‖ ≤ 4 := fun y => norm_le_of_dil hK2 hε1
  have n2 : ∀ y ∈ dil K (-ε), ‖y‖ ≤ 4 := fun y => norm_le_of_dil hK2 (by linarith)
  have J1 := ballInt_nonneg (5 / 2)
  have J2 := ballInt_nonneg (3 / 2)
  have hE0 : Real.exp ε ≤ 2 := by
    refine (Real.exp_le_exp.2 (hε1.trans (by linarith [Real.log_two_gt_d9]))).trans (Real.exp_log two_pos).le
  have hE1 : 1 ≤ Real.exp ε := Real.one_le_exp hε
  have hE2 : Real.exp ε ≤ 1 + 2 * ε := by
    have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := ε) (by rw [abs_of_nonneg hε]; linarith))).2
    nlinarith
  have hE3 : 1 - ε ≤ Real.exp (-ε) := by linarith [Real.add_one_le_exp (-ε)]
  have hE4 : Real.exp (-ε) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hE5 := Real.exp_pos (-ε)
  have s1 : Real.exp (2 * ε) = Real.exp ε ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
  have s2 : Real.exp (2 * -ε) = Real.exp (-ε) ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
  -- integrals of the more singular kernel
  have b1 : ∀ r, r = ε ∨ r = -ε → IntegrableOn (fun y => ‖x - Real.exp r • y‖ ^ ((3 / 2 : ℝ) - 3)) K ∧
      ∫ y in K, ‖x - Real.exp r • y‖ ^ ((3 / 2 : ℝ) - 3) ≤ 4 * ballInt (3 / 2) := fun r hr => by
    have hr1 : r ≤ 5 / 8 := by rcases hr with rfl | rfl <;> linarith
    have hr2 : 1 ≤ 4 * Real.exp (2 * r) := by
      rcases hr with rfl | rfl
      · rw [s1]; nlinarith
      · rw [s2]
        have h38 : 3 / 8 ≤ Real.exp (-ε) := by linarith
        have : 1 ≤ 2 * Real.exp (-ε) := by
          have h7 : Real.exp (-ε) * Real.exp ε = 1 := by rw [← Real.exp_add]; simp
          nlinarith
        nlinarith
    obtain ⟨i, h⟩ := integrableOn_kernel (q := 3 / 2) (by norm_num) (m r) (fun y => norm_le_of_dil hK2 hr1) hx
    rw [setIntegral_dil] at h
    refine ⟨?_, ?_⟩
    · exact integrableOn_dil hK i
    · have h0 : 0 ≤ ∫ y in K, ‖x - Real.exp r • y‖ ^ ((3 / 2 : ℝ) - 3) := integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
      nlinarith
  have a1 : ∀ r, r = ε ∨ r = -ε → IntegrableOn (fun y => ‖x - Real.exp r • y‖ ^ ((5 / 2 : ℝ) - 3)) K := fun r hr => by
    have hr1 : r ≤ 5 / 8 := by rcases hr with rfl | rfl <;> linarith
    obtain ⟨i, -⟩ := integrableOn_kernel (q := 5 / 2) (by norm_num) (m r) (fun y => norm_le_of_dil hK2 hr1) hx
    exact integrableOn_dil hK i
  obtain ⟨i1, h1⟩ := b1 ε (Or.inl rfl)
  obtain ⟨i2, h2⟩ := b1 (-ε) (Or.inr rfl)
  have j1 := a1 ε (Or.inl rfl)
  have j2 := a1 (-ε) (Or.inr rfl)
  have hA := (integrableOn_kernel (q := 5 / 2) (by norm_num) (m ε) n1 hx).2
  rw [setIntegral_dil] at hA
  rw [setIntegral_dil, setIntegral_dil, s1, s2]
  rw [s1] at hA
  have hA0 : 0 ≤ ∫ y in K, ‖x - Real.exp ε • y‖ ^ ((5 / 2 : ℝ) - 3) := integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  have hd : (∫ y in K, ‖x - Real.exp ε • y‖ ^ ((5 / 2 : ℝ) - 3)) - ∫ y in K, ‖x - Real.exp (-ε) • y‖ ^ ((5 / 2 : ℝ) - 3) ≤
      6 * ε * (8 * ballInt (3 / 2)) := by
    rw [← integral_sub j1 j2]
    calc _ ≤ ∫ y in K, 6 * ε * (‖x - Real.exp ε • y‖ ^ ((3 / 2 : ℝ) - 3) + ‖x - Real.exp (-ε) • y‖ ^ ((3 / 2 : ℝ) - 3)) := by
          refine setIntegral_mono_on (j1.sub j2) ((i1.add i2).const_mul _) hK fun y hy => ?_
          refine (le_abs_self _).trans ((abs_rpow_sub_le (norm_nonneg _) (norm_nonneg _)).trans ?_)
          refine mul_le_mul_of_nonneg_right ?_ (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))
          refine (abs_norm_sub_norm_le _ _).trans ?_
          rw [show x - Real.exp ε • y - (x - Real.exp (-ε) • y) = (Real.exp (-ε) - Real.exp ε) • y by module, norm_smul,
            Real.norm_eq_abs, abs_of_nonpos (by linarith)]
          have := hK2 y hy
          have h0 := norm_nonneg y
          nlinarith
      _ = 6 * ε * ((∫ y in K, ‖x - Real.exp ε • y‖ ^ ((3 / 2 : ℝ) - 3)) + ∫ y in K, ‖x - Real.exp (-ε) • y‖ ^ ((3 / 2 : ℝ) - 3)) := by
          rw [integral_const_mul, integral_add i1 i2]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  generalize (∫ y in K, ‖x - Real.exp ε • y‖ ^ ((5 / 2 : ℝ) - 3)) = A at *
  generalize (∫ y in K, ‖x - Real.exp (-ε) • y‖ ^ ((5 / 2 : ℝ) - 3)) = B at *
  have t1 : Real.exp ε ^ 2 - Real.exp (-ε) ^ 2 ≤ 9 * ε := by nlinarith
  have t2 : A ≤ ballInt (5 / 2) := (le_mul_of_one_le_left hA0 (by nlinarith)).trans hA
  have t3 : (Real.exp ε ^ 2 - Real.exp (-ε) ^ 2) * A ≤ 9 * ε * ballInt (5 / 2) :=
    (mul_le_mul_of_nonneg_right t1 hA0).trans (mul_le_mul_of_nonneg_left t2 (by linarith))
  have t4 : Real.exp (-ε) ^ 2 * (A - B) ≤ 6 * ε * (8 * ballInt (3 / 2)) := by
    have h0 : 0 ≤ 6 * ε * (8 * ballInt (3 / 2)) := by positivity
    have h9 : Real.exp (-ε) ^ 2 ≤ 1 := by nlinarith
    calc _ ≤ Real.exp (-ε) ^ 2 * (6 * ε * (8 * ballInt (3 / 2))) := mul_le_mul_of_nonneg_left hd (by positivity)
      _ ≤ _ := mul_le_of_le_one_left h0 h9
  nlinarith [mul_nonneg hε J2]

end InverseConstants
