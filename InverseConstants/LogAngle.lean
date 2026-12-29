/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.LogSquare

@[expose] public section

/-!
# The distribution of the logarithmic ratio of two linear forms

For a uniformly distributed direction the logarithmic ratio of two forms is more concentrated near the origin for a
parallelogram than for the rectangle with a larger ratio of the sides.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace InverseConstants

lemma arctan_sub_le {y₁ y₂ Y₁ Y₂ : ℝ} (hy : y₁ < y₂) (hY : Y₁ < Y₂) (h : (1 + y₁ * y₂) * (Y₂ - Y₁) ≤ (1 + Y₁ * Y₂) * (y₂ - y₁)) :
    Real.arctan Y₂ - Real.arctan Y₁ ≤ Real.arctan y₂ - Real.arctan y₁ := by
  by_contra hc
  have h1 := Real.arctan_strictMono hy
  have h2 := Real.arctan_strictMono hY
  have a1 := Real.arctan_lt_pi_div_two Y₂
  have a2 := Real.neg_pi_div_two_lt_arctan Y₁
  have neg : Real.sin ((Real.arctan y₂ - Real.arctan y₁) - (Real.arctan Y₂ - Real.arctan Y₁)) < 0 :=
    Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
  have p : ∀ y : ℝ, 0 < √(1 + y ^ 2) := fun y => Real.sqrt_pos.2 (by positivity)
  have p1 := p y₁
  have p2 := p y₂
  have p3 := p Y₁
  have p4 := p Y₂
  have e : Real.sin ((Real.arctan y₂ - Real.arctan y₁) - (Real.arctan Y₂ - Real.arctan Y₁)) =
      ((1 + Y₁ * Y₂) * (y₂ - y₁) - (1 + y₁ * y₂) * (Y₂ - Y₁)) / (√(1 + y₁ ^ 2) * √(1 + y₂ ^ 2) * √(1 + Y₁ ^ 2) * √(1 + Y₂ ^ 2)) := by
    simp only [Real.sin_sub, Real.cos_sub, Real.sin_arctan, Real.cos_arctan]
    field_simp
  rw [e] at neg
  exact absurd neg (not_lt.2 (div_nonneg (by linarith) (by positivity)))

lemma arctan_add_shift {X k : ℝ} (hX : 0 < X) :
    Real.arctan (X - k) + Real.arctan (X + k) = Real.pi / 2 + Real.arctan ((X ^ 2 - (1 + k ^ 2)) / (2 * X)) := by
  have h1 : 0 < Real.arctan (X - k) + Real.arctan (X + k) := by
    have := Real.arctan_strictMono (show -(X - k) < X + k by linarith)
    rw [Real.arctan_neg] at this; linarith
  have h2 := Real.arctan_lt_pi_div_two (X - k)
  have h3 := Real.arctan_lt_pi_div_two (X + k)
  have p : ∀ y : ℝ, 0 < √(1 + y ^ 2) := fun y => Real.sqrt_pos.2 (by positivity)
  have p1 := p (X - k)
  have p2 := p (X + k)
  have e : Real.tan (Real.arctan (X - k) + Real.arctan (X + k) - Real.pi / 2) = (X ^ 2 - (1 + k ^ 2)) / (2 * X) := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_sub_pi_div_two, Real.cos_sub_pi_div_two, Real.sin_add, Real.cos_add]
    simp only [Real.sin_arctan, Real.cos_arctan]
    set a := √(1 + (X - k) ^ 2)
    set b := √(1 + (X + k) ^ 2)
    rw [show -(1 / a * (1 / b) - (X - k) / a * ((X + k) / b)) = (X ^ 2 - (1 + k ^ 2)) / (a * b) by field_simp; ring,
      show (X - k) / a * (1 / b) + 1 / a * ((X + k) / b) = 2 * X / (a * b) by field_simp; ring,
      div_div_div_cancel_right₀ (mul_pos p1 p2).ne']
  rw [← e, Real.arctan_tan (by linarith) (by linarith)]
  ring

/-- The measure of the directions with logarithmic ratio at most `c`. -/
noncomputable def angMeas (p k c : ℝ) : ℝ := (Real.arctan (p * Real.exp c - k) - Real.arctan (p * Real.exp (-c) - k)) +
  (Real.arctan (p * Real.exp c + k) - Real.arctan (p * Real.exp (-c) + k))

/-- **The comparison of the distributions.** -/
theorem angMeas_le {p k c H : ℝ} (hp : 0 < p) (hpk : 1 + k ^ 2 ≤ p ^ 2) (hH : p ≤ H) (hc : 0 ≤ c) : angMeas H 0 c ≤ angMeas p k c := by
  rcases hc.eq_or_lt with rfl | hc
  · simp [angMeas]
  have hH0 := hp.trans_le hH
  set E := Real.exp c with hE
  have hE1 : 1 < E := Real.one_lt_exp_iff.2 hc
  have hE0 : 0 < E := by linarith
  have hEi : Real.exp (-c) = E⁻¹ := Real.exp_neg c
  have e : ∀ p k : ℝ, 0 < p → angMeas p k c = Real.arctan (((p * E) ^ 2 - (1 + k ^ 2)) / (2 * (p * E))) -
      Real.arctan (((p * E⁻¹) ^ 2 - (1 + k ^ 2)) / (2 * (p * E⁻¹))) := fun p k hp => by
    have h1 := arctan_add_shift (X := p * E) (k := k) (by positivity)
    have h2 := arctan_add_shift (X := p * E⁻¹) (k := k) (by positivity)
    unfold angMeas
    rw [hEi, ← hE]; linarith
  rw [e H 0 hH0, e p k hp]
  set α := 1 + k ^ 2 with hα
  have hα1 : 1 ≤ α := by rw [hα]; nlinarith [sq_nonneg k]
  have hp1 : 1 ≤ p := by nlinarith
  have hEinv : E⁻¹ < E := (inv_lt_one_of_one_lt₀ hE1).trans hE1
  have d : ∀ p α : ℝ, 0 < p → ((p * E) ^ 2 - α) / (2 * (p * E)) - ((p * E⁻¹) ^ 2 - α) / (2 * (p * E⁻¹)) = (p + α / p) * ((E - E⁻¹) / 2) :=
    fun p α hp => by field_simp; ring
  have m : ∀ p α : ℝ, 0 < p → 1 + ((p * E⁻¹) ^ 2 - α) / (2 * (p * E⁻¹)) * (((p * E) ^ 2 - α) / (2 * (p * E))) =
      ((p + α / p) ^ 2 - 4 * (α - 1) - 4 * α * ((E - E⁻¹) / 2) ^ 2) / 4 := fun p α hp => by field_simp; ring
  have hσ : 0 < (E - E⁻¹) / 2 := by linarith
  refine arctan_sub_le ?_ ?_ ?_
  · have := d p α hp
    have : 0 < (p + α / p) * ((E - E⁻¹) / 2) := by positivity
    linarith
  · have := d H (1 + 0 ^ 2) hH0
    have : 0 < (H + (1 + 0 ^ 2) / H) * ((E - E⁻¹) / 2) := by positivity
    linarith
  · rw [d p α hp, d H _ hH0, m p α hp, m H _ hH0]
    set σ := (E - E⁻¹) / 2
    set q := p + α / p with hq
    set Q := H + (1 + 0 ^ 2) / H with hQ
    set q₁ := p + 1 / p with hq₁
    have k1 : q₁ ≤ q := by rw [hq, hq₁]; gcongr
    have k2 : q₁ ≤ Q := by
      rw [hQ, hq₁, ← sub_nonneg, show H + (1 + 0 ^ 2) / H - (p + 1 / p) = (H - p) * (H * p - 1) / (H * p) by field_simp; ring]
      exact div_nonneg (mul_nonneg (by linarith) (by nlinarith)) (by positivity)
    have k0 : 0 < q₁ := by positivity
    have k3 : q ≤ α * q₁ := by
      rw [hq, hq₁, mul_add, mul_one_div]; nlinarith
    have k4 : q ^ 2 - 4 * (α - 1) ≤ q₁ ^ 2 := by
      have i1 : q ^ 2 - 4 * α = (p - α / p) ^ 2 := by rw [hq]; field_simp; ring
      have i2 : q₁ ^ 2 - 4 = (p - 1 / p) ^ 2 := by rw [hq₁]; field_simp; ring
      have i3 : 0 ≤ p - α / p := by rw [sub_nonneg, div_le_iff₀ hp]; nlinarith
      have i4 : p - α / p ≤ p - 1 / p := by gcongr
      nlinarith [pow_le_pow_left₀ i3 i4 2]
    have hQ0 : 0 < Q := by linarith
    have r1 : (q ^ 2 - 4 * (α - 1)) * Q ≤ Q ^ 2 * q := by
      calc _ ≤ q₁ ^ 2 * Q := mul_le_mul_of_nonneg_right k4 hQ0.le
        _ ≤ (Q * q) * Q := mul_le_mul_of_nonneg_right (by rw [sq]; exact mul_le_mul k2 k1 k0.le hQ0.le) hQ0.le
        _ = _ := by ring
    have r2 : σ ^ 2 * q ≤ α * σ ^ 2 * Q := by
      have : q ≤ α * Q := k3.trans (mul_le_mul_of_nonneg_left k2 (by linarith))
      nlinarith [sq_nonneg σ]
    have r3 : (q ^ 2 - 4 * (α - 1) - 4 * α * σ ^ 2) * Q ≤ (Q ^ 2 - 4 * σ ^ 2) * q := by linarith
    have := mul_le_mul_of_nonneg_right r3 (show 0 ≤ σ / 4 by positivity)
    convert this using 1 <;> ring

/-- The logarithmic ratio in the direction `ω`. -/
noncomputable def logRatio (p k ω : ℝ) : ℝ := Real.log (p / |Real.tan ω + k|)

lemma measurable_logRatio (p k : ℝ) : Measurable (logRatio p k) := by
  have : Measurable Real.tan := by
    have e : Real.tan = fun x => Real.sin x / Real.cos x := funext Real.tan_eq_sin_div_cos
    rw [e]; exact Real.measurable_sin.div Real.measurable_cos
  unfold logRatio; fun_prop

lemma abs_log_div_le_iff {p x c : ℝ} (hp : 0 < p) (hx : 0 < x) : |Real.log (p / x)| ≤ c ↔ p * Real.exp (-c) ≤ x ∧ x ≤ p * Real.exp c := by
  rw [Real.log_div hp.ne' hx.ne', abs_le, ← Real.log_le_log_iff (by positivity) hx, ← Real.log_le_log_iff hx (by positivity),
    Real.log_mul hp.ne' (Real.exp_pos _).ne', Real.log_mul hp.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
  constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith

/-- The uniform measure of the directions. -/
noncomputable def dirMeas : Measure ℝ := volume.restrict (Ioo (-(Real.pi / 2)) (Real.pi / 2))

lemma volume_Icc_arctan {a b : ℝ} (_h : a ≤ b) :
    volume (Icc (Real.arctan a) (Real.arctan b)) = ENNReal.ofReal (Real.arctan b - Real.arctan a) := Real.volume_Icc

lemma mem_Icc_arctan {a b ω : ℝ} (hω : ω ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    ω ∈ Icc (Real.arctan a) (Real.arctan b) ↔ a ≤ Real.tan ω ∧ Real.tan ω ≤ b := by
  have e : Real.arctan (Real.tan ω) = ω := Real.arctan_tan hω.1 hω.2
  rw [mem_Icc]
  conv_lhs => rw [← e]
  rw [Real.arctan_strictMono.le_iff_le, Real.arctan_strictMono.le_iff_le]

lemma le_dirMeas {p k c : ℝ} (hp : 0 < p) (hc : 0 ≤ c) :
    ENNReal.ofReal (angMeas p k c) ≤ dirMeas {ω | |logRatio p k ω| ≤ c} := by
  have hE : Real.exp (-c) ≤ Real.exp c := Real.exp_le_exp.2 (by linarith)
  have h0 : 0 < p * Real.exp (-c) := by positivity
  have h1 : p * Real.exp (-c) ≤ p * Real.exp c := by gcongr
  have m : MeasurableSet {ω | |logRatio p k ω| ≤ c} := measurableSet_le (measurable_logRatio p k).abs measurable_const
  rw [dirMeas, Measure.restrict_apply m]
  have hd : Disjoint (Icc (Real.arctan (p * Real.exp (-c) - k)) (Real.arctan (p * Real.exp c - k)))
      (Icc (Real.arctan (-(p * Real.exp c + k))) (Real.arctan (-(p * Real.exp (-c) + k)))) := by
    rw [disjoint_left]
    intro ω a b
    have : p * Real.exp (-c) - k ≤ -(p * Real.exp (-c) + k) := Real.arctan_strictMono.le_iff_le.1 (a.1.trans b.2)
    linarith
  have sub : Icc (Real.arctan (p * Real.exp (-c) - k)) (Real.arctan (p * Real.exp c - k)) ∪
      Icc (Real.arctan (-(p * Real.exp c + k))) (Real.arctan (-(p * Real.exp (-c) + k))) ⊆
      {ω | |logRatio p k ω| ≤ c} ∩ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    rintro ω (h | h)
    · have hω : ω ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨(Real.neg_pi_div_two_lt_arctan _).trans_le h.1, h.2.trans_lt (Real.arctan_lt_pi_div_two _)⟩
      obtain ⟨a, b⟩ := (mem_Icc_arctan hω).1 h
      have hx : 0 < Real.tan ω + k := by linarith
      refine ⟨?_, hω⟩
      change |Real.log _| ≤ c
      rw [abs_of_pos hx, abs_log_div_le_iff hp hx]; constructor <;> linarith
    · have hω : ω ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨(Real.neg_pi_div_two_lt_arctan _).trans_le h.1, h.2.trans_lt (Real.arctan_lt_pi_div_two _)⟩
      obtain ⟨a, b⟩ := (mem_Icc_arctan hω).1 h
      have hx : Real.tan ω + k < 0 := by linarith
      refine ⟨?_, hω⟩
      change |Real.log _| ≤ c
      rw [abs_of_neg hx, abs_log_div_le_iff hp (by linarith)]; constructor <;> linarith
  refine le_trans (le_of_eq ?_) (measure_mono sub)
  rw [measure_union hd measurableSet_Icc, volume_Icc_arctan (by linarith), volume_Icc_arctan (by linarith), Real.arctan_neg,
    Real.arctan_neg, ← ENNReal.ofReal_add, angMeas]
  · congr 1; ring
  · exact sub_nonneg.2 (Real.arctan_strictMono.monotone (by linarith))
  · have := Real.arctan_strictMono.monotone (show p * Real.exp (-c) + k ≤ p * Real.exp c + k by linarith)
    linarith

lemma dirMeas_le {H c : ℝ} (hH : 0 < H) (hc : 0 ≤ c) :
    dirMeas {ω | |logRatio H 0 ω| ≤ c} ≤ ENNReal.ofReal (angMeas H 0 c) := by
  have hE : Real.exp (-c) ≤ Real.exp c := Real.exp_le_exp.2 (by linarith)
  have h1 : H * Real.exp (-c) ≤ H * Real.exp c := by gcongr
  have m : MeasurableSet {ω | |logRatio H 0 ω| ≤ c} := measurableSet_le (measurable_logRatio H 0).abs measurable_const
  rw [dirMeas, Measure.restrict_apply m]
  have sub : {ω | |logRatio H 0 ω| ≤ c} ∩ Ioo (-(Real.pi / 2)) (Real.pi / 2) ⊆ ({0} : Set ℝ) ∪
      (Icc (Real.arctan (H * Real.exp (-c))) (Real.arctan (H * Real.exp c)) ∪
      Icc (Real.arctan (-(H * Real.exp c))) (Real.arctan (-(H * Real.exp (-c))))) := by
    rintro ω ⟨h, hω⟩
    change |Real.log _| ≤ c at h
    rw [add_zero] at h
    rcases lt_trichotomy (Real.tan ω) 0 with ht | ht | ht
    · rw [abs_of_neg ht, abs_log_div_le_iff hH (by linarith)] at h
      exact Or.inr (Or.inr ((mem_Icc_arctan hω).2 ⟨by linarith [h.2], by linarith [h.1]⟩))
    · refine Or.inl ?_
      have := Real.arctan_tan hω.1 hω.2
      rw [ht, Real.arctan_zero] at this
      exact this.symm
    · rw [abs_of_pos ht, abs_log_div_le_iff hH ht] at h
      exact Or.inr (Or.inl ((mem_Icc_arctan hω).2 h))
  refine (measure_mono sub).trans ((measure_union_le _ _).trans ?_)
  rw [Real.volume_singleton, zero_add]
  refine (measure_union_le _ _).trans (le_of_eq ?_)
  rw [volume_Icc_arctan h1, volume_Icc_arctan (by linarith), Real.arctan_neg, Real.arctan_neg, ← ENNReal.ofReal_add, angMeas]
  · simp only [sub_zero, add_zero]; congr 1; ring
  · exact sub_nonneg.2 (Real.arctan_strictMono.monotone h1)
  · have := Real.arctan_strictMono.monotone h1
    linarith

/-- **The comparison of the averages.** -/
theorem lintegral_logRatio_le {Ψ : ℝ → ℝ} (hc : Continuous Ψ) (he : ∀ v, Ψ (-v) = Ψ v) (ha : AntitoneOn Ψ (Ici 0)) (h0 : ∀ v, 0 ≤ Ψ v)
    {p k H : ℝ} (hp : 0 < p) (hpk : 1 + k ^ 2 ≤ p ^ 2) (hH : p ≤ H) :
    ∫⁻ ω, ENNReal.ofReal (Ψ (logRatio H 0 ω)) ∂dirMeas ≤ ∫⁻ ω, ENNReal.ofReal (Ψ (logRatio p k ω)) ∂dirMeas := by
  have ab : ∀ v, Ψ |v| = Ψ v := fun v => by rcases abs_choice v with h | h <;> rw [h]; exact he v
  have am : ∀ {u v : ℝ}, |u| ≤ |v| → Ψ v ≤ Ψ u := fun {u v} h => by
    rw [← ab u, ← ab v]; exact ha (abs_nonneg u) (abs_nonneg v) h
  rw [lintegral_eq_lintegral_meas_le _ (ae_of_all _ fun ω => h0 _) (hc.measurable.comp (measurable_logRatio H 0)).aemeasurable,
    lintegral_eq_lintegral_meas_le _ (ae_of_all _ fun ω => h0 _) (hc.measurable.comp (measurable_logRatio p k)).aemeasurable]
  refine lintegral_mono fun m => ?_
  set T : Set ℝ := {v | 0 ≤ v ∧ m ≤ Ψ v} with hT
  by_cases hne : T.Nonempty
  · by_cases hb : BddAbove T
    · have cl : IsClosed T := (isClosed_le continuous_const continuous_id).inter (isClosed_le continuous_const hc)
      have hc' := cl.csSup_mem hne hb
      set c := sSup T
      have key : ∀ v, m ≤ Ψ v ↔ |v| ≤ c := fun v =>
        ⟨fun h => le_csSup hb ⟨abs_nonneg v, by rwa [ab]⟩, fun h => hc'.2.trans (am (h.trans (le_abs_self c)))⟩
      simp only [key]
      exact (dirMeas_le (hp.trans_le hH) hc'.1).trans ((ENNReal.ofReal_le_ofReal (angMeas_le hp hpk hH hc'.1)).trans (le_dirMeas hp hc'.1))
    · have key : ∀ v, m ≤ Ψ v := fun v => by
        rw [bddAbove_def] at hb
        push Not at hb
        obtain ⟨w, hw, hvw⟩ := hb |v|
        exact hw.2.trans (am (hvw.le.trans (le_abs_self w)))
      simp only [key]; exact le_rfl
  · have key : ∀ v, ¬ m ≤ Ψ v := fun v h => hne ⟨|v|, abs_nonneg v, by rwa [ab]⟩
    simp only [key]; exact le_rfl

end InverseConstants
