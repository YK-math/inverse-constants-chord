/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.Rest
public import InverseConstants.Functional

@[expose] public section

/-!
# The concave remainder over all lines

The chord integral of exponent `q` differs from a function of the area by the integral of the concave remainder over all lines.
For two bodies near a third body that contains their midpoints up to a factor, the sum of the two remainder integrals exceeds
twice the third one by a multiple of the third one only.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal Pointwise

namespace InverseConstants

variable {q t β : ℝ} {K L M : Set Plane}

/-- The integral of the remainder over all lines. -/
noncomputable def restTot (q : ℝ) (K : Set Plane) : ℝ := ∫ θ in Ioc 0 Real.pi, restInt q K θ

lemma integrableOn_rest (hq : q ∈ Icc (1 : ℝ) 3) (hK : MeasurableSet K) (hR : ∀ x ∈ K, ‖x‖ ≤ 1 / 2) :
    IntegrableOn (fun p : ℝ × ℝ => rest q (chord K p.1 p.2)) (Ioc 0 Real.pi ×ˢ univ) := by
  refine (integrableOn_bound (1 / 2) ((q - 1) * (3 - q) / 3)).mono' (measurable_rest_chord hK hq.1).aestronglyMeasurable
    (ae_of_all _ fun p => ?_)
  rw [Real.norm_of_nonneg (rest_nonneg hq (chord_mem hR _ _))]
  exact rest_chord_le hq hR p

lemma restTot_eq_strip (hq : q ∈ Icc (1 : ℝ) 3) (hK : MeasurableSet K) (hR : ∀ x ∈ K, ‖x‖ ≤ 1 / 2) :
    restTot q K = ∫ p in Ioc 0 Real.pi ×ˢ univ, rest q (chord K p.1 p.2) := by
  have h := integrableOn_rest hq hK hR
  rw [Measure.volume_eq_prod] at h ⊢
  rw [setIntegral_prod _ h]
  simp only [setIntegral_univ]
  rfl

lemma integrableOn_restInt (hq : q ∈ Icc (1 : ℝ) 3) (hK : MeasurableSet K) (hR : ∀ x ∈ K, ‖x‖ ≤ 1 / 2) :
    IntegrableOn (restInt q K) (Ioc 0 Real.pi) := by
  have h := integrableOn_rest hq hK hR
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at h
  exact h.integral_prod_left

lemma restTot_nonneg (hq : q ∈ Icc (1 : ℝ) 3) (hR : ∀ x ∈ K, ‖x‖ ≤ 1 / 2) : 0 ≤ restTot q K :=
  integral_nonneg fun _ => restInt_nonneg hq hR _

lemma restTot_le (hq : q ∈ Icc (1 : ℝ) 3) (hK : MeasurableSet K) (hR : ∀ x ∈ K, ‖x‖ ≤ 1 / 2) :
    restTot q K ≤ Real.pi * ((q - 1) * (3 - q) / 3) := by
  rw [restTot_eq_strip hq hK hR]
  refine (integral_mono (integrableOn_rest hq hK hR) (integrableOn_bound _ _) (rest_chord_le hq hR)).trans (le_of_eq ?_)
  rw [setIntegral_strip _ _ (by norm_num)]; ring

/-- The remainder is a combination of the chord integrals of exponents `3`, `1` and `q`. -/
lemma restTot_eq (hq : q ∈ Icc (1 : ℝ) 3) (hK : IsBody K) (hR : ∀ x ∈ K, ‖x‖ ≤ 1 / 2) :
    restTot q K = q * (q - 1) / 6 * (3 * (volume K).toReal ^ 2) + q * (3 - q) / 2 * (Real.pi * (volume K).toReal) -
      chordInt q K := by
  have m := hK.measurableSet
  have i1 := integrableOn_chord m one_pos (by norm_num) hR
  have i3 := integrableOn_chord m (by norm_num : (0 : ℝ) < 3) (by norm_num) hR
  have iq := integrableOn_chord m (by linarith [hq.1] : 0 < q) (by norm_num) hR
  rw [restTot_eq_strip hq m hR, ← hK.chordInt_three, ← hK.chordInt_one]
  unfold chordInt
  have i4 : IntegrableOn (fun p : ℝ × ℝ => q * (q - 1) / 6 * chord K p.1 p.2 ^ (3 : ℝ) + q * (3 - q) / 2 * chord K p.1 p.2 ^ (1 : ℝ))
    (Ioc 0 Real.pi ×ˢ univ) := (i3.const_mul (q * (q - 1) / 6)).add (i1.const_mul (q * (3 - q) / 2))
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i3.const_mul _) (i1.const_mul _), ← integral_sub i4 iq]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  have e : ((3 : ℕ) : ℝ) = 3 := by norm_num
  simp only [rest, Real.rpow_one, ← Real.rpow_natCast, e]

lemma add_le_of_sqrt {A B m H t β : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hm : 0 ≤ m) (hH : 0 ≤ H) (ht : 1 ≤ t)
    (a1 : A ≤ t ^ 2 * m) (a2 : m ≤ t ^ 2 * A) (b1 : B ≤ t ^ 2 * m) (b2 : m ≤ t ^ 2 * B) (h1 : A * B ≤ H ^ 2)
    (h2 : H ≤ β ^ 2 * m) : A + B ≤ (2 * β ^ 2 + (t - t⁻¹) ^ 2) * m := by
  have t0 : 0 < t := by linarith
  have s1 : ∀ {a b : ℝ}, 0 ≤ b → a ≤ t ^ 2 * b → √a ≤ t * √b := fun {a b} hb h => by
    rw [← Real.sqrt_sq t0.le, ← Real.sqrt_mul (sq_nonneg t)]; exact Real.sqrt_le_sqrt h
  have x1 := s1 hm a1
  have x2 := s1 hA a2
  have y1 := s1 hm b1
  have y2 := s1 hB b2
  have x3 : t⁻¹ * √m ≤ √A := (inv_mul_le_iff₀ t0).2 x2
  have y3 : t⁻¹ * √m ≤ √B := (inv_mul_le_iff₀ t0).2 y2
  have p : √A * √B ≤ H := by rw [← Real.sqrt_mul hA, ← Real.sqrt_sq hH]; exact Real.sqrt_le_sqrt h1
  have d : (√A - √B) ^ 2 ≤ ((t - t⁻¹) * √m) ^ 2 := sq_le_sq' (by linarith) (by linarith)
  rw [mul_pow, Real.sq_sqrt hm] at d
  have e1 := Real.sq_sqrt hA
  have e2 := Real.sq_sqrt hB
  nlinarith

/-- **The sum of two remainder integrals.** -/
lemma restTot_add_le (hq : q ∈ Icc (1 : ℝ) 3) (hK : IsBody K) (hL : IsBody L) (hM : IsBody M) (ht : 1 ≤ t) (hβ : 1 ≤ β)
    (hβt : β ≤ t ^ 2) (hR : ∀ x ∈ t ^ 2 • M, ‖x‖ ≤ 1 / 2) (hKM : K ⊆ t • M) (hMK : M ⊆ t • K) (hLM : L ⊆ t • M)
    (hML : M ⊆ t • L) (h : ∀ x ∈ K, ∀ y ∈ L, (1 / 2 : ℝ) • (x + y) ∈ β • M) :
    restTot q K + restTot q L ≤ (2 * β ^ 2 + (t - t⁻¹) ^ 2) * restTot q M ∧ restTot q K ≤ t ^ 2 * restTot q M ∧
      restTot q M ≤ t ^ 2 * restTot q K := by
  have t0 : 0 < t := by linarith
  have hsub : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → a • M ⊆ b • M := fun {a b} ha hab => by
    rcases eq_or_lt_of_le (ha.trans hab) with hb | hb
    · rw [← hb, le_antisymm (hab.trans hb.ge) ha]
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨(a / b) • x, hM.convex.smul_mem_of_zero_mem (interior_subset hM.zero_mem_interior) hx ⟨by positivity, (div_le_one hb).2 hab⟩, ?_⟩
    simp only [smul_smul]; congr 1; field_simp
  have tt : t ≤ t ^ 2 := by nlinarith
  have up : ∀ {X : Set Plane}, X ⊆ t • M → t • X ⊆ t ^ 2 • M := fun hX => by
    rw [sq, ← smul_smul]; exact smul_set_mono hX
  have hM1 : M ⊆ t ^ 2 • M := by simpa using hsub zero_le_one (ht.trans tt)
  have RM : ∀ x ∈ M, ‖x‖ ≤ 1 / 2 := fun x hx => hR x (hM1 hx)
  have RtM : ∀ x ∈ t • M, ‖x‖ ≤ 1 / 2 := fun x hx => hR x (hsub t0.le tt hx)
  have RβM : ∀ x ∈ β • M, ‖x‖ ≤ 1 / 2 := fun x hx => hR x (hsub (by linarith) hβt hx)
  have mM := hM.measurableSet
  have hβM : IsBody (β • M) := by
    have := hM.exp_smul (Real.log β)
    rwa [Real.exp_log (by linarith)] at this
  have side : ∀ {X : Set Plane}, IsBody X → X ⊆ t • M → M ⊆ t • X → ∀ θ,
      restInt q X θ ≤ t ^ 2 * restInt q M θ ∧ restInt q M θ ≤ t ^ 2 * restInt q X θ := fun {X} hX h1 h2 θ => by
    have RtX : ∀ x ∈ t • X, ‖x‖ ≤ 1 / 2 := fun x hx => hR x (up h1 hx)
    exact ⟨(restInt_mono hq hX.measurableSet (mM.const_smul₀ t) h1 RtM θ).trans (restInt_smul_le hq mM ht RtM θ),
      (restInt_mono hq mM (hX.measurableSet.const_smul₀ t) h2 RtX θ).trans (restInt_smul_le hq hX.measurableSet ht RtX θ)⟩
  have RK : ∀ x ∈ K, ‖x‖ ≤ 1 / 2 := fun x hx => RtM x (hKM hx)
  have RL : ∀ x ∈ L, ‖x‖ ≤ 1 / 2 := fun x hx => RtM x (hLM hx)
  have iK := integrableOn_restInt hq hK.measurableSet RK
  have iL := integrableOn_restInt hq hL.measurableSet RL
  have iM := integrableOn_restInt hq mM RM
  refine ⟨?_, ?_, ?_⟩
  · unfold restTot
    rw [← integral_add iK iL, ← integral_const_mul]
    refine integral_mono (iK.add iL) (iM.const_mul _) fun θ => ?_
    exact add_le_of_sqrt (restInt_nonneg hq RK θ) (restInt_nonneg hq RL θ) (restInt_nonneg hq RM θ)
      (restInt_nonneg hq RβM θ) ht (side hK hKM hMK θ).1 (side hK hKM hMK θ).2 (side hL hLM hML θ).1
      (side hL hLM hML θ).2 (restInt_mul_le hq hK hL hβM h RK RL RβM θ) (restInt_smul_le hq mM hβ RβM θ)
  · unfold restTot; rw [← integral_const_mul]
    exact integral_mono iK (iM.const_mul _) fun θ => (side hK hKM hMK θ).1
  · unfold restTot; rw [← integral_const_mul]
    exact integral_mono iM (iK.const_mul _) fun θ => (side hK hKM hMK θ).2

end InverseConstants
