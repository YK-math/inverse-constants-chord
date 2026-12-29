/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.LowGamma

@[expose] public section

/-!
# The second variation at exponents close to one

For a polygon whose area functional has a small second variation the second variation of the logarithmic chord integral of
exponent `1 + e` is at least `e` times the coefficient of the lower end, up to a small multiple of `e`.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal Pointwise

namespace InverseConstants

variable {ι : Type} {α c y z p q : ι → ℝ} {i j : ι} {u : ι → Dir} {K A : Set Plane} {s k t κ e θ a b m M H : ℝ}

/-- The second difference of the logarithm with weights. -/
lemma log_weight_second {G₀ Gp Gm ρ : ℝ} (h0 : 0 < G₀) (hp : 0 < Gp) (hm : 0 < Gm) (hρ : 0 < ρ) :
    Real.log Gp + Real.log Gm - 2 * Real.log G₀ ≤ (Gp * ρ⁻¹ + Gm * ρ - 2 * G₀) / G₀ := by
  have hρ' := inv_pos.2 hρ
  have h1 := Real.log_le_sub_one_of_pos (div_pos (mul_pos hp hρ') h0)
  have h2 := Real.log_le_sub_one_of_pos (div_pos (mul_pos hm hρ) h0)
  rw [Real.log_div (mul_pos hp hρ').ne' h0.ne', Real.log_mul hp.ne' hρ'.ne', Real.log_inv] at h1
  rw [Real.log_div (mul_pos hm hρ).ne' h0.ne', Real.log_mul hm.ne' hρ.ne'] at h2
  have e1 : (Gp * ρ⁻¹ + Gm * ρ - 2 * G₀) / G₀ = Gp * ρ⁻¹ / G₀ - 1 + (Gm * ρ / G₀ - 1) := by field_simp; ring
  rw [e1]; linarith

/-- The effect of weights close to one. -/
lemma weight_second_le {D₀ Dp Dm ρ r B C : ℝ} (hρ : 0 < ρ) (hr : |Real.log ρ| ≤ r) (hr1 : r ≤ 1) (hB : |Dp - Dm| ≤ B) (hC : Dm ≤ C)
    (hm : 0 ≤ Dm) :
    Dp * ρ⁻¹ + Dm * ρ - 2 * D₀ ≤ (Dp + Dm - 2 * D₀) + 2 * r * B + 2 * r ^ 2 * C := by
  have r0 := (abs_nonneg _).trans hr
  have e1 : Real.exp (Real.log ρ) = ρ := Real.exp_log hρ
  have e2 : Real.exp (-Real.log ρ) = ρ⁻¹ := by rw [Real.exp_neg, e1]
  have k1 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (hr.trans hr1))).2
  have k2 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := -Real.log ρ) (by rw [abs_neg]; exact hr.trans hr1))).2
  have k3 := abs_exp_sub_one_le (t := -Real.log ρ) (by rw [abs_neg]; exact hr.trans hr1)
  rw [e1] at k1
  rw [e2] at k2 k3
  rw [abs_neg] at k3
  have k4 : Real.log ρ ^ 2 ≤ r ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hr 2
  have k5 : ρ⁻¹ + ρ - 2 ≤ 2 * r ^ 2 := by rw [neg_sq] at k2; linarith
  have k6 : (ρ⁻¹ - 1) * (Dp - Dm) ≤ 2 * r * B :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul (k3.trans (by linarith)) hB (abs_nonneg _) (by linarith))
  have k7 : (ρ⁻¹ + ρ - 2) * Dm ≤ 2 * r ^ 2 * C :=
    (mul_le_mul_of_nonneg_right k5 hm).trans (mul_le_mul_of_nonneg_left hC (by positivity))
  calc _ = (Dp + Dm - 2 * D₀) + (ρ⁻¹ - 1) * (Dp - Dm) + (ρ⁻¹ + ρ - 2) * Dm := by ring
    _ ≤ _ := by linarith

/-- The mean of the cut kernel. -/
noncomputable def lowT (θ m : ℝ) : ℝ := θ ^ (1 / 4 : ℝ) * m ^ (-(5 / 2) : ℝ) * ballInt (3 / 2)

/-- The constant of the errors of the order of the distance to the square. -/
noncomputable def lowB (θ m M : ℝ) : ℝ :=
  lowCmp θ m M + 320 * (kerConst (2 / θ ^ 2) m M * (8 * (ballInt (5 / 2) * ballVol) + 5 * (ballVol * (layerConst + 9 * ballInt (5 / 2))))) +
    12800 * (kerConst (2 / θ ^ 2) m M * ballInt (5 / 2) * ballVol)

lemma lowB_nonneg (hθ : 0 < θ) (F : Frm a b 1 m M) : 0 ≤ lowB θ m M := by
  have := lowCmp_nonneg hθ F
  have := kerConst_nonneg (k := 2 / θ ^ 2) (by positivity) F
  have := ballInt_nonneg (5 / 2)
  have := ballVol_nonneg
  have := layerConst_nonneg
  unfold lowB; positivity

/-- **The second difference of the logarithm of the energy.** -/
theorem Near.log_gEn_second [Fintype ι] (N : Near p q y s) (hs : 64 * s ≤ 5) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (he : 0 < e) (he1 : e ≤ 1)
    (F : Frm a b 1 m M) (hθm : θ ≤ m ^ 2) (hκ : 0 ≤ κ) (hκ1 : 16 * κ ≤ 1) (hθκ : θ ≤ m ^ 2 * κ ^ 2) (hab : 1 + b ^ 2 ≤ a ^ 2) (hH : a ≤ H)
    (ht0 : 0 < t) (hts : t ≤ s)
    (fp : gEn e a b (pcell p q fun k => Real.exp (t * y k)) ≠ ∞) (fm : gEn e a b (pcell p q fun k => Real.exp (-t * y k)) ≠ ∞)
    (f0 : gEn e a b (pcell p q fun _ => 1) ≠ ∞)
    (pp : 0 < (gEn e a b (pcell p q fun k => Real.exp (t * y k))).toReal) (pm : 0 < (gEn e a b (pcell p q fun k => Real.exp (-t * y k))).toReal)
    (p0 : 0 < (gEn e a b (pcell p q fun _ => 1)).toReal)
    (hcov : ∀ v, ‖v‖ ≤ κ → covR (pcell p q fun k => Real.exp (t * y k)) v * covR (pcell p q fun k => Real.exp (-t * y k)) v ≤
      covR (pcell p q fun _ => 1) v ^ 2) :
    Real.log (gEn e a b (pcell p q fun k => Real.exp (t * y k))).toReal + Real.log (gEn e a b (pcell p q fun k => Real.exp (-t * y k))).toReal -
      2 * Real.log (gEn e a b (pcell p q fun _ => 1)).toReal ≤
      t ^ 2 * (8 * Real.pi / a * (-(2 * dMinus H) + 4 * e + 6 * t + 4 * (a + |b| + 1) * e) + (8 + 2 ^ 20) * lowT θ m + lowB θ m M * s) /
        (gEn e a b (pcell p q fun _ => 1)).toReal := by
  have hat : |t| = t := abs_of_pos ht0
  have hatn : |-t| = t := by rw [abs_neg, hat]
  have hsp := N.pos
  have t2 := sq_nonneg t
  have t12 : |t| ≤ 1 / 2 := by rw [hat]; linarith
  have t12' : |-t| ≤ 1 / 2 := by rw [hatn]; linarith
  have K := ker_lowKer hθ hθ1 he he1 F
  have hC := kerConst_nonneg (k := 2 / θ ^ 2) (by positivity) F
  have Bp := N.isBody_cell t12
  have Bm := N.isBody_cell t12'
  have B0 : IsBody (pcell p q fun _ => (1 : ℝ)) := by simpa using N.isBody_cell (t := 0) (by norm_num)
  have kb : ∀ v, |lowKer e θ a b v| ≤ kerConst (2 / θ ^ 2) m M * ‖v‖ ^ ((5 / 2 : ℝ) - 3) := fun v => by
    rw [abs_of_nonneg (K.nonneg v)]; exact K.le v
  have dn := fun A => dbl_nonneg (g := lowKer e θ a b) K.nonneg A
  have main := N.dbl_low_second hs hθ hθ1 he he1 F hθm hab hH ht0.le hts
  have g1 := N.abs_dbl_sub_le hs K hC (t := t) (by rwa [hat])
  have g2 := N.abs_dbl_sub_le hs K hC (t := -t) (by rwa [hatn])
  have g3 := (le_abs_self _).trans (abs_dbl_le Bm.measurableSet (norm_le_four N t12') K.meas hC kb)
  obtain ⟨w1, w1'⟩ := N.volume_ratio hs (t := t) (by rwa [hat])
  obtain ⟨w2, w2'⟩ := N.volume_ratio hs (t := -t) (by rwa [hatn])
  have v1 := (N.volume_zero hs).1
  have sp := gEn_split hθ hθ1 he he1 F Bp.measurableSet (norm_le_four N t12)
  have sm := gEn_split hθ hθ1 he he1 F Bm.measurableSet (norm_le_four N t12')
  have s0 := gEn_split hθ hθ1 he he1 F B0.measurableSet (fun x hx => (norm_le_of_unitSq (N.cell_subset hx)).trans (by norm_num))
  have tl := lintegral_cov_mean_le (t := t) (T := lowT θ m) Bp Bm B0 (N.ball_subset t12) (N.ball_subset t12')
    (N.cell_subset_smul ht0.le hat.le) (by simpa using N.cell_subset_smul ht0.le hatn.le) ht0.le (by linarith)
    (N.volume_cell_le t12) (N.volume_cell_le t12') (measurable_lowRes hθ hθ1 he he1 F) (lowRes_nonneg e θ a b)
    (fun d hd => by
      have := norm_le_of_lowRes_ne he1 F hθκ hκ hd
      exact ⟨by linarith, hcov d this⟩)
    (lintegral_norm_lowRes_le hθ hθ1 he he1 F (hθm.trans (le_mul_of_one_le_right (sq_nonneg m) (by norm_num))))
  have hρ := areaRho_pos Bp Bm
  have lρ : |Real.log (areaRho (pcell p q fun k => Real.exp (t * y k)) (pcell p q fun k => Real.exp (-t * y k)))| ≤ 80 * s * t := by
    have V0 : volume.real (pcell p q fun _ => (1 : ℝ)) ≠ 0 := by linarith
    rw [Real.log_div w1.ne' V0, hat] at w1'
    rw [Real.log_div w2.ne' V0, hatn] at w2'
    have e1 : Real.log (areaRho (pcell p q fun k => Real.exp (t * y k)) (pcell p q fun k => Real.exp (-t * y k))) =
        (Real.log (volume.real (pcell p q fun k => Real.exp (t * y k))) - Real.log (volume.real (pcell p q fun k => Real.exp (-t * y k)))) / 2 := by
      rw [areaRho, Real.log_sqrt (by positivity), ← Real.log_div w1.ne' w2.ne']; rfl
    rw [e1, abs_le]
    have := abs_le.1 w1'
    have := abs_le.1 w2'
    constructor <;> linarith
  set ρ := areaRho (pcell p q fun k => Real.exp (t * y k)) (pcell p q fun k => Real.exp (-t * y k)) with hρdef
  have hρ' := inv_pos.2 hρ
  set Pp := pcell p q fun k => Real.exp (t * y k)
  set Pm := pcell p q fun k => Real.exp (-t * y k)
  set P0 := pcell p q fun _ => (1 : ℝ)
  change ENNReal.ofReal ρ⁻¹ * gTail e θ a b Pp + ENNReal.ofReal ρ * gTail e θ a b Pm ≤ 2 * gTail e θ a b P0 + _ at tl
  have tfin : ∀ {A : Set Plane}, gEn e a b A ≠ ∞ → gEn e a b A = ENNReal.ofReal (dbl (lowKer e θ a b) A) + gTail e θ a b A →
      gTail e θ a b A ≠ ∞ ∧ (gEn e a b A).toReal = dbl (lowKer e θ a b) A + (gTail e θ a b A).toReal := fun {A} h1 h2 => by
    have h3 : gTail e θ a b A ≠ ∞ := fun h => h1 (by rw [h2, h]; simp)
    exact ⟨h3, by rw [h2, ENNReal.toReal_add ENNReal.ofReal_ne_top h3, ENNReal.toReal_ofReal (dn A)]⟩
  obtain ⟨rp, ep⟩ := tfin fp sp
  obtain ⟨rm, em⟩ := tfin fm sm
  obtain ⟨r0, e0⟩ := tfin f0 s0
  have T0 : 0 ≤ lowT θ m := by
    have := F.hm
    have := ballInt_nonneg (3 / 2)
    unfold lowT; positivity
  have tl' := ENNReal.toReal_mono (by finiteness) tl
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hρ'.le, ENNReal.toReal_ofReal hρ.le, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofNat] at tl'
  refine (log_weight_second p0 pp pm hρ).trans (div_le_div_of_nonneg_right ?_ p0.le)
  rw [ep, em, e0]
  set C₂ := kerConst (2 / θ ^ 2) m M * (8 * (ballInt (5 / 2) * ballVol) + 5 * (ballVol * (layerConst + 9 * ballInt (5 / 2)))) with hC₂
  set C₁ := kerConst (2 / θ ^ 2) m M * ballInt (5 / 2) * ballVol with hC₁
  have C0 : 0 ≤ C₁ := (dn _).trans g3
  rw [hat] at g1
  rw [hatn] at g2
  have g4 : |dbl (lowKer e θ a b) Pp - dbl (lowKer e θ a b) Pm| ≤ 2 * C₂ * t := by
    have := abs_le.1 g1
    have := abs_le.1 g2
    rw [abs_le]; constructor <;> linarith
  have w := weight_second_le (D₀ := dbl (lowKer e θ a b) P0) hρ lρ (by nlinarith) g4 g3 (dn Pm)
  have eB : lowB θ m M * s * t ^ 2 = lowCmp θ m M * s * t ^ 2 + 320 * C₂ * s * t ^ 2 + 12800 * C₁ * s * t ^ 2 := by rw [lowB]; ring
  have s2 : 12800 * C₁ * (s * s) * t ^ 2 ≤ 12800 * C₁ * (1 * s) * t ^ 2 := by gcongr; linarith
  have eT : lowT θ m = θ ^ (1 / 4 : ℝ) * m ^ (-(5 / 2) : ℝ) * ballInt (3 / 2) := rfl
  rw [← eT] at main
  linear_combination w + main + tl' + s2 - eB

end InverseConstants
