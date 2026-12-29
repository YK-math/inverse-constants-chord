/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.EnergySecond
public import InverseConstants.RectValue

@[expose] public section

/-!
# The second difference of the logarithm of the energy
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace InverseConstants

variable {t β s C : ℝ} {ι : Type} [Fintype ι] {p q y : ι → ℝ} {f : Plane → ℝ}

/-- The second difference of `log (d * V ^ 2 + β * F)` after the removal of the volume. -/
lemma log_energy_second {d D V₀ Vp Vm F₀ Fp Fm rp rm Y C₁ C₂ C₃ C₄ : ℝ} (hd : D⁻¹ ≤ d) (hd1 : d ≤ 1) (hD : 0 < D) (hβ : 0 < β) (hs : 0 < s)
    (hs1 : s ≤ 1) (ht : 0 ≤ t) (hr : 160 * s * t ≤ 1) (hV : 1 ≤ V₀) (hV4 : V₀ ≤ 4) (hVp : 0 < Vp) (hVm : 0 < Vm) (hF : 0 ≤ F₀) (hF1 : F₀ ≤ C₁)
    (hFp0 : 0 ≤ Fp) (hFm0 : 0 ≤ Fm) (hFp : |Fp - F₀| ≤ C₂ * t) (hFm : |Fm - F₀| ≤ C₂ * t)
    (hrp : rp = 2 * Real.log (Vp / V₀)) (hrm : rm = 2 * Real.log (Vm / V₀)) (hrp1 : |rp| ≤ 160 * s * t) (hrm1 : |rm| ≤ 160 * s * t)
    (hY : 0 ≤ Y) (hY4 : Y ≤ C₄) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (h : Fp + Fm - 2 * F₀ ≤ -(Y * t ^ 2) + C₃ * (s + β) * t ^ 2) :
    (Real.log (d * Vp ^ 2 + β * Fp) - 2 * Real.log Vp) + (Real.log (d * Vm ^ 2 + β * Fm) - 2 * Real.log Vm) -
      2 * (Real.log (d * V₀ ^ 2 + β * F₀) - 2 * Real.log V₀) ≤
      β * ((-(Y / 16) + (D * (C₃ + 51200 * C₁ + 640 * C₂) + C₄ * C₁ / 256) * (s + β)) * t ^ 2 + D * C₁ * |rp + rm|) := by
  have hd0 : 0 < d := (inv_pos.2 hD).trans_le hd
  have hV0 : 0 < V₀ := by linarith
  have hC₁ : 0 ≤ C₁ := hF.trans hF1
  have t2 := sq_nonneg t
  have ev : ∀ W r : ℝ, 0 < W → r = 2 * Real.log (W / V₀) → W ^ 2 = V₀ ^ 2 * Real.exp r := fun W r hW hr => by
    rw [hr, two_mul, Real.exp_add, Real.exp_log (by positivity)]; field_simp
  have lg : ∀ W F r : ℝ, 0 < W → 0 ≤ F → r = 2 * Real.log (W / V₀) →
      Real.log (d * W ^ 2 + β * F) - 2 * Real.log W - (Real.log (d * V₀ ^ 2 + β * F₀) - 2 * Real.log V₀) ≤
        β * (F * Real.exp (-r) - F₀) / (d * V₀ ^ 2 + β * F₀) := fun W F r hW hF' hr => by
    have g0 : 0 < d * V₀ ^ 2 + β * F₀ := by positivity
    have g1 : 0 < d * W ^ 2 + β * F := by positivity
    have e1 : Real.log (d * W ^ 2 + β * F) - 2 * Real.log W - (Real.log (d * V₀ ^ 2 + β * F₀) - 2 * Real.log V₀) =
        Real.log ((d * V₀ ^ 2 + β * (F * Real.exp (-r))) / (d * V₀ ^ 2 + β * F₀)) := by
      have e2 : d * V₀ ^ 2 + β * (F * Real.exp (-r)) = (d * W ^ 2 + β * F) * Real.exp (-r) := by
        rw [add_mul, ev W r hW hr, mul_assoc d, mul_assoc (V₀ ^ 2), ← Real.exp_add, add_neg_cancel, Real.exp_zero]; ring
      rw [e2, Real.log_div (by positivity) g0.ne', Real.log_mul g1.ne' (Real.exp_pos _).ne', Real.log_exp, hr, Real.log_div hW.ne' hV0.ne']
      ring
    rw [e1]
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
    field_simp; ring
  have a1 := lg Vp Fp rp hVp hFp0 hrp
  have a2 := lg Vm Fm rm hVm hFm0 hrm
  set g := d * V₀ ^ 2 + β * F₀ with hg
  have g0 : 0 < g := by positivity
  have g1 : D⁻¹ ≤ g := by
    have : d ≤ d * V₀ ^ 2 := le_mul_of_one_le_right hd0.le (one_le_pow₀ hV)
    have : 0 ≤ β * F₀ := by positivity
    linarith
  have g2 : g ≤ 16 + β * C₁ := by
    have h1 : V₀ ^ 2 ≤ 16 := by nlinarith
    have h2 : d * V₀ ^ 2 ≤ 1 * 16 := mul_le_mul hd1 h1 (by positivity) zero_le_one
    have := mul_le_mul_of_nonneg_left hF1 hβ.le
    linarith
  have st0 : 0 ≤ 160 * s * t := by positivity
  have ex : ∀ r : ℝ, |r| ≤ 160 * s * t → Real.exp (-r) - 1 ≤ -r + (160 * s * t) ^ 2 ∧ |Real.exp (-r) - 1| ≤ 320 * s * t := fun r hr' => by
    have h1 := Real.abs_exp_sub_one_sub_id_le (x := -r) (by rw [abs_neg]; exact hr'.trans hr)
    have h2 := (abs_le.1 h1).2
    have h3 : (-r) ^ 2 ≤ (160 * s * t) ^ 2 := by rw [neg_sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hr' 2
    have h4 := abs_exp_sub_one_le (t := -r) (by rw [abs_neg]; exact hr'.trans hr)
    rw [abs_neg] at h4
    exact ⟨by linarith, by linarith⟩
  have key : ∀ F r : ℝ, |F - F₀| ≤ C₂ * t → |r| ≤ 160 * s * t →
      F * Real.exp (-r) ≤ F + F₀ * (-r) + (C₁ * (25600 * s) + 320 * C₂ * s) * t ^ 2 := fun F r hF' hr' => by
    obtain ⟨k1, k2⟩ := ex r hr'
    have k3 := mul_le_mul_of_nonneg_left k1 hF
    have k4 : (F - F₀) * (Real.exp (-r) - 1) ≤ C₂ * t * (320 * s * t) :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul hF' k2 (abs_nonneg _) (by positivity))
    have k5 : F₀ * (160 * s * t) ^ 2 ≤ C₁ * (25600 * s) * t ^ 2 := by
      calc F₀ * (160 * s * t) ^ 2 ≤ C₁ * (25600 * (s * s) * t ^ 2) := by
            rw [show (160 * s * t) ^ 2 = 25600 * (s * s) * t ^ 2 by ring]; exact mul_le_mul_of_nonneg_right hF1 (by positivity)
        _ ≤ C₁ * (25600 * (s * 1) * t ^ 2) := by gcongr
        _ = _ := by ring
    calc F * Real.exp (-r) = F + F₀ * (Real.exp (-r) - 1) + (F - F₀) * (Real.exp (-r) - 1) := by ring
      _ ≤ F + F₀ * (-r + (160 * s * t) ^ 2) + C₂ * t * (320 * s * t) := by linarith
      _ ≤ _ := by linarith
  have b1 := key Fp rp hFp hrp1
  have b2 := key Fm rm hFm hrm1
  have b3 : F₀ * (-(rp + rm)) ≤ C₁ * |rp + rm| :=
    (mul_le_mul_of_nonneg_left (neg_le_abs _) hF).trans (mul_le_mul_of_nonneg_right hF1 (abs_nonneg _))
  set Z := (C₃ + 51200 * C₁ + 640 * C₂) * (s + β) * t ^ 2 + C₁ * |rp + rm| with hZ
  have Z0 : 0 ≤ Z := by positivity
  have b4 : (Fp * Real.exp (-rp) - F₀) + (Fm * Real.exp (-rm) - F₀) ≤ -(Y * t ^ 2) + Z := by
    have : 0 ≤ (51200 * C₁ + 640 * C₂) * β * t ^ 2 := by positivity
    rw [hZ]; linarith
  have b5 : (-(Y * t ^ 2) + Z) / g ≤ -(Y / 16 * t ^ 2) + C₄ * C₁ / 256 * β * t ^ 2 + D * Z := by
    have k1 : Z / g ≤ D * Z := by
      rw [div_eq_mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_right ((inv_le_comm₀ g0 hD).2 g1) Z0
    have k2 : 1 / 16 - β * C₁ / 256 ≤ 1 / g := by
      refine le_trans ?_ (one_div_le_one_div_of_le g0 g2)
      have : 0 ≤ β * C₁ := by positivity
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have k3 := mul_le_mul_of_nonneg_left k2 (show 0 ≤ Y * t ^ 2 by positivity)
    have k4 : Y * (β * C₁ / 256 * t ^ 2) ≤ C₄ * (β * C₁ / 256 * t ^ 2) := mul_le_mul_of_nonneg_right hY4 (by positivity)
    rw [add_div, show -(Y * t ^ 2) / g = -(Y * t ^ 2 * (1 / g)) by ring]
    linarith
  have b6 : 0 ≤ C₄ * C₁ / 256 * s * t ^ 2 := by have := hY.trans hY4; positivity
  calc _ ≤ β * (((Fp * Real.exp (-rp) - F₀) + (Fm * Real.exp (-rm) - F₀)) / g) := by
        rw [show β * (((Fp * Real.exp (-rp) - F₀) + (Fm * Real.exp (-rm) - F₀)) / g) =
          β * (Fp * Real.exp (-rp) - F₀) / g + β * (Fm * Real.exp (-rm) - F₀) / g by ring]
        linarith
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ hβ.le
        refine ((div_le_div_iff_of_pos_right g0).2 b4).trans (b5.trans ?_)
        rw [hZ]; linarith

lemma real_volume_dil (K : Set Plane) (r : ℝ) : volume.real (dil K r) = Real.exp (2 * r) * volume.real K := by
  have h1 := setIntegral_dil (K := K) (fun _ => (1 : ℝ)) r
  simpa only [integral_const, smul_eq_mul, mul_one, Measure.real, Measure.restrict_apply_univ] using h1

omit [Fintype ι] in
lemma real_volume_pulled (t : ℝ) : volume.real (pulled p q y t) = volume.real (pcell p q fun k => Real.exp (t * y k)) :=
  (measurePreserving_stretch t).measureReal_preimage (isClosed_cell p q _).measurableSet.nullMeasurableSet

namespace Near

variable (H : Near p q y s)
include H

omit [Fintype ι] in
lemma volume_zero (hs : 64 * s ≤ 5) : 1 ≤ volume.real (pcell p q fun _ => 1) ∧ volume.real (pcell p q fun _ => 1) ≤ 4 := by
  have e4 : volume.real unitSq = 4 := by rw [Measure.real, volume_unitSq, ENNReal.toReal_ofReal (by norm_num)]
  have f4 : volume unitSq ≠ ⊤ := by rw [volume_unitSq]; exact ENNReal.ofReal_ne_top
  have h2 := measureReal_mono H.cell_subset f4
  have h1 := measureReal_mono H.sand_unitSq.lower (measure_ne_top_of_subset H.cell_subset f4)
  rw [real_volume_dil, e4] at h1
  rw [e4] at h2
  refine ⟨le_trans ?_ h1, h2⟩
  have k1 : Real.exp (-(5 / 4 : ℝ)) ≤ Real.exp (2 * -(8 * s)) := Real.exp_le_exp.2 (by linarith)
  have k2 : (1 / 4 : ℝ) ≤ Real.exp (-(5 / 4 : ℝ)) := by
    have k3 : -(5 / 8 : ℝ) + 1 ≤ Real.exp (-(5 / 8)) := Real.add_one_le_exp _
    have k4 : Real.exp (-(5 / 4 : ℝ)) = Real.exp (-(5 / 8)) * Real.exp (-(5 / 8)) := by rw [← Real.exp_add]; norm_num
    have k5 : -(5 / 16 : ℝ) + 1 ≤ Real.exp (-(5 / 16)) := Real.add_one_le_exp _
    have k6 : Real.exp (-(5 / 8 : ℝ)) = Real.exp (-(5 / 16)) * Real.exp (-(5 / 16)) := by rw [← Real.exp_add]; norm_num
    have k7 : (47 / 100 : ℝ) ≤ Real.exp (-(5 / 8)) := by rw [k6]; nlinarith
    have k8 : -(5 / 32 : ℝ) + 1 ≤ Real.exp (-(5 / 32)) := Real.add_one_le_exp _
    have k9 : Real.exp (-(5 / 16 : ℝ)) = Real.exp (-(5 / 32)) * Real.exp (-(5 / 32)) := by rw [← Real.exp_add]; norm_num
    have k10 : (71 / 100 : ℝ) ≤ Real.exp (-(5 / 16)) := by rw [k9]; nlinarith
    rw [k4, k6]
    have k11 : (1 / 2 : ℝ) ≤ Real.exp (-(5 / 16)) * Real.exp (-(5 / 16)) := by nlinarith
    nlinarith
  linarith

omit [Fintype ι] in
lemma volume_ratio (hs : 64 * s ≤ 5) (ht : |t| ≤ s) :
    0 < volume.real (pcell p q fun k => Real.exp (t * y k)) ∧
    |2 * Real.log (volume.real (pcell p q fun k => Real.exp (t * y k)) / volume.real (pcell p q fun _ => 1))| ≤ 160 * s * |t| := by
  have S := H.sand ht
  have hv := (H.volume_zero hs).1
  have hV0 : 0 < volume.real (pcell p q fun _ => 1) := by linarith
  have q4 : ∀ x ∈ pulled p q y t, ‖x‖ ≤ 4 := fun x hx => (norm_le_two_of_coord (H.coord_le hx)).trans (by norm_num)
  have hP2 : ∀ x ∈ pulled p q y 0, ‖x‖ ≤ 2 := fun x hx => norm_le_two_of_coord (H.coord_le hx)
  have hsp := H.pos
  have he : 40 * s * |t| ≤ 5 / 8 := by nlinarith [abs_nonneg t]
  have h1 := measureReal_mono S.lower (volume_lt_top q4).ne
  have h2 := measureReal_mono S.upper (volume_lt_top fun x hx => norm_le_of_dil hP2 he hx).ne
  rw [real_volume_dil, pulled_zero, real_volume_pulled] at h1 h2
  set V := volume.real (pcell p q fun k => Real.exp (t * y k))
  set V₀ := volume.real (pcell p q fun _ => (1 : ℝ))
  have hV : 0 < V := lt_of_lt_of_le (by positivity) h1
  refine ⟨hV, ?_⟩
  have a1 : -(80 * s * |t|) ≤ Real.log (V / V₀) := by
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hV0]
    convert h1 using 3; ring
  have a2 : Real.log (V / V₀) ≤ 80 * s * |t| := by
    rw [Real.log_le_iff_le_exp (by positivity), div_le_iff₀ hV0]
    convert h2 using 3; ring
  rw [abs_le]; constructor <;> linarith

omit [Fintype ι] in
/-- The energy moves slowly. -/
lemma abs_dbl_sub_le (hs : 64 * s ≤ 5) (K : Ker f C) (hC : 0 ≤ C) (ht : |t| ≤ s) :
    |dbl f (pcell p q fun k => Real.exp (t * y k)) - dbl f (pcell p q fun _ => 1)| ≤
      C * (8 * (ballInt (5 / 2) * ballVol) + 5 * (ballVol * (layerConst + 9 * ballInt (5 / 2)))) * |t| := by
  have hsp := H.pos
  have ht8 : |t| ≤ 1 / 8 := by linarith
  have t0 := abs_nonneg t
  have J := ballInt_nonneg (5 / 2)
  have hW := ballVol_nonneg
  have hL := layerConst_nonneg
  have hh : ∀ v, |f v| ≤ C * ‖v‖ ^ ((5 / 2 : ℝ) - 3) := fun v => by rw [abs_of_nonneg (K.nonneg v)]; exact K.le v
  have q4 : ∀ x ∈ pulled p q y t, ‖x‖ ≤ 4 := fun x hx => (norm_le_two_of_coord (H.coord_le hx)).trans (by norm_num)
  have mQ : MeasurableSet (pulled p q y t) := (isClosed_pulled p q y t).measurableSet
  have mP : MeasurableSet (pcell p q fun _ => (1 : ℝ)) := (isClosed_cell p q _).measurableSet
  have hP2 : ∀ x ∈ pcell p q fun _ => (1 : ℝ), ‖x‖ ≤ 2 := fun x hx => norm_le_of_unitSq (H.cell_subset hx)
  have he0 : 0 ≤ 40 * s * |t| := by positivity
  have he : 40 * s * |t| ≤ 5 / 8 := by nlinarith
  have S := H.sand ht
  rw [pulled_zero] at S
  have S0 : Sand (pcell p q fun _ => (1 : ℝ)) (pcell p q fun _ => 1) (40 * s * |t|) :=
    ⟨mP, fun x hx => by have := dil_mono_of_cell (by linarith) hx (r' := 0); rwa [dil_zero] at this,
      fun x hx => dil_mono_of_cell he0 (by rwa [dil_zero])⟩
  have m1 : Measurable fun v => f (stretch t v) - f v := (K.meas.comp (continuous_stretch t).measurable).sub K.meas
  have b1 := K.abs_stretch_sub_le hC ht8
  have c1 : 0 ≤ 8 * C * |t| := by positivity
  have e1 : dbl f (pcell p q fun k => Real.exp (t * y k)) =
      dbl f (pulled p q y t) + dbl (fun v => f (stretch t v) - f v) (pulled p q y t) := by
    rw [← dbl_add K.meas hh hC m1 b1 c1 mQ q4, ← dbl_preimage f _ t]
    simp only [add_sub_cancel]; rfl
  have d1 := abs_double_sub_le mP hP2 (S0.lower.trans S0.upper) he0 he S S0 K.meas hh hC
  have d2 := abs_dbl_le mQ q4 m1 c1 b1
  have d1' : |dbl f (pulled p q y t) - dbl f (pcell p q fun _ => 1)| ≤ C * (ballVol * (layerConst + 9 * ballInt (5 / 2))) * (40 * s * |t|) := d1
  have d3 : C * (ballVol * (layerConst + 9 * ballInt (5 / 2))) * (40 * s * |t|) ≤ C * (ballVol * (layerConst + 9 * ballInt (5 / 2))) * (5 * |t|) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    nlinarith
  rw [e1, add_sub_right_comm]
  refine (abs_add_le _ _).trans ?_
  linarith

end Near

end InverseConstants
