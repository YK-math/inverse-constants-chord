/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.BodySecond

@[expose] public section

/-!
# The second variation of the energy near a parallelogram

For the kernel `‖v‖ ^ (-β)` with `β` close to zero the second variation of the logarithm of the energy of a polygon close to a
parallelogram is at least `4 * β * dPlus H`, up to an error `β * C * (s + β)`.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace InverseConstants

lemma dPlus_le_half {H : ℝ} (hH : 0 < H) : dPlus H ≤ 1 / 2 := by
  have i2 : Integrable fun u => profile 2 (Real.log H + u) := by
    refine (integrable_boxFun (p := 2) ⟨by norm_num, le_rfl⟩ (Real.log H)).congr (ae_of_all _ fun u => ?_)
    simp [wt]
  have h := integral_mono (integrable_sech_two (Real.log H)) i2 fun u =>
    mul_le_of_le_one_left (profile_two_nonneg _) (sech_le_one u)
  rw [integral_sech_profile, integral_profile_two, Real.exp_log hH] at h
  linarith

/-- The energy with the kernel `‖v‖ ^ (-β)`, written with the truncated kernel. -/
noncomputable def cellEnergy (β D a b c : ℝ) (A : Set Plane) : ℝ := D ^ (-β) * volume.real A ^ 2 + β * dbl (powKer β D a b c) A

/-- **The second variation of the energy near a parallelogram.** -/
theorem exists_energy_second {m M D : ℝ} (hm : 0 < m) (hmM : m ≤ M) (hD : 1 ≤ D) (hDM : 16 * M ≤ D) :
    ∃ C, 0 ≤ C ∧ ∀ {ι : Type} {p q y : ι → ℝ} {s a b c β H κE κA : ℝ}, Finite ι → Near p q y s → 64 * s ≤ 5 → Frm a b c m M → 0 < β →
      β ≤ 1 / 2 → 1 + (b / c) ^ 2 ≤ (a / c) ^ 2 → a / c ≤ H →
      Tendsto (fun t : ℝ => (Real.log (cellEnergy β D a b c (pcell p q fun k => Real.exp (t * y k))) +
        Real.log (cellEnergy β D a b c (pcell p q fun k => Real.exp (-t * y k))) -
        2 * Real.log (cellEnergy β D a b c (pcell p q fun _ => 1))) / t ^ 2) (𝓝[>] 0) (𝓝 (-κE)) →
      Tendsto (fun t : ℝ => (Real.log (volume.real (pcell p q fun k => Real.exp (t * y k))) +
        Real.log (volume.real (pcell p q fun k => Real.exp (-t * y k))) -
        2 * Real.log (volume.real (pcell p q fun _ => 1))) / t ^ 2) (𝓝[>] 0) (𝓝 (-κA)) → 0 ≤ κA → κA ≤ s →
      β * (4 * dPlus H - C * (s + β)) ≤ κE := by
  have hM : 0 < M := hm.trans_le hmM
  have hD0 : 0 < D := by linarith
  have J := ballInt_nonneg (5 / 2)
  have hW := ballVol_nonneg
  have hL := layerConst_nonneg
  have hS := secConst_nonneg
  have Kc0 : 0 ≤ kerConst (2 * √D) m M := by unfold kerConst; positivity
  have hlD := Real.log_nonneg hD
  set Kc := kerConst (2 * √D) m M with hKc
  set C₁ := Kc * ballInt (5 / 2) * ballVol with hC₁
  set C₂ := Kc * (8 * (ballInt (5 / 2) * ballVol) + 5 * (ballVol * (layerConst + 9 * ballInt (5 / 2)))) with hC₂
  set C₃ := energyConst m M D with hC₃
  have c1 : 0 ≤ C₁ := by positivity
  have c2 : 0 ≤ C₂ := by positivity
  have c3 : 0 ≤ C₃ := by
    have : 0 ≤ logConst m M := by unfold logConst; positivity
    have : 0 ≤ cmpConst m M D := by
      have := Kc0
      unfold cmpConst; positivity
    rw [hC₃, energyConst]; positivity
  set K := D * (C₃ + 51200 * C₁ + 640 * C₂) + 32 * C₁ / 256 with hK
  have K0 : 0 ≤ K := by positivity
  refine ⟨K + 2 * D * C₁, by positivity, ?_⟩
  intro ι p q y s a b c β H κE κA hfin N hs F hβ hβ1 hk hH hE hA hκ0 hκs
  have := Fintype.ofFinite ι
  have hsp := N.pos
  have hpc : 0 < a / c := div_pos F.ha F.hc
  have hH0 := hpc.trans_le hH
  have hd := dPlus_nonneg hH0
  have hd' := dPlus_le_half hH0
  have Kp : Ker (powKer β D a b c) Kc := ker_trKer (prof_pow hD hβ hβ1) F
  have mP : ∀ r : ι → ℝ, MeasurableSet (pcell p q r) := fun r => (isClosed_cell p q r).measurableSet
  have fnn : ∀ A, 0 ≤ dbl (powKer β D a b c) A := fun A => integral_nonneg fun x => integral_nonneg fun z => Kp.nonneg _
  have hP4 : ∀ x ∈ pcell p q fun _ => (1 : ℝ), ‖x‖ ≤ 4 := fun x hx => (norm_le_of_unitSq (N.cell_subset hx)).trans (by norm_num)
  have f1 : dbl (powKer β D a b c) (pcell p q fun _ => 1) ≤ C₁ :=
    (le_abs_self _).trans (abs_dbl_le (mP _) hP4 Kp.meas Kc0 fun v => by rw [abs_of_nonneg (Kp.nonneg v)]; exact Kp.le v)
  have d1 : D ^ (-β) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hD (by linarith)
  have d2 : D⁻¹ ≤ D ^ (-β) := by rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hD (by linarith)
  obtain ⟨v1, v4⟩ := N.volume_zero hs
  -- the inequality for small positive times
  have small : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t ≤ s ∧ 16 * (M / m) ^ 2 * t ≤ 1 ∧ 160 * s * t ≤ 1 := by
    have e : ∀ r : ℝ, 0 < r → ∀ᶠ t : ℝ in 𝓝[>] 0, r * t ≤ 1 := fun r hr => by
      have : Tendsto (fun t : ℝ => r * t) (𝓝[>] 0) (𝓝 0) := by
        have h : Continuous fun t : ℝ => r * t := by fun_prop
        simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
      exact (this.eventually_lt_const one_pos).mono fun _ h => h.le
    filter_upwards [self_mem_nhdsWithin, e s⁻¹ (inv_pos.2 hsp), e (16 * (M / m) ^ 2) (by positivity), e (160 * s) (by positivity)] with t h1 h2 h3 h4
    refine ⟨h1, ?_, h3, h4⟩
    rwa [inv_mul_le_iff₀ hsp, mul_one] at h2
  have key : ∀ᶠ t : ℝ in 𝓝[>] 0, (Real.log (cellEnergy β D a b c (pcell p q fun k => Real.exp (t * y k))) +
        Real.log (cellEnergy β D a b c (pcell p q fun k => Real.exp (-t * y k))) -
        2 * Real.log (cellEnergy β D a b c (pcell p q fun _ => 1))) / t ^ 2 ≤
      2 * ((Real.log (volume.real (pcell p q fun k => Real.exp (t * y k))) +
        Real.log (volume.real (pcell p q fun k => Real.exp (-t * y k))) -
        2 * Real.log (volume.real (pcell p q fun _ => 1))) / t ^ 2) +
      β * (-(64 * dPlus H / Real.cosh (2 * t) ^ 2 / 16) + K * (s + β) + D * C₁ * (2 * |(Real.log (volume.real (pcell p q fun k => Real.exp (t * y k))) +
        Real.log (volume.real (pcell p q fun k => Real.exp (-t * y k))) -
        2 * Real.log (volume.real (pcell p q fun _ => 1))) / t ^ 2|)) := by
    filter_upwards [small] with t ⟨t0, ts, tm, t160⟩
    have hat : |t| = t := abs_of_pos t0
    have hatn : |-t| = t := by rw [abs_neg, hat]
    have h1 := N.dbl_pow_second hs F hD hDM hβ hβ1 t0.le ts tm
    have t8 : t ≤ 1 / 8 := by linarith
    have fin := (dbl_log_square F t0.le t8 hD hDM).1
    have cmp : dirInt H 0 t ≤ dirInt (a / c) (b / c) t :=
      lintegral_logRatio_le (continuous_gdiff _) (gdiff_neg _) (antitoneOn_gdiff (by positivity)) (gdiff_nonneg (by positivity)) hpc hk hH
    have fin' : dirInt H 0 t ≠ ⊤ := ne_top_of_le_ne_top fin cmp
    have h2 := dirInt_rect_ge hH0 t0.le t8 fin'
    have h3 := mul_le_mul_of_nonneg_left (ENNReal.toReal_mono fin cmp) (show 0 ≤ 16 / Real.pi by positivity)
    obtain ⟨w1, w1'⟩ := N.volume_ratio hs (t := t) (by rwa [hat])
    obtain ⟨w2, w2'⟩ := N.volume_ratio hs (t := -t) (by rwa [hatn])
    have g1 := N.abs_dbl_sub_le hs Kp Kc0 (t := t) (by rwa [hat])
    have g2 := N.abs_dbl_sub_le hs Kp Kc0 (t := -t) (by rwa [hatn])
    rw [hat] at w1' g1
    rw [hatn] at w2' g2
    have hc1 : 1 ≤ Real.cosh (2 * t) ^ 2 := one_le_pow₀ (Real.one_le_cosh _)
    have L := log_energy_second (Y := 64 * dPlus H / Real.cosh (2 * t) ^ 2) (C₁ := C₁) (C₂ := C₂) (C₃ := C₃) (C₄ := 32) (D := D) (β := β) (s := s)
      (t := t) d2 d1 hD0 hβ hsp (by linarith) t0.le t160 v1 v4 w1 w2 (fnn _) f1 (fnn _) (fnn _) g1 g2 rfl rfl w1' w2' (by positivity)
      ((div_le_self (by positivity) hc1).trans (by linarith)) c2 c3 (by
        refine h1.trans ?_
        have : 64 * dPlus H * t ^ 2 / Real.cosh (2 * t) ^ 2 = 64 * dPlus H / Real.cosh (2 * t) ^ 2 * t ^ 2 := by ring
        rw [this] at h2
        linarith)
    have hV0 : volume.real (pcell p q fun _ => (1 : ℝ)) ≠ 0 := by linarith
    rw [Real.log_div w1.ne' hV0, Real.log_div w2.ne' hV0] at L
    set A := Real.log (volume.real (pcell p q fun k => Real.exp (t * y k)))
    set B := Real.log (volume.real (pcell p q fun k => Real.exp (-t * y k)))
    set V := Real.log (volume.real (pcell p q fun _ => (1 : ℝ)))
    have t2 : 0 < t ^ 2 := by positivity
    have e1 : |2 * (A - V) + 2 * (B - V)| = 2 * |(A + B - 2 * V) / t ^ 2| * t ^ 2 := by
      rw [abs_div, abs_of_pos t2, show 2 * (A - V) + 2 * (B - V) = 2 * (A + B - 2 * V) by ring, abs_mul, abs_two]
      field_simp
    rw [e1, ← hK] at L
    unfold cellEnergy
    rw [div_le_iff₀ t2]
    have e2 : (A + B - 2 * V) / t ^ 2 * t ^ 2 = A + B - 2 * V := div_mul_cancel₀ _ t2.ne'
    linear_combination L - 2 * e2
  have cosh1 : Tendsto (fun t : ℝ => 64 * dPlus H / Real.cosh (2 * t) ^ 2 / 16) (𝓝[>] 0) (𝓝 (4 * dPlus H)) := by
    have h : Continuous fun t : ℝ => 64 * dPlus H / Real.cosh (2 * t) ^ 2 / 16 :=
      (continuous_const.div ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).pow 2)
        fun t => (pow_pos (Real.cosh_pos _) 2).ne').div_const _
    have := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simp only [mul_zero, Real.cosh_zero, one_pow, div_one] at this
    convert this using 2; ring
  have lim := le_of_tendsto_of_tendsto hE ((hA.const_mul 2).add (((cosh1.neg.add_const (K * (s + β))).add ((hA.abs.const_mul 2).const_mul (D * C₁))).const_mul β)) key
  rw [abs_neg, abs_of_nonneg hκ0] at lim
  have e3 : D * C₁ * (2 * κA) ≤ D * C₁ * (2 * (s + β)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have e4 := mul_le_mul_of_nonneg_left e3 hβ.le
  linarith

end InverseConstants
