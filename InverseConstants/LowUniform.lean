/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.LowerEnd
public import InverseConstants.ThinLower
public import InverseConstants.MeanExample

/-!
# The lower end for all ratios

A lower bound for thin bodies at the lower end and the lower bound on a compact interval of ratios are combined. The result is stated in
terms of the coefficient `dMinus`, and it is averaged with respect to a law. The constant for thin bodies is a parameter `m`, so that
each lower bound for thin bodies gives a bound for all ratios.
-/

@[expose] public section

open Set Filter Topology MeasureTheory

namespace InverseConstants

variable {κ e m ε : ℝ}

/-- The best constant for the exponent `1 + e` is asymptotically at least `m * κ ^ (1 - e) * (1 - κ ^ e)` when both `e` and `κ` tend to
zero. The two limits are not related to each other. -/
def ThinLowBound (m : ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ (e : ℝ) (q : Icc (1 : ℝ) 3), (q : ℝ) = 1 + e → 0 ≤ e → e ≤ δ → ∀ κ, 0 < κ → κ ≤ δ →
    (m - ε) * thinLow e κ ≤ bestConst (ExpLaw.single q) κ

/-- There is a positive constant for thin bodies. -/
theorem exists_thinLowBound (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (h4 : VolumeLogBrunnMinkowski 4) :
    ∃ m > 0, ThinLowBound m := by
  obtain ⟨m, hm, κ₀, hκ₀, e₀, he₀, h⟩ := exists_thinLow_le_bestConst hBM h4
  refine ⟨m, hm, fun ε hε => ⟨min (min κ₀ e₀) 1, by positivity, fun e q hq he he1 κ hκ hκ1 => ?_⟩⟩
  refine le_trans ?_ (h e q hq he (he1.trans ((min_le_left _ _).trans (min_le_right _ _))) κ hκ
    (hκ1.trans ((min_le_left _ _).trans (min_le_left _ _))))
  exact mul_le_mul_of_nonneg_right (by linarith) (thinLow_nonneg he hκ.le (hκ1.trans (min_le_right _ _)))

lemma dMinus_le {H : ℝ} (hH : 1 < H) : dMinus H ≤ 2 / Real.pi * (1 + 1 / Real.log H) * (Real.log H / H) := by
  have h0 : 0 < H := by linarith
  have L := Real.log_pos hH
  have h1 : Real.log (1 + H ^ 2) ≤ 2 * Real.log H + 1 := by
    rw [show 1 + H ^ 2 = H ^ 2 * (1 + H⁻¹ ^ 2) by field_simp; ring, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have : Real.log (1 + H⁻¹ ^ 2) ≤ H⁻¹ ^ 2 := by linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + H⁻¹ ^ 2 by positivity)]
    have : H⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hH.le)
    push_cast; linarith
  have h2 : H * Real.log (1 + H⁻¹ ^ 2) ≤ 1 / H := by
    have : Real.log (1 + H⁻¹ ^ 2) ≤ H⁻¹ ^ 2 := by linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + H⁻¹ ^ 2 by positivity)]
    calc _ ≤ H * H⁻¹ ^ 2 := mul_le_mul_of_nonneg_left this h0.le
      _ = _ := by field_simp
  have hp := Real.pi_pos
  calc dMinus H ≤ ((2 * Real.log H + 1) / H + 1 / H) / Real.pi := by
        unfold dMinus; gcongr
    _ = _ := by field_simp; ring

lemma inv_sideRatio_le (hκ : 0 < κ) (h : κ ≤ 1 / 2) : (sideRatio κ)⁻¹ ≤ (1 + κ) * κ := by
  have h1 : ((1 + κ) * κ)⁻¹ ≤ sideRatio κ := by
    refine Real.le_sqrt_of_sq_le ?_
    have : 0 < (1 + κ) * κ := by positivity
    have h2 : 1 ≤ (1 - κ ^ 2) * (1 + κ) ^ 2 := by nlinarith [pow_pos hκ 3, pow_pos hκ 2, mul_pos hκ hκ, mul_nonneg hκ.le (sq_nonneg κ)]
    rw [inv_pow, inv_pow, inv_le_iff_one_le_mul₀ (by positivity)]
    calc (1 : ℝ) ≤ (1 - κ ^ 2) * (1 + κ) ^ 2 := h2
      _ = _ := by field_simp
  exact inv_le_of_inv_le₀ (by positivity) h1

lemma dMinus_mul_le (he : 0 ≤ e) (hκ : 0 < κ) (h : κ ≤ 1 / 2) (hL : 0 < Real.log (sideRatio κ)) :
    dMinus (sideRatio κ) * ((sideRatio κ ^ e - 1) / Real.log (sideRatio κ)) ≤
      2 / Real.pi * (1 + 1 / Real.log (sideRatio κ)) * (1 + κ) * thinLow e κ := by
  set H := sideRatio κ with hH
  have h0 : 0 ≤ H := Real.sqrt_nonneg _
  have h1 : 1 < H := (Real.log_pos_iff h0).1 hL
  have hp := Real.pi_pos
  have a1 : 0 ≤ (H ^ e - 1) / Real.log H := div_nonneg (by linarith [Real.one_le_rpow h1.le he]) hL.le
  have a2 : H ^ e ≤ κ⁻¹ ^ e := Real.rpow_le_rpow h0 (sideRatio_le hκ) he
  have a3 : (κ⁻¹ ^ e - 1) * κ = thinLow e κ := by
    rw [thinLow, Real.inv_rpow hκ.le, Real.rpow_sub hκ, Real.rpow_one]
    have := Real.rpow_pos_of_pos hκ e
    field_simp
  calc _ ≤ 2 / Real.pi * (1 + 1 / Real.log H) * (Real.log H / H) * ((H ^ e - 1) / Real.log H) :=
        mul_le_mul_of_nonneg_right (dMinus_le h1) a1
    _ = 2 / Real.pi * (1 + 1 / Real.log H) * ((H ^ e - 1) * H⁻¹) := by field_simp
    _ ≤ 2 / Real.pi * (1 + 1 / Real.log H) * ((κ⁻¹ ^ e - 1) * ((1 + κ) * κ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul (by linarith) (inv_sideRatio_le hκ h) (by positivity) (by linarith [Real.one_le_rpow h1.le he])
    _ = _ := by rw [← a3]; ring

lemma rpow_sub_one_div_le {H : ℝ} (hH : 1 ≤ H) (he : 0 ≤ e) (h : e * Real.log H ≤ 1) :
    (H ^ e - 1) / Real.log H ≤ e * (1 + e * Real.log H) := by
  rcases (Real.log_nonneg hH).eq_or_lt with h0 | h0
  · rw [← h0]; simpa using he
  rw [div_le_iff₀ h0, Real.rpow_def_of_pos (by linarith), mul_comm (Real.log H)]
  have x0 : 0 ≤ e * Real.log H := by positivity
  have := Real.abs_exp_sub_one_sub_id_le (x := e * Real.log H) (by rwa [abs_of_nonneg x0])
  nlinarith [(abs_le.1 this).2]

/-- **The lower bound at the lower end, uniformly in the ratio.** For the constant `2 / π` for thin bodies the factor is `1 - ε`. -/
theorem ThinLowBound.uniform (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (h4 : VolumeLogBrunnMinkowski 4)
    (h : ThinLowBound m) (hm : 0 < m) (hm1 : m ≤ 2 / Real.pi) (hε : 0 < ε) :
    ∃ e₀ > 0, ∀ (e : ℝ) (q : Icc (1 : ℝ) 3), (q : ℝ) = 1 + e → 0 ≤ e → e ≤ e₀ → ∀ κ, 0 < κ → κ ≤ 1 / √2 →
      (1 - ε) * (Real.pi / 2 * m) * (dMinus (sideRatio κ) * ((sideRatio κ ^ e - 1) / Real.log (sideRatio κ))) ≤
        bestConst (ExpLaw.single q) κ := by
  have s2 : (1 : ℝ) / √2 < 1 := by
    rw [div_lt_one (by positivity)]; exact Real.lt_sqrt_of_sq_lt (by norm_num)
  have hp := Real.pi_pos
  have pos : ∀ e κ : ℝ, 0 ≤ e → 0 < κ → κ ≤ 1 / √2 →
      0 ≤ dMinus (sideRatio κ) * ((sideRatio κ ^ e - 1) / Real.log (sideRatio κ)) := fun e κ he h0 h1 => by
    have := one_le_sideRatio h0 h1
    exact mul_nonneg (dMinus_nonneg (by linarith)) (div_nonneg (by linarith [Real.one_le_rpow this he]) (Real.log_nonneg this))
  wlog hε1 : ε ≤ 1 generalizing ε
  · refine ⟨1, one_pos, fun e q hq he _ κ hκ hκ1 => le_trans ?_ (bestConst_nonneg hBM _ hκ.le (by linarith))⟩
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith [not_le.1 hε1]) (by positivity)) (pos e κ he hκ hκ1)
  have hpm : Real.pi / 2 * m ≤ 1 := by
    calc _ ≤ Real.pi / 2 * (2 / Real.pi) := by gcongr
      _ = 1 := by field_simp
  -- thin bodies
  obtain ⟨δ, hδ, thin⟩ := h (m * (ε / 4)) (by positivity)
  set k := min (min δ (1 / 2)) (min (ε / 8) (Real.exp (-(8 / ε)) / 2)) with hk
  have hk0 : 0 < k := by positivity
  have k1 : k ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have k2 : k ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have k3 : k ≤ ε / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have k4 : k ≤ Real.exp (-(8 / ε)) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  -- the compact interval of ratios
  obtain ⟨d, hd, hdm⟩ : ∃ d > (0 : ℝ), ∀ κ, k ≤ κ → κ ≤ 1 / √2 → d ≤ dMinus (sideRatio κ) := by
    rcases le_or_gt k (1 / √2) with h | h
    · have c : ContinuousOn (fun κ => dMinus (sideRatio κ)) (Icc k (1 / √2)) :=
        continuousOn_dMinus.comp (continuousOn_sideRatio.mono fun x hx => hk0.trans_le hx.1)
          fun x hx => one_pos.trans_le (one_le_sideRatio (hk0.trans_le hx.1) hx.2)
      obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 h) c
      have hx1 := one_le_sideRatio (hk0.trans_le hx.1) hx.2
      refine ⟨_, ?_, fun κ h1 h2 => hmin ⟨h1, h2⟩⟩
      have := dMinus_exp_pos (Real.log (sideRatio x))
      rwa [Real.exp_log (by linarith)] at this
    · exact ⟨1, one_pos, fun κ h1 h2 => absurd (h1.trans h2) (not_le.2 h)⟩
  obtain ⟨e₁, he₁, comp⟩ := exists_le_bestConst_low hBM h4 hk0 (ε := ε * d / 2) (by positivity)
  refine ⟨min (min δ e₁) (ε / 2 * k), by positivity, fun e q hq he he1 κ hκ hκ1 => ?_⟩
  have e1 := he1.trans ((min_le_left _ _).trans (min_le_left _ _))
  have e2 := he1.trans ((min_le_left _ _).trans (min_le_right _ _))
  have e3 := he1.trans (min_le_right _ _)
  have H1 := one_le_sideRatio hκ hκ1
  rcases le_total κ k with hc | hc
  · refine le_trans ?_ (thin e q hq he e1 κ hκ (hc.trans k1))
    have hκ2 := hc.trans k2
    have t0 := thinLow_nonneg he hκ.le (by linarith)
    have l1 : 8 / ε ≤ Real.log (sideRatio κ) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have a := inv_sideRatio_le hκ hκ2
      have a2 : (sideRatio κ)⁻¹ ≤ Real.exp (-(8 / ε)) := a.trans (by nlinarith [hc.trans k4])
      rw [Real.exp_neg] at a2
      exact (inv_le_inv₀ (by linarith) (Real.exp_pos _)).1 a2
    have l0 : 0 < Real.log (sideRatio κ) := lt_of_lt_of_le (by positivity) l1
    have l2 : 1 / Real.log (sideRatio κ) ≤ ε / 8 := by
      rw [div_le_iff₀ l0]; rw [div_le_iff₀ hε] at l1; linarith
    calc _ ≤ (1 - ε) * (Real.pi / 2 * m) * (2 / Real.pi * (1 + ε / 8) * (1 + ε / 8) * thinLow e κ) := by
          refine mul_le_mul_of_nonneg_left ((dMinus_mul_le he hκ hκ2 l0).trans ?_) (mul_nonneg (by linarith) (by positivity))
          have := hc.trans k3
          gcongr
      _ = m * ((1 - ε) * (1 + ε / 8) * (1 + ε / 8)) * thinLow e κ := by field_simp
      _ ≤ m * (1 - ε / 4) * thinLow e κ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hm.le) t0
          nlinarith [mul_pos hε hε, mul_pos (mul_pos hε hε) hε]
      _ = _ := by ring
  · refine le_trans ?_ (comp q (by linarith) κ hc hκ1)
    have dd := hdm κ hc hκ1
    have L : Real.log (sideRatio κ) ≤ k⁻¹ := by
      have := (sideRatio_le hκ).trans (inv_anti₀ hk0 hc)
      linarith [Real.log_le_sub_one_of_pos (show 0 < sideRatio κ by linarith)]
    have L0 := Real.log_nonneg H1
    have x1 : e * Real.log (sideRatio κ) ≤ ε / 2 := by
      calc _ ≤ ε / 2 * k * k⁻¹ := by gcongr
        _ = _ := by field_simp
    have r := rpow_sub_one_div_le H1 he (by linarith)
    have r0 := pos e κ he hκ hκ1
    rw [show ((q : ℝ) - 1) = e by linarith]
    calc _ ≤ (1 - ε) * 1 * (dMinus (sideRatio κ) * ((sideRatio κ ^ e - 1) / Real.log (sideRatio κ))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpm (by linarith)) r0
      _ ≤ (1 - ε) * 1 * (dMinus (sideRatio κ) * (e * (1 + ε / 2))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (r.trans ?_) (by linarith)) (by linarith)
          gcongr
      _ = e * (dMinus (sideRatio κ) * ((1 - ε) * (1 + ε / 2))) := by ring
      _ ≤ e * (dMinus (sideRatio κ) * (1 - ε / 2)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by linarith)) he
          nlinarith
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ he
          nlinarith

/-- **The part of a law near the lower end.** The number `e₀` depends neither on the law nor on the ratio. -/
theorem ThinLowBound.lowTerm_le (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (h4 : VolumeLogBrunnMinkowski 4)
    (h : ThinLowBound m) (hm : 0 < m) (hm1 : m ≤ 2 / Real.pi) (hε : 0 < ε) :
    ∃ e₀ > 0, ∀ P : ExpLaw, (∀ᵐ q ∂P.law, q ≤ 1 + e₀ ∨ 2 ≤ q) → ∀ κ, 0 < κ → κ ≤ 1 / √2 →
      (1 - ε) * (Real.pi / 2 * m) * lowTerm P (sideRatio κ) ≤ ∫ q in Iio 2, bestConst (ExpLaw.single (expProj q)) κ ∂P.law := by
  have s2 : (1 : ℝ) / √2 < 1 := by
    rw [div_lt_one (by positivity)]; exact Real.lt_sqrt_of_sq_lt (by norm_num)
  obtain ⟨e₀, he₀, h⟩ := h.uniform hBM h4 hm hm1 hε
  refine ⟨e₀, he₀, fun P hP κ hκ hκ1 => ?_⟩
  have i := integrable_bestConst hBM P hκ.le (by linarith)
  have h1 := one_le_sideRatio hκ hκ1
  rw [lowTerm, ← integral_const_mul, ← integral_const_mul]
  have hc : Continuous fun q : ℝ => (sideRatio κ ^ (q - 1) - 1) / Real.log (sideRatio κ) :=
    (((Real.continuous_const_rpow (by linarith)).comp (by fun_prop)).sub continuous_const).div_const _
  have i1 : Integrable (fun q : ℝ => (sideRatio κ ^ (q - 1) - 1) / Real.log (sideRatio κ)) P.law := by
    have := P.prob
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (1 : ℝ) 3) hc.continuousOn
    exact Integrable.of_bound hc.aestronglyMeasurable C (P.mem.mono hC)
  refine setIntegral_mono_on_ae ((i1.const_mul _).const_mul _).integrableOn i.integrableOn measurableSet_Iio ?_
  filter_upwards [hP, P.mem] with q hq hm hq2
  have hq3 := hq.resolve_right (not_le.2 hq2)
  exact h (q - 1) (expProj q) (by rw [expProj_eq hm]; ring) (by linarith [hm.1]) (by linarith) κ hκ hκ1

/-- The lower bound for the mean of the best constants of the single exponents. -/
theorem ThinLowBound.ends_le_integral (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (h4 : VolumeLogBrunnMinkowski 4)
    (h : ThinLowBound m) (hm : 0 < m) (hm1 : m ≤ 2 / Real.pi) (hε : 0 < ε) :
    ∃ e₀ > 0, ∀ P : ExpLaw, (∀ᵐ q ∂P.law, q ≤ 1 + e₀ ∨ 3 - e₀ ≤ q) → ∀ κ, 0 < κ → κ ≤ 1 / √2 →
      (1 - ε) * (highTerm P (sideRatio κ) + Real.pi / 2 * m * lowTerm P (sideRatio κ)) ≤ ∫ q, bestConst (ExpLaw.single (expProj q)) κ ∂P.law := by
  have s2 : (1 : ℝ) / √2 < 1 := by
    rw [div_lt_one (by positivity)]; exact Real.lt_sqrt_of_sq_lt (by norm_num)
  obtain ⟨e₁, he₁, l⟩ := h.lowTerm_le hBM h4 hm hm1 hε
  obtain ⟨e₂, he₂, r⟩ := exists_highTerm_le hBM h4 hε
  refine ⟨min (min e₁ e₂) (1 / 2), by positivity, fun P hP κ hκ hκ1 => ?_⟩
  have m1 : min (min e₁ e₂) (1 / 2) ≤ e₁ := (min_le_left _ _).trans (min_le_left _ _)
  have m2 : min (min e₁ e₂) (1 / 2) ≤ e₂ := (min_le_left _ _).trans (min_le_right _ _)
  have m3 : min (min e₁ e₂) (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have i := integrable_bestConst hBM P hκ.le (by linarith)
  have a := l P (hP.mono fun q hq => hq.imp (fun h => by linarith) fun h => by linarith) κ hκ hκ1
  have b := r P (hP.mono fun q hq => hq.imp (fun h => by linarith) fun h => by linarith) κ hκ hκ1
  rw [← integral_add_compl measurableSet_Ici i, compl_Ici]
  calc _ = (1 - ε) * highTerm P (sideRatio κ) + (1 - ε) * (Real.pi / 2 * m) * lowTerm P (sideRatio κ) := by ring
    _ ≤ _ := add_le_add b a

/-- **The lower bound for a law near the two ends.** -/
theorem ThinLowBound.ends_le (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (h4 : VolumeLogBrunnMinkowski 4)
    (h : ThinLowBound m) (hm : 0 < m) (hm1 : m ≤ 2 / Real.pi) (hε : 0 < ε) :
    ∃ e₀ > 0, ∀ P : ExpLaw, (∀ᵐ q ∂P.law, q ≤ 1 + e₀ ∨ 3 - e₀ ≤ q) → ∀ κ, 0 < κ → κ ≤ 1 / √2 →
      (1 - ε) * (highTerm P (sideRatio κ) + Real.pi / 2 * m * lowTerm P (sideRatio κ)) ≤ bestConst P κ := by
  have s2 : (1 : ℝ) / √2 < 1 := by
    rw [div_lt_one (by positivity)]; exact Real.lt_sqrt_of_sq_lt (by norm_num)
  obtain ⟨e₀, he₀, l⟩ := h.ends_le_integral hBM h4 hm hm1 hε
  exact ⟨e₀, he₀, fun P hP κ hκ hκ1 => (l P hP κ hκ hκ1).trans (integral_bestConst_le hBM P hκ.le (by linarith))⟩

/-- **The order of the best constant for all laws near the two ends and all ratios.** -/
theorem exists_bestConst_ends_order (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (h4 : VolumeLogBrunnMinkowski 4) :
    ∃ a > 0, ∃ e₀ > 0, ∀ P : ExpLaw, (∀ᵐ q ∂P.law, q ≤ 1 + e₀ ∨ 3 - e₀ ≤ q) → ∀ κ, 0 < κ → κ < 1 / √2 →
      a * (highTerm P (sideRatio κ) + lowTerm P (sideRatio κ)) ≤ bestConst P κ ∧
        bestConst P κ ≤ 2 * (highTerm P (sideRatio κ) + lowTerm P (sideRatio κ)) := by
  obtain ⟨m₀, hm₀, h₀⟩ := exists_thinLowBound hBM h4
  have hp := Real.pi_pos
  set m := min m₀ (2 / Real.pi) with hm
  have hm1 : 0 < m := by positivity
  have h : ThinLowBound m := fun ε hε => by
    obtain ⟨δ, hδ, h⟩ := h₀ ε hε
    refine ⟨min δ 1, by positivity, fun e q hq he he1 κ hκ hκ1 => le_trans ?_ (h e q hq he (he1.trans (min_le_left _ _)) κ hκ
      (hκ1.trans (min_le_left _ _)))⟩
    exact mul_le_mul_of_nonneg_right (by linarith [min_le_left m₀ (2 / Real.pi)]) (thinLow_nonneg he hκ.le (hκ1.trans (min_le_right _ _)))
  obtain ⟨e₁, he₁, l⟩ := h.ends_le hBM h4 hm1 (min_le_right _ _) (ε := 1 / 2) (by norm_num)
  obtain ⟨e₂, he₂, r⟩ := exists_bestConst_ends_le hBM (ε := 1) one_pos
  have hpm : Real.pi / 2 * m ≤ 1 := by
    calc _ ≤ Real.pi / 2 * (2 / Real.pi) := by gcongr; exact min_le_right _ _
      _ = 1 := by field_simp
  refine ⟨Real.pi / 4 * m, by positivity, min e₁ e₂, by positivity, fun P hP κ hκ hκ1 => ⟨?_, ?_⟩⟩
  · refine le_trans ?_ (l P (hP.mono fun q hq => hq.imp (fun h => h.trans (by linarith [min_le_left e₁ e₂]))
      fun h => le_trans (by linarith [min_le_left e₁ e₂]) h) κ hκ hκ1.le)
    have H1 := one_le_sideRatio hκ hκ1.le
    have : 0 ≤ highTerm P (sideRatio κ) := by
      refine mul_nonneg (dPlus_nonneg (by linarith)) (integral_nonneg_of_ae (ae_restrict_of_ae (P.mem.mono fun q hq => ?_)))
      exact mul_nonneg (by linarith [hq.2]) (Real.rpow_nonneg (by linarith) _)
    nlinarith
  · have := r P (hP.mono fun q hq => hq.imp (fun h => h.trans (by linarith [min_le_right e₁ e₂]))
      fun h => le_trans (by linarith [min_le_right e₁ e₂]) h) κ hκ hκ1
    linarith

end InverseConstants
