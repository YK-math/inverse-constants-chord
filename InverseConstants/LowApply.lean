/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module


public import InverseConstants.LowSharp
public import InverseConstants.LowMean
public import InverseConstants.UpperAsym
public import InverseConstants.BoxCrit

/-!
# Laws near the two ends

The best constant of a law near the two ends is relatively asymptotic to the sum of the two principal terms, uniformly in the law and
in the ratio. Consequently it is relatively asymptotic to the mean of the best constants of the single exponents. An example shows that
the lower end cannot be neglected although its mass tends to zero.
-/

@[expose] public section

open Set Filter Topology MeasureTheory

namespace InverseConstants

variable {κ κ' ε H : ℝ}

lemma inv_sqrt_two_lt_one : (1 : ℝ) / √2 < 1 := by
  rw [div_lt_one (by positivity)]; exact Real.lt_sqrt_of_sq_lt (by norm_num)

lemma pi_div_two_mul : Real.pi / 2 * (2 / Real.pi) = 1 := by have := Real.pi_pos; field_simp

/-- The best constant increases with the ratio. -/
lemma bestConst_mono (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (P : ExpLaw) (hκ : 0 ≤ κ) (h : κ ≤ κ') (hκ1 : κ' < 1) :
    bestConst P κ ≤ bestConst P κ' := by
  rw [(threeInfima P hBM (hκ.trans h) hκ1).2.2]
  refine le_csInf (nonempty_polygonValues (hκ.trans h) hκ1) ?_
  rintro _ ⟨ι, _, u, c, z, hP, hr, hz, rfl⟩
  refine bestConst_le_curv P hBM hκ (h.trans_lt hκ1) hP (fun θ φ => ?_) hz
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h (hP.isBody.supp_pos θ).le) (hr θ φ)

/-- **The two principal terms.** The error depends only on the distance of the exponents from the two ends. -/
theorem exists_bestConst_ends_asymp (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (h4 : VolumeLogBrunnMinkowski 4) (hε : 0 < ε) :
    ∃ e₀ > 0, ∀ P : ExpLaw, (∀ᵐ q ∂P.law, q ≤ 1 + e₀ ∨ 3 - e₀ ≤ q) → ∀ κ, 0 < κ → κ < 1 / √2 →
      (1 - ε) * (highTerm P (sideRatio κ) + lowTerm P (sideRatio κ)) ≤ bestConst P κ ∧
      bestConst P κ ≤ (1 + ε) * (highTerm P (sideRatio κ) + lowTerm P (sideRatio κ)) := by
  obtain ⟨e₁, h1, l⟩ := (thinLowBound_two_div_pi hBM h4).ends_le hBM h4 (by have := Real.pi_pos; positivity) le_rfl hε
  obtain ⟨e₂, h2, r⟩ := exists_bestConst_ends_le hBM hε
  refine ⟨min e₁ e₂, by positivity, fun P hP κ hκ hκ1 => ⟨?_, ?_⟩⟩
  · have := l P (hP.mono fun q hq => hq.imp (fun h => h.trans (by linarith [min_le_left e₁ e₂])) fun h => le_trans (by linarith [min_le_left e₁ e₂]) h) κ hκ hκ1.le
    rwa [pi_div_two_mul, one_mul] at this
  · exact r P (hP.mono fun q hq => hq.imp (fun h => h.trans (by linarith [min_le_right e₁ e₂])) fun h => le_trans (by linarith [min_le_right e₁ e₂]) h) κ hκ hκ1

lemma integrable_affine (P : ExpLaw) (a b : ℝ) : Integrable (fun q : ℝ => a + b * q) P.law := by
  have := P.prob
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (1 : ℝ) 3) (f := fun q : ℝ => a + b * q) (by fun_prop)
  exact Integrable.of_bound (by fun_prop) C (P.mem.mono hC)

/-- The lower bound at the ratio of the square. -/
lemma ends_le_integral_crit (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (P : ExpLaw) (hε1 : ε ≤ 1)
    (h : ∀ κ, 0 < κ → κ ≤ 1 / √2 → (1 - ε) * (highTerm P (sideRatio κ) + lowTerm P (sideRatio κ)) ≤
      ∫ q, bestConst (ExpLaw.single (expProj q)) κ ∂P.law) :
    (1 - ε) * (dPlus 1 * ∫ q in Ici 2, (3 - q) ∂P.law + dMinus 1 * ∫ q in Iio 2, (q - 1) ∂P.law) ≤
      ∫ q, bestConst (ExpLaw.single (expProj q)) (1 / √2) ∂P.law := by
  have p2 : (0 : ℝ) < 1 / √2 := by positivity
  have s1 : sideRatio (1 / √2) = 1 := by
    rw [sideRatio, one_div, inv_inv, Real.sq_sqrt (by norm_num)]; norm_num
  have cS : Tendsto sideRatio (𝓝[<] (1 / √2)) (𝓝 1) := by
    have := (continuousOn_sideRatio.continuousAt (Ioi_mem_nhds p2)).tendsto
    rw [s1] at this
    exact this.mono_left nhdsWithin_le_nhds
  have cP := (continuousOn_dPlus.continuousAt (Ioi_mem_nhds one_pos)).tendsto.comp cS
  have cM := (continuousOn_dMinus.continuousAt (Ioi_mem_nhds one_pos)).tendsto.comp cS
  refine le_of_tendsto (((cP.mul_const _).add (cM.mul_const _)).const_mul (1 - ε)) ?_
  filter_upwards [Ioo_mem_nhdsLT p2] with κ hκ
  have hκ1 := hκ.2.le
  have H1 := one_le_sideRatio hκ.1 hκ1
  have H2 : 1 < sideRatio κ := by
    refine lt_of_le_of_ne H1 fun e => ?_
    have h1 : √(κ⁻¹ ^ 2 - 1) = 1 := e.symm
    have h2 : κ⁻¹ ^ 2 = 2 := by
      have := Real.sqrt_eq_one.1 h1; linarith
    have h3 : √2 < κ⁻¹ := by
      rw [← inv_inv √2]; exact inv_strictAnti₀ hκ.1 (by simpa using hκ.2)
    have := (Real.sqrt_lt' (inv_pos.2 hκ.1)).1 h3
    linarith
  have H0 : 0 < sideRatio κ := by linarith
  have L0 := Real.log_pos H2
  have i1 : IntegrableOn (fun q : ℝ => 3 - q) (Ici 2) P.law := by
    have := (integrable_affine P 3 (-1)).integrableOn (s := Ici 2)
    refine this.congr (ae_of_all _ fun q => ?_); ring
  have i2 : IntegrableOn (fun q : ℝ => q - 1) (Iio 2) P.law := by
    have := (integrable_affine P (-1) 1).integrableOn (s := Iio 2)
    refine this.congr (ae_of_all _ fun q => ?_); ring
  have a1 : dPlus (sideRatio κ) * ∫ q in Ici 2, (3 - q) ∂P.law ≤ highTerm P (sideRatio κ) := by
    refine mul_le_mul_of_nonneg_left ?_ (dPlus_nonneg H0)
    refine integral_mono_ae i1 (integrable_highInt P H0).integrableOn ?_
    filter_upwards [ae_restrict_of_ae P.mem] with q hq
    exact le_mul_of_one_le_right (by linarith [hq.2]) (Real.one_le_rpow H1 (by linarith [hq.2]))
  have a2 : dMinus (sideRatio κ) * ∫ q in Iio 2, (q - 1) ∂P.law ≤ lowTerm P (sideRatio κ) := by
    refine mul_le_mul_of_nonneg_left ?_ (dMinus_nonneg H0)
    refine integral_mono_ae i2 (integrable_lowTerm P H0).integrableOn (ae_of_all _ fun q => ?_)
    show q - 1 ≤ (sideRatio κ ^ (q - 1) - 1) / Real.log (sideRatio κ)
    rw [le_div_iff₀ L0, Real.rpow_def_of_pos H0]
    linarith [Real.add_one_le_exp (Real.log (sideRatio κ) * (q - 1))]
  have a3 : ∫ q, bestConst (ExpLaw.single (expProj q)) κ ∂P.law ≤ ∫ q, bestConst (ExpLaw.single (expProj q)) (1 / √2) ∂P.law :=
    integral_mono (integrable_bestConst hBM P hκ.1.le (hκ1.trans_lt inv_sqrt_two_lt_one)) (integrable_bestConst hBM P p2.le inv_sqrt_two_lt_one)
      fun q => bestConst_mono hBM _ hκ.1.le hκ1 inv_sqrt_two_lt_one
  refine le_trans ?_ ((h κ hκ.1 hκ1).trans a3)
  exact mul_le_mul_of_nonneg_left (add_le_add a1 a2) (by linarith)

/-- **The mean of the best constants of the single exponents.** For laws near the two ends the best constant is relatively close to the
mean, uniformly in the law and in the ratio up to the ratio of the square. The mean is always a lower bound. -/
theorem exists_bestConst_le_integral (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (h4 : VolumeLogBrunnMinkowski 4) (hε : 0 < ε) :
    ∃ e₀ > 0, ∀ P : ExpLaw, (∀ᵐ q ∂P.law, q ≤ 1 + e₀ ∨ 3 - e₀ ≤ q) → ∀ κ, 0 < κ → κ ≤ 1 / √2 →
      ∫ q, bestConst (ExpLaw.single (expProj q)) κ ∂P.law ≤ bestConst P κ ∧
      bestConst P κ ≤ (1 + ε) * ∫ q, bestConst (ExpLaw.single (expProj q)) κ ∂P.law := by
  set δ := min (ε / 4) (1 / 4) with hδ
  have δ0 : 0 < δ := by positivity
  have δ1 : δ ≤ 1 / 4 := min_le_right _ _
  have δ2 : 4 * δ ≤ ε := by have := min_le_left (ε / 4) (1 / 4); linarith
  have d1 : 0 < 1 - δ := by linarith
  -- the comparison of the two bounds
  have key : ∀ {R I T : ℝ}, 0 ≤ I → (1 - δ) * R ≤ I → T ≤ (1 + δ) * R → T ≤ (1 + ε) * I := fun {R I T} hI h1 h2 => by
    have h3 : R ≤ I / (1 - δ) := (le_div_iff₀ d1).2 (by linarith)
    have h4 : (1 + δ) / (1 - δ) ≤ 1 + ε := by rw [div_le_iff₀ d1]; nlinarith
    calc T ≤ (1 + δ) * R := h2
      _ ≤ (1 + δ) * (I / (1 - δ)) := by gcongr
      _ = (1 + δ) / (1 - δ) * I := by ring
      _ ≤ _ := by gcongr
  obtain ⟨e₁, h1, l⟩ := (thinLowBound_two_div_pi hBM h4).ends_le_integral hBM h4 (by have := Real.pi_pos; positivity) le_rfl δ0
  obtain ⟨e₂, h2, r⟩ := exists_bestConst_ends_le hBM δ0
  obtain ⟨e₃, h3, r'⟩ := exists_bestConst_ends_le_crit hBM δ0
  refine ⟨min e₁ (min e₂ e₃), by positivity, fun P hP κ hκ hκ1 => ?_⟩
  have hκ2 := hκ1.trans_lt inv_sqrt_two_lt_one
  have m1 : min e₁ (min e₂ e₃) ≤ e₁ := min_le_left _ _
  have m2 : min e₁ (min e₂ e₃) ≤ e₂ := (min_le_right _ _).trans (min_le_left _ _)
  have m3 : min e₁ (min e₂ e₃) ≤ e₃ := (min_le_right _ _).trans (min_le_right _ _)
  have P1 : ∀ᵐ q ∂P.law, q ≤ 1 + e₁ ∨ 3 - e₁ ≤ q := hP.mono fun q hq => hq.imp (fun h => by linarith) fun h => by linarith
  have P2 : ∀ᵐ q ∂P.law, q ≤ 1 + e₂ ∨ 3 - e₂ ≤ q := hP.mono fun q hq => hq.imp (fun h => by linarith) fun h => by linarith
  have P3 : ∀ᵐ q ∂P.law, q ≤ 1 + e₃ ∨ 3 - e₃ ≤ q := hP.mono fun q hq => hq.imp (fun h => by linarith) fun h => by linarith
  have L : ∀ κ, 0 < κ → κ ≤ 1 / √2 → (1 - δ) * (highTerm P (sideRatio κ) + lowTerm P (sideRatio κ)) ≤
      ∫ q, bestConst (ExpLaw.single (expProj q)) κ ∂P.law := fun κ h h' => by
    have := l P P1 κ h h'
    rwa [pi_div_two_mul, one_mul] at this
  have I0 : ∀ κ, 0 < κ → κ < 1 → 0 ≤ ∫ q, bestConst (ExpLaw.single (expProj q)) κ ∂P.law := fun κ h h' =>
    integral_nonneg fun q => bestConst_nonneg hBM _ h.le h'
  refine ⟨integral_bestConst_le hBM P hκ.le hκ2, ?_⟩
  rcases hκ1.eq_or_lt with rfl | hκ3
  · exact key (I0 _ hκ hκ2) (ends_le_integral_crit hBM P (by linarith) L) (r' P P3)
  · exact key (I0 _ hκ hκ2) (L κ hκ hκ1) (r P P2 κ hκ hκ3)

/-- The quotient by the mean is uniformly close to one whenever the mean is positive. -/
theorem exists_abs_quotient_sub_one_le (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (h4 : VolumeLogBrunnMinkowski 4) (hε : 0 < ε) :
    ∃ e₀ > 0, ∀ P : ExpLaw, (∀ᵐ q ∂P.law, q ≤ 1 + e₀ ∨ 3 - e₀ ≤ q) → ∀ κ, 0 < κ → κ ≤ 1 / √2 →
      0 < ∫ q, bestConst (ExpLaw.single (expProj q)) κ ∂P.law →
      |bestConst P κ / (∫ q, bestConst (ExpLaw.single (expProj q)) κ ∂P.law) - 1| ≤ ε := by
  obtain ⟨e₀, he, h⟩ := exists_bestConst_le_integral hBM h4 hε
  refine ⟨e₀, he, fun P hP κ hκ hκ1 hI => ?_⟩
  obtain ⟨a, b⟩ := h P hP κ hκ hκ1
  have h1 := (one_le_div hI).2 a
  have h2 := (div_le_iff₀ hI).2 b
  rw [abs_le]; constructor <;> linarith

/-! ### The mass of the lower end tends to zero but its contribution does not -/

/-- The mass `c * t` at the exponent `1 + t` and the remaining mass at the exponent `3 - t`. -/
noncomputable def endsLaw (c t : ℝ) : ExpLaw := (pointLaw t).mix (lowPointLaw t) (projIcc 0 1 zero_le_one (c * t))

lemma tendsto_dMinus_mul : Tendsto (fun H => dMinus H * (H / Real.log H)) atTop (𝓝 (2 / Real.pi)) := by
  have hp := Real.pi_pos
  have u : Tendsto (fun H : ℝ => 2 / Real.pi * (1 + 1 / Real.log H)) atTop (𝓝 (2 / Real.pi)) := by
    have := ((tendsto_const_nhds (x := (1 : ℝ))).add (Real.tendsto_log_atTop.inv_tendsto_atTop)).const_mul (2 / Real.pi)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u ?_ ?_
  · filter_upwards [eventually_gt_atTop 1] with H hH
    have h0 : 0 < H := by linarith
    have L := Real.log_pos hH
    have h1 : 2 * Real.log H ≤ Real.log (1 + H ^ 2) := by
      have := Real.log_le_log (by positivity : 0 < H ^ 2) (by linarith : H ^ 2 ≤ 1 + H ^ 2)
      rw [Real.log_pow] at this; exact_mod_cast this
    have h2 : 0 ≤ H * Real.log (1 + H⁻¹ ^ 2) := mul_nonneg h0.le (Real.log_nonneg (by nlinarith [sq_nonneg H⁻¹]))
    have h3 : (2 * Real.log H / H) / Real.pi ≤ dMinus H := by unfold dMinus; gcongr; have := div_le_div_of_nonneg_right h1 h0.le; linarith
    calc 2 / Real.pi = (2 * Real.log H / H) / Real.pi * (H / Real.log H) := by field_simp
      _ ≤ _ := by gcongr
  · filter_upwards [eventually_gt_atTop 1] with H hH
    have h0 : 0 < H := by linarith
    have L := Real.log_pos hH
    calc _ ≤ 2 / Real.pi * (1 + 1 / Real.log H) * (Real.log H / H) * (H / Real.log H) := by have := dMinus_le hH; gcongr
      _ = _ := by field_simp

/-- **The two ends contribute at the same order** although the mass of the lower end tends to zero. -/
theorem tendsto_endsLaw (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (h4 : VolumeLogBrunnMinkowski 4) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ => bestConst (endsLaw c t) (expRatio t) / (t * Real.exp (1 / t) / Real.exp (1 / t ^ 2))) (𝓝[>] 0)
      (𝓝 (Real.pi / 3 + 2 * c / Real.pi)) := by
  have hp := Real.pi_pos
  have small : ∀ e₀ > (0 : ℝ), ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t ≤ 1 / 2 ∧ t ≤ e₀ ∧ c * t ≤ 1 := fun e₀ he => by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < min (1 / 2) (min e₀ (1 / c)) by positivity)] with t ht
    refine ⟨ht.1, ht.2.trans (min_le_left _ _), ht.2.trans ((min_le_right _ _).trans (min_le_left _ _)), ?_⟩
    have := ht.2.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ hc] at this; linarith
  have aeS : ∀ (q : Icc (1 : ℝ) 3) (p : ℝ → Prop), MeasurableSet {x | p x} → p q → ∀ᵐ x ∂(ExpLaw.single q).law, p x := fun q p hm h =>
    (ae_dirac_iff hm).2 h
  set M : ℝ → ℝ := fun t => t * Real.exp (1 / t) / Real.exp (1 / t ^ 2) with hM
  have M0 : ∀ t, 0 < t → 0 < M t := fun t h => by simp only [hM]; positivity
  -- the principal terms
  set A : ℝ → ℝ := fun t => (1 - c * t) * (dPlus (Real.exp (1 / t ^ 2)) * Real.exp (1 / t ^ 2)) +
    c * (dMinus (Real.exp (1 / t ^ 2)) * (Real.exp (1 / t ^ 2) / Real.log (Real.exp (1 / t ^ 2)))) * (1 - Real.exp (-(1 / t))) with hA
  have eA : ∀ t, 0 < t → t ≤ 1 / 2 → c * t ≤ 1 →
      highTerm (endsLaw c t) (sideRatio (expRatio t)) + lowTerm (endsLaw c t) (sideRatio (expRatio t)) = M t * A t := fun t h0 h1 h2 => by
    have hs : 0 < sideRatio (expRatio t) := by rw [sideRatio_expRatio]; positivity
    have ew : ((projIcc (0 : ℝ) 1 zero_le_one (c * t) : Icc (0 : ℝ) 1) : ℝ) = c * t := by rw [projIcc_of_mem _ ⟨by positivity, h2⟩]
    have e := expProj_eq (q := 3 - t) ⟨by linarith, by linarith⟩
    have e' := expProj_eq (q := 1 + t) ⟨by linarith, by linarith⟩
    have z1 : highTerm (lowPointLaw t) (sideRatio (expRatio t)) = 0 := highTerm_eq_zero (aeS _ (fun x => x < 2) measurableSet_Iio (by rw [e']; linarith)) _
    have z2 : lowTerm (pointLaw t) (sideRatio (expRatio t)) = 0 := by
      have : (pointLaw t).law.restrict (Iio 2) = 0 := by
        rw [Measure.restrict_eq_zero, pointLaw, ExpLaw.single, Measure.dirac_apply' _ measurableSet_Iio, indicator_of_notMem]
        rw [mem_Iio, e]; linarith
      rw [lowTerm, this, integral_zero_measure, mul_zero]
    have e1 : highTerm (pointLaw t) (sideRatio (expRatio t)) = dPlus (Real.exp (1 / t ^ 2)) * (t * Real.exp (1 / t)) := by
      rw [pointLaw, highTerm_single (by rw [e]; linarith), e, sideRatio_expRatio, ← Real.exp_mul]
      congr 3 <;> [ring; (field_simp; ring)]
    rw [endsLaw, highTerm_mix _ _ _ hs, lowTerm_mix _ _ _ hs, z1, z2, ew, e1, lowTerm_point h0 h1]
    have e2 : Real.exp (1 / t) * Real.exp (-(1 / t)) = 1 := by rw [← Real.exp_add]; simp
    simp only [hM, hA, Real.log_exp]
    have e3 : Real.exp (1 / t) * (1 - Real.exp (-(1 / t))) = Real.exp (1 / t) - 1 := by rw [mul_sub, e2, mul_one]
    rw [← e3]
    field_simp
    ring
  have T0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have Ti : Tendsto (fun t : ℝ => 1 / t) (𝓝[>] 0) atTop := by simpa only [one_div] using tendsto_inv_nhdsGT_zero (𝕜 := ℝ)
  have Ti2 : Tendsto (fun t : ℝ => 1 / t ^ 2) (𝓝[>] 0) atTop := by
    have := (tendsto_pow_atTop (α := ℝ) two_ne_zero).comp Ti
    refine this.congr fun t => ?_
    simp [Function.comp]
  have TE := Real.tendsto_exp_atTop.comp Ti2
  have TA : Tendsto A (𝓝[>] 0) (𝓝 (Real.pi / 3 + 2 * c / Real.pi)) := by
    have a1 : Tendsto (fun t : ℝ => 1 - c * t) (𝓝[>] 0) (𝓝 1) := by simpa using (T0.const_mul c).const_sub 1
    have a2 := tendsto_dPlus_mul.comp TE
    have a3 := (tendsto_dMinus_mul.comp TE).const_mul c
    have a4 : Tendsto (fun t : ℝ => 1 - Real.exp (-(1 / t))) (𝓝[>] 0) (𝓝 1) := by
      simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp Ti).const_sub 1)
    have := (a1.mul a2).add (a3.mul a4)
    rw [show 1 * (Real.pi / 3) + c * (2 / Real.pi) * 1 = Real.pi / 3 + 2 * c / Real.pi by ring] at this
    exact this
  have L0 : 0 < Real.pi / 3 + 2 * c / Real.pi := by positivity
  have pA : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < A t := TA.eventually (eventually_gt_nhds L0)
  have T1 : Tendsto (fun t : ℝ => bestConst (endsLaw c t) (expRatio t) / (M t * A t)) (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_div_of_rel ?_ fun ε hε => ?_
    · filter_upwards [small 1 one_pos, pA] with t ht h
      exact mul_pos (M0 t ht.1) h
    · obtain ⟨e₀, he, h⟩ := exists_bestConst_ends_asymp hBM h4 hε
      filter_upwards [small e₀ he] with t ht
      obtain ⟨t0, t1, t2, t3⟩ := ht
      rw [← eA t t0 t1 t3]
      have e := expProj_eq (q := 3 - t) ⟨by linarith, by linarith⟩
      have e' := expProj_eq (q := 1 + t) ⟨by linarith, by linarith⟩
      have ms : MeasurableSet {q : ℝ | q ≤ 1 + e₀ ∨ 3 - e₀ ≤ q} := measurableSet_Iic.union measurableSet_Ici
      refine h _ (ae_add_measure_iff.2 ⟨Measure.ae_smul_measure (aeS _ _ ms (Or.inr ?_)) _, Measure.ae_smul_measure (aeS _ _ ms (Or.inl ?_)) _⟩) _
        (expRatio_pos t) (expRatio_lt t0)
      · rw [e]; linarith
      · rw [e']; linarith
  have T2 := T1.mul TA
  rw [one_mul] at T2
  refine T2.congr' ?_
  filter_upwards [small 1 one_pos, pA] with t ht h
  have := M0 t ht.1
  show _ / (M t * A t) * A t = _ / M t
  field_simp

end InverseConstants
