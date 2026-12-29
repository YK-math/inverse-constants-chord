/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module


public import InverseConstants.ShapeArea

@[expose] public section

/-!
# Symmetric perturbations of the logarithmic support function

The averaged logarithmic chord integral of a body changes at most quadratically, in the derivative norm, under a symmetric
perturbation of the logarithmic support function. The constant depends only on the ratio of the body.
-/

open Set Filter Topology MeasureTheory
open scoped NNReal Pointwise

namespace InverseConstants

variable {f g u v : Dir → ℝ} {K L : Set Plane} {k : ℝ}

lemma LogFunctional.wulff_add {Φ : Set Plane → ℝ} {η : Set Plane → Measure Dir} (H : LogFunctional Φ η) (hf : Continuous f) (a : ℝ) :
    Φ (wulff id fun θ => f θ + a) = Φ (wulff id f) + a := by rw [wulff_id_add, H.dilate (isBody_wulff_id hf)]

lemma sq_le_volume_wulff (hf : Continuous f) {r : ℝ} (hr : 0 ≤ r) (h : ∀ θ, r ≤ Real.exp (f θ)) : r ^ 2 ≤ (volume (wulff id f)).toReal := by
  have h1 := ENNReal.toReal_mono (isBody_wulff_id hf).volume_ne_top (measure_mono (μ := volume) (closedBall_subset_wulff (u := id) h))
  refine le_trans ?_ h1
  rw [EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal Real.pi_pos.le]
  nlinarith [Real.pi_gt_three, sq_nonneg r]

/-- The two-sided estimate for the quadratic form. -/
lemma angForm_pair_ge {F : ℝ → ℝ} {w : ℝ → ℝ} (hF : PerLip F) (hw : PerLip w) {N s : ℝ} (hF0 : ∀ t, F t ≤ 0) (hN : 1 ≤ N)
    (hFN : ∀ t, DifferentiableAt ℝ F t → |deriv F t| ≤ N) (hs : ∀ t, |w t| ≤ s) (hs2 : s ≤ 2) :
    2 * angForm (fun t => Real.exp (F t)) -
        8 * Real.exp 4 * N ^ 2 * ((∫ θ in (0 : ℝ)..Real.pi, w θ ^ 2) + ∫ θ in (0 : ℝ)..Real.pi, deriv w θ ^ 2) ≤
      angForm (fun t => Real.exp (F t + w t)) + angForm (fun t => Real.exp (F t - w t)) := by
  have i : ∀ {h : ℝ → ℝ}, PerLip h → IntervalIntegrable (fun θ => h θ ^ 2 - deriv h θ ^ 2) volume 0 Real.pi := fun hh =>
    ((hh.continuous.pow 2).intervalIntegrable _ _).sub (hh.ii_deriv_sq _ _)
  have i1 : IntervalIntegrable (fun θ => w θ ^ 2) volume 0 Real.pi := (hw.continuous.pow 2).intervalIntegrable _ _
  have i2 := hw.ii_deriv_sq 0 Real.pi
  have p1 := (hF.add hw).exp
  have p2 := (hF.sub hw).exp
  unfold angForm
  rw [← intervalIntegral.integral_add i1 i2, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub ((i hF.exp).const_mul _) ((i1.add i2).const_mul _), ← intervalIntegral.integral_add (i p1) (i p2)]
  refine intervalIntegral.integral_mono_ae Real.pi_pos.le (((i hF.exp).const_mul _).sub ((i1.add i2).const_mul _)) ((i p1).add (i p2)) ?_
  filter_upwards [hF.ae_diff, hw.ae_diff] with θ a b
  have d0 : deriv (fun t => Real.exp (F t)) θ = _ := a.hasDerivAt.exp.deriv
  have d1 : deriv (fun t => Real.exp (F t + w t)) θ = _ := (a.hasDerivAt.add b.hasDerivAt).exp.deriv
  have d2 : deriv (fun t => Real.exp (F t - w t)) θ = _ := (a.hasDerivAt.sub b.hasDerivAt).exp.deriv
  simp only [d0, d1, d2]
  exact pair_form_ge (hF0 θ) ((hs θ).trans hs2) hN (hFN θ a)

set_option maxHeartbeats 1000000 in
-- many explicit estimates in one place
/-- **The area changes at most quadratically under a symmetric perturbation.** -/
theorem exists_area_second_le (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (hk : 0 < k) :
    ∃ C > 0, ∀ {K : Set Plane}, IsBody K → Round k K → ∀ {u : Dir → ℝ}, DirLip u →
      areaFun K - (areaFun (wulff id fun θ => logSupp K θ + u θ) + areaFun (wulff id fun θ => logSupp K θ - u θ)) / 2 ≤ C * slopeSq u := by
  have hp := Real.pi_pos
  have H := logFunctional_logChord (ExpLaw.single expOne) hBM
  have sh : ∀ {f : Dir → ℝ}, Continuous f → ∀ a, areaFun (wulff id fun θ => f θ + a) = areaFun (wulff id f) + a := fun hf a => H.wulff_add hf a
  set Q := Real.exp 4 with hQ
  set j := (k * Real.exp (-2)) ^ 2 with hj
  have j0 : 0 < j := by positivity
  set C := (8 * Q * k⁻¹ ^ 2 * (Real.pi ^ 2 + 1) + 8 * Q ^ 2 * Real.pi ^ 3) / j ^ 2 with hC
  refine ⟨C + 2, by positivity, fun {K} hK rK {u} hu => ?_⟩
  -- the case of a perturbation of small size
  have main : ∀ {w : Dir → ℝ}, DirLip w → ∀ {s : ℝ}, 0 ≤ s → (∀ θ, |w θ| ≤ s) → s ^ 2 ≤ Real.pi * slopeSq w →
      areaFun K - (areaFun (wulff id fun θ => logSupp K θ + w θ) + areaFun (wulff id fun θ => logSupp K θ - w θ)) / 2 ≤
        (C + 2) * slopeSq w := fun {w} hw {s} s0 hs hs2 => by
    have hf := hK.continuous_logSupp
    have E0 := slopeSq_nonneg w
    set E := slopeSq w with hE
    have C0 : 0 ≤ C := by positivity
    rcases le_or_gt 1 E with h1 | h1
    · have a1 := H.abs_sub_le (f := fun θ => logSupp K θ + w θ) (g := logSupp K) (hf.add hw.continuous) hf (s := s) fun θ => by
        simpa using hs θ
      have a2 := H.abs_sub_le (f := fun θ => logSupp K θ - w θ) (g := logSupp K) (hf.sub hw.continuous) hf (s := s) fun θ => by
        simpa using hs θ
      rw [hK.wulff_logSupp] at a1 a2
      have : s ≤ 2 * E := le_of_sq_le_sq (by nlinarith [Real.pi_le_four]) (by linarith)
      have := mul_nonneg C0 E0
      linarith [(abs_le.1 a1).1, (abs_le.1 a2).1]
    have s2 : s ≤ 2 := le_of_sq_le_sq (by nlinarith [Real.pi_le_four]) (by norm_num)
    have k1 := rK.le_one hK
    obtain ⟨i, -, hi, -, -⟩ := exists_extreme hf
    set m := logSupp K i with hm
    set F : Dir → ℝ := fun θ => logSupp K θ + -m with hFd
    have LF : DirLip F := hK.dirLip_logSupp.add_const _
    have F0 : ∀ θ, F θ ≤ 0 := fun θ => by simp only [hFd]; linarith [hi θ]
    have F1 : ∀ θ, Real.log k ≤ F θ := fun θ => by simp only [hFd]; linarith [rK.log_le hK hk i θ]
    have c0 := LF.continuous
    have c1 : Continuous fun θ => F θ + w θ := c0.add hw.continuous
    have c2 : Continuous fun θ => F θ - w θ := c0.sub hw.continuous
    have e0 : areaFun (wulff id F) = areaFun K + -m := by rw [hFd, sh hf, hK.wulff_logSupp]
    have e1 : areaFun (wulff id fun θ => F θ + w θ) = areaFun (wulff id fun θ => logSupp K θ + w θ) + -m := by
      rw [← sh (f := fun θ => logSupp K θ + w θ) (hf.add hw.continuous)]; congr 2; funext θ; simp only [hFd]; ring
    have e2 : areaFun (wulff id fun θ => F θ - w θ) = areaFun (wulff id fun θ => logSupp K θ - w θ) + -m := by
      rw [← sh (f := fun θ => logSupp K θ - w θ) (hf.sub hw.continuous)]; congr 2; funext θ; simp only [hFd]; ring
    have b0 := isBody_wulff_id c0
    have b1 := isBody_wulff_id c1
    have b2 := isBody_wulff_id c2
    set V := (volume (wulff id F)).toReal with hV
    set a := (volume (wulff id fun θ => F θ + w θ)).toReal with ha
    set b := (volume (wulff id fun θ => F θ - w θ)).toReal with hb
    have eV : angForm (fun t : ℝ => Real.exp (F (t : Dir))) = V := by
      rw [hV, hFd, wulff_id_add, hK.wulff_logSupp, toReal_volume_smul]; exact hK.angForm_exp _
    have Vpi : V ≤ Real.pi := by
      rw [← eV]
      have := (PerLip.exp LF).angForm_le (M := 1) fun t => by rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.2 (F0 _)
      linarith
    have V0 : 0 ≤ V := ENNReal.toReal_nonneg
    have lo : ∀ {f : Dir → ℝ}, Continuous f → (∀ θ, Real.log k - 2 ≤ f θ) → j ≤ (volume (wulff id f)).toReal := fun {f} hf h =>
      sq_le_volume_wulff hf (by positivity) fun θ => by
        rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul hk.ne' (Real.exp_pos _).ne', Real.log_exp]; linarith [h θ]
    have jV : j ≤ V := lo c0 fun θ => by linarith [F1 θ]
    have ja : j ≤ a := lo c1 fun θ => by linarith [F1 θ, (abs_le.1 (hs θ)).1]
    have jb : j ≤ b := lo c2 fun θ => by linarith [F1 θ, (abs_le.1 (hs θ)).2]
    have j1 : j ≤ 1 := pow_le_one₀ (by positivity) (by
      have := mul_le_mul k1 (Real.exp_le_one_iff.2 (by norm_num : (-2 : ℝ) ≤ 0)) (Real.exp_pos _).le zero_le_one; linarith)
    -- the sum
    have sum := angForm_pair_ge (F := fun t : ℝ => F (t : Dir)) (w := fun t : ℝ => w (t : Dir)) LF hw (N := k⁻¹) (s := s) (fun t => F0 _)
      ((one_le_inv₀ hk).2 k1) (fun t ht => by
        have h2 : (fun t : ℝ => F (t : Dir)) = fun t : ℝ => logSupp K (t : Dir) + -m := rfl
        have h3 : DifferentiableAt ℝ (fun t : ℝ => logSupp K (t : Dir)) t := by
          have := ht.sub_const (-m); simpa [hFd] using this
        rw [h2, deriv_add_const]; exact hK.abs_deriv_logSupp_le hk rK h3) (fun t => hs _) s2
    have q1 := angForm_exp_le (F := fun θ => F θ + w θ) (LF.add hw)
    have q2 := angForm_exp_le (F := fun θ => F θ - w θ) (LF.sub hw)
    have iw : ∫ θ in (0 : ℝ)..Real.pi, w (θ : Dir) ^ 2 ≤ Real.pi ^ 2 * E := by
      have h2 : ∫ θ in (0 : ℝ)..Real.pi, w (θ : Dir) ^ 2 ≤ ∫ _ in (0 : ℝ)..Real.pi, s ^ 2 :=
        intervalIntegral.integral_mono_on hp.le (((PerLip.continuous hw).pow 2).intervalIntegrable _ _) intervalIntegrable_const
          fun θ _ => sq_le_sq' (by linarith [(abs_le.1 (hs θ)).1]) (abs_le.1 (hs θ)).2
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h2
      have := mul_le_mul_of_nonneg_left hs2 hp.le
      linarith
    have P : 2 * V - a - b ≤ 8 * Q * k⁻¹ ^ 2 * (Real.pi ^ 2 + 1) * E := by
      rw [eV] at sum
      have h2 : ∫ θ in (0 : ℝ)..Real.pi, deriv (fun t : ℝ => w (t : Dir)) θ ^ 2 = E := rfl
      rw [h2] at sum
      have := mul_le_mul_of_nonneg_left iw (show 0 ≤ 8 * Q * k⁻¹ ^ 2 by positivity)
      linarith
    -- the individual terms
    have near : ∀ {f : Dir → ℝ}, Continuous f → (∀ θ, |f θ - F θ| ≤ s) → ((volume (wulff id f)).toReal - V) ^ 2 ≤ 4 * Q ^ 2 * Real.pi ^ 3 * E :=
        fun {f} hf h => by
      have g1 : (volume (wulff id f)).toReal ≤ Real.exp s ^ 2 * V := by
        rw [hV, ← toReal_volume_smul, ← wulff_id_add]
        exact ENNReal.toReal_mono (isBody_wulff_id (c0.add_const s)).volume_ne_top
          (measure_mono (wulff_mono fun θ => by linarith [(abs_le.1 (h θ)).2]))
      have g2 : Real.exp (-s) ^ 2 * V ≤ (volume (wulff id f)).toReal := by
        rw [hV, ← toReal_volume_smul, ← wulff_id_add]
        exact ENNReal.toReal_mono (isBody_wulff_id hf).volume_ne_top
          (measure_mono (wulff_mono fun θ => by linarith [(abs_le.1 (h θ)).1]))
      rw [← Real.exp_natCast_mul] at g1 g2
      have g3 := (abs_le.1 (abs_exp_sub_one_le_mul (((2 : ℕ) : ℝ) * s))).2
      have g4 := Real.add_one_le_exp (((2 : ℕ) : ℝ) * -s)
      push_cast at g1 g2 g3 g4
      rw [abs_of_nonneg (by linarith)] at g3
      have g5 : Real.exp (2 * s) ≤ Q := Real.exp_le_exp.2 (by linarith)
      have Q1 : 1 ≤ Q := Real.one_le_exp (by norm_num)
      have g6 : 2 * s * Real.exp (2 * s) ≤ 2 * s * Q := mul_le_mul_of_nonneg_left g5 (by linarith)
      have g7 : 2 * s * Q * V ≤ 2 * s * Q * Real.pi := mul_le_mul_of_nonneg_left Vpi (by positivity)
      have g8 : 2 * s * V ≤ 2 * s * Q * V := by
        have := mul_le_mul_of_nonneg_left Q1 (show 0 ≤ 2 * s * V by positivity); linarith
      have g9 : |(volume (wulff id f)).toReal - V| ≤ 2 * s * Q * Real.pi := by
        rw [abs_le]; constructor <;> nlinarith
      have := pow_le_pow_left₀ (abs_nonneg _) g9 2
      rw [sq_abs] at this
      have h3 := mul_le_mul_of_nonneg_left hs2 (show 0 ≤ 4 * Q ^ 2 * Real.pi ^ 2 by positivity)
      linarith
    have n1 := near c1 fun θ => by simpa using hs θ
    have n2 := near c2 fun θ => by simpa using hs θ
    have L0 := log_mid_le j0 j1 ja jb jV (by positivity) P
    have L1 : 2 * Real.log V - Real.log a - Real.log b ≤ C * E := by
      refine L0.trans ?_
      rw [hC, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      linarith
    have lg : ∀ {X : Set Plane}, IsBody X → areaFun X = (Real.log Real.pi + Real.log (volume X).toReal) / 2 := fun hX => by
      rw [areaFun_eq hX, Real.log_mul hp.ne' hX.volume_toReal_pos.ne']
    have l0 := lg b0
    have l1 := lg b1
    have l2 := lg b2
    have := mul_nonneg C0 E0
    linarith
  -- the general case
  set z := u ((0 : ℝ) : Dir) with hz
  have E0 := slopeSq_nonneg u
  have hu' := hu.add_const (-z)
  have h := main hu' (s := Real.sqrt (Real.pi * slopeSq u)) (Real.sqrt_nonneg _)
    (fun θ => by have := hu.sq_sub_le θ ((0 : ℝ) : Dir); rw [← sub_eq_add_neg]; exact Real.abs_le_sqrt this)
    (by rw [slopeSq_add_const, Real.sq_sqrt (by positivity)])
  rw [slopeSq_add_const] at h
  have hf := hK.continuous_logSupp
  have e1 : areaFun (wulff id fun θ => logSupp K θ + (u θ + -z)) = areaFun (wulff id fun θ => logSupp K θ + u θ) + -z := by
    rw [← sh (f := fun θ => logSupp K θ + u θ) (hf.add hu.continuous)]; congr 2; funext θ; ring
  have e2 : areaFun (wulff id fun θ => logSupp K θ - (u θ + -z)) = areaFun (wulff id fun θ => logSupp K θ - u θ) + z := by
    rw [← sh (f := fun θ => logSupp K θ - u θ) (hf.sub hu.continuous)]; congr 2; funext θ; ring
  rw [e1, e2] at h
  linarith

end InverseConstants
