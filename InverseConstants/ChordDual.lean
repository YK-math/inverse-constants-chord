/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module


public import InverseConstants.AreaDual
public import InverseConstants.Compare

@[expose] public section

/-!
# The dual estimate for the averaged chord integral

A symmetric perturbation of the logarithmic support function changes the averaged logarithmic chord integral at most
quadratically in the derivative norm. Consequently the dual norm of the difference of two observations is at most a constant
times the derivative distance.
-/

open Set Filter Topology MeasureTheory
open scoped NNReal Pointwise

namespace InverseConstants

variable {f g u v : Dir → ℝ} {K L : Set Plane} {k : ℝ}

lemma IsBody.logSupp_smul (hK : IsBody K) (a : ℝ) (θ : Dir) : logSupp (Real.exp a • K) θ = logSupp K θ + a := by
  have hK' := hK.exp_smul a
  have h1 := supp_le_of_subset hK' hK (s := a) subset_rfl θ
  have h2 := supp_le_of_subset hK hK' (s := -a) (by rw [smul_smul, ← Real.exp_add]; simp) θ
  have h3 : supp (Real.exp a • K) θ = Real.exp a * supp K θ := by
    refine le_antisymm h1 ?_
    have := mul_le_mul_of_nonneg_left h2 (Real.exp_pos a).le
    rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at this
  rw [logSupp, h3, Real.log_mul (Real.exp_pos a).ne' (hK.supp_pos θ).ne', Real.log_exp, add_comm]; rfl

lemma logDist_le_of_abs {s : ℝ} (hK : IsBody K) (hL : IsBody L) (h : ∀ θ, |logSupp L θ - logSupp K θ| ≤ s) : logDist K L ≤ s := by
  obtain ⟨i, j, -, -, e⟩ := exists_extreme (dirLip_sub hK hL).continuous
  rw [logDist, e]; linarith [(abs_le.1 (h i)).2, (abs_le.1 (h j)).1]

/-- The averaged functional is the average of the functionals of the single exponents. -/
lemma logChord_eq_integral (P : ExpLaw) (hK : IsBody K) :
    Integrable (fun q => logChord (ExpLaw.single (expProj q)).law K) P.law ∧
      logChord P.law K = ∫ q, logChord (ExpLaw.single (expProj q)).law K ∂P.law := by
  have e : (fun q => Real.log (chordInt q K) / (q + 1)) =ᵐ[P.law] fun q => logChord (ExpLaw.single (expProj q)).law K :=
    P.mem.mono fun q hq => by simp only [logChord_single, expProj_eq hq]
  exact ⟨(integrable_logChord P.mem hK).congr e, integral_congr_ae e⟩

set_option maxHeartbeats 1000000 in
-- many explicit estimates in one place
/-- The estimate for a single exponent, a body of size one and a perturbation of small size. -/
lemma exists_single_second_le (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (hk : 0 < k) :
    ∃ C > 0, ∀ {K : Set Plane}, IsBody K → Round k K → (∀ θ, logSupp K θ ≤ 0) → (∀ θ, Real.log k ≤ logSupp K θ) →
      ∀ {u : Dir → ℝ}, DirLip u → ∀ {s : ℝ}, 0 ≤ s → s ≤ 2 → (∀ θ, |u θ| ≤ s) → s ^ 2 ≤ Real.pi * slopeSq u → ∀ q : Icc (1 : ℝ) 3,
      logChord (ExpLaw.single q).law K - (logChord (ExpLaw.single q).law (wulff id fun θ => logSupp K θ + u θ) +
        logChord (ExpLaw.single q).law (wulff id fun θ => logSupp K θ - u θ)) / 2 ≤ C * slopeSq u := by
  have hp := Real.pi_pos
  have H := logFunctional_logChord (ExpLaw.single expOne) hBM
  obtain ⟨C₁, hC₁, h₁⟩ := exists_area_second_le hBM hk
  obtain ⟨C₂, hC₂, h₂⟩ := exists_deficit_le hBM (k := k * Real.exp (-4)) (by positivity)
  set r := k * Real.exp (-2) with hr
  have r0 : 0 < r := by positivity
  refine ⟨(r ^ 4 / 3888)⁻¹ * C₁ + C₂ * (C₁ + 4 * Real.pi), by positivity, fun {K} hK rK hi lo {u} hu {s} s0 s2 hs hsE q => ?_⟩
  have E0 := slopeSq_nonneg u
  have hu' := hu.continuous
  have hf := hK.continuous_logSupp
  have k1 := rK.le_one hK
  have r1 : r ≤ 1 := by
    have := mul_le_mul k1 (Real.exp_le_one_iff.2 (by norm_num : (-2 : ℝ) ≤ 0)) (Real.exp_pos _).le zero_le_one; linarith
  have area := h₁ hK rK hu
  have hA : IsBody (wulff id fun θ => logSupp K θ + u θ) := isBody_wulff_id (hf.add hu')
  have hB : IsBody (wulff id fun θ => logSupp K θ - u θ) := isBody_wulff_id (hf.sub hu')
  have up : ∀ {g : Dir → ℝ} (hg : Continuous g), ∀ θ, logSupp (wulff id g) θ ≤ g θ := fun hg θ => logSupp_wulff_le (isBody_wulff_id hg) θ
  have a1 := up (hf.add hu')
  have b1 := up (hf.sub hu')
  -- the lower bounds for the perturbed bodies
  have dn : ∀ {g : Dir → ℝ}, Continuous g → (∀ θ, logSupp K θ + -s ≤ g θ) → ∀ θ, logSupp K θ + -s ≤ logSupp (wulff id g) θ := fun {g} hg h θ => by
    have hB := isBody_wulff_id hg
    rw [← hK.logSupp_smul]
    refine Real.log_le_log ((hK.exp_smul _).supp_pos θ) (supp_mono (hK.exp_smul _) hB ?_ θ)
    conv_lhs => rw [← hK.wulff_logSupp]
    rw [smul_wulff]; exact wulff_mono h
  have a2 := dn (hf.add hu') fun θ => by simp only [Pi.add_apply]; linarith [(abs_le.1 (hs θ)).1]
  have b2 := dn (hf.sub hu') fun θ => by simp only [Pi.sub_apply]; linarith [(abs_le.1 (hs θ)).2]
  change ∀ θ, logSupp (wulff id fun θ => logSupp K θ + u θ) θ ≤ logSupp K θ + u θ at a1
  change ∀ θ, logSupp (wulff id fun θ => logSupp K θ - u θ) θ ≤ logSupp K θ - u θ at b1
  change ∀ θ, _ ≤ logSupp (wulff id fun θ => logSupp K θ + u θ) θ at a2
  change ∀ θ, _ ≤ logSupp (wulff id fun θ => logSupp K θ - u θ) θ at b2
  set A := wulff id fun θ => logSupp K θ + u θ with hAd
  set B := wulff id fun θ => logSupp K θ - u θ with hBd
  have rd : ∀ {X : Set Plane}, IsBody X → (∀ θ, logSupp X θ ≤ logSupp K θ + s) → (∀ θ, logSupp K θ + -s ≤ logSupp X θ) → Round (k * Real.exp (-4)) X :=
      fun {X} hX h1 h2 θ φ => by
    rw [← hX.exp_logSupp θ, ← hX.exp_logSupp φ, ← Real.exp_log hk, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [h1 θ, h2 φ, rK.log_le hK hk θ φ])
  have rA := rd hA (fun θ => by linarith [a1 θ, (abs_le.1 (hs θ)).2]) a2
  have rB := rd hB (fun θ => by linarith [b1 θ, (abs_le.1 (hs θ)).1]) b2
  have hδ : logDist A B ≤ 2 * s := logDist_le_of_abs hA hB fun θ => by
    have h1 := abs_le.1 (hs θ)
    rw [abs_le]; constructor <;> linarith [a1 θ, a2 θ, b1 θ, b2 θ, h1.1, h1.2]
  -- the midpoint of the perturbed bodies
  have hW : IsBody (wulff id (interp (logSupp A) (logSupp B) (1 / 2))) :=
    isBody_wulff_id (continuous_interp hA.continuous_logSupp hB.continuous_logSupp (1 / 2))
  have WK : wulff id (interp (logSupp A) (logSupp B) (1 / 2)) ⊆ K := by
    conv_rhs => rw [← hK.wulff_logSupp]
    exact wulff_mono fun θ => by unfold interp; linarith [a1 θ, b1 θ]
  have ball : Metric.closedBall (0 : Plane) r ⊆ wulff id (interp (logSupp A) (logSupp B) (1 / 2)) :=
    closedBall_subset_wulff fun θ => by
      rw [← Real.log_le_iff_le_exp r0, hr, Real.log_mul hk.ne' (Real.exp_pos _).ne', Real.log_exp]
      unfold interp; linarith [a2 θ, b2 θ, lo θ]
  have bd : ∀ x ∈ K, ‖x‖ ≤ 3 := fun x hx => by
    obtain ⟨θ, hθ⟩ := exists_proj_eq_norm x
    rw [← hθ]
    have h1 := hK.proj_le_supp hx θ
    rw [← hK.exp_logSupp] at h1
    linarith [Real.exp_le_one_iff.2 (hi θ)]
  have inc := (chord_area_increment hW hK r0 r1 ball WK bd q).2
  have dA : deficit areaFun A B = areaFun (wulff id (interp (logSupp A) (logSupp B) (1 / 2))) - (areaFun A + areaFun B) / 2 := rfl
  have dq : deficit (logChord (ExpLaw.single q).law) A B =
    logChord (ExpLaw.single q).law (wulff id (interp (logSupp A) (logSupp B) (1 / 2))) -
      (logChord (ExpLaw.single q).law A + logChord (ExpLaw.single q).law B) / 2 := rfl
  have d0 : 0 ≤ deficit areaFun A B := H.deficit_nonneg hA hB
  have mA : areaFun (wulff id (interp (logSupp A) (logSupp B) (1 / 2))) ≤ areaFun K := H.mono hW hK WK
  have e2 := h₂ hA hB rA rB q
  have δ0 := hA.logDist_nonneg hB
  have δ2 : logDist A B ^ 2 ≤ 4 * Real.pi * slopeSq u := by
    have := pow_le_pow_left₀ δ0 hδ 2; linarith
  have lq : ((q : ℝ) - 1) * (3 - q) ≤ 1 := by nlinarith [sq_nonneg ((q : ℝ) - 2)]
  have t1 : ((q : ℝ) - 1) * (3 - q) * logDist A B ^ 2 ≤ 4 * Real.pi * slopeSq u := by
    have := mul_le_mul_of_nonneg_right lq (sq_nonneg (logDist A B)); linarith
  have t2 : deficit areaFun A B ≤ C₁ * slopeSq u := by linarith
  have t3 := mul_le_mul_of_nonneg_left (add_le_add t2 t1) hC₂.le
  have c0 : 0 < r ^ 4 / 3888 := by positivity
  have t4 : logChord (ExpLaw.single q).law K - logChord (ExpLaw.single q).law (wulff id (interp (logSupp A) (logSupp B) (1 / 2))) ≤
      (r ^ 4 / 3888)⁻¹ * (C₁ * slopeSq u) := by
    rw [← mul_le_mul_iff_of_pos_left c0, ← mul_assoc, mul_inv_cancel₀ c0.ne', one_mul]
    linarith
  linarith

/-- **The averaged chord integral changes at most quadratically under a symmetric perturbation.** -/
theorem exists_second_le (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (hk : 0 < k) :
    ∃ C > 0, ∀ {K : Set Plane}, IsBody K → Round k K → ∀ {u : Dir → ℝ}, DirLip u → ∀ P : ExpLaw,
      logChord P.law K - (logChord P.law (wulff id fun θ => logSupp K θ + u θ) +
        logChord P.law (wulff id fun θ => logSupp K θ - u θ)) / 2 ≤ C * slopeSq u := by
  have hp := Real.pi_pos
  obtain ⟨C, hC, h⟩ := exists_single_second_le hBM hk
  refine ⟨C + 2, by positivity, fun {K} hK rK {u} hu P => ?_⟩
  have H := logFunctional_logChord P hBM
  have hf := hK.continuous_logSupp
  have E0 := slopeSq_nonneg u
  have CE := mul_nonneg hC.le E0
  -- normalize the perturbation and the body
  set z := u ((0 : ℝ) : Dir) with hz
  obtain ⟨i, -, hi, -, -⟩ := exists_extreme hf
  set m := logSupp K i with hm
  set w : Dir → ℝ := fun θ => u θ + -z with hw
  have Lw : DirLip w := hu.add_const _
  have Ew : slopeSq w = slopeSq u := slopeSq_add_const _ _
  set s := Real.sqrt (Real.pi * slopeSq u) with hs
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  have s2 : s ^ 2 = Real.pi * slopeSq u := Real.sq_sqrt (by positivity)
  have ws : ∀ θ, |w θ| ≤ s := fun θ => by
    have := hu.sq_sub_le θ ((0 : ℝ) : Dir)
    simp only [hw]; rw [← sub_eq_add_neg]; exact Real.abs_le_sqrt this
  have sh : ∀ {f : Dir → ℝ}, Continuous f → ∀ a, logChord P.law (wulff id fun θ => f θ + a) = logChord P.law (wulff id f) + a :=
    fun hf a => H.wulff_add hf a
  have hK' := hK.exp_smul (-m)
  have lK : ∀ θ, logSupp (Real.exp (-m) • K) θ = logSupp K θ + -m := hK.logSupp_smul (-m)
  have e0 : logChord P.law (Real.exp (-m) • K) = logChord P.law K + -m := H.dilate hK _
  have e1 : logChord P.law (wulff id fun θ => logSupp (Real.exp (-m) • K) θ + w θ) =
      logChord P.law (wulff id fun θ => logSupp K θ + u θ) + (-m + -z) := by
    rw [← sh (f := fun θ => logSupp K θ + u θ) (hf.add hu.continuous)]; congr 2; funext θ; rw [lK]; simp only [hw]; ring
  have e2 : logChord P.law (wulff id fun θ => logSupp (Real.exp (-m) • K) θ - w θ) =
      logChord P.law (wulff id fun θ => logSupp K θ - u θ) + (-m + z) := by
    rw [← sh (f := fun θ => logSupp K θ - u θ) (hf.sub hu.continuous)]; congr 2; funext θ; rw [lK]; simp only [hw]; ring
  have key : logChord P.law (Real.exp (-m) • K) - (logChord P.law (wulff id fun θ => logSupp (Real.exp (-m) • K) θ + w θ) +
      logChord P.law (wulff id fun θ => logSupp (Real.exp (-m) • K) θ - w θ)) / 2 ≤ (C + 2) * slopeSq u := by
    have hf' := hK'.continuous_logSupp
    rcases le_or_gt 1 (slopeSq u) with h1 | h1
    · have a1 := H.abs_sub_le (f := fun θ => logSupp (Real.exp (-m) • K) θ + w θ) (g := logSupp (Real.exp (-m) • K))
        (hf'.add Lw.continuous) hf' (s := s) fun θ => by simpa using ws θ
      have a2 := H.abs_sub_le (f := fun θ => logSupp (Real.exp (-m) • K) θ - w θ) (g := logSupp (Real.exp (-m) • K))
        (hf'.sub Lw.continuous) hf' (s := s) fun θ => by simpa using ws θ
      rw [hK'.wulff_logSupp] at a1 a2
      have : s ≤ 2 * slopeSq u := le_of_sq_le_sq (by nlinarith [Real.pi_le_four]) (by linarith)
      linarith [(abs_le.1 a1).1, (abs_le.1 a2).1]
    · have s3 : s ≤ 2 := le_of_sq_le_sq (by nlinarith [Real.pi_le_four]) (by norm_num)
      have rK' : Round k (Real.exp (-m) • K) := fun θ φ => by
        rw [← hK'.exp_logSupp θ, ← hK'.exp_logSupp φ, lK, lK, Real.exp_add, Real.exp_add, hK.exp_logSupp, hK.exp_logSupp, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (rK θ φ) (Real.exp_pos _).le
      have g := h hK' rK' (fun θ => by rw [lK]; linarith [hi θ]) (fun θ => by rw [lK]; linarith [rK.log_le hK hk i θ]) Lw s0 s3 ws
        (by rw [Ew, s2])
      rw [Ew] at g
      have b1 : IsBody (wulff id fun θ => logSupp (Real.exp (-m) • K) θ + w θ) := isBody_wulff_id (hf'.add Lw.continuous)
      have b2 : IsBody (wulff id fun θ => logSupp (Real.exp (-m) • K) θ - w θ) := isBody_wulff_id (hf'.sub Lw.continuous)
      obtain ⟨i0, j0⟩ := logChord_eq_integral P hK'
      obtain ⟨i1, j1⟩ := logChord_eq_integral P b1
      obtain ⟨i2, j2⟩ := logChord_eq_integral P b2
      have i3 : Integrable (fun q => (logChord (ExpLaw.single (expProj q)).law (wulff id fun θ => logSupp (Real.exp (-m) • K) θ + w θ) +
          logChord (ExpLaw.single (expProj q)).law (wulff id fun θ => logSupp (Real.exp (-m) • K) θ - w θ)) / 2) P.law := (i1.add i2).div_const 2
      rw [j0, j1, j2, ← integral_add i1 i2, ← integral_div, ← integral_sub i0 i3]
      have := integral_mono (μ := P.law) (i0.sub i3) (integrable_const (C * slopeSq u)) fun q => g (expProj q)
      rw [integral_const, probReal_univ, one_smul] at this
      refine this.trans (by linarith)
  rw [e0, e1, e2] at key
  linarith

end InverseConstants
