/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.RayCurv

/-!
# The lower bound of the second variation by the losses along the rays
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal Pointwise

namespace InverseConstants

variable {ι : Type} [Fintype ι] {u v : ι → Dir} {α c z ε : ι → ℝ} {e : ℝ} {K : Set Plane} {S : Plane ≃L[ℝ] Plane}

lemma IsBody.measurable_rayInt (hK : IsBody K) (e : ℝ) : Measurable fun r => rayInt e K (rayP r) := by
  have : StronglyMeasurable (Function.uncurry fun r x : ℝ => rayDens e K (rayP r) x) := by
    refine Measurable.stronglyMeasurable ?_
    unfold rayDens Function.uncurry
    exact Measurable.mul (by fun_prop) (hK.measurable_covR.comp (by fun_prop))
  exact this.integral_prod_right.measurable

lemma measurable_rayAvg {g : Plane → ℝ} (gm : Measurable g) (e : ℝ) :
    Measurable fun r => ∫ x, Real.exp (e * x) * g (Real.exp x • rayP r) := by
  have : StronglyMeasurable (Function.uncurry fun r x : ℝ => Real.exp (e * x) * g (Real.exp x • rayP r)) := by
    refine Measurable.stronglyMeasurable ?_
    unfold Function.uncurry
    exact Measurable.mul (by fun_prop) (gm.comp (by fun_prop))
  exact this.integral_prod_right.measurable

lemma measurable_weight (S : Plane ≃L[ℝ] Plane) (β : ℝ) : Measurable fun r => ‖S (rayP r)‖ ^ (-β) := by fun_prop

/-- The mixture of the integrals along the rays is finite. -/
lemma integrable_weight_rayInt (he : 0 < e) (he1 : e < 1) (hK : IsBody K) (hS : IsBody (S '' K)) (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) :
    Integrable (fun r => ‖S (rayP r)‖ ^ (-(2 - e)) * rayInt e K (rayP r)) ∧
      (linEn (2 - e) S K).toReal = 2 * ∫ r, ‖S (rayP r)‖ ^ (-(2 - e)) * rayInt e K (rayP r) := by
  have h := linEn_eq_ray hK (β := 2 - e) (by linarith) S
  have hs := (linEn_spec (β := 2 - e) (S := S) (by linarith) ⟨1 + e, by constructor <;> linarith⟩ (by simp; ring) hK.measurableSet hS).2.1
  rw [show 2 - (2 - e) = e by ring] at h
  have p : ∀ r, 0 ≤ ‖S (rayP r)‖ ^ (-(2 - e)) * rayInt e K (rayP r) := fun r => mul_nonneg (by positivity) (rayInt_nonneg _ _ _)
  have m := (measurable_weight S (2 - e)).mul (hK.measurable_rayInt e)
  have I : Integrable (fun r => ‖S (rayP r)‖ ^ (-(2 - e)) * rayInt e K (rayP r)) := by
    refine ⟨m.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ p)]
    rw [h] at hs
    exact lt_of_le_of_lt (le_mul_of_one_le_left' (by norm_num)) hs
  refine ⟨I, ?_⟩
  rw [h, ← ofReal_integral_eq_lintegral_ofReal I (ae_of_all _ p), ENNReal.toReal_mul, ENNReal.toReal_ofReal (integral_nonneg p)]
  simp

lemma le_log_quotient {M0 Mp Mm a t L : ℝ} (h0 : 0 < M0) (hp : 0 < Mp) (hm : 0 < Mm) (ht : 0 < t)
    (h : 1 / 2 * (Real.exp (-(a * t)) * Mp + Real.exp (a * t) * Mm) ≤ M0 - t ^ 2 / 2 * L) :
    L ≤ (2 * Real.log (2 * M0) - Real.log (2 * Mm) - Real.log (2 * Mp)) / t ^ 2 * M0 := by
  have t2 : 0 < t ^ 2 := by positivity
  rw [Real.log_mul two_ne_zero h0.ne', Real.log_mul two_ne_zero hp.ne', Real.log_mul two_ne_zero hm.ne']
  have e1 := Real.log_le_sub_one_of_pos (show 0 < Real.exp (-(a * t)) * Mp / M0 by positivity)
  have e2 := Real.log_le_sub_one_of_pos (show 0 < Real.exp (a * t) * Mm / M0 by positivity)
  rw [Real.log_div (by positivity) h0.ne', Real.log_mul (Real.exp_pos _).ne' hp.ne', Real.log_exp] at e1
  rw [Real.log_div (by positivity) h0.ne', Real.log_mul (Real.exp_pos _).ne' hm.ne', Real.log_exp] at e2
  have e3 : Real.exp (-(a * t)) * Mp / M0 + Real.exp (a * t) * Mm / M0 ≤ 2 - t ^ 2 * L / M0 := by
    rw [← add_div, div_le_iff₀ h0, sub_mul, div_mul_cancel₀ _ h0.ne']; linarith
  have e4 : t ^ 2 * L / M0 ≤ 2 * Real.log M0 - Real.log Mm - Real.log Mp := by linarith
  rw [div_le_iff₀ h0] at e4
  rw [div_mul_eq_mul_div, le_div_iff₀ t2]
  linarith

set_option maxHeartbeats 1000000 in
-- the two parts of the weight are treated by dominated convergence
/-- **The second variation is bounded below by the losses along the rays minus the variance.** -/
theorem ray_curv (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (he : 0 < e) (he1 : e < 1) (q : Icc (1 : ℝ) 3) (hq : (q : ℝ) = 1 + e)
    (hP : IsPolygon u c) (H : IsNet α u c) (hz : ∀ i, |z i| ≤ 2) (HS : IsImage S u v ε) {W1 W2 : ℝ → ℝ} (m1 : Measurable W1)
    (m2 : Measurable W2) (h1 : ∀ r, 0 ≤ W1 r) (h2 : ∀ r, 0 ≤ W2 r) (hW : ∀ r, W1 r + W2 r = ‖S (rayP r)‖ ^ (-(2 - e)))
    {g : Plane → ℝ} {C : ℝ} (hC : 0 ≤ C) (gm : Measurable g) (g0 : ∀ d, 0 ≤ g d) (gC : ∀ d, g d ≤ C * covR (wulff u c) d)
    (hG : ∀ d, CutOpen u c d → ∀ ρ : ℝ, g d ≤ ∑ i, edgeLen α u (cutC u c d) i * proj (u i) d * (z i - ρ) ^ 2) {G2 : ℝ}
    (hG2 : ∀ η > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ), G2 - η ≤ (2 * (∫ r, W2 r * rayInt e (wulff u c) (rayP r)) -
      (∫ r, W2 r * rayInt e (wulff u (lineC c z t)) (rayP r)) - ∫ r, W2 r * rayInt e (wulff u (lineC c z (-t))) (rayP r)) / t ^ 2) (a : ℝ) :
    (∫ r, W1 r * ∫ x, Real.exp (e * x) * g (Real.exp x • rayP r)) + G2 -
        (∫ r, W1 r * ((rayD e α u c z (rayP r) - a * rayInt e (wulff u c) (rayP r)) ^ 2 / rayInt e (wulff u c) (rayP r))) -
        (∫ r, W2 r * (a ^ 2 * rayInt e (wulff u c) (rayP r) - 2 * a * rayD e α u c z (rayP r))) ≤
      (2 + e) * curv (logChord (ExpLaw.single q).law) v (fun i => c i + ε i) z *
        ∫ r, ‖S (rayP r)‖ ^ (-(2 - e)) * rayInt e (wulff u c) (rayP r) := by
  have c0 : lineC c z 0 = c := by funext i; simp [lineC]
  have BP := H.isBody
  have Bt : ∀ t, IsBody (wulff u (lineC c z t)) := fun t => (H.congr _).isBody
  have BS : ∀ c', IsBody (S '' wulff u c') := fun c' => by
    rw [← HS.image_eq]
    refine isBody_of_finite ?_
    rw [HS.image_eq]
    exact ((H.congr c').isBody.compact.image S.continuous).isBounded
  set J : ℝ → ℝ := fun r => rayInt e (wulff u c) (rayP r) with hJ
  set F : ℝ → ℝ → ℝ := fun r t => rayInt e (wulff u (lineC c z t)) (rayP r) with hF
  set W : ℝ → ℝ := fun r => ‖S (rayP r)‖ ^ (-(2 - e)) with hWd
  set D : ℝ → ℝ := fun r => rayD e α u c z (rayP r) with hD
  set G : ℝ → ℝ := fun r => ∫ x, Real.exp (e * x) * g (Real.exp x • rayP r) with hGd
  have Jp : ∀ r, 0 < J r := fun r => BP.rayInt_pos he (rayP_ne_zero r)
  have Fp : ∀ r t, 0 < F r t := fun r t => (Bt t).rayInt_pos he (rayP_ne_zero r)
  have F0 : ∀ r, F r 0 = J r := fun r => by simp only [hF, hJ, c0]
  have Fb : ∀ r t, Real.exp (-(6 * |t|)) * J r ≤ F r t ∧ F r t ≤ Real.exp (6 * |t|) * J r := fun r t =>
    H.rayInt_line hz he he1.le (rayP_ne_zero r) t
  have FD : ∀ r, HasDerivAt (F r) (D r) 0 := fun r => (H.hasDerivAt_rayInt hz he (rayP_ne_zero r)).2
  have mF : ∀ t, Measurable fun r => F r t := fun t => (Bt t).measurable_rayInt e
  have mJ : Measurable J := BP.measurable_rayInt e
  have mG : Measurable G := measurable_rayAvg gm e
  have mD : Measurable D := measurable_rayAvg (H.measurable_covD z) e
  replace hW : ∀ r, W1 r + W2 r = W r := hW
  have W0 : ∀ r, 0 ≤ W r := fun r => by rw [← hW]; exact add_nonneg (h1 r) (h2 r)
  have Wle1 : ∀ r, W1 r ≤ W r := fun r => by rw [← hW]; linarith [h2 r]
  have Wle2 : ∀ r, W2 r ≤ W r := fun r => by rw [← hW]; linarith [h1 r]
  have IW := integrable_weight_rayInt he he1 BP (BS c) hBM
  have IWt := fun t => integrable_weight_rayInt he he1 (Bt t) (BS (lineC c z t)) hBM
  -- domination by the mixture
  have dom : ∀ {w f : ℝ → ℝ} {k : ℝ}, Measurable w → (∀ r, 0 ≤ w r) → (∀ r, w r ≤ W r) → Measurable f → (∀ r, |f r| ≤ k * J r) → 0 ≤ k →
      Integrable fun r => w r * f r := fun {w f k} mw w0 wW mf hf hk => by
    refine (IW.1.const_mul k).mono' (mw.mul mf).aestronglyMeasurable (ae_of_all _ fun r => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (w0 r)]
    calc _ ≤ W r * (k * J r) := mul_le_mul (wW r) (hf r) (abs_nonneg _) (W0 r)
      _ = _ := by ring
  have G0 : ∀ r, 0 ≤ G r := fun r => integral_nonneg fun x => mul_nonneg (Real.exp_pos _).le (g0 _)
  have GJ : ∀ r, |G r| ≤ C * J r := fun r => by
    rw [abs_of_nonneg (G0 r)]
    simp only [hGd, hJ, rayInt]
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (Real.exp_pos _).le (g0 _))
      ((BP.integrable_rayDens he (rayP_ne_zero r)).const_mul C) (ae_of_all _ fun x => ?_)
    simp only [rayDens]
    calc _ ≤ Real.exp (e * x) * (C * covR (wulff u c) (Real.exp x • rayP r)) := mul_le_mul_of_nonneg_left (gC _) (Real.exp_pos _).le
      _ = _ := by ring
  have FJ : ∀ t r, |F r t| ≤ Real.exp (6 * |t|) * J r := fun t r => by rw [abs_of_pos (Fp r t)]; exact (Fb r t).2
  have I1G := dom m1 h1 Wle1 mG GJ hC
  have JJ : ∀ r, |J r| ≤ 1 * J r := fun r => by rw [abs_of_pos (Jp r), one_mul]
  have I1J := dom m1 h1 Wle1 mJ JJ zero_le_one
  have I2J := dom m2 h2 Wle2 mJ JJ zero_le_one
  have I1F := fun t => dom m1 h1 Wle1 (mF t) (FJ t) (Real.exp_pos _).le
  have I2F := fun t => dom m2 h2 Wle2 (mF t) (FJ t) (Real.exp_pos _).le
  have mR : ∀ t, Measurable fun r => rootDiff (F r) a t := fun t =>
    (((mF t).const_mul _).sqrt).sub (((mF (-t)).const_mul _).sqrt)
  have mT : ∀ t, Measurable fun r => tiltSum (F r) a t := fun t => ((mF t).const_mul _).add ((mF (-t)).const_mul _)
  set k := (4 * (6 + |a|)) ^ 2 with hk
  have k0 : 0 ≤ k := by positivity
  have ha := abs_nonneg a
  have small : ∀ᶠ t in 𝓝[>] (0 : ℝ), (6 + |a|) * t ≤ 1 := by
    have : Ioo (0 : ℝ) (6 + |a|)⁻¹ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by positivity)
    filter_upwards [this] with t ht
    rw [← mul_inv_cancel₀ (show 6 + |a| ≠ 0 by positivity)]
    exact mul_le_mul_of_nonneg_left ht.2.le (by positivity)
  -- the limits of the two error terms
  have L1 : Tendsto (fun t => ∫ r, W1 r * (rootDiff (F r) a t ^ 2 / t ^ 2)) (𝓝[>] 0) (𝓝 (∫ r, W1 r * ((D r - a * J r) ^ 2 / J r))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun r => k * (W r * J r))
      (Eventually.of_forall fun t => (m1.mul (((mR t).pow_const 2).div_const _)).aestronglyMeasurable) ?_ (IW.1.const_mul k)
      (ae_of_all _ fun r => (tendsto_rootDiff (Jp r) (F0 r) (FD r) a).const_mul _)
    filter_upwards [small, self_mem_nhdsWithin] with t ht (t0 : 0 < t)
    refine ae_of_all _ fun r => ?_
    have := (quotient_bounds (Jp r).le (Fb r) t0 ht).1
    rw [Real.norm_of_nonneg (mul_nonneg (h1 r) (by positivity))]
    calc _ ≤ W r * (k * J r) := mul_le_mul (Wle1 r) this (by positivity) (W0 r)
      _ = _ := by ring
  have L2 : Tendsto (fun t => ∫ r, W2 r * (tiltSum (F r) a t / t ^ 2)) (𝓝[>] 0) (𝓝 (∫ r, W2 r * (a ^ 2 * J r - 2 * a * D r))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun r => k * (W r * J r))
      (Eventually.of_forall fun t => (m2.mul ((mT t).div_const _)).aestronglyMeasurable) ?_ (IW.1.const_mul k)
      (ae_of_all _ fun r => (tendsto_tiltSum (F0 r) (FD r) a).const_mul _)
    filter_upwards [small, self_mem_nhdsWithin] with t ht (t0 : 0 < t)
    refine ae_of_all _ fun r => ?_
    have := (quotient_bounds (Jp r).le (Fb r) t0 ht).2
    rw [norm_mul, Real.norm_of_nonneg (h2 r), Real.norm_eq_abs]
    calc _ ≤ W r * (k * J r) := mul_le_mul (Wle2 r) this (abs_nonneg _) (W0 r)
      _ = _ := by ring
  have L3 : Tendsto (fun t : ℝ => (1 - t ^ 2 * C / 8) * ∫ r, W1 r * G r) (𝓝[>] 0) (𝓝 (∫ r, W1 r * G r)) := by
    have : Tendsto (fun t : ℝ => (1 - t ^ 2 * C / 8) * ∫ r, W1 r * G r) (𝓝 0) (𝓝 ((1 - (0 : ℝ) ^ 2 * C / 8) * ∫ r, W1 r * G r)) :=
      Continuous.tendsto (by fun_prop) 0
    rw [show (1 - (0 : ℝ) ^ 2 * C / 8) * ∫ r, W1 r * G r = ∫ r, W1 r * G r by ring] at this
    exact this.mono_left nhdsWithin_le_nhds
  -- the total mixture
  set M : ℝ → ℝ := fun t => ∫ r, W r * F r t with hM
  set M0 := ∫ r, W r * J r with hM0
  have M0p : 0 < M0 := by
    have s := (linEn_spec (β := 2 - e) (S := S) (by linarith) q (by rw [hq]; ring) BP.measurableSet (BS c))
    have := ENNReal.toReal_pos s.1.ne' s.2.1.ne
    rw [IW.2] at this; linarith
  have Mp : ∀ t, 0 < M t := fun t => by
    have s := (linEn_spec (β := 2 - e) (S := S) (by linarith) q (by rw [hq]; ring) (Bt t).measurableSet (BS (lineC c z t)))
    have := ENNReal.toReal_pos s.1.ne' s.2.1.ne
    rw [(IWt t).2] at this; linarith
  have Ms : ∀ t, M t = (∫ r, W1 r * F r t) + ∫ r, W2 r * F r t := fun t => by
    rw [← integral_add (I1F t) (I2F t)]
    exact integral_congr_ae (ae_of_all _ fun r => by simp only; rw [← add_mul, hW])
  have M0s : M0 = (∫ r, W1 r * J r) + ∫ r, W2 r * J r := by
    rw [← integral_add I1J I2J]
    exact integral_congr_ae (ae_of_all _ fun r => by simp only; rw [← add_mul, hW])
  have T := tendsto_linEn hBM (β := 2 - e) (by linarith) q (by rw [hq]; ring) hP HS z
  rw [show 4 - (2 - e) = 2 + e by ring] at T
  refine le_of_forall_pos_le_add fun η hη => ?_
  have T' := ((T.mul_const M0).const_add η)
  have LL := (((L3.sub L1).add_const (G2 - η)).sub L2)
  have goal := le_of_tendsto_of_tendsto LL (T.mul_const M0) ?_
  · linarith
  have small2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ^ 2 * C ≤ 4 := by
    have : Tendsto (fun t : ℝ => t ^ 2 * C) (𝓝 0) (𝓝 ((0 : ℝ) ^ 2 * C)) := Continuous.tendsto (by fun_prop) 0
    exact ((this.eventually_lt_const (by norm_num)).filter_mono nhdsWithin_le_nhds).mono fun _ h => h.le
  filter_upwards [hG2 η hη, self_mem_nhdsWithin, small, small2] with t ht (t0 : 0 < t) hsm hC4
  have t2 : 0 < t ^ 2 := by positivity
  rw [show (fun i => c i - t * z i) = lineC c z (-t) by funext i; simp only [lineC]; ring, show (fun i => c i + t * z i) = lineC c z t from rfl,
    IW.2, (IWt t).2, (IWt (-t)).2]
  change _ ≤ (2 * Real.log (2 * M0) - Real.log (2 * M (-t)) - Real.log (2 * M t)) / t ^ 2 * M0
  refine le_log_quotient (a := a) M0p (Mp t) (Mp (-t)) t0 ?_
  have E := fun r => half_sum_eq (F := F r) (a := a) (Fp r t).le (Fp r (-t)).le
  have IR : Integrable fun r => W1 r * (rootDiff (F r) a t ^ 2 / t ^ 2) :=
    dom m1 h1 Wle1 (((mR t).pow_const 2).div_const _) (fun r => by
      rw [abs_of_nonneg (by positivity)]; exact (quotient_bounds (Jp r).le (Fb r) t0 hsm).1) k0
  have IT : Integrable fun r => W2 r * (tiltSum (F r) a t / t ^ 2) :=
    dom m2 h2 Wle2 ((mT t).div_const _) (fun r => (quotient_bounds (Jp r).le (Fb r) t0 hsm).2) k0
  have IX : Integrable fun r => W1 r * J r - t ^ 2 / 2 * (1 - t ^ 2 * C / 8) * (W1 r * G r) := I1J.sub (I1G.const_mul _)
  have IY : Integrable fun r => 1 / 2 * (W2 r * F r t + W2 r * F r (-t)) := ((I2F t).add (I2F (-t))).const_mul _
  -- the first part
  have A1 : 1 / 2 * (Real.exp (-(a * t)) * (∫ r, W1 r * F r t) + Real.exp (a * t) * ∫ r, W1 r * F r (-t)) ≤
      (∫ r, W1 r * J r) - t ^ 2 / 2 * ((1 - t ^ 2 * C / 8) * ∫ r, W1 r * G r) +
        t ^ 2 / 2 * ∫ r, W1 r * (rootDiff (F r) a t ^ 2 / t ^ 2) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((I1F t).const_mul _) ((I1F (-t)).const_mul _), ← integral_const_mul,
      ← mul_assoc, ← integral_const_mul, ← integral_const_mul, ← integral_sub I1J (I1G.const_mul _),
      ← integral_add IX (IR.const_mul _)]
    refine integral_mono ((((I1F t).const_mul _).add ((I1F (-t)).const_mul _)).const_mul _)
      (IX.add (IR.const_mul _)) fun r => ?_
    have h := H.rayInt_mul_le (hBM 1 (by norm_num)) z he (rayP_ne_zero r) hC4 gm g0 gC hG
    replace h : √(F r t * F r (-t)) ≤ J r - t ^ 2 / 2 * (1 - t ^ 2 * C / 8) * G r := h
    have h' := mul_le_mul_of_nonneg_left h (h1 r)
    have e := E r
    have e' : t ^ 2 / 2 * (W1 r * (rootDiff (F r) a t ^ 2 / t ^ 2)) = W1 r * (rootDiff (F r) a t ^ 2 / 2) := by field_simp
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [e']
    calc _ = W1 r * ((Real.exp (-(a * t)) * F r t + Real.exp (a * t) * F r (-t)) / 2) := by ring
      _ = W1 r * √(F r t * F r (-t)) + W1 r * (rootDiff (F r) a t ^ 2 / 2) := by rw [e]; ring
      _ ≤ _ := by linarith
  -- the second part
  have A2 : 1 / 2 * (Real.exp (-(a * t)) * (∫ r, W2 r * F r t) + Real.exp (a * t) * ∫ r, W2 r * F r (-t)) =
      1 / 2 * ((∫ r, W2 r * F r t) + ∫ r, W2 r * F r (-t)) + t ^ 2 / 2 * ∫ r, W2 r * (tiltSum (F r) a t / t ^ 2) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((I2F t).const_mul _) ((I2F (-t)).const_mul _), ← integral_const_mul,
      ← integral_add (I2F t) (I2F (-t)), ← integral_const_mul, ← integral_const_mul,
      ← integral_add IY (IT.const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun r => ?_)
    simp only [Pi.add_apply, tiltSum]
    field_simp
    ring
  replace ht : G2 - η ≤ (2 * (∫ r, W2 r * J r) - (∫ r, W2 r * F r t) - ∫ r, W2 r * F r (-t)) / t ^ 2 := ht
  rw [le_div_iff₀ t2] at ht
  rw [Ms t, Ms (-t), M0s]
  linarith

end InverseConstants
