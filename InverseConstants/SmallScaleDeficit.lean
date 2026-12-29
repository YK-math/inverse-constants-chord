/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.SmallScale
public import InverseConstants.SecondDiff
public import InverseConstants.ScaleGain

/-!
# The second variation for velocities with small second variation of the area

The gain in the window of small scales gives the lower bound `c (q - 1) (3 - q)` for the second variation of the normalized
logarithmic chord integral of exponent `q`, if the second variation of the logarithmic area is small.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal Pointwise

namespace InverseConstants

variable {K L P : Set Plane} {ι : Type} [Fintype ι] {u : ι → Dir} {c z : ι → ℝ} {a k t ε τ s q : ℝ}

lemma cov_mono (h : K ⊆ L) (d : Plane) : cov K d ≤ cov L d :=
  lintegral_mono fun x => mul_le_mul' (indicator_le_indicator_of_subset h (fun _ => zero_le) x)
    (indicator_le_indicator_of_subset h (fun _ => zero_le) (x + d))

lemma IsBody.covR_mono (hL : IsBody L) (h : K ⊆ L) (d : Plane) : covR K d ≤ covR L d :=
  ENNReal.toReal_mono ((cov_le hL.measurableSet d).trans_lt hL.volume_ne_top.lt_top).ne (cov_mono h d)

lemma IsBody.pairVol_smul (hK : IsBody K) (s a : ℝ) :
    pairVol (Real.exp s • K) (Real.exp s * a) = Real.exp (4 * s) * pairVol K a := by
  have hs := Real.exp_pos s
  rw [IsBody.pairVol_scale _ hs]
  simp only [hK.covR_smul hs (hK.exp_smul s), integral_const_mul]
  rw [pairVol, ← mul_assoc, ← Real.exp_natCast_mul, ← Real.exp_add]; congr 2; push_cast; ring

lemma IsBody.pairVol_le_of_subset (hP : IsBody P) (hK : IsBody K) (hs : 0 ≤ s) (h : P ⊆ Real.exp s • K) (ha : 0 ≤ a) :
    pairVol P a ≤ Real.exp (4 * s) * pairVol K a := by
  have h1 : pairVol P a ≤ pairVol (Real.exp s • K) a :=
    setIntegral_mono (hP.integrableOn_covR a) ((hK.exp_smul s).integrableOn_covR a) fun d => (hK.exp_smul s).covR_mono h d
  refine h1.trans ?_
  rw [← hK.pairVol_smul]
  exact (hK.exp_smul s).pairVol_mono (le_mul_of_one_le_left ha (Real.one_le_exp hs))

lemma IsBody.pairVol_mul_self_le (h4 : VolumeLogBrunnMinkowski 4) (hK : IsBody K) (s s' : ℝ) :
    pairVol K (Real.exp s) * pairVol K (Real.exp s') ≤ pairVol K (Real.exp ((s + s') / 2)) ^ 2 := by
  have h := pairVol_mul_le h4 hK hK hK (fun x hx => by
    rw [← hK.wulff_logSupp]
    intro θ
    induction θ using QuotientAddGroup.induction_on with
    | H t =>
      have h1 := hx t
      rw [← sq] at h1
      have h2 := abs_le_of_sq_le_sq h1 (hK.supp_pos _).le
      show proj ((t : ℝ) : Dir) x ≤ Real.exp (logSupp K ((t : ℝ) : Dir))
      rw [hK.exp_logSupp]; exact (le_abs_self _).trans h2) (Real.exp_pos s) (Real.exp_pos s')
  rwa [← Real.exp_add, Real.sqrt_eq_rpow, ← Real.exp_mul, show (s + s') * (1 / 2) = (s + s') / 2 by ring] at h

namespace PolygonData

variable (H : PolygonData u c z k)

include H

/-- The gain at the scale `2 τ` for all pairs of scales with this geometric mean. -/
lemma mul_le_all [DecidableEq ι] (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (h4 : VolumeLogBrunnMinkowski 4)
    (hQ : curv areaFun u c z ≤ 1 / 8) (hε : 0 < ε) (hτ : 0 < τ) (hτk : 10 ^ 13 * τ ≤ k ^ 5)
    (hε1 : ε ≤ k ^ 3 * τ / 256000 / 16) (t : ℝ) :
    pairVol (wulff u fun i => c i - ε * z i) (Real.exp (-t) * (2 * τ)) *
      pairVol (wulff u fun i => c i + ε * z i) (Real.exp t * (2 * τ)) ≤
      (pairVol (wulff u c) (2 * τ) * (1 - k ^ 3 * τ / 256000 * ε ^ 2)) ^ 2 := by
  have hk := H.k_pos
  have hk1 := H.k_le
  have hB := H.poly.isBody
  have hK := H.isBody_line' ε
  have hL := H.isBody_line ε
  have k5 : k ^ 5 ≤ 1 := pow_le_one₀ hk.le hk1
  have k3 : k ^ 3 ≤ 1 := pow_le_one₀ hk.le hk1
  set g := k ^ 3 * τ / 256000 with hg
  have g0 : 0 < g := by positivity
  have g1 : g ≤ 1 / 8 := by
    have : k ^ 3 * τ ≤ 1 * 1 := mul_le_mul k3 (by linarith) hτ.le zero_le_one
    rw [hg]; linarith
  have hε2 : ε ≤ 1 / 8 := by linarith
  set N := pairVol (wulff u c) (2 * τ) with hN
  have Npos : 0 < N := by
    have h1 := hB.pairVol_mono (a := 0) (b := 2 * τ) (by linarith)
    refine lt_of_lt_of_le ?_ (setIntegral_mono_on (f := fun _ => (volume (wulff u c)).toReal / 2) (integrableOn_const
      measure_closedBall_lt_top.ne) (hB.integrableOn_covR _) Metric.isClosed_closedBall.measurableSet fun d hd => ?_)
    · rw [setIntegral_const, smul_eq_mul, Measure.real, volume_closedBall_toReal (by linarith)]
      have := hB.volume_toReal_pos; positivity
    · rw [mem_closedBall_zero_iff] at hd
      have k5' : k ^ 5 ≤ k := by
        have : k ^ 5 ≤ k ^ 1 := pow_le_pow_of_le_one hk.le hk1 (by norm_num)
        simpa using this
      refine le_trans ?_ (hB.le_covR hk H.ball (by linarith))
      rw [div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
      have : 2 / k * ‖d‖ ≤ 1 / 2 := by rw [div_mul_eq_mul_div, div_le_iff₀ hk]; linarith
      linarith
  set G : ℝ → ℝ := fun t => pairVol (wulff u fun i => c i - ε * z i) (Real.exp (-t) * (2 * τ)) *
      pairVol (wulff u fun i => c i + ε * z i) (Real.exp t * (2 * τ)) with hG
  have G0 : ∀ t, 0 ≤ G t := fun t => mul_nonneg (pairVol_nonneg _ _) (pairVol_nonneg _ _)
  have small : ∀ t, |t| ≤ 1 → G t ≤ (N * (1 - g * (ε ^ 2 + t ^ 2))) ^ 2 := fun t ht =>
    (Real.sqrt_le_iff.1 (H.sqrt_le hBM hQ hε hε2 ht hτ hτk)).2
  have hlog : 2 * τ = Real.exp (Real.log (2 * τ)) := (Real.exp_log (by linarith)).symm
  have dbl : ∀ t, G (2 * t) * G 0 ≤ G t ^ 2 := fun t => by
    have h1 := hK.pairVol_mul_self_le h4 (-(2 * t) + Real.log (2 * τ)) (-0 + Real.log (2 * τ))
    have h2 := hL.pairVol_mul_self_le h4 (2 * t + Real.log (2 * τ)) (0 + Real.log (2 * τ))
    rw [show (-(2 * t) + Real.log (2 * τ) + (-0 + Real.log (2 * τ))) / 2 = -t + Real.log (2 * τ) by ring] at h1
    rw [show (2 * t + Real.log (2 * τ) + (0 + Real.log (2 * τ))) / 2 = t + Real.log (2 * τ) by ring] at h2
    simp only [Real.exp_add, ← hlog] at h1 h2
    have := mul_le_mul h1 h2 (mul_nonneg (pairVol_nonneg _ _) (pairVol_nonneg _ _)) (sq_nonneg _)
    simp only [hG]
    calc _ = _ := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have eε : ε ^ 2 ≤ 1 / 4 := by nlinarith
  have M0 : (N * (1 - g / 4)) ^ 2 ≤ G 0 := by
    have b1 := hB.pairVol_le_of_subset hK hε.le (a := 2 * τ) (wulff_sub_subset fun i => by
      have := H.mul_le hε.le i; linarith) (by linarith)
    have b2 := hB.pairVol_le_of_subset hL hε.le (a := 2 * τ) (wulff_sub_subset fun i => by
      have := H.mul_le hε.le i; linarith) (by linarith)
    have e : 1 - g / 4 ≤ Real.exp (-(4 * ε)) := by linarith [Real.add_one_le_exp (-(4 * ε))]
    have e' : Real.exp (-(4 * ε)) * Real.exp (4 * ε) = 1 := by rw [← Real.exp_add]; simp
    have ep := Real.exp_pos (-(4 * ε))
    have c1 : ∀ {x : ℝ}, 0 ≤ x → N ≤ Real.exp (4 * ε) * x → N * (1 - g / 4) ≤ x := fun {x} hx h => by
      calc N * (1 - g / 4) ≤ N * Real.exp (-(4 * ε)) := mul_le_mul_of_nonneg_left e Npos.le
        _ ≤ Real.exp (4 * ε) * x * Real.exp (-(4 * ε)) := mul_le_mul_of_nonneg_right h ep.le
        _ = (Real.exp (-(4 * ε)) * Real.exp (4 * ε)) * x := by ring
        _ = x := by rw [e', one_mul]
    simp only [hG, neg_zero, Real.exp_zero, one_mul]
    rw [sq]
    exact mul_le_mul (c1 (pairVol_nonneg _ _) b1) (c1 (pairVol_nonneg _ _) b2) (mul_nonneg Npos.le (by linarith)) (pairVol_nonneg _ _)
  have mono : ∀ {x y : ℝ}, x ≤ y → 0 ≤ 1 - g * y → (N * (1 - g * y)) ^ 2 ≤ (N * (1 - g * x)) ^ 2 := fun {x y} hxy hy =>
    pow_le_pow_left₀ (mul_nonneg Npos.le hy)
      (mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left hxy g0.le]) Npos.le) 2
  rcases le_total |t| 1 with ht | ht
  · refine (small t ht).trans (mono (by linarith [sq_nonneg t]) ?_)
    have : t ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) ht
    nlinarith
  · have M1 : 0 < (N * (1 - g / 4)) ^ 2 := pow_pos (mul_pos Npos (by linarith)) 2
    refine (le_of_doubling G0 dbl M1 M0 (fun t h1 h2 => ?_) (by linarith : 1 / 2 ≤ |t|)).trans ?_
    · refine (small t h2).trans ?_
      have h3 : 1 / 4 ≤ t ^ 2 := by rw [← sq_abs]; nlinarith
      have h5 : t ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h2
      have h4 := mono (x := 1 / 4) (y := ε ^ 2 + t ^ 2) (by linarith [sq_nonneg ε]) (by nlinarith)
      rwa [mul_one_div] at h4
    · have h4 := mono (x := ε ^ 2) (y := 1 / 4) eε (by linarith)
      rwa [mul_one_div] at h4

end PolygonData

end InverseConstants
