/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.LogEnergy

@[expose] public section

/-!
# The small powers against the logarithm

The second difference along the stretch of a small negative power of the norm is at most the second difference of the
logarithm, up to an error with the product of the exponent and the square of the time.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace InverseConstants

variable {a b c m M D t β : ℝ} {v w : Plane}

lemma abs_log_le_two {r : ℝ} (h : |r - 1| ≤ 1 / 2) : |Real.log r| ≤ 2 * |r - 1| := by
  have h' := abs_le.1 h
  have hr : 0 < r := by linarith
  have h1 := Real.log_le_sub_one_of_pos hr
  have h2 := Real.one_sub_inv_le_log_of_pos hr
  have h3 : -(2 * |r - 1|) ≤ 1 - r⁻¹ := by
    rw [show 1 - r⁻¹ = (r - 1) / r by field_simp, le_div_iff₀ hr]
    have := neg_abs_le (r - 1)
    have := abs_nonneg (r - 1)
    nlinarith
  rw [abs_le]; constructor <;> linarith [le_abs_self (r - 1), abs_nonneg (r - 1)]

lemma cosh_sub_one_bd {x : ℝ} (hx : |x| ≤ 1) : 0 ≤ Real.cosh x - 1 ∧ Real.cosh x - 1 ≤ x ^ 2 := by
  refine ⟨by linarith [Real.one_le_cosh x], ?_⟩
  have h1 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le hx)).2
  have h2 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := -x) (by rwa [abs_neg]))).2
  rw [neg_sq] at h2
  rw [Real.cosh_eq]; linarith

/-- The logarithmic change of the norm. -/
noncomputable def logChange (a b c t : ℝ) (v : Plane) : ℝ := Real.log (nrm a b c (stretch t v)) - Real.log (nrm a b c v)

lemma num_le {P Q R N x y t : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hN : 0 ≤ N) (hPQ : P + Q ≤ N) (hR : |R| ≤ P + Q) (x0 : 0 ≤ x) (hx : x ≤ (4 * t) ^ 2)
    (y0 : 0 ≤ y) (hy : y ≤ (2 * t) ^ 2) : |2 * (P * Q) * x + 2 * (R * (P + Q)) * y| ≤ 64 * N ^ 2 * t ^ 2 := by
  have t2 := sq_nonneg t
  have hS : 0 ≤ P + Q := add_nonneg hP hQ
  have p1 : P * Q ≤ N ^ 2 := by
    calc P * Q ≤ N * N := mul_le_mul (by linarith) (by linarith) hQ hN
      _ = N ^ 2 := by ring
  have p2 : |R| * (P + Q) ≤ N ^ 2 := by
    calc |R| * (P + Q) ≤ N * N := mul_le_mul (hR.trans hPQ) hPQ hS hN
      _ = N ^ 2 := by ring
  have b1 : |2 * (P * Q) * x| ≤ 2 * N ^ 2 * (16 * t ^ 2) := by
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul (by linarith) (hx.trans_eq (by ring)) x0 (by positivity)
  have b2 : |2 * (R * (P + Q)) * y| ≤ 2 * N ^ 2 * (4 * t ^ 2) := by
    rw [abs_mul, abs_of_nonneg y0, abs_mul, abs_mul, abs_of_nonneg hS, abs_of_pos two_pos]
    exact mul_le_mul (by linarith) (hy.trans_eq (by ring)) y0 (by positivity)
  have := mul_nonneg (sq_nonneg N) t2
  exact (abs_add_le _ _).trans (by linarith)

lemma small_sq {ρ t : ℝ} (h : 16 * ρ ^ 2 * |t| ≤ 1) : 64 * ρ ^ 4 * t ^ 2 ≤ 1 / 2 := by
  have h1 := pow_le_one₀ (n := 2) (by positivity) h
  rw [mul_pow, mul_pow, sq_abs] at h1
  have e : (16 : ℝ) ^ 2 * (ρ ^ 2) ^ 2 * t ^ 2 = 4 * (64 * ρ ^ 4 * t ^ 2) := by ring
  linarith [show 0 ≤ 64 * ρ ^ 4 * t ^ 2 by positivity]

/-- The arithmetic of the comparison. -/
lemma cmp_arith {N f K z β L S A B X : ℝ} {d : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1 / 2) (hN : 0 < N) (eN : N = d + β * f) (hd : d ≤ 1)
    (hd' : 1 - β * L ≤ d) (hf0 : 0 ≤ f) (hf : f ≤ K * z) (hL : 0 ≤ L) (hK : 0 ≤ K) (hz : 0 ≤ z) (hz1 : 1 ≤ 3 * z) (hS : |S| ≤ A)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hX : X ≤ -β * S + β ^ 2 * (2 * B)) :
    N * X / β ≤ -S + (β * ((3 * L + K) * A * z) + β * ((3 + K) * (2 * B) * z)) := by
  have hKz : 0 ≤ K * z := mul_nonneg hK hz
  have s1 : N * X / β ≤ N * (-S) + N * (β * (2 * B)) := by
    rw [div_le_iff₀ hβ]
    exact (mul_le_mul_of_nonneg_left hX hN.le).trans_eq (by ring)
  have k1 : β * f ≤ β * (K * z) := mul_le_mul_of_nonneg_left hf hβ.le
  have k2 : 0 ≤ β * f := mul_nonneg hβ.le hf0
  have k3 : 0 ≤ β * (K * z) := mul_nonneg hβ.le hKz
  have k4 : 0 ≤ β * L := mul_nonneg hβ.le hL
  have h5 : |N - 1| ≤ β * (L + K * z) := by rw [abs_le]; constructor <;> linarith
  have h6 : (N - 1) * (-S) ≤ β * (L + K * z) * A := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_neg]
    exact mul_le_mul h5 hS (abs_nonneg _) (by positivity)
  have h7 : β * (L + K * z) * A ≤ β * ((3 * L + K) * A * z) := by
    have k5 : L * A ≤ L * A * (3 * z) := le_mul_of_one_le_right (by positivity) hz1
    calc _ = β * (L * A + K * z * A) := by ring
      _ ≤ β * (L * A * (3 * z) + K * z * A) := mul_le_mul_of_nonneg_left (by linarith) hβ.le
      _ = _ := by ring
  have k6 : β * (K * z) ≤ K * z := by nlinarith
  have h8 : N ≤ (3 + K) * z := by linarith
  have s3 : N * (β * (2 * B)) ≤ β * ((3 + K) * (2 * B) * z) := by
    calc _ ≤ (3 + K) * z * (β * (2 * B)) := mul_le_mul_of_nonneg_right h8 (by positivity)
      _ = _ := by ring
  linarith

namespace Frm

lemma one_le_ratio (F : Frm a b c m M) : 1 ≤ M / m := by
  have hv : (!₂[1, 0] : Plane) ≠ 0 := fun h => by simpa using congrArg (fun x : Plane => x 0) h
  rw [one_le_div F.hm]
  exact le_of_mul_le_mul_right ((F.lo _).trans (F.up _)) (norm_pos_iff.2 hv)

lemma abs_logChange_le (F : Frm a b c m M) (hv : v ≠ 0) (ht : |t| ≤ 1) (h : 4 * (M / m) * |t| ≤ 1) :
    |logChange a b c t v| ≤ 4 * (M / m) * |t| := by
  have h0 := F.pos hv
  have h1 := F.pos (stretch_ne_zero hv t)
  have hm := F.hm
  have hM := F.hM
  have e : logChange a b c t v = Real.log (nrm a b c (InverseConstants.stretch t v) / nrm a b c v) := (Real.log_div h1.ne' h0.ne').symm
  have h2 : |nrm a b c (InverseConstants.stretch t v) / nrm a b c v - 1| ≤ 2 * (M / m) * |t| := by
    rw [div_sub_one h0.ne', abs_div, abs_of_pos h0, div_le_iff₀ h0]
    calc _ ≤ M * ‖InverseConstants.stretch t v - v‖ := (nrm_sub_le _ _ _ _ _).trans (F.up _)
      _ ≤ M * (2 * |t| * ‖v‖) := mul_le_mul_of_nonneg_left (norm_stretch_sub_le ht v) hM.le
      _ = 2 * (M / m) * |t| * (m * ‖v‖) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (F.lo v) (by positivity)
  rw [e]
  exact (abs_log_le_two (h2.trans (by linarith))).trans (by linarith)

lemma abs_logChange_add_le (F : Frm a b c m M) (hv : v ≠ 0) (h : 16 * (M / m) ^ 2 * |t| ≤ 1) :
    |logChange a b c t v + logChange a b c (-t) v| ≤ 64 * (M / m) ^ 4 * t ^ 2 := by
  have hr := F.one_le_ratio
  have hm := F.hm
  have hM := F.hM
  have t0 := abs_nonneg t
  have hr2 : 1 ≤ (M / m) ^ 2 := one_le_pow₀ hr
  have ht : 16 * |t| ≤ 1 := by nlinarith
  have n0 := F.pos hv
  have q0 := qf_pos (b := b) F.ha.ne' F.hc.ne' hv
  have q1 := qf_pos (b := b) F.ha.ne' F.hc.ne' (stretch_ne_zero hv t)
  have q2 := qf_pos (b := b) F.ha.ne' F.hc.ne' (stretch_ne_zero hv (-t))
  set y := qf a b c (InverseConstants.stretch t v) * qf a b c (InverseConstants.stretch (-t) v) / qf a b c v ^ 2 with hy
  have e : logChange a b c t v + logChange a b c (-t) v = Real.log y / 2 := by
    rw [hy, Real.log_div (by positivity) (by positivity), Real.log_mul q1.ne' q2.ne', Real.log_pow, logChange, logChange, log_nrm, log_nrm, log_nrm]
    push_cast; ring
  -- the numerator
  set P := (a * v 0) ^ 2 with hP
  set Q := (b ^ 2 + c ^ 2) * v 1 ^ 2 with hQ
  set R := 2 * (a * v 0) * (b * v 1) with hR
  have hq : qf a b c v = P + Q + R := by simp only [qf, hP, hQ, hR]; ring
  have hEE : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  have hq1 : qf a b c (InverseConstants.stretch t v) = P * Real.exp (2 * t) + Q * Real.exp (-(2 * t)) + R := by
    rw [show 2 * t = t + t by ring, neg_add, Real.exp_add, Real.exp_add]
    simp only [qf, hP, hQ, hR, stretch_zero_apply, stretch_one_apply]
    linear_combination (2 * a * v 0 * b * v 1) * hEE
  have hq2 : qf a b c (InverseConstants.stretch (-t) v) = P * Real.exp (-(2 * t)) + Q * Real.exp (2 * t) + R := by
    rw [show 2 * t = t + t by ring, neg_add, Real.exp_add, Real.exp_add]
    simp only [qf, hP, hQ, hR, stretch_zero_apply, stretch_one_apply, neg_neg]
    linear_combination (2 * a * v 0 * b * v 1) * hEE
  have num : qf a b c (InverseConstants.stretch t v) * qf a b c (InverseConstants.stretch (-t) v) - qf a b c v ^ 2 =
      2 * (P * Q) * (Real.cosh (4 * t) - 1) + 2 * (R * (P + Q)) * (Real.cosh (2 * t) - 1) := by
    have e2 : Real.exp (2 * t) * Real.exp (-(2 * t)) = 1 := by rw [← Real.exp_add]; simp
    have e4 : Real.exp (4 * t) = Real.exp (2 * t) ^ 2 := by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    have e4' : Real.exp (-(4 * t)) = Real.exp (-(2 * t)) ^ 2 := by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    rw [hq, hq1, hq2, Real.cosh_eq, Real.cosh_eq, e4, e4']
    linear_combination (P ^ 2 + Q ^ 2) * e2
  have c4 := cosh_sub_one_bd (x := 4 * t) (by rw [abs_mul]; norm_num; linarith)
  have c2 := cosh_sub_one_bd (x := 2 * t) (by rw [abs_mul]; norm_num; linarith)
  set N := M ^ 2 * ‖v‖ ^ 2 with hN
  have hN0 : 0 ≤ N := by positivity
  have hP0 : 0 ≤ P := sq_nonneg _
  have hQ0 : 0 ≤ Q := by positivity
  -- the bounds by the largest norm
  have cs : ∀ x : Plane, qf a b c x ≤ M ^ 2 * ‖x‖ ^ 2 := fun x => by
    have h1 := pow_le_pow_left₀ (nrm_nonneg a b c x) (F.up x) 2
    rwa [nrm, Real.sq_sqrt (by unfold qf; positivity), mul_pow] at h1
  have nsq : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hPQ : P + Q ≤ N := by
    have k1 := cs v
    have k2 := cs !₂[v 0, -v 1]
    have n2 : ‖(!₂[v 0, -v 1] : Plane)‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
    have q2 : qf a b c !₂[v 0, -v 1] = P + Q - R := by simp only [qf, hP, hQ, hR]; simp; ring
    rw [n2, ← nsq, q2] at k2
    rw [hq] at k1
    linarith
  have hRa : |R| ≤ P + Q := by
    rw [abs_le]; constructor <;> simp only [hP, hQ, hR] <;> nlinarith [sq_nonneg (a * v 0 + b * v 1), sq_nonneg (a * v 0 - b * v 1), sq_nonneg (c * v 1)]
  have t2 := sq_nonneg t
  have hnum : |qf a b c (InverseConstants.stretch t v) * qf a b c (InverseConstants.stretch (-t) v) - qf a b c v ^ 2| ≤ 64 * N ^ 2 * t ^ 2 := by
    rw [num]; exact num_le hP0 hQ0 hN0 hPQ hRa c4.1 c4.2 c2.1 c2.2
  have hden : (m ^ 2 * ‖v‖ ^ 2) ^ 2 ≤ qf a b c v ^ 2 := by
    have h1 := pow_le_pow_left₀ (mul_nonneg hm.le (norm_nonneg v)) (F.lo v) 2
    rw [nrm, Real.sq_sqrt q0.le, mul_pow] at h1
    exact pow_le_pow_left₀ (by positivity) h1 2
  have hv0 := norm_pos_iff.2 hv
  have hy1 : |y - 1| ≤ 64 * (M / m) ^ 4 * t ^ 2 := by
    rw [hy, div_sub_one (by positivity), abs_div, abs_of_pos (show 0 < qf a b c v ^ 2 by positivity), div_le_iff₀ (by positivity)]
    calc _ ≤ 64 * N ^ 2 * t ^ 2 := hnum
      _ = 64 * (M / m) ^ 4 * t ^ 2 * (m ^ 2 * ‖v‖ ^ 2) ^ 2 := by rw [hN]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hden (by positivity)
  have hy2 := small_sq h
  rw [e, abs_div, abs_two]
  linarith [abs_log_le_two (hy1.trans hy2)]

end Frm

/-- The kernel of the small power. -/
noncomputable def powKer (β D a b c : ℝ) : Plane → ℝ := trKer (powProf β D) D a b c

lemma one_le_three_mul {v : Plane} (hv : v ≠ 0) (hv8 : ‖v‖ ≤ 8) : 1 ≤ 3 * ‖v‖ ^ ((5 / 2 : ℝ) - 3) := by
  have h0 := norm_pos_iff.2 hv
  have h1 := rpow_mul_sqrt h0
  have h2 : √‖v‖ ≤ 3 := by rw [Real.sqrt_le_left (by norm_num)]; linarith
  have h3 := Real.rpow_nonneg h0.le ((5 / 2 : ℝ) - 3)
  nlinarith

lemma nrm_stretch_le_D (F : Frm a b c m M) (hDM : 16 * M ≤ D) (hv8 : ‖v‖ ≤ 8) (ht : |t| ≤ 1 / 8) : nrm a b c (stretch t v) ≤ D := by
  have h1 := norm_stretch_sub_le (t := t) (by linarith) v
  have h2 : ‖stretch t v‖ ≤ 16 := by
    have h3 : ‖stretch t v‖ ≤ ‖stretch t v - v‖ + ‖v‖ := by simpa using norm_add_le (stretch t v - v) v
    have := abs_nonneg t
    nlinarith [norm_nonneg v]
  exact (F.up _).trans ((mul_le_mul_of_nonneg_left h2 F.hM.le).trans (by linarith))

lemma sdiff_logKer (F : Frm a b c m M) (hDM : 16 * M ≤ D) (hv : v ≠ 0) (hv8 : ‖v‖ ≤ 8) (ht : |t| ≤ 1 / 8) :
    sdiff (logKer D a b c) t v = -(logChange a b c t v + logChange a b c (-t) v) := by
  have h1 := nrm_stretch_le_D F hDM hv8 ht
  have h2 := nrm_stretch_le_D (t := -t) F hDM hv8 (by rwa [abs_neg])
  have h3 : nrm a b c v ≤ D := (F.up _).trans ((mul_le_mul_of_nonneg_left hv8 F.hM.le).trans (by linarith [F.hM]))
  unfold sdiff logKer
  rw [trKer_of_ne _ _ _ _ _ hv, trKer_of_ne _ _ _ _ _ (stretch_ne_zero hv t), trKer_of_ne _ _ _ _ _ (stretch_ne_zero hv (-t)),
    min_eq_left h1, min_eq_left h2, min_eq_left h3]
  unfold logProf logChange
  ring

/-- The constant of the second difference of the logarithm. -/
noncomputable def logConst (m M : ℝ) : ℝ := 192 * (M / m) ^ 4

lemma abs_sdiff_logKer_le (F : Frm a b c m M) (hDM : 16 * M ≤ D) (hv8 : ‖v‖ ≤ 8) (h : 16 * (M / m) ^ 2 * |t| ≤ 1) :
    |sdiff (logKer D a b c) t v| ≤ logConst m M * t ^ 2 * ‖v‖ ^ ((5 / 2 : ℝ) - 3) := by
  have ht : |t| ≤ 1 / 8 := by nlinarith [one_le_pow₀ (n := 2) F.one_le_ratio, abs_nonneg t]
  rcases eq_or_ne v 0 with rfl | hv
  · rw [sdiff, map_zero, map_zero, logKer, trKer_zero]; norm_num
  · rw [sdiff_logKer F hDM hv hv8 ht, abs_neg]
    refine (F.abs_logChange_add_le hv h).trans ?_
    have h1 := one_le_three_mul hv hv8
    have h2 : 0 ≤ 64 * (M / m) ^ 4 * t ^ 2 := by positivity
    unfold logConst
    nlinarith

/-- The constant of the comparison. -/
noncomputable def cmpConst (m M D : ℝ) : ℝ :=
  (3 * Real.log D + kerConst (2 * √D) m M) * (64 * (M / m) ^ 4) + (3 + kerConst (2 * √D) m M) * (32 * (M / m) ^ 2)

/-- **The second difference of the small power is at most that of the logarithm.** -/
theorem sdiff_powKer_le (F : Frm a b c m M) (hD : 1 ≤ D) (hDM : 16 * M ≤ D) (hβ : 0 < β) (hβ1 : β ≤ 1 / 2) (hv8 : ‖v‖ ≤ 8)
    (h : 16 * (M / m) ^ 2 * |t| ≤ 1) :
    sdiff (powKer β D a b c) t v ≤ sdiff (logKer D a b c) t v + β * (cmpConst m M D * t ^ 2) * ‖v‖ ^ ((5 / 2 : ℝ) - 3) := by
  have hr := F.one_le_ratio
  have ht : |t| ≤ 1 / 8 := by nlinarith [one_le_pow₀ (n := 2) hr, abs_nonneg t]
  have hD0 : 0 < D := by linarith
  have hC := kerConst_nonneg (k := 2 * √D) (by positivity) F
  have hlD := Real.log_nonneg hD
  rcases eq_or_ne v 0 with rfl | hv
  · rw [sdiff, sdiff, map_zero, map_zero, powKer, logKer, trKer_zero, trKer_zero]; norm_num
  have h1 := nrm_stretch_le_D F hDM hv8 ht
  have h2 := nrm_stretch_le_D (t := -t) F hDM hv8 (by rwa [abs_neg])
  have h3 : nrm a b c v ≤ D := (F.up _).trans ((mul_le_mul_of_nonneg_left hv8 F.hM.le).trans (by linarith [F.hM]))
  have n0 := F.pos hv
  have n1 := F.pos (stretch_ne_zero hv t)
  have n2 := F.pos (stretch_ne_zero hv (-t))
  set x := logChange a b c t v with hx
  set x' := logChange a b c (-t) v with hx'
  have h4 : 4 * (M / m) * |t| ≤ 1 := by nlinarith [abs_nonneg t]
  have bx := F.abs_logChange_le hv (by linarith : |t| ≤ 1) h4
  have bx' := F.abs_logChange_le (t := -t) hv (by rw [abs_neg]; linarith) (by rwa [abs_neg])
  rw [abs_neg] at bx'
  have bs := F.abs_logChange_add_le hv h
  rw [← hx] at bx bs
  rw [← hx'] at bx' bs
  set z := ‖v‖ ^ ((5 / 2 : ℝ) - 3) with hz
  have z0 : 0 ≤ z := Real.rpow_nonneg (norm_nonneg _) _
  have z1 := one_le_three_mul hv hv8
  rw [← hz] at z1
  -- the power
  set N := nrm a b c v ^ (-β) with hN
  have hN0 : 0 < N := Real.rpow_pos_of_pos n0 _
  have ep : ∀ u, 0 < nrm a b c u → nrm a b c u ^ (-β) = N * Real.exp (-β * (Real.log (nrm a b c u) - Real.log (nrm a b c v))) := fun u hu => by
    rw [hN, Real.rpow_def_of_pos hu, Real.rpow_def_of_pos n0, ← Real.exp_add]; congr 1; ring
  have hf : powKer β D a b c v = (N - D ^ (-β)) / β := by
    unfold powKer; rw [trKer_of_ne _ _ _ _ _ hv, min_eq_left h3]; rfl
  have hfle : powKer β D a b c v ≤ kerConst (2 * √D) m M * z := (ker_trKer (prof_pow hD hβ hβ1) F).le v
  have hf0 : 0 ≤ powKer β D a b c v := (ker_trKer (prof_pow hD hβ hβ1) F).nonneg v
  have eN : N = D ^ (-β) + β * powKer β D a b c v := by rw [hf]; field_simp; ring
  have dD1 : D ^ (-β) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hD (by linarith)
  have dD2 : 1 - β * Real.log D ≤ D ^ (-β) := by
    rw [Real.rpow_def_of_pos hD0]; linarith [Real.add_one_le_exp (Real.log D * -β)]
  have e : sdiff (powKer β D a b c) t v = N * ((Real.exp (-β * x) - 1) + (Real.exp (-β * x') - 1)) / β := by
    unfold sdiff
    rw [hf]
    unfold powKer
    rw [trKer_of_ne _ _ _ _ _ (stretch_ne_zero hv t), trKer_of_ne _ _ _ _ _ (stretch_ne_zero hv (-t)), min_eq_left h1, min_eq_left h2]
    unfold powProf
    rw [ep _ n1, ep _ n2, hx, hx']
    unfold logChange
    ring
  have ex : ∀ x, |x| ≤ 4 * (M / m) * |t| → Real.exp (-β * x) - 1 ≤ -β * x + β ^ 2 * (16 * (M / m) ^ 2 * t ^ 2) := fun x hx => by
    have h5 : |-β * x| ≤ 1 := by rw [abs_mul, abs_neg, abs_of_pos hβ]; nlinarith [abs_nonneg x]
    have h6 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le h5)).2
    have h7 : x ^ 2 ≤ 16 * (M / m) ^ 2 * t ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg x) hx 2
      rw [sq_abs, mul_pow, mul_pow, sq_abs] at this; linarith
    have h8 : (-β * x) ^ 2 ≤ β ^ 2 * (16 * (M / m) ^ 2 * t ^ 2) := by
      rw [mul_pow, neg_sq]; exact mul_le_mul_of_nonneg_left h7 (sq_nonneg β)
    linarith
  have s0 : sdiff (logKer D a b c) t v = -(x + x') := sdiff_logKer F hDM hv hv8 ht
  rw [e, s0]
  set K := kerConst (2 * √D) m M with hK
  set f := powKer β D a b c v with hfdef
  set A := 64 * (M / m) ^ 4 * t ^ 2 with hA
  set B := 16 * (M / m) ^ 2 * t ^ 2 with hB
  have hX : (Real.exp (-β * x) - 1) + (Real.exp (-β * x') - 1) ≤ -β * (x + x') + β ^ 2 * (2 * B) := by linarith [ex x bx, ex x' bx']
  have s4 : β * (cmpConst m M D * t ^ 2) * z = β * ((3 * Real.log D + K) * A * z) + β * ((3 + K) * (2 * B) * z) := by
    unfold cmpConst; rw [← hK, hA, hB]; ring
  rw [s4]
  exact cmp_arith hβ hβ1 hN0 eN dD1 dD2 hf0 hfle hlD hC z0 z1 bs (by positivity) (by positivity) hX

end InverseConstants
