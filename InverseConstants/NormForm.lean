/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.DirAverage
public import InverseConstants.KernelSecond

@[expose] public section

/-!
# Truncated kernels of a Euclidean norm

The logarithm and the small negative powers of a Euclidean norm, truncated far away, satisfy the bounds of a weakly
singular kernel with constants that depend only on the bounds of the norm.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace InverseConstants

/-- The Euclidean norm with a triangular matrix. -/
noncomputable def nrm (a b c : ℝ) (v : Plane) : ℝ := √(qf a b c v)

/-- The bounds of the norm. -/
structure Frm (a b c m M : ℝ) : Prop where
  ha : 0 < a
  hc : 0 < c
  hm : 0 < m
  lo : ∀ v, m * ‖v‖ ≤ nrm a b c v
  up : ∀ v, nrm a b c v ≤ M * ‖v‖

variable {a b c m M D t : ℝ} {v w : Plane}

lemma nrm_eq (a b c : ℝ) (v : Plane) : nrm a b c v = ‖(!₂[a * v 0 + b * v 1, c * v 1] : Plane)‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, nrm, qf]; simp [mul_pow]

lemma nrm_nonneg (a b c : ℝ) (v : Plane) : 0 ≤ nrm a b c v := Real.sqrt_nonneg _

lemma nrm_neg (a b c : ℝ) (v : Plane) : nrm a b c (-v) = nrm a b c v := by
  unfold nrm qf; congr 1; simp only [PiLp.neg_apply]; ring

lemma continuous_nrm (a b c : ℝ) : Continuous (nrm a b c) := (continuous_qf a b c).sqrt

lemma nrm_sub_le (a b c : ℝ) (v w : Plane) : |nrm a b c v - nrm a b c w| ≤ nrm a b c (v - w) := by
  rw [nrm_eq, nrm_eq, nrm_eq]
  refine (abs_norm_sub_norm_le _ _).trans_eq (congrArg _ ?_)
  ext i; fin_cases i <;> simp <;> ring

lemma nrm_stretch (a b c t : ℝ) (v : Plane) :
    nrm a b c (stretch t v) = nrm (a * Real.exp t) (b * Real.exp (-t)) (c * Real.exp (-t)) v := by
  unfold nrm qf; congr 1; simp only [stretch_zero_apply, stretch_one_apply]; ring

lemma log_nrm (a b c : ℝ) (v : Plane) : Real.log (nrm a b c v) = Real.log (qf a b c v) / 2 :=
  Real.log_sqrt (by unfold qf; positivity)

namespace Frm

lemma pos (F : Frm a b c m M) (hv : v ≠ 0) : 0 < nrm a b c v := (mul_pos F.hm (norm_pos_iff.2 hv)).trans_le (F.lo v)

lemma hM (F : Frm a b c m M) : 0 < M := by
  have hv : (!₂[1, 0] : Plane) ≠ 0 := fun h => by simpa using congrArg (fun x : Plane => x 0) h
  exact pos_of_mul_pos_left ((F.pos hv).trans_le (F.up _)) (norm_nonneg _)

lemma le_exp_mul (t : ℝ) (v : Plane) : Real.exp (-|t|) * ‖v‖ ≤ ‖stretch t v‖ := by
  have h := norm_stretch_le (-t) (stretch t v)
  rw [stretch_neg_stretch, abs_neg] at h
  calc _ ≤ Real.exp (-|t|) * (Real.exp |t| * ‖stretch t v‖) := by gcongr
    _ = _ := by rw [← mul_assoc, ← Real.exp_add]; simp

lemma stretch (F : Frm a b c m M) (t : ℝ) :
    Frm (a * Real.exp t) (b * Real.exp (-t)) (c * Real.exp (-t)) (m * Real.exp (-|t|)) (M * Real.exp |t|) where
  ha := mul_pos F.ha (Real.exp_pos _)
  hc := mul_pos F.hc (Real.exp_pos _)
  hm := mul_pos F.hm (Real.exp_pos _)
  lo v := by
    rw [← nrm_stretch, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (le_exp_mul t v) F.hm.le).trans (F.lo _)
  up v := by
    rw [← nrm_stretch, mul_assoc]
    exact (F.up _).trans (mul_le_mul_of_nonneg_left (norm_stretch_le t v) F.hM.le)

end Frm

/-- The kernel of a profile, truncated at `D`. -/
noncomputable def trKer (Ψ : ℝ → ℝ) (D a b c : ℝ) (v : Plane) : ℝ := by
  classical exact if v = 0 then 0 else Ψ (min (nrm a b c v) D)

/-- The conditions on a profile. -/
structure Prof (Ψ : ℝ → ℝ) (D k : ℝ) : Prop where
  meas : Measurable Ψ
  hD : 0 < D
  hk : 0 ≤ k
  zero : Ψ D = 0
  nonneg : ∀ r, 0 < r → r ≤ D → 0 ≤ Ψ r
  le : ∀ r, 0 < r → r ≤ D → Ψ r ≤ k * r ^ ((5 / 2 : ℝ) - 3)
  diff : ∀ r s, 0 < r → r ≤ s → s ≤ D → |Ψ r - Ψ s| ≤ k * (s - r) * r ^ ((3 / 2 : ℝ) - 3)

/-- The constant of the truncated kernel. -/
noncomputable def kerConst (k m M : ℝ) : ℝ := k * m ^ ((5 / 2 : ℝ) - 3) + k * M * m ^ ((3 / 2 : ℝ) - 3)

lemma kerConst_nonneg {k : ℝ} (hk : 0 ≤ k) (F : Frm a b c m M) : 0 ≤ kerConst k m M := by
  have := F.hm; have := F.hM; unfold kerConst; positivity

lemma trKer_zero (Ψ : ℝ → ℝ) (D a b c : ℝ) : trKer Ψ D a b c 0 = 0 := by simp [trKer]

lemma trKer_of_ne (Ψ : ℝ → ℝ) (D a b c : ℝ) (hv : v ≠ 0) : trKer Ψ D a b c v = Ψ (min (nrm a b c v) D) := by simp [trKer, hv]

lemma trKer_stretch (Ψ : ℝ → ℝ) (D a b c t : ℝ) (v : Plane) :
    trKer Ψ D a b c (stretch t v) = trKer Ψ D (a * Real.exp t) (b * Real.exp (-t)) (c * Real.exp (-t)) v := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [map_zero, trKer_zero, trKer_zero]
  · rw [trKer_of_ne _ _ _ _ _ hv, trKer_of_ne _ _ _ _ _ (stretch_ne_zero hv t), nrm_stretch]

theorem ker_trKer {Ψ : ℝ → ℝ} {k : ℝ} (P : Prof Ψ D k) (F : Frm a b c m M) : Ker (trKer Ψ D a b c) (kerConst k m M) := by
  have hm := F.hm
  have hM := F.hM
  have hk := P.hk
  have hmin : ∀ {v : Plane}, v ≠ 0 → 0 < min (nrm a b c v) D := fun hv => lt_min (F.pos hv) P.hD
  have c1 : k * m ^ ((5 / 2 : ℝ) - 3) ≤ kerConst k m M := le_add_of_nonneg_right (by positivity)
  have c2 : k * M * m ^ ((3 / 2 : ℝ) - 3) ≤ kerConst k m M := le_add_of_nonneg_left (by positivity)
  have hpow : ∀ {v : Plane}, v ≠ 0 → ∀ e : ℝ, e ≤ 0 → nrm a b c v ^ e ≤ m ^ e * ‖v‖ ^ e := fun {v} hv e he => by
    rw [← Real.mul_rpow hm.le (norm_nonneg _)]
    exact Real.rpow_le_rpow_of_nonpos (mul_pos hm (norm_pos_iff.2 hv)) (F.lo v) he
  have nn : ∀ v, 0 ≤ trKer Ψ D a b c v := fun v => by
    rcases eq_or_ne v 0 with rfl | hv
    · rw [trKer_zero]
    · rw [trKer_of_ne _ _ _ _ _ hv]; exact P.nonneg _ (hmin hv) (min_le_right _ _)
  have le : ∀ v, trKer Ψ D a b c v ≤ kerConst k m M * ‖v‖ ^ ((5 / 2 : ℝ) - 3) := fun v => by
    have hz : 0 ≤ ‖v‖ ^ ((5 / 2 : ℝ) - 3) := Real.rpow_nonneg (norm_nonneg _) _
    rcases eq_or_ne v 0 with rfl | hv
    · rw [trKer_zero]; exact mul_nonneg (kerConst_nonneg hk F) hz
    · rw [trKer_of_ne _ _ _ _ _ hv]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right c1 hz)
      rw [mul_assoc]
      rcases le_total (nrm a b c v) D with h | h
      · rw [min_eq_left h]
        exact (P.le _ (F.pos hv) h).trans (mul_le_mul_of_nonneg_left (hpow hv _ (by norm_num)) hk)
      · rw [min_eq_right h, P.zero]; positivity
  have half : ∀ v w : Plane, v ≠ 0 → w ≠ 0 → nrm a b c v ≤ nrm a b c w →
      |trKer Ψ D a b c v - trKer Ψ D a b c w| ≤ kerConst k m M * ‖v - w‖ * ‖v‖ ^ ((3 / 2 : ℝ) - 3) := fun v w hv hw h => by
    have hz : 0 ≤ ‖v‖ ^ ((3 / 2 : ℝ) - 3) := Real.rpow_nonneg (norm_nonneg _) _
    rw [trKer_of_ne _ _ _ _ _ hv, trKer_of_ne _ _ _ _ _ hw]
    rcases le_total (nrm a b c v) D with h1 | h1
    · refine (P.diff _ _ (hmin hv) (min_le_min_right _ h) (min_le_right _ _)).trans ?_
      rw [min_eq_left h1]
      have h2 : min (nrm a b c w) D - nrm a b c v ≤ M * ‖v - w‖ := by
        have := (nrm_sub_le a b c w v).trans (F.up _)
        rw [norm_sub_rev] at this
        linarith [min_le_left (nrm a b c w) D, le_abs_self (nrm a b c w - nrm a b c v)]
      calc k * (min (nrm a b c w) D - nrm a b c v) * nrm a b c v ^ ((3 / 2 : ℝ) - 3)
          ≤ k * (M * ‖v - w‖) * (m ^ ((3 / 2 : ℝ) - 3) * ‖v‖ ^ ((3 / 2 : ℝ) - 3)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h2 hk) (hpow hv _ (by norm_num)) (Real.rpow_nonneg (nrm_nonneg _ _ _ _) _) (by positivity)
        _ = k * M * m ^ ((3 / 2 : ℝ) - 3) * (‖v - w‖ * ‖v‖ ^ ((3 / 2 : ℝ) - 3)) := by ring
        _ ≤ kerConst k m M * (‖v - w‖ * ‖v‖ ^ ((3 / 2 : ℝ) - 3)) := mul_le_mul_of_nonneg_right c2 (by positivity)
        _ = _ := by ring
    · rw [min_eq_right h1, min_eq_right (h1.trans h), sub_self, abs_zero]
      have := kerConst_nonneg hk F; positivity
  have K0 := kerConst_nonneg hk F
  have zz : ∀ w : Plane, |trKer Ψ D a b c 0 - trKer Ψ D a b c w| ≤
      kerConst k m M * ‖(0 : Plane) - w‖ * (‖(0 : Plane)‖ ^ ((3 / 2 : ℝ) - 3) + ‖w‖ ^ ((3 / 2 : ℝ) - 3)) := fun w => by
    rcases eq_or_ne w 0 with rfl | hw
    · simp
    · have h1 : ‖w‖ * ‖w‖ ^ ((3 / 2 : ℝ) - 3) = ‖w‖ ^ ((5 / 2 : ℝ) - 3) := by
        rw [show (5 / 2 : ℝ) - 3 = 1 + (3 / 2 - 3) by norm_num, Real.rpow_add (norm_pos_iff.2 hw), Real.rpow_one]
      rw [trKer_zero, zero_sub, zero_sub, abs_neg, norm_neg, norm_zero, Real.zero_rpow (by norm_num), zero_add, abs_of_nonneg (nn w), mul_assoc, h1]
      exact le w
  refine ⟨?_, nn, fun v => ?_, le, fun v w => ?_⟩
  · classical
    unfold trKer
    exact Measurable.ite (measurableSet_singleton 0) measurable_const (P.meas.comp ((continuous_nrm a b c).measurable.min measurable_const))
  · rcases eq_or_ne v 0 with rfl | hv
    · simp
    · rw [trKer_of_ne _ _ _ _ _ hv, trKer_of_ne _ _ _ _ _ (neg_ne_zero.2 hv), nrm_neg]
  · have z1 : 0 ≤ ‖v‖ ^ ((3 / 2 : ℝ) - 3) := Real.rpow_nonneg (norm_nonneg _) _
    have z2 : 0 ≤ ‖w‖ ^ ((3 / 2 : ℝ) - 3) := Real.rpow_nonneg (norm_nonneg _) _
    rcases eq_or_ne v 0 with rfl | hv
    · exact zz w
    rcases eq_or_ne w 0 with rfl | hw
    · have := zz v
      rwa [abs_sub_comm, norm_sub_rev, add_comm] at this
    rcases le_total (nrm a b c v) (nrm a b c w) with h | h
    · exact (half v w hv hw h).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    · have := half w v hw hv h
      rw [abs_sub_comm, norm_sub_rev] at this
      exact this.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

/-! ### The logarithmic profile -/

/-- The logarithmic profile. -/
noncomputable def logProf (D r : ℝ) : ℝ := Real.log D - Real.log r

lemma rpow_half_mul {r : ℝ} (hr : 0 < r) : r ^ ((3 / 2 : ℝ) - 3) * √r = r⁻¹ := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hr, ← Real.rpow_neg_one]; norm_num

lemma rpow_mul_sqrt {r : ℝ} (hr : 0 < r) : r ^ ((5 / 2 : ℝ) - 3) * √r = 1 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hr]; norm_num

lemma prof_log (hD : 0 < D) : Prof (logProf D) D (2 * √D) where
  meas := by have := Real.measurable_log; unfold logProf; fun_prop
  hD := hD
  hk := by positivity
  zero := sub_self _
  nonneg r hr h := sub_nonneg.2 (Real.log_le_log hr h)
  le r hr h := by
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (div_pos hD hr))
    rw [Real.log_sqrt (div_pos hD hr).le, Real.log_div hD.ne' hr.ne', Real.sqrt_div hD.le] at h1
    have h2 : r ^ ((5 / 2 : ℝ) - 3) = (√r)⁻¹ := eq_inv_of_mul_eq_one_left (rpow_mul_sqrt hr)
    unfold logProf
    rw [h2, mul_assoc, ← div_eq_mul_inv]; linarith
  diff r s hr h hs := by
    have hs0 := hr.trans_le h
    unfold logProf
    rw [show Real.log D - Real.log r - (Real.log D - Real.log s) = Real.log (s / r) by rw [Real.log_div hs0.ne' hr.ne']; ring,
      abs_of_nonneg (Real.log_nonneg ((one_le_div hr).2 h))]
    have h1 := Real.log_le_sub_one_of_pos (div_pos hs0 hr)
    have h2 : s / r - 1 = (s - r) * r⁻¹ := by field_simp
    have h3 : √r ≤ √D := Real.sqrt_le_sqrt (h.trans hs)
    have h4 : 0 ≤ r ^ ((3 / 2 : ℝ) - 3) := Real.rpow_nonneg hr.le _
    calc _ ≤ (s - r) * (r ^ ((3 / 2 : ℝ) - 3) * √r) := by rw [rpow_half_mul hr, ← h2]; exact h1
      _ ≤ (s - r) * (r ^ ((3 / 2 : ℝ) - 3) * √D) := by have := sub_nonneg.2 h; gcongr
      _ ≤ _ := by
        have := mul_nonneg (mul_nonneg (sub_nonneg.2 h) h4) (Real.sqrt_nonneg D)
        nlinarith

/-! ### The power profile -/

/-- The power profile. -/
noncomputable def powProf (β D r : ℝ) : ℝ := (r ^ (-β) - D ^ (-β)) / β

lemma prof_pow {β : ℝ} (hD : 1 ≤ D) (hβ : 0 < β) (hβ1 : β ≤ 1 / 2) : Prof (powProf β D) D (2 * √D) where
  meas := by unfold powProf; fun_prop
  hD := by linarith
  hk := by positivity
  zero := by simp [powProf]
  nonneg r hr h := div_nonneg (sub_nonneg.2 (Real.rpow_le_rpow_of_nonpos hr h (by linarith))) hβ.le
  le r hr h := by
    have hD0 : 0 < D := by linarith
    have hq : 0 < D / r := div_pos hD0 hr
    have h1 : 1 ≤ √(D / r) := Real.one_le_sqrt.2 ((one_le_div hr).2 h)
    have h2 := rpow_one_add_le_one_add_mul_self (s := √(D / r) - 1) (by linarith) (p := 2 * β) (by linarith) (by linarith)
    rw [show 1 + (√(D / r) - 1) = √(D / r) by ring, Real.sqrt_eq_rpow, ← Real.rpow_mul hq.le, show 1 / 2 * (2 * β) = β by ring,
      ← Real.sqrt_eq_rpow, Real.sqrt_div hD0.le, Real.div_rpow hD0.le hr.le] at h2
    have h3 : r ^ ((5 / 2 : ℝ) - 3) = (√r)⁻¹ := eq_inv_of_mul_eq_one_left (rpow_mul_sqrt hr)
    have h4 : D ^ (-β) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hD (by linarith)
    have h5 := Real.rpow_pos_of_pos hD0 (-β)
    have h6 : D ^ (-β) * (D ^ β / r ^ β) = r ^ (-β) := by
      rw [Real.rpow_neg hD0.le, Real.rpow_neg hr.le]
      have := (Real.rpow_pos_of_pos hD0 β).ne'
      field_simp
    have h7 : 0 ≤ √D / √r := by positivity
    unfold powProf
    rw [h3, mul_assoc, ← div_eq_mul_inv, div_le_iff₀ hβ, ← h6]
    calc _ = D ^ (-β) * (D ^ β / r ^ β - 1) := by ring
      _ ≤ D ^ (-β) * (2 * β * (√D / √r)) := by refine mul_le_mul_of_nonneg_left ?_ h5.le; nlinarith
      _ ≤ 1 * (2 * β * (√D / √r)) := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = _ := by ring
  diff r s hr h hs := by
    have hs0 := hr.trans_le h
    have hD0 : 0 < D := by linarith
    have h0 := sub_nonneg.2 h
    have hrβ := Real.rpow_pos_of_pos hr (-β)
    have h1 : r ^ (-β) - s ^ (-β) ≤ β * ((s - r) * r⁻¹) * r ^ (-β) := by
      have e : s ^ (-β) = r ^ (-β) * (s / r) ^ (-β) := by rw [← Real.mul_rpow hr.le (by positivity)]; congr 1; field_simp
      have l := Real.log_le_sub_one_of_pos (div_pos hs0 hr)
      have x := Real.add_one_le_exp (Real.log (s / r) * -β)
      rw [← Real.rpow_def_of_pos (div_pos hs0 hr)] at x
      have h2 : s / r - 1 = (s - r) * r⁻¹ := by field_simp
      rw [h2] at l
      rw [e]
      have h3 : 1 - (s / r) ^ (-β) ≤ β * ((s - r) * r⁻¹) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h3 hrβ.le]
    have h2 : s ^ (-β) ≤ r ^ (-β) := Real.rpow_le_rpow_of_nonpos hr h (by linarith)
    have h3 : r⁻¹ * r ^ (-β) ≤ r ^ ((3 / 2 : ℝ) - 3) * √D := by
      have e : r⁻¹ * r ^ (-β) = r ^ ((3 / 2 : ℝ) - 3) * r ^ (1 / 2 - β) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hr, ← Real.rpow_add hr]; congr 1; ring
      rw [e]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hr.le _)
      calc r ^ (1 / 2 - β) ≤ D ^ (1 / 2 - β) := Real.rpow_le_rpow hr.le (h.trans hs) (by linarith)
        _ ≤ D ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hD (by linarith)
        _ = √D := (Real.sqrt_eq_rpow D).symm
    have h4 : 0 ≤ r ^ ((3 / 2 : ℝ) - 3) := Real.rpow_nonneg hr.le _
    unfold powProf
    rw [show (r ^ (-β) - D ^ (-β)) / β - (s ^ (-β) - D ^ (-β)) / β = (r ^ (-β) - s ^ (-β)) / β by ring,
      abs_of_nonneg (div_nonneg (sub_nonneg.2 h2) hβ.le), div_le_iff₀ hβ]
    calc _ ≤ β * ((s - r) * (r⁻¹ * r ^ (-β))) := h1.trans_eq (by ring)
      _ ≤ β * ((s - r) * (r ^ ((3 / 2 : ℝ) - 3) * √D)) := by gcongr
      _ ≤ _ := by
        have := mul_nonneg (mul_nonneg hβ.le h0) (mul_nonneg h4 (Real.sqrt_nonneg D))
        nlinarith

end InverseConstants
