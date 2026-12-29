/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.LogCompare

/-!
# The truncated kernel of the lower end

The power `x ^ (-(1 - e / 2))` is replaced below `θ` by its tangent.  The resulting kernel is bounded, and its second differences
along the stretching flow are bounded by the square of the time.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace InverseConstants

variable {a b m M t e θ : ℝ} {v w : Plane}

/-- A function of the maximum, stationary at the threshold. -/
lemma hasDerivAt_max_comp {F F1 : ℝ → ℝ} (h1 : ∀ u, θ ≤ u → HasDerivAt F (F1 u) u) (h0 : F1 θ = 0) (x : ℝ) :
    HasDerivAt (fun x => F (max x θ)) (F1 (max x θ)) x := by
  rcases lt_trichotomy x θ with hx | rfl | hx
  · rw [max_eq_right hx.le, h0]
    refine (hasDerivAt_const x (F θ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hx] with y hy
    rw [max_eq_right (le_of_lt hy)]
  · rw [max_self, h0]
    have h := h1 x le_rfl
    rw [h0, hasDerivAt_iff_isLittleO] at h
    rw [hasDerivAt_iff_isLittleO]
    have c : Tendsto (fun y => max y x) (𝓝 x) (𝓝 x) := by
      have : Continuous fun y : ℝ => max y x := by fun_prop
      simpa using this.tendsto x
    have h2 := h.comp_tendsto c
    simp only [Function.comp_def, max_self, smul_zero, sub_zero] at h2 ⊢
    refine h2.trans_isBigO (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun y => ?_))
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    rcases le_total y x with h | h
    · rw [max_eq_right h, sub_self, abs_zero]; exact abs_nonneg _
    · rw [max_eq_left h]
  · rw [max_eq_left hx.le]
    refine (h1 x hx.le).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with y hy
    rw [max_eq_left (le_of_lt hy)]

/-- The power, continued by its tangent below `θ`. -/
noncomputable def lowG (e θ x : ℝ) : ℝ := max x θ ^ (-(1 - e / 2)) + (1 - e / 2) * θ ^ (-(2 - e / 2)) * (max x θ - x)

/-- Its derivative. -/
noncomputable def lowG1 (e θ x : ℝ) : ℝ := -((1 - e / 2) * max x θ ^ (-(2 - e / 2)))

lemma hasDerivAt_lowG (hθ : 0 < θ) (x : ℝ) : HasDerivAt (lowG e θ) (lowG1 e θ x) x := by
  set B := (1 - e / 2) * θ ^ (-(2 - e / 2)) with hB
  have h := hasDerivAt_max_comp (θ := θ) (F := fun u => u ^ (-(1 - e / 2)) + B * u) (F1 := fun u => -(1 - e / 2) * u ^ (-(2 - e / 2)) + B)
    (fun u hu => by
      have h1 := (Real.hasDerivAt_rpow_const (x := u) (p := -(1 - e / 2)) (Or.inl (hθ.trans_le hu).ne')).add ((hasDerivAt_id' u).const_mul B)
      refine h1.congr_deriv ?_
      rw [mul_one, show -(1 - e / 2) - 1 = -(2 - e / 2) by ring]) (by simp only [hB]; ring) x
  have h2 := h.sub ((hasDerivAt_id' x).const_mul B)
  refine (h2.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  · rw [lowG1]; ring
  · simp only [lowG, Pi.sub_apply]; rw [← hB]; ring

lemma lowG_of_ge {x : ℝ} (h : θ ≤ x) : lowG e θ x = x ^ (-(1 - e / 2)) := by rw [lowG, max_eq_left h]; ring

lemma lowG_nonneg (hθ : 0 < θ) (he1 : e ≤ 1) (x : ℝ) : 0 ≤ lowG e θ x := by
  have h1 : 0 < max x θ := lt_max_of_lt_right hθ
  have h2 : 0 ≤ max x θ - x := sub_nonneg.2 (le_max_left _ _)
  have h3 : 0 ≤ 1 - e / 2 := by linarith
  unfold lowG; positivity

/-- The tangent lies below the power. -/
lemma lowG_le_rpow (hθ : 0 < θ) (he1 : e ≤ 1) {x : ℝ} (hx : 0 < x) : lowG e θ x ≤ x ^ (-(1 - e / 2)) := by
  rcases le_total θ x with h | h
  · rw [lowG_of_ge h]
  rw [lowG, max_eq_right h]
  set p := 1 - e / 2 with hp
  have hp0 : 0 ≤ p := by linarith
  have hq : 0 < x / θ := div_pos hx hθ
  have h1 : 1 - p * (x / θ - 1) ≤ (x / θ) ^ (-p) := by
    rw [Real.rpow_def_of_pos hq]
    have h2 := Real.add_one_le_exp (Real.log (x / θ) * -p)
    have h3 := Real.log_le_sub_one_of_pos hq
    nlinarith
  have h4 := Real.rpow_pos_of_pos hθ (-p)
  have e1 : x ^ (-p) = θ ^ (-p) * (x / θ) ^ (-p) := by rw [← Real.mul_rpow hθ.le hq.le]; congr 1; field_simp
  have e2 : θ ^ (-(2 - e / 2)) = θ ^ (-p) * θ⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hθ]; congr 1; rw [hp]; ring
  rw [e1, e2]
  calc θ ^ (-p) + p * (θ ^ (-p) * θ⁻¹) * (θ - x) = θ ^ (-p) * (1 - p * (x / θ - 1)) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 h4.le

lemma max_rpow_le (hθ : 0 < θ) (hθ1 : θ ≤ 1) {s : ℝ} {n : ℕ} (hs : 0 ≤ s) (hn : s ≤ n) (x : ℝ) : max x θ ^ (-s) ≤ 1 / θ ^ n := by
  refine (Real.rpow_le_rpow_of_nonpos hθ (le_max_right x θ) (by linarith)).trans ?_
  refine (Real.rpow_le_rpow_of_exponent_ge hθ hθ1 (neg_le_neg hn)).trans (le_of_eq ?_)
  rw [Real.rpow_neg hθ.le, Real.rpow_natCast, one_div]

lemma abs_lowG1_le (hθ : 0 < θ) (hθ1 : θ ≤ 1) (he : 0 < e) (he1 : e ≤ 1) (x : ℝ) : |lowG1 e θ x| ≤ 1 / θ ^ 2 := by
  have h0 : 0 < max x θ := lt_max_of_lt_right hθ
  have h1 := max_rpow_le (n := 2) hθ hθ1 (s := 2 - e / 2) (by linarith) (by push_cast; linarith) x
  have h2 := Real.rpow_nonneg h0.le (-(2 - e / 2))
  rw [lowG1, abs_neg, abs_of_nonneg (mul_nonneg (by linarith) h2)]
  nlinarith

lemma lowG1_lip (hθ : 0 < θ) (hθ1 : θ ≤ 1) (he : 0 < e) (he1 : e ≤ 1) (x y : ℝ) :
    |lowG1 e θ x - lowG1 e θ y| ≤ 2 / θ ^ 3 * |x - y| := by
  have h := (convex_Ici θ).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun u : ℝ => u ^ (-(2 - e / 2)))
    (f' := fun u => -(2 - e / 2) * u ^ (-(2 - e / 2) - 1)) (C := 2 / θ ^ 3) (fun u hu =>
      (Real.hasDerivAt_rpow_const (Or.inl (hθ.trans_le hu).ne')).hasDerivWithinAt) (fun u hu => by
      have h1 := max_rpow_le (n := 3) hθ hθ1 (s := 3 - e / 2) (by linarith) (by push_cast; linarith) u
      have hu' : θ ≤ u := hu
      rw [max_eq_left hu'] at h1
      have h2 := Real.rpow_nonneg (hθ.trans_le hu').le (-(3 - e / 2))
      rw [show -(2 - e / 2) - 1 = -(3 - e / 2) by ring, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by linarith : 0 < 2 - e / 2), abs_of_nonneg h2,
        show 2 / θ ^ 3 = 2 * (1 / θ ^ 3) by ring]
      exact mul_le_mul (by linarith) h1 h2 (by norm_num)) (show max y θ ∈ Ici θ from le_max_right _ _) (show max x θ ∈ Ici θ from le_max_right _ _)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
  have h3 : |max x θ - max y θ| ≤ |x - y| := abs_max_sub_max_le_abs x y θ
  have h4 : 0 ≤ 2 / θ ^ 3 * |x - y| := by positivity
  rw [lowG1, lowG1, show -((1 - e / 2) * max x θ ^ (-(2 - e / 2))) - -((1 - e / 2) * max y θ ^ (-(2 - e / 2))) =
    -((1 - e / 2) * (max x θ ^ (-(2 - e / 2)) - max y θ ^ (-(2 - e / 2)))) by ring, abs_neg, abs_mul, abs_of_pos (by linarith : 0 < 1 - e / 2)]
  have h5 := h.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  have := abs_nonneg (max x θ ^ (-(2 - e / 2)) - max y θ ^ (-(2 - e / 2)))
  nlinarith

/-- The first-order expansion. -/
lemma lowG_taylor (hθ : 0 < θ) (hθ1 : θ ≤ 1) (he : 0 < e) (he1 : e ≤ 1) (x y : ℝ) :
    |lowG e θ y - lowG e θ x - lowG1 e θ x * (y - x)| ≤ 2 / θ ^ 3 * (y - x) ^ 2 := by
  have h := (convex_uIcc x y).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun u => lowG e θ u - lowG1 e θ x * u)
    (f' := fun u => lowG1 e θ u - lowG1 e θ x * 1) (C := 2 / θ ^ 3 * |y - x|) (fun u _ =>
      ((hasDerivAt_lowG hθ u).sub ((hasDerivAt_id' u).const_mul _)).hasDerivWithinAt) (fun u hu => by
      rw [mul_one, Real.norm_eq_abs]
      exact (lowG1_lip hθ hθ1 he he1 u x).trans (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hu) (by positivity))) left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, ← sq, sq_abs] at h
  rwa [show lowG e θ y - lowG e θ x - lowG1 e θ x * (y - x) = lowG e θ y - lowG1 e θ x * y - (lowG e θ x - lowG1 e θ x * x) by ring]

lemma lowG_sq_le (hθ : 0 < θ) (hθ1 : θ ≤ 1) (he : 0 < e) (he1 : e ≤ 1) {r : ℝ} (hr : 0 < r) :
    lowG e θ (r ^ 2) ≤ 2 / θ ^ 2 * r ^ ((5 / 2 : ℝ) - 3) := by
  have hk : 1 ≤ 2 / θ ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
  rcases le_total r 1 with h | h
  · have h1 : 1 ≤ r ^ ((5 / 2 : ℝ) - 3) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr h (by norm_num)
    have h2 : lowG e θ (r ^ 2) ≤ 2 / θ ^ 2 := by
      have m1 := max_rpow_le (n := 1) hθ hθ1 (s := 1 - e / 2) (by linarith) (by push_cast; linarith) (r ^ 2)
      have m2 := max_rpow_le (n := 2) hθ hθ1 (s := 2 - e / 2) (by linarith) (by push_cast; linarith) θ
      rw [max_self] at m2
      have m4 : 0 ≤ θ ^ (-(2 - e / 2)) := Real.rpow_nonneg hθ.le _
      have hθ2 : 0 < θ ^ 2 := by positivity
      rcases le_total θ (r ^ 2) with h3 | h3
      · rw [lowG_of_ge h3]; rw [max_eq_left h3, pow_one] at m1
        refine m1.trans ?_
        rw [div_le_div_iff₀ hθ hθ2]; nlinarith
      · rw [lowG]
        rw [max_eq_right h3] at m1 ⊢
        rw [pow_one] at m1
        have m3 : (1 - e / 2) * θ ^ (-(2 - e / 2)) * (θ - r ^ 2) ≤ 1 / θ ^ 2 * θ := by
          refine mul_le_mul ?_ (by nlinarith) (by linarith) (by positivity)
          nlinarith
        have m5 : 1 / θ ^ 2 * θ = 1 / θ := by field_simp
        have m6 : 1 / θ ≤ 1 / θ ^ 2 := by rw [div_le_div_iff₀ hθ hθ2]; nlinarith
        rw [m5] at m3
        rw [show 2 / θ ^ 2 = 1 / θ ^ 2 + 1 / θ ^ 2 by ring]; linarith
    exact h2.trans (le_mul_of_one_le_right (by positivity) h1)
  · refine (lowG_le_rpow hθ he1 (by positivity)).trans ?_
    have h1 : (r ^ 2) ^ (-(1 - e / 2)) = r ^ (e - 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]; congr 1; push_cast; ring
    rw [h1]
    have h2 : r ^ (e - 2) ≤ r ^ ((5 / 2 : ℝ) - 3) := Real.rpow_le_rpow_of_exponent_le h (by linarith)
    exact h2.trans (le_mul_of_one_le_left (Real.rpow_nonneg hr.le _) hk)

lemma lowG_sq_diff (hθ : 0 < θ) (hθ1 : θ ≤ 1) (he : 0 < e) (he1 : e ≤ 1) {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) :
    |lowG e θ (r ^ 2) - lowG e θ (s ^ 2)| ≤ 2 / θ ^ 2 * (s - r) * r ^ ((3 / 2 : ℝ) - 3) := by
  have hk : 1 ≤ 1 / θ ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
  have h := (convex_Icc r s).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun u => lowG e θ (u ^ 2))
    (f' := fun u => lowG1 e θ (u ^ 2) * (2 * u)) (C := 2 / θ ^ 2 * r ^ ((3 / 2 : ℝ) - 3)) (fun u _ => by
      refine (((hasDerivAt_lowG hθ (u ^ 2)).comp u (hasDerivAt_pow 2 u)).congr_deriv ?_).hasDerivWithinAt
      push_cast; ring) (fun u hu => by
      have hu0 : 0 < u := hr.trans_le hu.1
      have p1 := abs_lowG1_le hθ hθ1 he he1 (u ^ 2)
      have mono : u ^ ((3 / 2 : ℝ) - 3) ≤ r ^ ((3 / 2 : ℝ) - 3) := Real.rpow_le_rpow_of_nonpos hr hu.1 (by norm_num)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * u)]
      have goal : |lowG1 e θ (u ^ 2)| * u ≤ 1 / θ ^ 2 * u ^ ((3 / 2 : ℝ) - 3) := by
        rcases le_total u 1 with h1 | h1
        · have q1 : 1 ≤ u ^ ((3 / 2 : ℝ) - 3) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu0 h1 (by norm_num)
          exact mul_le_mul p1 (h1.trans q1) hu0.le (by positivity)
        · have q2 : |lowG1 e θ (u ^ 2)| ≤ (u ^ 2) ^ (-(2 - e / 2)) := by
            have q3 : 0 < max (u ^ 2) θ := lt_max_of_lt_right hθ
            have q4 := Real.rpow_nonneg q3.le (-(2 - e / 2))
            rw [lowG1, abs_neg, abs_of_nonneg (mul_nonneg (by linarith) q4)]
            refine le_trans (by nlinarith) (Real.rpow_le_rpow_of_nonpos (by positivity) (le_max_left (u ^ 2) θ) (by linarith))
          have q5 : (u ^ 2) ^ (-(2 - e / 2)) * u = u ^ (e - 3) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le, ← Real.rpow_add_one hu0.ne']; congr 1; push_cast; ring
          have q6 : u ^ (e - 3) ≤ u ^ ((3 / 2 : ℝ) - 3) := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
          calc _ ≤ (u ^ 2) ^ (-(2 - e / 2)) * u := mul_le_mul_of_nonneg_right q2 hu0.le
            _ ≤ u ^ ((3 / 2 : ℝ) - 3) := by rw [q5]; exact q6
            _ ≤ _ := le_mul_of_one_le_left (Real.rpow_nonneg hu0.le _) hk
      have goal2 := goal.trans (mul_le_mul_of_nonneg_left mono (by positivity : 0 ≤ 1 / θ ^ 2))
      rw [show 2 / θ ^ 2 * r ^ ((3 / 2 : ℝ) - 3) = 2 * (1 / θ ^ 2 * r ^ ((3 / 2 : ℝ) - 3)) by ring]
      linarith) (left_mem_Icc.2 hrs) (right_mem_Icc.2 hrs)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hrs)] at h
  exact h.trans_eq (by ring)

/-- The truncated kernel. -/
noncomputable def lowKer (e θ a b : ℝ) (v : Plane) : ℝ := by classical exact if v = 0 then 0 else lowG e θ (qf a b 1 v)

lemma lowKer_zero (e θ a b : ℝ) : lowKer e θ a b 0 = 0 := by simp [lowKer]

lemma lowKer_of_ne (hv : v ≠ 0) : lowKer e θ a b v = lowG e θ (qf a b 1 v) := by simp [lowKer, hv]

lemma nrm_sq (a b c : ℝ) (v : Plane) : nrm a b c v ^ 2 = qf a b c v := by rw [nrm, Real.sq_sqrt (by unfold qf; positivity)]

theorem ker_lowKer (hθ : 0 < θ) (hθ1 : θ ≤ 1) (he : 0 < e) (he1 : e ≤ 1) (F : Frm a b 1 m M) :
    Ker (lowKer e θ a b) (kerConst (2 / θ ^ 2) m M) := by
  have hm := F.hm
  have hM := F.hM
  set k := 2 / θ ^ 2 with hkd
  have hk : 0 ≤ k := by positivity
  have c1 : k * m ^ ((5 / 2 : ℝ) - 3) ≤ kerConst k m M := le_add_of_nonneg_right (by positivity)
  have c2 : k * M * m ^ ((3 / 2 : ℝ) - 3) ≤ kerConst k m M := le_add_of_nonneg_left (by positivity)
  have K0 := kerConst_nonneg hk F
  have hpow : ∀ {v : Plane}, v ≠ 0 → ∀ e : ℝ, e ≤ 0 → nrm a b 1 v ^ e ≤ m ^ e * ‖v‖ ^ e := fun {v} hv e he => by
    rw [← Real.mul_rpow hm.le (norm_nonneg _)]
    exact Real.rpow_le_rpow_of_nonpos (mul_pos hm (norm_pos_iff.2 hv)) (F.lo v) he
  have nn : ∀ v, 0 ≤ lowKer e θ a b v := fun v => by
    rcases eq_or_ne v 0 with rfl | hv
    · rw [lowKer_zero]
    · rw [lowKer_of_ne hv]; exact lowG_nonneg hθ he1 _
  have le : ∀ v, lowKer e θ a b v ≤ kerConst k m M * ‖v‖ ^ ((5 / 2 : ℝ) - 3) := fun v => by
    have hz : 0 ≤ ‖v‖ ^ ((5 / 2 : ℝ) - 3) := Real.rpow_nonneg (norm_nonneg _) _
    rcases eq_or_ne v 0 with rfl | hv
    · rw [lowKer_zero]; exact mul_nonneg K0 hz
    · rw [lowKer_of_ne hv, ← nrm_sq]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right c1 hz)
      rw [mul_assoc]
      exact (lowG_sq_le hθ hθ1 he he1 (F.pos hv)).trans (mul_le_mul_of_nonneg_left (hpow hv _ (by norm_num)) hk)
  have half : ∀ v w : Plane, v ≠ 0 → w ≠ 0 → nrm a b 1 v ≤ nrm a b 1 w →
      |lowKer e θ a b v - lowKer e θ a b w| ≤ kerConst k m M * ‖v - w‖ * ‖v‖ ^ ((3 / 2 : ℝ) - 3) := fun v w hv hw h => by
    have hz : 0 ≤ ‖v‖ ^ ((3 / 2 : ℝ) - 3) := Real.rpow_nonneg (norm_nonneg _) _
    rw [lowKer_of_ne hv, lowKer_of_ne hw, ← nrm_sq, ← nrm_sq]
    refine (lowG_sq_diff hθ hθ1 he he1 (F.pos hv) h).trans ?_
    have h2 : nrm a b 1 w - nrm a b 1 v ≤ M * ‖v - w‖ := by
      have := (nrm_sub_le a b 1 w v).trans (F.up _)
      rw [norm_sub_rev] at this
      linarith [le_abs_self (nrm a b 1 w - nrm a b 1 v)]
    calc k * (nrm a b 1 w - nrm a b 1 v) * nrm a b 1 v ^ ((3 / 2 : ℝ) - 3)
        ≤ k * (M * ‖v - w‖) * (m ^ ((3 / 2 : ℝ) - 3) * ‖v‖ ^ ((3 / 2 : ℝ) - 3)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2 hk) (hpow hv _ (by norm_num)) (Real.rpow_nonneg (nrm_nonneg _ _ _ _) _) (by positivity)
      _ = k * M * m ^ ((3 / 2 : ℝ) - 3) * (‖v - w‖ * ‖v‖ ^ ((3 / 2 : ℝ) - 3)) := by ring
      _ ≤ kerConst k m M * (‖v - w‖ * ‖v‖ ^ ((3 / 2 : ℝ) - 3)) := mul_le_mul_of_nonneg_right c2 (by positivity)
      _ = _ := by ring
  have zz : ∀ w : Plane, |lowKer e θ a b 0 - lowKer e θ a b w| ≤
      kerConst k m M * ‖(0 : Plane) - w‖ * (‖(0 : Plane)‖ ^ ((3 / 2 : ℝ) - 3) + ‖w‖ ^ ((3 / 2 : ℝ) - 3)) := fun w => by
    rcases eq_or_ne w 0 with rfl | hw
    · simp
    · have h1 : ‖w‖ * ‖w‖ ^ ((3 / 2 : ℝ) - 3) = ‖w‖ ^ ((5 / 2 : ℝ) - 3) := by
        rw [show (5 / 2 : ℝ) - 3 = 1 + (3 / 2 - 3) by norm_num, Real.rpow_add (norm_pos_iff.2 hw), Real.rpow_one]
      rw [lowKer_zero, zero_sub, zero_sub, abs_neg, norm_neg, norm_zero, Real.zero_rpow (by norm_num), zero_add, abs_of_nonneg (nn w), mul_assoc, h1]
      exact le w
  refine ⟨?_, nn, fun v => ?_, le, fun v w => ?_⟩
  · classical
    unfold lowKer
    refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
    have : Continuous (lowG e θ) := continuous_iff_continuousAt.2 fun x => (hasDerivAt_lowG hθ x).continuousAt
    exact (this.comp (continuous_qf a b 1)).measurable
  · rcases eq_or_ne v 0 with rfl | hv
    · simp
    · rw [lowKer_of_ne hv, lowKer_of_ne (neg_ne_zero.2 hv), ← nrm_sq, ← nrm_sq, nrm_neg]
  · have z1 : 0 ≤ ‖v‖ ^ ((3 / 2 : ℝ) - 3) := Real.rpow_nonneg (norm_nonneg _) _
    have z2 : 0 ≤ ‖w‖ ^ ((3 / 2 : ℝ) - 3) := Real.rpow_nonneg (norm_nonneg _) _
    rcases eq_or_ne v 0 with rfl | hv
    · exact zz w
    rcases eq_or_ne w 0 with rfl | hw
    · have := zz v
      rwa [abs_sub_comm, norm_sub_rev, add_comm] at this
    rcases le_total (nrm a b 1 v) (nrm a b 1 w) with h | h
    · exact (half v w hv hw h).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    · have := half w v hw hv h
      rw [abs_sub_comm, norm_sub_rev] at this
      exact this.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

end InverseConstants
