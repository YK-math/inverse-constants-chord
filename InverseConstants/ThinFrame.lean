/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.LineEnergy
public import InverseConstants.NearDiskLaw
public import InverseConstants.EdgeLowerSum

@[expose] public section

/-!
# The normal position of a body

Every body is, up to a similarity, the image under `diag (1, y)` of a body in the unit square which touches the sides at `(1, 0)`
and at a point `(s, 1)`. The images of such a body under `diag (1, ρ)` with fixed `ρ` have a ratio bounded from below.
-/

open Set Filter Topology MeasureTheory

namespace InverseConstants

variable {ι : Type} [Fintype ι] {u v : ι → Dir} {c e z : ι → ℝ} {K P : Set Plane} {κ y ρ b R h : ℝ}

/-- The second variation is invariant under similarities. -/
theorem curv_similar (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) {β r : ℝ} (hβ1 : β < 2) (q : Icc (1 : ℝ) 3) (hq : (q : ℝ) = 3 - β)
    (hP : IsPolygon u c) {S : Plane ≃L[ℝ] Plane} (H : IsImage S u v e) (hr : 0 < r) (hS : ∀ x, ‖S x‖ = r * ‖x‖) (z : ι → ℝ) :
    curv (logChord (ExpLaw.single q).law) v (fun i => c i + e i) z = curv (logChord (ExpLaw.single q).law) u c z := by
  have H0 : IsImage (ContinuousLinearEquiv.refl ℝ Plane) u u (fun _ => (0 : ℝ)) := ⟨fun i x => by simp⟩
  have T0 := tendsto_linEn hBM hβ1 q hq hP H0 z
  simp only [add_zero] at T0
  have T1 := tendsto_linEn hBM hβ1 q hq hP H z
  have rp : 0 < r ^ (-β) := Real.rpow_pos_of_pos hr _
  have e : ∀ A, linEn β S A = ENNReal.ofReal (r ^ (-β)) * linEn β (ContinuousLinearEquiv.refl ℝ Plane) A := fun A => by
    simp only [linEn, hS, ContinuousLinearEquiv.refl_apply, Real.mul_rpow hr.le (norm_nonneg _), ENNReal.ofReal_mul rp.le]
    simp only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have l : ∀ c', Real.log (linEn β S (wulff u c')).toReal =
      Real.log (r ^ (-β)) + Real.log (linEn β (ContinuousLinearEquiv.refl ℝ Plane) (wulff u c')).toReal := fun c' => by
    have b : IsBody ((ContinuousLinearEquiv.refl ℝ Plane) '' wulff u c') := by
      simpa using isBody_all hP.bounded c'
    have s := linEn_spec hβ1 q hq isClosed_wulff.measurableSet b
    rw [e, ENNReal.toReal_mul, ENNReal.toReal_ofReal rp.le, Real.log_mul rp.ne' (ENNReal.toReal_pos s.1.ne' s.2.1.ne).ne']
  have := tendsto_nhds_unique (T1.congr fun t => by
    rw [l, l, l, show ∀ a b c d : ℝ, 2 * (a + b) - (a + c) - (a + d) = 2 * b - c - d from fun a b c d => by ring]) T0
  have h4 : (4 - β) ≠ 0 := by intro h; linarith
  exact mul_left_cancel₀ h4 this

/-- The rotation by `-b` followed by the scaling of the axes. -/
noncomputable def frameMap (b R h : ℝ) (hR : R ≠ 0) (hh : h ≠ 0) : Plane ≃L[ℝ] Plane :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => !₂[(v 0 * Real.cos b + v 1 * Real.sin b) / R, (-(v 0 * Real.sin b) + v 1 * Real.cos b) / h]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x => by ext i; fin_cases i <;> simp <;> ring
      invFun := fun v => !₂[R * v 0 * Real.cos b - h * v 1 * Real.sin b, R * v 0 * Real.sin b + h * v 1 * Real.cos b]
      left_inv := fun v => by
        have := Real.sin_sq_add_cos_sq b
        ext i; fin_cases i
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_div_cancel₀ _ hR, mul_div_cancel₀ _ hh, Fin.zero_eta]
          linear_combination (v 0) * this
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_div_cancel₀ _ hR, mul_div_cancel₀ _ hh, Fin.mk_one]
          linear_combination (v 1) * this
      right_inv := fun v => by
        have := Real.sin_sq_add_cos_sq b
        ext i; fin_cases i
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta]
          rw [div_eq_iff hR]; linear_combination (R * v 0) * this
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.mk_one]
          rw [div_eq_iff hh]; linear_combination (h * v 1) * this }

lemma frameMap_apply (hR : R ≠ 0) (hh : h ≠ 0) (v : Plane) : frameMap b R h hR hh v =
    !₂[(v 0 * Real.cos b + v 1 * Real.sin b) / R, (-(v 0 * Real.sin b) + v 1 * Real.cos b) / h] := rfl

lemma norm_shear_frameMap (hR : 0 < R) (hh : 0 < h) (v : Plane) (hy : h / R ≠ 0) :
    ‖shear 0 (h / R) hy (frameMap b R h hR.ne' hh.ne' v)‖ = R⁻¹ * ‖v‖ := by
  rw [norm_shear, frameMap_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero]
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  have : R⁻¹ = √(R⁻¹ ^ 2) := (Real.sqrt_sq (by positivity)).symm
  rw [this, ← Real.sqrt_mul (by positivity)]
  congr 1
  have := Real.sin_sq_add_cos_sq b
  field_simp
  linear_combination (v 0 ^ 2 + v 1 ^ 2) * this

/-- A body in the unit square which contains the points `(1, 0)`, `(s, 1)` and `(0, κ / y)`. -/
structure BoxBody (P : Set Plane) (κ y : ℝ) : Prop where
  coord : ∀ p ∈ P, |p 0| ≤ 1 ∧ |p 1| ≤ 1
  pt1 : !₂[1, 0] ∈ P
  pt2 : ∃ s : ℝ, |s| ≤ 1 ∧ !₂[s, 1] ∈ P
  pt3 : !₂[0, κ / y] ∈ P

/-- **The normal position.** -/
theorem exists_frame (hK : IsBody K) (hκ : 0 < κ) (hr : Round κ K) : ∃ (b R h : ℝ) (hR : 0 < R) (hh : 0 < h),
    h ≤ R ∧ BoxBody (frameMap b R h hR.ne' hh.ne' '' K) κ (h / R) := by
  obtain ⟨x0, m0, hx0⟩ := hK.compact.exists_isMaxOn hK.nonempty continuous_norm.continuousOn
  have hx0 : ∀ x ∈ K, ‖x‖ ≤ ‖x0‖ := fun x hx => hx0 hx
  obtain ⟨s, b, e0⟩ := exists_smul_unitVec x0
  have es : ‖x0‖ = |s| := by rw [e0, norm_smul, norm_unitVec, mul_one, Real.norm_eq_abs]
  set R := |s| with hRd
  have trig := Real.sin_sq_add_cos_sq b
  have pb : ∀ x : Plane, proj ((b + Real.pi / 2 : ℝ) : Dir) x = |-(x 0 * Real.sin b) + x 1 * Real.cos b| := fun x => by
    rw [proj_coe, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]; ring_nf
  set h := supp K ((b + Real.pi / 2 : ℝ) : Dir) with hh
  have h0 : 0 < h := hK.supp_pos _
  have hRle : h ≤ R := hK.supp_le fun x hx => (proj_le_norm _ _).trans ((hx0 x hx).trans es.le)
  have hR : 0 < R := h0.trans_le hRle
  have s2 : s ^ 2 = R ^ 2 := (sq_abs s).symm
  refine ⟨b, R, h, hR, h0, hRle, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [frameMap_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [abs_div, abs_div, abs_of_pos hR, abs_of_pos h0, div_le_one hR, div_le_one h0]
    refine ⟨?_, by rw [← pb]; exact hK.proj_le_supp hx _⟩
    rw [← proj_coe]; exact (proj_le_norm _ _).trans ((hx0 x hx).trans es.le)
  · refine ⟨(R / s) • x0, ?_, ?_⟩
    · rcases abs_cases s with h | h
      · rw [hRd, h.1, div_self (by intro h'; rw [hRd, h', abs_zero] at hR; exact lt_irrefl _ hR), one_smul]; exact m0
      · rw [hRd, h.1, neg_div, div_self h.2.ne, neg_smul, one_smul]; exact hK.symm _ m0
    · have hs : s ≠ 0 := by intro h'; rw [hRd, h', abs_zero] at hR; exact lt_irrefl _ hR
      rw [frameMap_apply, e0]
      ext i; fin_cases i
      · simp only [unitVec, PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, Fin.zero_eta]
        rw [div_eq_iff hR.ne']; field_simp; linear_combination trig
      · simp only [unitVec, PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, Fin.mk_one]
        rw [div_eq_iff h0.ne']; ring
  · obtain ⟨x, hx, ex⟩ := hK.exists_supp_eq ((b + Real.pi / 2 : ℝ) : Dir)
    rw [← hh, pb] at ex
    obtain ⟨x', hx', ex'⟩ : ∃ x ∈ K, -(x 0 * Real.sin b) + x 1 * Real.cos b = h := by
      rcases abs_cases (-(x 0 * Real.sin b) + x 1 * Real.cos b) with h | h
      · exact ⟨x, hx, by rw [← h.1, ex]⟩
      · refine ⟨-x, hK.symm x hx, ?_⟩
        simp only [PiLp.neg_apply]; linarith [h.1]
    refine ⟨(x' 0 * Real.cos b + x' 1 * Real.sin b) / R, ?_, x', hx', ?_⟩
    · rw [abs_div, abs_of_pos hR, div_le_one hR, ← proj_coe]
      exact (proj_le_norm _ _).trans ((hx0 x' hx').trans es.le)
    · rw [frameMap_apply, ex', div_self h0.ne']
  · have low : ∀ φ, κ * R ≤ supp K φ := fun φ => by
      refine le_trans ?_ (hr (b : Dir) φ)
      refine mul_le_mul_of_nonneg_left ?_ hκ.le
      have := hK.proj_le_supp m0 (b : Dir)
      rw [e0, proj_smul, proj_coe] at this
      simp only [unitVec, Matrix.cons_val_zero, Matrix.cons_val_one] at this
      rwa [show Real.cos b * Real.cos b + Real.sin b * Real.sin b = 1 by linear_combination trig, abs_one, mul_one] at this
    refine ⟨(κ * R) • unitVec (b + Real.pi / 2), closedBall_subset hK low ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, norm_unitVec, mul_one, Real.norm_of_nonneg (by positivity)]
    · rw [frameMap_apply]
      ext i; fin_cases i
      · simp only [unitVec, PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, Fin.zero_eta,
          Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
        rw [div_eq_iff hR.ne']; ring
      · simp only [unitVec, PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, Fin.mk_one,
          Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
        rw [div_eq_iff h0.ne']; field_simp; linear_combination trig

namespace BoxBody

variable (H : BoxBody P κ y)
include H

lemma norm_le {x : Plane} (hx : x ∈ P) : ‖x‖ ≤ 2 := by
  obtain ⟨h0, h1⟩ := H.coord x hx
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, Real.sqrt_le_left (by norm_num)]
  nlinarith [abs_nonneg (x 0), abs_nonneg (x 1)]

lemma div_le_one' : κ / y ≤ 1 := by
  have := (H.coord _ H.pt3).2
  simp only [Matrix.cons_val_one] at this
  exact (le_abs_self _).trans this

/-- The bounds for the support function of the image. -/
lemma supp_image (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hκ : 0 < κ) (hy : 0 < y) (hD : IsBody (shear 0 ρ hρ.ne' '' P)) (θ : Dir) :
    supp (shear 0 ρ hρ.ne' '' P) θ ≤ √(1 + ρ ^ 2) ∧ ρ / 4 ≤ supp (shear 0 ρ hρ.ne' '' P) θ ∧
      ρ * (κ / y) / √(1 + ρ ^ 2) ≤ supp (shear 0 ρ hρ.ne' '' P) θ := by
  induction θ using QuotientAddGroup.induction_on with
  | H t =>
    change supp _ (t : Dir) ≤ _ ∧ _ ≤ supp _ (t : Dir) ∧ _ ≤ supp _ (t : Dir)
    have trig := Real.sin_sq_add_cos_sq t
    have pr : ∀ p : Plane, proj (t : Dir) (shear 0 ρ hρ.ne' p) = |p 0 * Real.cos t + ρ * p 1 * Real.sin t| := fun p => by
      rw [proj_coe]
      change |(p 0 + 0 * p 1) * Real.cos t + ρ * p 1 * Real.sin t| = _
      rw [zero_mul, add_zero]
    have mem : ∀ {p : Plane}, p ∈ P → |p 0 * Real.cos t + ρ * p 1 * Real.sin t| ≤ supp (shear 0 ρ hρ.ne' '' P) (t : Dir) := fun hp => by
      rw [← pr]; exact hD.proj_le_supp (mem_image_of_mem _ hp) _
    have m1 := mem H.pt1
    obtain ⟨s, hs, hp2⟩ := H.pt2
    have m2 := mem hp2
    have m3 := mem H.pt3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, mul_zero, zero_mul, add_zero, zero_add, mul_one] at m1 m2 m3
    set S := supp (shear 0 ρ hρ.ne' '' P) (t : Dir) with hS
    refine ⟨?_, ?_, ?_⟩
    · refine hD.supp_le ?_
      rintro _ ⟨p, hp, rfl⟩
      rw [pr]
      obtain ⟨h0, h1⟩ := H.coord p hp
      refine Real.abs_le_sqrt ?_
      have q0 : p 0 ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h0
      have q1 : p 1 ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h1
      calc (p 0 * Real.cos t + ρ * p 1 * Real.sin t) ^ 2 ≤ p 0 ^ 2 + ρ ^ 2 * p 1 ^ 2 := by
            have e : p 0 ^ 2 + ρ ^ 2 * p 1 ^ 2 - (p 0 * Real.cos t + ρ * p 1 * Real.sin t) ^ 2 = (p 0 * Real.sin t - ρ * p 1 * Real.cos t) ^ 2 := by
              linear_combination (-(p 0 ^ 2) - ρ ^ 2 * p 1 ^ 2) * trig
            linarith [sq_nonneg (p 0 * Real.sin t - ρ * p 1 * Real.cos t)]
        _ ≤ 1 + ρ ^ 2 := by nlinarith [sq_nonneg ρ]
    · by_contra hc
      have c1 : |Real.cos t| < ρ / 4 := by linarith
      have c2 : 3 / 4 ≤ |Real.sin t| := by
        by_contra h'
        have : Real.sin t ^ 2 ≤ 9 / 16 := by rw [← sq_abs]; nlinarith [abs_nonneg (Real.sin t)]
        have : Real.cos t ^ 2 ≤ 1 / 16 := by rw [← sq_abs]; nlinarith [abs_nonneg (Real.cos t)]
        linarith
      have c3 : ρ * |Real.sin t| ≤ |s * Real.cos t + ρ * Real.sin t| + |Real.cos t| := by
        have h1 : ρ * Real.sin t = (s * Real.cos t + ρ * Real.sin t) - s * Real.cos t := by ring
        calc ρ * |Real.sin t| = |ρ * Real.sin t| := by rw [abs_mul, abs_of_pos hρ]
          _ ≤ |s * Real.cos t + ρ * Real.sin t| + |s * Real.cos t| := by rw [h1]; simpa using abs_sub (s * Real.cos t + ρ * Real.sin t) (s * Real.cos t)
          _ ≤ _ := by
            refine add_le_add le_rfl ?_
            rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hs
      nlinarith
    · set τ := ρ * (κ / y) with hτ
      have k1 : κ / y ≤ 1 := by
        have := (H.coord _ H.pt3).2
        simp only [Matrix.cons_val_one] at this
        exact (le_abs_self _).trans this
      have τ0 : 0 < τ := by positivity
      have τρ : τ ≤ ρ := mul_le_of_le_one_right hρ.le k1
      have S0 : 0 < S := hD.supp_pos _
      rw [abs_mul, abs_of_pos τ0] at m3
      rw [div_le_iff₀ (by positivity)]
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow S, Real.sq_sqrt (by positivity)]
      have a1 : Real.cos t ^ 2 ≤ S ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) m1 2
      have a2 : τ ^ 2 * Real.sin t ^ 2 ≤ S ^ 2 := by rw [← sq_abs (Real.sin t), ← mul_pow]; exact pow_le_pow_left₀ (by positivity) m3 2
      have a3 : τ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ τ0.le τρ 2
      nlinarith [sq_nonneg S, mul_le_mul_of_nonneg_left a1 (sq_nonneg τ), mul_le_mul_of_nonneg_left a3 (sq_nonneg S)]

/-- **The ratio of the image.** -/
theorem round_image (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hκ : 0 < κ) (hy : 0 < y) (hD : IsBody (shear 0 ρ hρ.ne' '' P)) :
    Round (max (ρ / 8) (ρ * (κ / y) / (1 + ρ ^ 2))) (shear 0 ρ hρ.ne' '' P) := by
  intro θ φ
  obtain ⟨a1, -, -⟩ := H.supp_image hρ hρ1 hκ hy hD θ
  obtain ⟨-, a2, a3⟩ := H.supp_image hρ hρ1 hκ hy hD φ
  have s0 : 0 < √(1 + ρ ^ 2) := by positivity
  have s1 : √(1 + ρ ^ 2) ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; nlinarith
  have e : √(1 + ρ ^ 2) * √(1 + ρ ^ 2) = 1 + ρ ^ 2 := Real.mul_self_sqrt (by positivity)
  have τ0 : 0 < ρ * (κ / y) := by positivity
  refine (mul_le_mul_of_nonneg_left a1 (by positivity)).trans ?_
  rw [max_mul_of_nonneg _ _ s0.le]
  refine max_le ?_ ?_
  · refine le_trans ?_ a2; nlinarith
  · refine le_trans (le_of_eq ?_) a3
    rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) s0.ne', mul_assoc, e]

lemma ball_subset (hP : IsBody P) (hκ : 0 < κ) (hy : 0 < y) : Metric.closedBall 0 (1 / 4) ⊆ P := by
  have e : shear 0 1 one_ne_zero '' P = P := by
    have : ∀ x : Plane, shear 0 1 one_ne_zero x = x := fun x => by
      change !₂[x 0 + 0 * x 1, 1 * x 1] = x
      ext i; fin_cases i <;> simp
    simp only [this, image_id']
  refine closedBall_subset hP fun θ => ?_
  have := (H.supp_image one_pos le_rfl hκ hy (by rw [e]; exact hP) θ).2.1
  rwa [e] at this

end BoxBody

end InverseConstants
