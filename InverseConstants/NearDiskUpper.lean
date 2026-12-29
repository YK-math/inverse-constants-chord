module

public import InverseConstants.TrigInt
public import InverseConstants.GrowthOde
public import InverseConstants.NearDiskLaw
public import InverseConstants.EdgeLowerSum

@[expose] public section

/-!
# The upper bound for the best constant by the value of the disk form

The bodies with support functions `exp (± s r)`, `r` a finite sum of the functions `cos ((4 i + 2) x)`, have the disk as logarithmic
midpoint. The first variation and the estimate of the cone chord mass bound the midpoint deficit from above by the disk form of `r`.
-/

open Set Filter Topology MeasureTheory

namespace InverseConstants

variable {M : ℕ} {a : ℕ → ℝ} {s : ℝ}

/-! ### The mass of a velocity -/

lemma integral_rate_eq (q : Icc (1 : ℝ) 3) {K : Set Plane} (hK : IsBody K) {V : Dir → ℝ} (hV : Continuous V) :
    ∫ p in lines K, rate q K V p = ((q : ℝ) + 1) * chordInt q K * ∫ φ, V φ ∂coneChord (ExpLaw.single q).law K := by
  have h := hK.integral_rate_law (single_mem q) hV
  simp only [ExpLaw.single, integral_dirac] at h
  have h1 := hK.chordInt_pos q.2
  have h2 := q.2.1
  rw [ExpLaw.single, ← h, mul_div_cancel₀]
  positivity

lemma integrableOn_rate {q : ℝ} (hq : 1 ≤ q) {K : Set Plane} (hK : IsBody K) {V : Dir → ℝ} (hV : Continuous V) :
    IntegrableOn (rate q K V) (lines K) := by
  have := (hK.integrableOn_pow_mul hq (hK.integrableOn_speed_mul hV)).const_mul 2
  refine this.congr (ae_of_all _ fun p => ?_)
  simp only [rate]; ring

lemma rate_nonneg {q : ℝ} (hq : 1 ≤ q) {K : Set Plane} (hK : IsBody K) {V : Dir → ℝ} (hV0 : ∀ φ, 0 ≤ V φ) :
    ∀ᵐ p ∂volume.restrict (lines K), 0 ≤ rate q K V p := by
  filter_upwards [ae_restrict_mem hK.measurableSet_lines] with p hp
  exact mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (chord_nonneg _ _ _) _)) (mul_nonneg (hK.speed_nonneg hp.2) (hV0 _))

/-! ### The disk -/

lemma chord_disk (θ s : ℝ) : chord (trigBody M a 0) θ s = 2 * √(1 - s ^ 2) := by
  have e : trigBody M a 0 = Metric.closedBall 0 1 := by
    ext x
    rw [mem_closedBall_zero_iff]
    constructor
    · intro h
      obtain ⟨r, b, rfl⟩ := exists_smul_unitVec x
      have h1 : proj (b : Dir) (r • unitVec b) ≤ Real.exp (0 * trigDir M a (b : Dir)) := h (b : Dir)
      rw [zero_mul, Real.exp_zero, proj_coe_eq, inner_smul_right, real_inner_self_eq_norm_sq, norm_unitVec, one_pow, mul_one] at h1
      rwa [norm_smul, norm_unitVec, mul_one, Real.norm_eq_abs]
    · intro h θ
      change proj θ x ≤ Real.exp (0 * trigDir M a θ)
      rw [zero_mul, Real.exp_zero]
      induction θ using QuotientAddGroup.induction_on with
      | H φ =>
        refine (proj_coe_eq φ x).trans_le ((abs_real_inner_le_norm _ _).trans ?_)
        rw [norm_unitVec, one_mul]; exact h
  rw [e, chord_closedBall zero_le_one, one_pow]

lemma isSmoothSupp_one : IsSmoothSupp (fun _ => 1) (fun _ => 0) (fun _ => 0) where
  d1 x := hasDerivAt_const x 1
  d2 x := hasDerivAt_const x 0
  cont := continuous_const
  per _ := rfl
  pos _ := one_pos
  curv _ := by norm_num

/-- The chord integrals of the disk. -/
lemma chordInt_disk (q : Icc (1 : ℝ) 3) : ((q : ℝ) + 1) * chordInt q (trigBody M a 0) = q * (2 * Real.pi * circInt q 1) := by
  have hq := q.2.1
  have hB := isBody_trigBody (M := M) (a := a) 0
  have hs : ∀ φ : ℝ, supp (trigBody M a 0) (φ : Dir) = 1 := fun φ => by
    rw [supp_trigBody le_rfl (by simp), expS, zero_mul, Real.exp_zero]
  have h1 := integral_rate_eq q hB (V := fun _ => 1) continuous_const
  have hp := hB.isProbabilityMeasure_coneChord (single_mem q)
  rw [integral_const, probReal_univ, one_smul, mul_one] at h1
  have h2 := isSmoothSupp_one.lintegral_rate hB hs hq (V := fun _ => 1) continuous_const
  have h3 := ofReal_integral_eq_lintegral_ofReal (integrableOn_rate hq hB (V := fun _ => 1) continuous_const)
    (rate_nonneg hq hB fun _ => zero_le_one)
  have i1 : IntervalIntegrable (fun t => circDist t ^ ((q : ℝ) - 1)) volume 0 (2 * Real.pi) := intervalIntegrable_circDist (by linarith)
  have e : ∀ θ : ℝ, ∫⁻ t in Ioo 0 (2 * Real.pi), ENNReal.ofReal (q * chord (trigBody M a 0) θ
      (offs (fun _ => 1) (fun _ => 0) θ (θ + Real.pi - t / 2)) ^ ((q : ℝ) - 1) *
        angWeight (fun _ => 1) (fun _ => 0) (fun _ => 1) (θ + Real.pi - t / 2)) = ENNReal.ofReal (q * (2 * circInt q 1)) := fun θ => by
    have e1 : ∀ t ∈ Ioo 0 (2 * Real.pi), ENNReal.ofReal (q * chord (trigBody M a 0) θ
        (offs (fun _ => 1) (fun _ => 0) θ (θ + Real.pi - t / 2)) ^ ((q : ℝ) - 1) *
        angWeight (fun _ => 1) (fun _ => 0) (fun _ => 1) (θ + Real.pi - t / 2)) = ENNReal.ofReal (q * circDist t ^ ((q : ℝ) - 1)) := by
      intro t ht
      have h5 := circDist_pos ht
      unfold circDist at h5
      have h4 : offs (fun _ => 1) (fun _ => 0) θ (θ + Real.pi - t / 2) = -Real.cos (t / 2) := by
        rw [offs, show θ + Real.pi - t / 2 - θ = Real.pi - t / 2 by ring, Real.cos_pi_sub]; ring
      rw [h4, chord_disk, neg_sq, ← Real.sin_sq, Real.sqrt_sq (by linarith)]
      simp only [angWeight, circDist]
      congr 1; ring
    rw [setLIntegral_congr_fun measurableSet_Ioo e1, ← ofReal_integral_eq_lintegral_ofReal, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by positivity), intervalIntegral.integral_const_mul, integral_circDist]
    · exact (((intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).1 i1).mono_set Ioo_subset_Ioc_self).const_mul _
    · refine (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun t ht => ?_)
      exact mul_nonneg (by linarith) (Real.rpow_nonneg (circDist_pos ht).le _)
  simp only [e] at h2
  rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul' Real.pi_pos.le, ← h3, h1] at h2
  have hc : 0 ≤ circInt q 1 := by
    have := integral_circDist (q := (q : ℝ))
    have h0 : 0 ≤ ∫ t in (0 : ℝ)..(2 * Real.pi), circDist t ^ ((q : ℝ) - 1) :=
      intervalIntegral.integral_nonneg (by positivity) fun t ht => Real.rpow_nonneg
        (mul_nonneg zero_le_two (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2]))) _
    linarith
  have := hB.chordInt_pos q.2
  have h6 := (ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)).1 h2
  rw [h6]; ring

/-! ### The first variation along the test bodies -/

/-- The logarithmic chord integral along the test bodies. -/
noncomputable def trigVal (q : Icc (1 : ℝ) 3) (M : ℕ) (a : ℕ → ℝ) (s : ℝ) : ℝ := logChord (ExpLaw.single q).law (trigBody M a s)

lemma trigDir_le (θ : Dir) : |trigDir M a θ| ≤ trigBd M a := by
  induction θ using QuotientAddGroup.induction_on with
  | H x => exact abs_trig_le x

lemma hasDerivAt_trigVal (q : Icc (1 : ℝ) 3) (s : ℝ) :
    HasDerivAt (trigVal q M a) (∫ θ, trigDir M a θ ∂coneChord (ExpLaw.single q).law (trigBody M a s)) s := by
  have h := hasDerivAt_logChord (single_mem q) (u := (id : Dir → Dir)) (c := fun θ => s * trigDir M a θ) continuous_id
    (continuous_trigDir.const_mul s) (continuous_trigDir (M := M) (a := a)) (isBody_trigBody s)
  have e : (fun t : ℝ => logChord (ExpLaw.single q).law (wulff id fun i : Dir => s * trigDir M a i + t * trigDir M a (id i))) =
      fun t => trigVal q M a (s + t) := by
    funext t; simp only [trigVal, trigBody, id, add_mul]
  rw [e] at h
  have h' : HasDerivAt (fun t => trigVal q M a (s + t)) (∫ θ, trigDir M a θ ∂coneChord (ExpLaw.single q).law (trigBody M a s)) (s - s) := by
    rw [sub_self]; exact h
  have := HasDerivAt.comp_sub_const s s h'
  simpa using this

lemma trigVal_deriv_ge (q : Icc (1 : ℝ) 3) (s : ℝ) :
    -trigBd M a ≤ ∫ θ, trigDir M a θ ∂coneChord (ExpLaw.single q).law (trigBody M a s) := by
  have hp := (isBody_trigBody (M := M) (a := a) s).isProbabilityMeasure_coneChord (single_mem q)
  have := norm_integral_le_of_norm_le_const (μ := coneChord (ExpLaw.single q).law (trigBody M a s)) (f := trigDir M a)
    (ae_of_all _ fun θ => trigDir_le θ)
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at this
  exact (abs_le.1 this).1

lemma trigVal_deriv_ge' (q : Icc (1 : ℝ) 3) (h0 : 0 ≤ s) (hs : s * trigBd M a ≤ 1 / 20) :
    trigBd M a - Real.exp (-(((q : ℝ) + 1) * (trigVal q M a s - trigVal q M a 0))) *
      (trigBd M a + s * trigForm M a q + 100 * trigBd M a ^ 3 * s ^ 2) ≤
        ∫ θ, trigDir M a θ ∂coneChord (ExpLaw.single q).law (trigBody M a s) := by
  have hq := q.2.1
  have hB := isBody_trigBody (M := M) (a := a) s
  have hp := hB.isProbabilityMeasure_coneChord (single_mem q)
  have hV : Continuous fun θ => trigBd M a - trigDir M a θ := continuous_const.sub continuous_trigDir
  have hV0 : ∀ θ, 0 ≤ trigBd M a - trigDir M a θ := fun θ => sub_nonneg.2 ((le_abs_self _).trans (trigDir_le θ))
  have h1 := integral_rate_eq q hB hV
  have h2 := lintegral_rate_trig_le (M := M) (a := a) q.2 h0 hs
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_rate hq hB hV) (rate_nonneg hq hB hV0), h1] at h2
  have hi : Integrable (trigDir M a) (coneChord (ExpLaw.single q).law (trigBody M a s)) :=
    Integrable.of_bound continuous_trigDir.aestronglyMeasurable (trigBd M a) (ae_of_all _ fun θ => trigDir_le θ)
  have h3 : ∫ θ, (trigBd M a - trigDir M a θ) ∂coneChord (ExpLaw.single q).law (trigBody M a s) =
      trigBd M a - ∫ θ, trigDir M a θ ∂coneChord (ExpLaw.single q).law (trigBody M a s) := by
    rw [integral_sub (integrable_const _) hi, integral_const, probReal_univ, one_smul]
  have h4 : 0 ≤ ∫ θ, (trigBd M a - trigDir M a θ) ∂coneChord (ExpLaw.single q).law (trigBody M a s) := integral_nonneg hV0
  rw [h3] at h2 h4
  have p1 := hB.chordInt_pos q.2
  have p0 := (isBody_trigBody (M := M) (a := a) 0).chordInt_pos q.2
  have e0 := chordInt_disk (M := M) (a := a) q
  set T := trigBd M a + s * trigForm M a q + 100 * trigBd M a ^ 3 * s ^ 2 with hT
  set I := ∫ θ, trigDir M a θ ∂coneChord (ExpLaw.single q).law (trigBody M a s) with hI
  have e1 : chordInt q (trigBody M a s) = Real.exp (((q : ℝ) + 1) * trigVal q M a s) := chordInt_eq_exp q hB
  have e2 : chordInt q (trigBody M a 0) = Real.exp (((q : ℝ) + 1) * trigVal q M a 0) := chordInt_eq_exp q (isBody_trigBody 0)
  have hx : Real.exp (-(((q : ℝ) + 1) * (trigVal q M a s - trigVal q M a 0))) * chordInt q (trigBody M a s) = chordInt q (trigBody M a 0) := by
    rw [e1, e2, ← Real.exp_add]; congr 1; ring
  have h5 : ((q : ℝ) + 1) * chordInt q (trigBody M a s) * (trigBd M a - I) ≤ ((q : ℝ) + 1) * chordInt q (trigBody M a 0) * T := by
    rw [e0, mul_assoc (q : ℝ)]
    rcases le_or_gt 0 ((q : ℝ) * (2 * Real.pi * circInt q 1 * T)) with h | h
    · exact (ENNReal.ofReal_le_ofReal_iff h).1 h2
    · rw [ENNReal.ofReal_of_nonpos h.le, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h2
      have h7 : 0 ≤ ((q : ℝ) + 1) * chordInt q (trigBody M a s) * (trigBd M a - I) := by positivity
      have p3 : 0 < ((q : ℝ) + 1) * chordInt q (trigBody M a 0) := by positivity
      rw [e0] at p3
      have : T < 0 := by
        by_contra hc
        push Not at hc
        have := mul_nonneg p3.le hc
        linarith
      have hTf : 0 ≤ trigForm M a q := trigForm_nonneg q.2
      have := trigBd_pos M a
      have : 0 ≤ T := by positivity
      linarith
  rw [← hx] at h5
  have h6 : (((q : ℝ) + 1) * chordInt q (trigBody M a s)) * (trigBd M a - I) ≤ (((q : ℝ) + 1) * chordInt q (trigBody M a s)) *
      (Real.exp (-(((q : ℝ) + 1) * (trigVal q M a s - trigVal q M a 0))) * T) := by linarith
  have := le_of_mul_le_mul_left h6 (by positivity)
  linarith

/-- The second order lower bound along the test bodies, uniformly in the exponent. -/
theorem trigVal_ge (M : ℕ) (a : ℕ → ℝ) : ∃ δ > 0, δ * trigBd M a ≤ 1 / 20 ∧ ∃ D ≥ 0, ∀ q : Icc (1 : ℝ) 3, ∀ s ∈ Icc 0 δ,
    -(trigForm M a q * s ^ 2 / 2 + D * s ^ 3) ≤ trigVal q M a s - trigVal q M a 0 := by
  have hB := trigBd_pos M a
  obtain ⟨δ, hδ, hδB, D, hD, h⟩ := second_order_ge hB (Q₀ := trigFormBd M a) trigFormBd_nonneg (C := 100 * trigBd M a ^ 3) (by positivity)
  refine ⟨δ, hδ, hδB, D, hD, fun q s hs => ?_⟩
  refine h (u := fun s => trigVal q M a s - trigVal q M a 0) (by linarith [q.2.1] : (0 : ℝ) ≤ (q : ℝ) + 1) (by linarith [q.2.2])
    (trigForm_nonneg q.2) (trigForm_le q.2) (sub_self _) (fun x _ => (hasDerivAt_trigVal q x).sub_const _)
    (fun x _ => trigVal_deriv_ge q x) (fun x hx => trigVal_deriv_ge' q hx.1 ?_) s hs
  exact (mul_le_mul_of_nonneg_right hx.2 (by linarith)).trans hδB

end InverseConstants
