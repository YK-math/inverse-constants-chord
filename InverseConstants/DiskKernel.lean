module

public import InverseConstants.LawSeparation

@[expose] public section

/-!
# The coefficients of the disk form come from the kernel on the circle

For `1 < q < 3` the frequency `j` has the weight `j ^ 2 - (q + 1) + (q - 1) D j / D 1` in the disk form, where `D j` is the integral of
`|u(t) - u(0)| ^ (q - 3) * (1 - cos (j t))` over the circle. We show that this is `diskCoeff j q`.
-/

open Set Filter Topology MeasureTheory

namespace InverseConstants

/-- The distance of two points of the unit circle at the angle `t`. -/
noncomputable def circDist (t : ℝ) : ℝ := 2 * Real.sin (t / 2)

/-- The integral of the kernel against `1 - cos (j t)`. -/
noncomputable def circInt (q : ℝ) (j : ℕ) : ℝ := ∫ t in (0 : ℝ)..(2 * Real.pi), circDist t ^ (q - 3) * (1 - Real.cos (j * t))

/-- The integrals of the increments. -/
noncomputable def circIncr (q : ℝ) (j : ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..(2 * Real.pi), circDist t ^ (q - 2) * Real.sin ((j + 1 / 2) * t)

lemma continuous_circDist : Continuous circDist := by unfold circDist; fun_prop

lemma circDist_pos {t : ℝ} (ht : t ∈ Ioo 0 (2 * Real.pi)) : 0 < circDist t :=
  mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2]))

lemma circDist_ge {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ Real.pi) : 2 / Real.pi * t ≤ circDist t := by
  have := Real.mul_le_sin (x := t / 2) (by linarith) (by linarith)
  unfold circDist; linarith

lemma circDist_symm (t : ℝ) : circDist (2 * Real.pi - t) = circDist t := by
  rw [circDist, circDist, show (2 * Real.pi - t) / 2 = Real.pi - t / 2 by ring, Real.sin_pi_sub]

lemma intervalIntegrable_circDist {r : ℝ} (hr : -1 < r) :
    IntervalIntegrable (fun t => circDist t ^ r) volume 0 (2 * Real.pi) := by
  have hpi := Real.pi_pos
  rcases le_or_gt 0 r with h | h
  · exact (continuous_circDist.rpow_const fun _ => Or.inr h).intervalIntegrable _ _
  have i1 : IntervalIntegrable (fun t : ℝ => t ^ r) volume 0 (2 * Real.pi) := intervalIntegral.intervalIntegrable_rpow' hr
  have i2 : IntervalIntegrable (fun t : ℝ => (2 * Real.pi - t) ^ r) volume 0 (2 * Real.pi) := by
    have := (i1.comp_sub_left (2 * Real.pi)).symm
    simpa using this
  have i3 := (i1.add i2).const_mul ((2 / Real.pi) ^ r)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)] at i3 ⊢
  refine i3.mono' (((continuous_circDist.measurable).pow_const r).aestronglyMeasurable) ?_
  refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht => ?_
  have h0 := ht.1
  have h1 : 0 < 2 * Real.pi - t := by linarith [ht.2]
  have hc : (0 : ℝ) < 2 / Real.pi := by positivity
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (circDist_pos ht).le _), mul_add, ← Real.mul_rpow hc.le h0.le,
    ← Real.mul_rpow hc.le h1.le]
  rcases le_total t Real.pi with h2 | h2
  · exact (Real.rpow_le_rpow_of_nonpos (by positivity) (circDist_ge h0.le h2) h.le).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg (by positivity) _))
  · have := circDist_ge h1.le (by linarith)
    rw [circDist_symm] at this
    exact (Real.rpow_le_rpow_of_nonpos (by positivity) this h.le).trans
      (le_add_of_nonneg_left (Real.rpow_nonneg (by positivity) _))

variable {q : ℝ}

lemma intervalIntegrable_incr (hq : 1 < q) (c : ℝ) :
    IntervalIntegrable (fun t => circDist t ^ (q - 2) * Real.sin (c * t)) volume 0 (2 * Real.pi) :=
  (intervalIntegrable_circDist (by linarith)).mul_continuousOn (by fun_prop)

lemma incr_eq (j : ℕ) {t : ℝ} (ht : t ∈ Ioo 0 (2 * Real.pi)) :
    circDist t ^ (q - 3) * (1 - Real.cos ((j + 1 : ℕ) * t)) =
      circDist t ^ (q - 3) * (1 - Real.cos (j * t)) + circDist t ^ (q - 2) * Real.sin ((j + 1 / 2) * t) := by
  have h := Real.cos_sub_cos (j * t) ((j + 1 : ℕ) * t)
  rw [show ((j : ℝ) * t + (j + 1 : ℕ) * t) / 2 = (j + 1 / 2) * t by push_cast; ring,
    show ((j : ℝ) * t - (j + 1 : ℕ) * t) / 2 = -(t / 2) by push_cast; ring, Real.sin_neg] at h
  rw [show q - 2 = (q - 3) + 1 by ring, Real.rpow_add_one (circDist_pos ht).ne']
  have e : Real.cos ((j + 1 : ℕ) * t) = Real.cos (j * t) - circDist t * Real.sin ((j + 1 / 2) * t) := by
    unfold circDist; linarith
  rw [e]; ring

lemma intervalIntegrable_circ (hq : 1 < q) (j : ℕ) :
    IntervalIntegrable (fun t => circDist t ^ (q - 3) * (1 - Real.cos (j * t))) volume 0 (2 * Real.pi) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have := ih.add (intervalIntegrable_incr hq (j + 1 / 2))
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)] at this ⊢
    exact this.congr ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => (incr_eq j ht).symm)

lemma circInt_succ (hq : 1 < q) (j : ℕ) : circInt q (j + 1) = circInt q j + circIncr q j := by
  rw [circInt, circInt, circIncr, ← intervalIntegral.integral_add (intervalIntegrable_circ hq j) (intervalIntegrable_incr hq _)]
  simp only [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi), integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun t ht => incr_eq j ht

lemma circInt_zero : circInt q 0 = 0 := by simp [circInt]

/-- The recursion for the increments, from the derivative of `circDist t ^ (q - 1) * sin (j t)`. -/
lemma circIncr_succ (hq : 1 < q) (j : ℕ) :
    ((1 + q) / 2 + j) * circIncr q (j + 1) = ((3 - q) / 2 + j) * circIncr q j := by
  have hd : ∀ t ∈ Ioo 0 (2 * Real.pi), HasDerivAt (fun t => circDist t ^ (q - 1) * Real.sin ((j + 1 : ℕ) * t))
      (((1 + q) / 2 + j) * (circDist t ^ (q - 2) * Real.sin (((j + 1 : ℕ) + 1 / 2) * t)) -
        ((3 - q) / 2 + j) * (circDist t ^ (q - 2) * Real.sin ((j + 1 / 2) * t))) t := by
    intro t ht
    have h1 : HasDerivAt circDist (Real.cos (t / 2)) t := by
      have h : HasDerivAt (fun x : ℝ => 2 * Real.sin (x / 2)) (2 * (Real.cos (t / 2) * (1 / 2))) t :=
        (((hasDerivAt_id' t).div_const 2).sin).const_mul 2
      rwa [show 2 * (Real.cos (t / 2) * (1 / 2)) = Real.cos (t / 2) by ring] at h
    have h2 : HasDerivAt (fun t : ℝ => Real.sin ((j + 1 : ℕ) * t)) (Real.cos ((j + 1 : ℕ) * t) * (j + 1 : ℕ)) t := by
      have h := ((hasDerivAt_id' t).const_mul ((j + 1 : ℕ) : ℝ)).sin
      rwa [mul_one] at h
    have h3 := (h1.rpow_const (p := q - 1) (Or.inl (circDist_pos ht).ne')).mul h2
    convert h3 using 1
    rw [show q - 1 - 1 = q - 2 by ring, show q - 1 = (q - 2) + 1 by ring, Real.rpow_add_one (circDist_pos ht).ne',
      show (((j + 1 : ℕ) : ℝ) + 1 / 2) * t = (j + 1 : ℕ) * t + t / 2 by ring,
      show ((j : ℝ) + 1 / 2) * t = (j + 1 : ℕ) * t - t / 2 by push_cast; ring, Real.sin_add, Real.sin_sub]
    unfold circDist
    push_cast
    ring
  have hi := ((intervalIntegrable_incr hq (((j + 1 : ℕ) : ℝ) + 1 / 2)).const_mul ((1 + q) / 2 + j)).sub
    ((intervalIntegrable_incr hq ((j : ℝ) + 1 / 2)).const_mul ((3 - q) / 2 + j))
  have hc : Continuous fun t => circDist t ^ (q - 1) * Real.sin ((j + 1 : ℕ) * t) :=
    (continuous_circDist.rpow_const fun _ => Or.inr (by linarith)).mul (by fun_prop)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by positivity) hc.continuousOn hd hi
  rw [intervalIntegral.integral_sub ((intervalIntegrable_incr hq _).const_mul _) ((intervalIntegrable_incr hq _).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
  have z : circDist (2 * Real.pi) = 0 := by simp [circDist]
  rw [z, Real.zero_rpow (by linarith)] at h
  simp only [mul_zero, Real.sin_zero, zero_mul, sub_zero] at h
  exact sub_eq_zero.1 h

lemma circIncr_eq (hq : 1 < q) (i : ℕ) : (q - 1) * circIncr q i = circIncr q 0 * diskIncr i q := by
  induction i with
  | zero => simp [diskIncr]; ring
  | succ i ih =>
    have h := circIncr_succ hq i
    have hp : (0 : ℝ) < (1 + q) / 2 + i := by positivity
    have e : circIncr q (i + 1) = ((3 - q) / 2 + i) / ((1 + q) / 2 + i) * circIncr q i := by
      rw [div_mul_eq_mul_div, eq_div_iff hp.ne', ← h]; ring
    rw [e, mul_left_comm, ih, diskIncr, diskIncr, Finset.prod_range_succ]
    ring

lemma circInt_one_pos (hq : 1 < q) : 0 < circInt q 1 := by
  refine intervalIntegral.intervalIntegral_pos_of_pos_on (intervalIntegrable_circ hq 1) (fun t ht => ?_) (by positivity)
  refine mul_pos (Real.rpow_pos_of_pos (circDist_pos ht) _) ?_
  have h := Real.cos_sq' (t / 2)
  have h2 := Real.cos_sq (t / 2)
  have h3 := circDist_pos ht
  unfold circDist at h3
  rw [show 2 * (t / 2) = t by ring] at h2
  rw [Nat.cast_one, one_mul]
  nlinarith [mul_pos h3 h3]

/-- **The coefficients come from the kernel.** For `1 < q` and `1 ≤ j` the number `diskCoeff j q` is
`j ^ 2 - (q + 1) + (q - 1) D j / D 1`. -/
theorem diskCoeff_eq_circInt (hq : 1 < q) {j : ℕ} (hj : 1 ≤ j) :
    diskCoeff j q = (j : ℝ) ^ 2 - (q + 1) + (q - 1) * circInt q j / circInt q 1 := by
  have h1 : circInt q 1 = circIncr q 0 := by rw [circInt_succ hq 0, circInt_zero, zero_add]
  have hs : ∀ j, circInt q j = ∑ i ∈ Finset.range j, circIncr q i := by
    intro j
    induction j with
    | zero => simp [circInt_zero]
    | succ j ih => rw [circInt_succ hq, ih, Finset.sum_range_succ]
  have hp := circInt_one_pos hq
  have h2 : (q - 1) * circInt q j = circInt q 1 * ((q - 1) + ∑ i ∈ Finset.Ico 1 j, diskIncr i q) := by
    rw [hs, Finset.mul_sum, Finset.sum_congr rfl fun i _ => circIncr_eq hq i, ← Finset.mul_sum, ← h1, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    simp [diskIncr]
  rw [h2, mul_div_cancel_left₀ _ hp.ne', diskCoeff]
  ring

/-- The disk form of a velocity `z`: the mean of `z' ^ 2 - (q + 1) z ^ 2` plus the kernel applied to the differences of `z`. The number
`circInt q 1 / (q - 1)` is the potential `∫ |u - y| ^ (q - 3) dy` of the unit disk at a boundary point `u`; see `disk_potential`. -/
noncomputable def diskForm (q : ℝ) (z : ℝ → ℝ) : ℝ :=
  (∫ θ in (0 : ℝ)..(2 * Real.pi), (deriv z θ ^ 2 - (q + 1) * z θ ^ 2)) / (2 * Real.pi) +
    (∫ t in (0 : ℝ)..(2 * Real.pi), circDist t ^ (q - 3) * ∫ θ in (0 : ℝ)..(2 * Real.pi), (z θ - z (θ + t)) ^ 2) /
      (4 * Real.pi * (circInt q 1 / (q - 1)))

lemma integral_cos_add {j : ℕ} (hj : 1 ≤ j) (c : ℝ) : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * j * θ + c) = 0 := by
  have hj' : (2 * j : ℝ) ≠ 0 := by positivity
  rw [intervalIntegral.integral_comp_mul_add (fun x => Real.cos x) hj', integral_cos,
    show 2 * (j : ℝ) * (2 * Real.pi) + c = 2 * j * 0 + c + (2 * j : ℕ) * (2 * Real.pi) by push_cast; ring,
    Real.sin_add_nat_mul_two_pi, sub_self, smul_zero]

/-- **The disk form at a frequency.** On `√2 cos (j θ + a)` the disk form is `diskCoeff j q`. -/
theorem diskForm_cos (hq : 1 < q) {j : ℕ} (hj : 1 ≤ j) (a : ℝ) :
    diskForm q (fun θ => √2 * Real.cos (j * θ + a)) = diskCoeff j q := by
  have hpi := Real.pi_pos
  have s2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd : ∀ θ, deriv (fun θ => √2 * Real.cos (j * θ + a)) θ = √2 * (-Real.sin (j * θ + a) * j) := by
    intro θ
    have h := ((((hasDerivAt_id' θ).const_mul (j : ℝ)).add_const a).cos).const_mul √2
    rw [mul_one] at h
    exact h.deriv
  have ci : ∀ (r s c : ℝ), ∫ θ in (0 : ℝ)..(2 * Real.pi), (r + s * Real.cos (2 * j * θ + c)) = r * (2 * Real.pi) := by
    intro r s c
    rw [intervalIntegral.integral_add (by simp) (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const_mul, integral_cos_add hj]
    simp; ring
  have e1 : ∫ θ in (0 : ℝ)..(2 * Real.pi), (deriv (fun θ => √2 * Real.cos (j * θ + a)) θ ^ 2 -
      (q + 1) * (√2 * Real.cos (j * θ + a)) ^ 2) = ((j : ℝ) ^ 2 - (q + 1)) * (2 * Real.pi) := by
    rw [← ci ((j : ℝ) ^ 2 - (q + 1)) (-((j : ℝ) ^ 2 + (q + 1))) (2 * a)]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [hd]
    rw [show 2 * (j : ℝ) * θ + 2 * a = 2 * (j * θ + a) by ring, Real.cos_two_mul, mul_pow, mul_pow, mul_pow, neg_sq, s2, Real.sin_sq]
    ring
  have e2 : ∀ t, ∫ θ in (0 : ℝ)..(2 * Real.pi), (√2 * Real.cos (j * θ + a) - √2 * Real.cos (j * (θ + t) + a)) ^ 2 =
      (4 * Real.pi) * (1 - Real.cos (j * t)) := by
    intro t
    rw [show (4 * Real.pi) * (1 - Real.cos (j * t)) = (2 * (1 - Real.cos (j * t))) * (2 * Real.pi) by ring,
      ← ci _ (-(2 * (1 - Real.cos (j * t)))) (2 * a + j * t)]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have h := Real.cos_sub_cos (j * θ + a) (j * (θ + t) + a)
    have h2 := Real.sin_sq_eq_half_sub (j * θ + a + j * t / 2)
    have h3 := Real.sin_sq_eq_half_sub (j * t / 2)
    rw [show ((j : ℝ) * θ + a + (j * (θ + t) + a)) / 2 = j * θ + a + j * t / 2 by ring,
      show ((j : ℝ) * θ + a - (j * (θ + t) + a)) / 2 = -(j * t / 2) by ring, Real.sin_neg] at h
    rw [show 2 * ((j : ℝ) * θ + a + j * t / 2) = 2 * j * θ + (2 * a + j * t) by ring] at h2
    rw [show 2 * ((j : ℝ) * t / 2) = j * t by ring] at h3
    rw [← mul_sub, mul_pow, s2, h, show 2 * (-2 * Real.sin (j * θ + a + j * t / 2) * -Real.sin (j * t / 2)) ^ 2 =
      8 * Real.sin (j * θ + a + j * t / 2) ^ 2 * Real.sin (j * t / 2) ^ 2 by ring, h2, h3]
    ring
  have hp := circInt_one_pos hq
  have hq' : q - 1 ≠ 0 := by linarith
  have e3 : ∫ t in (0 : ℝ)..(2 * Real.pi), circDist t ^ (q - 3) * ((4 * Real.pi) * (1 - Real.cos (j * t))) =
      (4 * Real.pi) * circInt q j := by
    rw [circInt, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => by ring
  rw [diskForm, e1]
  simp only [e2]
  rw [e3, diskCoeff_eq_circInt hq hj]
  field_simp

end InverseConstants
