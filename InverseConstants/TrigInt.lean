module

public import InverseConstants.TrigMass
public import InverseConstants.DiskPotential
public import InverseConstants.DiskValue

@[expose] public section

/-!
# The integrated first variation close to the disk
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace InverseConstants

variable {M : ℕ} {a : ℕ → ℝ} {s q : ℝ}

/-- The disk form of the polynomial. -/
noncomputable def trigForm (M : ℕ) (a : ℕ → ℝ) (q : ℝ) : ℝ := ∑ i ∈ Finset.range M, a i ^ 2 / 2 * diskCoeff (4 * i + 2) q

lemma continuous_massBd (φt : ℝ) : Continuous fun φ => massBd M a q s φ φt := by
  have := continuous_trig (M := M) (a := a)
  unfold massBd firstOrder; fun_prop

lemma measurable_massBd : Measurable (Function.uncurry (massBd M a q s)) := by
  have h1 := (continuous_trig (M := M) (a := a)).measurable
  have h2 := continuous_circDist.measurable
  unfold Function.uncurry massBd firstOrder cosCo sinCo; fun_prop

lemma massBd_periodic (φ t : ℝ) : massBd M a q s (φ + Real.pi) t = massBd M a q s φ t := by
  simp only [massBd, firstOrder, trig_periodic M a φ, cos_freq_add_pi, sin_freq_add_pi]

/-- The density after the integration over the normal angle. -/
noncomputable def angInt (M : ℕ) (a : ℕ → ℝ) (q s t : ℝ) : ℝ :=
  Real.pi * ((trigBd M a + 100 * trigBd M a ^ 3 * s ^ 2) * circDist t ^ (q - 1) +
    s * ∑ i ∈ Finset.range M, a i ^ 2 / 2 * ((freq i ^ 2 - (q + 1)) * circDist t ^ (q - 1) +
      2 * ((q - 1) * (circDist t ^ (q - 3) * (1 - Real.cos ((4 * i + 2 : ℕ) * t))))))

lemma integral_massBd {t : ℝ} (ht : t ∈ Ioo 0 (2 * Real.pi)) :
    ∫ φ in Ioc 0 Real.pi, massBd M a q s φ t = angInt M a q s t := by
  have hd := circDist_pos ht
  have h6 : 0 < Real.sin (t / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])
  have hc : 0 < 1 - Real.cos t := by rw [one_sub_cos_eq]; positivity
  have ec : 1 - Real.cos t = circDist t ^ 2 / 2 := by rw [one_sub_cos_eq, circDist]; ring
  have ep : circDist t ^ (q - 1) = circDist t ^ (q - 3) * circDist t ^ 2 := by
    rw [show q - 1 = q - 3 + (2 : ℕ) by push_cast; ring, Real.rpow_add_natCast hd.ne']
  rw [← intervalIntegral.integral_of_le Real.pi_pos.le]
  have ct := continuous_trig (M := M) (a := a)
  have c1 : Continuous fun φ => (trigBd M a - trig M a φ) * (1 + s * firstOrder M a q φ t) := by unfold firstOrder; fun_prop
  simp only [massBd]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (c1.intervalIntegrable _ _)
    intervalIntegrable_const, intervalIntegral.integral_const]
  simp only [firstOrder]
  rw [integral_trig_mul, angInt, smul_eq_mul, sub_zero]
  have e : ∀ i, a i ^ 2 / 2 * ((freq i ^ 2 - (q + 1)) * circDist t ^ (q - 1) +
      2 * ((q - 1) * (circDist t ^ (q - 3) * (1 - Real.cos ((4 * i + 2 : ℕ) * t))))) =
        -(circDist t ^ (q - 1) / 2) * (a i * cosCo a q t i) := fun i => by
    have ef : ((4 * i + 2 : ℕ) : ℝ) = freq i := by unfold freq; push_cast; ring
    rw [ef, cosCo, show (Real.cos (freq i * t) - Real.cos t) / (1 - Real.cos t) = 1 - (1 - Real.cos (freq i * t)) / (1 - Real.cos t) by
      field_simp; ring, ec, ep]
    field_simp; ring
  rw [Finset.sum_congr rfl fun i _ => e i, ← Finset.mul_sum]
  ring

lemma mul_circInt_eq (hq : q ∈ Icc (1 : ℝ) 3) (i : ℕ) :
    (freq i ^ 2 - (q + 1)) * circInt q 1 + (q - 1) * circInt q (4 * i + 2) = circInt q 1 * diskCoeff (4 * i + 2) q := by
  have ef : ((4 * i + 2 : ℕ) : ℝ) = freq i := by unfold freq; push_cast; ring
  rcases hq.1.eq_or_lt with rfl | h
  · rw [diskCoeff, Finset.sum_eq_zero fun j hj => diskIncr_end (Finset.mem_Ico.1 hj).1 (Or.inl rfl), ef]; ring
  · rw [diskCoeff_eq_circInt h (by omega), ef]
    have := (circInt_one_pos h).ne'
    field_simp

lemma integral_circDist : ∫ t in (0 : ℝ)..(2 * Real.pi), circDist t ^ (q - 1) = 2 * circInt q 1 := by
  have h := intervalIntegral.integral_comp_div (a := 0) (b := 2 * Real.pi) (fun u => (2 * Real.sin u) ^ (q - 1)) (two_ne_zero (α := ℝ))
  rw [zero_div, mul_div_cancel_left₀ _ (two_ne_zero (α := ℝ)), smul_eq_mul, ← circInt_one_eq] at h
  exact h

lemma intervalIntegrable_kernel (hq : 1 ≤ q) (j : ℕ) :
    IntervalIntegrable (fun t => (q - 1) * (circDist t ^ (q - 3) * (1 - Real.cos (j * t)))) volume 0 (2 * Real.pi) := by
  rcases hq.eq_or_lt with rfl | h
  · simp
  · exact (intervalIntegrable_circ h j).const_mul _

lemma intervalIntegrable_term (hq : 1 ≤ q) (i : ℕ) : IntervalIntegrable (fun t => a i ^ 2 / 2 * ((freq i ^ 2 - (q + 1)) * circDist t ^ (q - 1) +
      2 * ((q - 1) * (circDist t ^ (q - 3) * (1 - Real.cos ((4 * i + 2 : ℕ) * t)))))) volume 0 (2 * Real.pi) :=
  (((intervalIntegrable_circDist (by linarith)).const_mul _).add ((intervalIntegrable_kernel hq _).const_mul _)).const_mul _

lemma intervalIntegrable_sum (hq : 1 ≤ q) : IntervalIntegrable (fun t => ∑ i ∈ Finset.range M, a i ^ 2 / 2 * ((freq i ^ 2 - (q + 1)) * circDist t ^ (q - 1) +
      2 * ((q - 1) * (circDist t ^ (q - 3) * (1 - Real.cos ((4 * i + 2 : ℕ) * t)))))) volume 0 (2 * Real.pi) := by
  have := IntervalIntegrable.sum (Finset.range M) fun i _ => intervalIntegrable_term (a := a) hq i
  rwa [Finset.sum_fn] at this

lemma intervalIntegrable_angInt (hq : 1 ≤ q) : IntervalIntegrable (angInt M a q s) volume 0 (2 * Real.pi) :=
  (((intervalIntegrable_circDist (by linarith)).const_mul _).add ((intervalIntegrable_sum hq).const_mul _)).const_mul _

lemma integral_angInt (hq : q ∈ Icc (1 : ℝ) 3) : ∫ t in (0 : ℝ)..(2 * Real.pi), angInt M a q s t =
    2 * Real.pi * circInt q 1 * (trigBd M a + s * trigForm M a q + 100 * trigBd M a ^ 3 * s ^ 2) := by
  have i1 := intervalIntegrable_circDist (r := q - 1) (by linarith [hq.1])
  have e : ∀ i, ∫ t in (0 : ℝ)..(2 * Real.pi), a i ^ 2 / 2 * ((freq i ^ 2 - (q + 1)) * circDist t ^ (q - 1) +
      2 * ((q - 1) * (circDist t ^ (q - 3) * (1 - Real.cos ((4 * i + 2 : ℕ) * t))))) =
        2 * circInt q 1 * (a i ^ 2 / 2 * diskCoeff (4 * i + 2) q) := fun i => by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (i1.const_mul _) ((intervalIntegrable_kernel hq.1 _).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_circDist]
    have := mul_circInt_eq hq i
    rw [show ∫ t in (0 : ℝ)..(2 * Real.pi), circDist t ^ (q - 3) * (1 - Real.cos ((4 * i + 2 : ℕ) * t)) = circInt q (4 * i + 2) from rfl]
    linear_combination (a i ^ 2) * this
  unfold angInt
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (i1.const_mul _) ((intervalIntegrable_sum hq.1).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_circDist,
    intervalIntegral.integral_finsetSum fun i _ => intervalIntegrable_term hq.1 i, Finset.sum_congr rfl fun i _ => e i, ← Finset.mul_sum, trigForm]
  ring

/-- The mass of `B - r`, not normalized. -/
lemma lintegral_rate_trig_le (hq : q ∈ Icc (1 : ℝ) 3) (h0 : 0 ≤ s) (hs : s * trigBd M a ≤ 1 / 20) :
    ∫⁻ p in lines (trigBody M a s), ENNReal.ofReal (rate q (trigBody M a s) (fun θ => trigBd M a - trigDir M a θ) p) ≤
      ENNReal.ofReal (q * (2 * Real.pi * circInt q 1 * (trigBd M a + s * trigForm M a q + 100 * trigBd M a ^ 3 * s ^ 2))) := by
  have hs1 : s * trigBd M a < 1 := by linarith
  have hV0 : ∀ θ, 0 ≤ trigBd M a - trigDir M a θ := fun θ => by
    induction θ using QuotientAddGroup.induction_on with
    | H x => exact sub_nonneg.2 ((le_abs_self _).trans (abs_trig_le x))
  have H := isSmoothSupp_expS h0 hs1
  refine (H.lintegral_rate_le (isBody_trigBody s) (supp_trigBody h0 hs1) hq.1 (continuous_const.sub continuous_trigDir) hV0
    measurable_massBd massBd_periodic fun φ t ht => density_le hq h0 hs φ ht).trans ?_
  rw [ENNReal.ofReal_mul (by linarith [hq.1])]
  refine mul_le_mul_right ?_ _
  have hU0 : ∀ t ∈ Ioo 0 (2 * Real.pi), ∀ φ, 0 ≤ massBd M a q s φ t := fun t ht φ => by
    refine le_trans ?_ (density_le hq h0 hs φ ht)
    exact mul_nonneg (Real.rpow_nonneg (div_nonneg (H.gap_nonneg _ _)
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])).le) _) (H.angWeight_nonneg hV0 _)
  have e1 : ∀ t ∈ Ioo 0 (2 * Real.pi), ∫⁻ φ in Ioc 0 Real.pi, ENNReal.ofReal (massBd M a q s φ t) = ENNReal.ofReal (angInt M a q s t) := by
    intro t ht
    rw [← integral_massBd ht, ofReal_integral_eq_lintegral_ofReal]
    · exact ((continuous_massBd t).integrableOn_Icc (a := 0) (b := Real.pi)).mono_set Ioc_subset_Icc_self
    · exact ae_of_all _ (hU0 t ht)
  have i2 : IntegrableOn (angInt M a q s) (Ioo 0 (2 * Real.pi)) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).1 (intervalIntegrable_angInt hq.1)).mono_set Ioo_subset_Ioc_self
  rw [setLIntegral_congr_fun measurableSet_Ioo e1, ← ofReal_integral_eq_lintegral_ofReal i2, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by positivity), integral_angInt hq]
  refine (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun t ht => ?_)
  change 0 ≤ angInt M a q s t
  rw [← integral_massBd ht]
  exact integral_nonneg (hU0 t ht)

/-- A bound for the form which does not depend on the exponent. -/
noncomputable def trigFormBd (M : ℕ) (a : ℕ → ℝ) : ℝ := ∑ i ∈ Finset.range M, a i ^ 2 / 2 * (((4 * i + 2 : ℝ)) ^ 2 + 2 * (4 * i + 2))

lemma trigFormBd_nonneg : 0 ≤ trigFormBd M a := Finset.sum_nonneg fun i _ => by positivity

lemma trigForm_nonneg (hq : q ∈ Icc (1 : ℝ) 3) : 0 ≤ trigForm M a q :=
  Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) ((isDiskSeq_diskCoeff hq).pos i).le

lemma trigForm_le (hq : q ∈ Icc (1 : ℝ) 3) : trigForm M a q ≤ trigFormBd M a :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (isDiskSeq_diskCoeff hq i).2 (by positivity)

end InverseConstants
