module

public import InverseConstants.Neighbour

@[expose] public section

/-!
# The energy of the interpolation
-/

open Set Filter Topology MeasureTheory ENNReal

namespace InverseConstants

variable {ι : Type} [Fintype ι] [Nonempty ι] {u : ι → Dir} {z : ι → ℝ} {c : ι → ℝ} {α : ι → ℝ}

lemma measurable_slopeR : Measurable (slopeR u z) := by
  have : slopeR u z = fun x => derivWithin (interpR u z) (Ioi x) x := by
    funext x; exact ((hasDerivWithinAt_interpR x).derivWithin (uniqueDiffWithinAt_Ioi x)).symm
  rw [this]; exact measurable_derivWithin_Ioi _

lemma exists_bound_slopeR : ∃ C, ∀ x, |slopeR u z x| ≤ C := by
  obtain ⟨C, hC⟩ := ((finite_angles (u := u) 0 Real.pi).image fun a => |slopeR u z a|).bddAbove
  refine ⟨C, fun x => ?_⟩
  obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ioc Real.pi_pos (prv u x) 0
  rw [zsmul_eq_mul, zero_add] at hn
  have h := hC ⟨_, ⟨(angles_add n).2 (prv_mem x), Ioc_subset_Icc_self hn⟩, rfl⟩
  have e : slopeR u z (prv u x + n * Real.pi) = slopeR u z (prv u x) := by
    simpa [mul_comm] using slopeR_periodic.int_mul n (prv u x)
  beta_reduce at h
  rwa [e, ← slopeR_eq (prv_mem x) (prv_le x) (lt_nxt_prv x)] at h

lemma hasRate_interp : HasRate (interpC u z) (slopeR u z) where
  deriv x _ := hasDerivWithinAt_interpR x
  memLp := by
    obtain ⟨C, hC⟩ := exists_bound_slopeR (u := u) (z := z)
    exact MemLp.of_bound measurable_slopeR.aestronglyMeasurable C (ae_of_all _ hC)

lemma intervalIntegrable_slopeR (a b : ℝ) : IntervalIntegrable (slopeR u z) volume a b := by
  obtain ⟨C, hC⟩ := exists_bound_slopeR (u := u) (z := z)
  rw [intervalIntegrable_iff]
  exact Measure.integrableOn_of_bounded (by simp) measurable_slopeR.aestronglyMeasurable (ae_of_all _ hC)

lemma intervalIntegrable_slopeR_sq (a b : ℝ) : IntervalIntegrable (fun x => slopeR u z x ^ 2) volume a b := by
  obtain ⟨C, hC⟩ := exists_bound_slopeR (u := u) (z := z)
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := C ^ 2) (by simp) (measurable_slopeR.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hC x) 2

lemma energy_slopeR_nonneg : 0 ≤ energy (slopeR u z) :=
  mul_nonneg (inv_nonneg.2 Real.pi_pos.le) (intervalIntegral.integral_nonneg Real.pi_pos.le fun _ _ => sq_nonneg _)

lemma sq_interpR_sub_le {a b : ℝ} (hab : a ≤ b) (hb : b ≤ a + Real.pi) :
    (interpR u z b - interpR u z a) ^ 2 ≤ (b - a) * (Real.pi * energy (slopeR u z)) := by
  have e : Real.pi * energy (slopeR u z) = ∫ x in a..(a + Real.pi), slopeR u z x ^ 2 := by
    rw [energy, ← mul_assoc, mul_inv_cancel₀ Real.pi_ne_zero, one_mul]
    have : Function.Periodic (fun x => slopeR u z x ^ 2) Real.pi := fun x => by simp only [slopeR_periodic x]
    simpa using this.intervalIntegral_add_eq 0 a
  have hle : ∫ x in a..b, slopeR u z x ^ 2 ≤ Real.pi * energy (slopeR u z) := by
    rw [e]
    exact intervalIntegral.integral_mono_interval le_rfl hab hb (ae_of_all _ fun _ => sq_nonneg _)
      (intervalIntegrable_slopeR_sq _ _)
  have f : interpR u z b - interpR u z a = ∫ x in a..b, slopeR u z x :=
    (intervalIntegral.integral_eq_sub_of_hasDeriv_right continuous_interpR.continuousOn
      (fun x _ => hasDerivWithinAt_interpR x) (intervalIntegrable_slopeR a b)).symm
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  set D := interpR u z b - interpR u z a with hD
  have hpos : 0 < b - a := sub_pos.2 hlt
  have h0 : 0 ≤ ∫ x in a..b, (slopeR u z x - D / (b - a)) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _
  have e2 : ∫ x in a..b, (slopeR u z x - D / (b - a)) ^ 2 =
      (∫ x in a..b, slopeR u z x ^ 2) - 2 * (D / (b - a)) * D + (b - a) * (D / (b - a)) ^ 2 := by
    have : ∀ x, (slopeR u z x - D / (b - a)) ^ 2 =
        slopeR u z x ^ 2 - 2 * (D / (b - a)) * slopeR u z x + (D / (b - a)) ^ 2 := fun x => by ring
    simp_rw [this]
    rw [intervalIntegral.integral_add ((intervalIntegrable_slopeR_sq _ _).sub ((intervalIntegrable_slopeR _ _).const_mul _))
      intervalIntegrable_const, intervalIntegral.integral_sub (intervalIntegrable_slopeR_sq _ _)
      ((intervalIntegrable_slopeR _ _).const_mul _), intervalIntegral.integral_const_mul, ← f,
      intervalIntegral.integral_const, smul_eq_mul]
  have e3 : 2 * (D / (b - a)) * D - (b - a) * (D / (b - a)) ^ 2 = D ^ 2 / (b - a) := by field_simp; ring
  have : D ^ 2 / (b - a) ≤ Real.pi * energy (slopeR u z) := by linarith
  rw [div_le_iff₀ hpos] at this; linarith

/-- The interpolation is Hölder continuous on the circle of directions. -/
lemma sq_interpC_sub_le (a b : ℝ) :
    (interpC u z (a : Dir) - interpC u z (b : Dir)) ^ 2 ≤ Real.pi ^ 2 / 2 * energy (slopeR u z) * |Real.sin (a - b)| := by
  have hp := Real.pi_pos
  obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ioc hp b (a - Real.pi / 2)
  rw [zsmul_eq_mul] at hn
  set b' := b + n * Real.pi with hb'
  have e1 : (b : Dir) = (b' : Dir) := (coe_eq_iff_dir.2 ⟨n, rfl⟩).symm
  have e2 : |Real.sin (a - b)| = |Real.sin (a - b')| := by
    rw [show a - b = (a - b') + n * Real.pi by rw [hb']; ring, Real.sin_add_int_mul_pi, abs_mul]
    simp
  have hab : |a - b'| ≤ Real.pi / 2 := abs_le.2 ⟨by linarith [hn.2], by linarith [hn.1]⟩
  have hs := Real.mul_abs_le_abs_sin hab
  have hE := energy_slopeR_nonneg (u := u) (z := z)
  rw [e1, e2, interpC_coe, interpC_coe]
  have : (interpR u z a - interpR u z b') ^ 2 ≤ |a - b'| * (Real.pi * energy (slopeR u z)) := by
    rcases le_total a b' with h | h
    · rw [abs_of_nonpos (by linarith), neg_sub, ← neg_sq, neg_sub]
      exact sq_interpR_sub_le h (by linarith [hn.2])
    · rw [abs_of_nonneg (by linarith)]
      exact sq_interpR_sub_le h (by linarith [hn.1])
  refine this.trans ?_
  have : |a - b'| ≤ Real.pi / 2 * |Real.sin (a - b')| := by
    have := mul_le_mul_of_nonneg_left hs (half_pos hp).le
    rwa [← mul_assoc, show Real.pi / 2 * (2 / Real.pi) = 1 by field_simp, one_mul] at this
  calc _ ≤ (Real.pi / 2 * |Real.sin (a - b')|) * (Real.pi * energy (slopeR u z)) :=
        mul_le_mul_of_nonneg_right this (by positivity)
    _ = _ := by ring

lemma lintegral_slopeR_sq_le (hu : Function.Injective u) (hα : ∀ k, (α k : Dir) = u k) :
    ∫⁻ x in Ioc 0 Real.pi, ENNReal.ofReal (slopeR u z x ^ 2) ≤
      ∑ i, ENNReal.ofReal ((z (lbl u (nxt u (α i) : ℝ)) - z i) ^ 2 / (nxt u (α i) - α i)) := by
  classical
  have hp := Real.pi_pos
  set g : ι → ℝ → ℝ≥0∞ := fun i x => if (prv u x : Dir) = u i then ENNReal.ofReal (slopeR u z x ^ 2) else 0 with hg
  have hprv : Measurable (prv u) := by
    refine Monotone.measurable fun x y h => prv_max (prv_mem x) ((prv_le x).trans h)
  have hm : ∀ i, Measurable (g i) := fun i =>
    Measurable.ite ((AddCircle.measurable_mk'.comp hprv) (measurableSet_singleton (u i)))
      (measurable_slopeR.pow_const 2).ennreal_ofReal measurable_const
  have h1 : ∀ x, ENNReal.ofReal (slopeR u z x ^ 2) ≤ ∑ i, g i x := fun x => by
    obtain ⟨i, hi⟩ := prv_mem (u := u) x
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun i => g i x) (fun _ _ => zero_le) (Finset.mem_univ i))
    simp only [hg, ite_eq_left hi.symm]
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_finsetSum _ fun i _ => hm i]
  refine Finset.sum_le_sum fun i _ => ?_
  have hper : Function.Periodic (g i) Real.pi := fun x => by
    have h := prv_add (u := u) x 1
    simp only [Int.cast_one, one_mul] at h
    simp only [hg, h, slopeR_periodic x]
    rw [show ((prv u x + Real.pi : ℝ) : Dir) = (prv u x : Dir) from coe_eq_iff_dir.2 ⟨1, by simp⟩]
  have := lintegral_periodic hp hper 0 (α i)
  rw [zero_add] at this
  rw [this, ← setLIntegral_congr Ioo_ae_eq_Ioc]
  have hi : α i ∈ angles u := ⟨i, (hα i).symm⟩
  have hlt := lt_nxt (u := u) (α i)
  have h2 : ∀ x ∈ Ioo (α i) (α i + Real.pi), g i x ≤
      (Ioo (α i) (nxt u (α i))).indicator (fun _ => ENNReal.ofReal (slopeR u z (α i) ^ 2)) x + 
      ({nxt u (α i)} : Set ℝ).indicator (fun _ => ∞) x := fun x hx => by
    simp only [hg]
    split_ifs with h
    · have h3 : prv u x = α i := by
        rw [← hα] at h
        obtain ⟨n, hn⟩ := coe_eq_iff_dir.1 h
        have a1 := prv_max hi hx.1.le
        have a2 := prv_le (u := u) x
        have n1 : (-1 : ℝ) < n := by by_contra! h; nlinarith
        have n2 : (n : ℝ) < 1 := by by_contra! h; nlinarith [hx.2]
        have n1' : -1 < n := by exact_mod_cast n1
        have n2' : n < 1 := by exact_mod_cast n2
        have : n = 0 := by omega
        subst this; simpa using hn
      have h4 := lt_nxt_prv (u := u) x
      rw [h3] at h4
      rw [indicator_of_mem (show x ∈ Ioo (α i) (nxt u (α i)) from ⟨hx.1, h4⟩), slopeR_eq hi hx.1.le h4]
      exact le_self_add
    · exact zero_le
  refine (setLIntegral_mono' measurableSet_Ioo h2).trans ?_
  refine (setLIntegral_le_lintegral _ _).trans ?_
  rw [lintegral_add_left (measurable_const.indicator measurableSet_Ioo), lintegral_indicator_const measurableSet_Ioo,
    lintegral_indicator_const (measurableSet_singleton _), Real.volume_singleton, mul_zero, add_zero, Real.volume_Ioo,
    ← ENNReal.ofReal_mul (sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have hpos := sub_pos.2 hlt
  rw [slopeR, prv_eq hi le_rfl hlt, hα, lbl_apply hu, div_pow]
  field_simp

/-- The energy is bounded by the sum over the edges of the increments towards both neighbours. -/
lemma two_energy_le (hP : IsPolygon u c) (hα : ∀ k, (α k : Dir) = u k) {jp jm : ι → ι} (hjp : ∀ i, jp i ≠ i)
    (hjm : ∀ i, jm i ≠ i)
    (hp : ∀ i k, k ≠ i → k ≠ jp i → bnd (kap α i) (muu α i) i (jp i) c < bnd (kap α i) (muu α i) i k c)
    (hm : ∀ i k, k ≠ i → k ≠ jm i →
      bnd (kap α i) (fun k => -muu α i k) i (jm i) c < bnd (kap α i) (fun k => -muu α i k) i k c) :
    2 * (Real.pi * energy (slopeR u z)) ≤
      ∑ i, (sqDiff z i (jp i) / |muu α i (jp i)| + sqDiff z i (jm i) / |muu α i (jm i)|) := by
  have hu := hP.injective
  set f : ι → ℝ := fun i => (z (lbl u (nxt u (α i) : ℝ)) - z i) ^ 2 / (nxt u (α i) - α i) with hf
  have f0 : ∀ i, 0 ≤ f i := fun i => div_nonneg (sq_nonneg _) (sub_pos.2 (lt_nxt _)).le
  have hE : Real.pi * energy (slopeR u z) ≤ ∑ i, f i := by
    have h := lintegral_slopeR_sq_le (z := z) hu hα
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => f0 i, ← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).1 (intervalIntegrable_slopeR_sq _ _))
      (ae_of_all _ fun _ => sq_nonneg _), ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun i _ => f0 i)] at h
    rwa [energy, ← mul_assoc, mul_inv_cancel₀ Real.pi_ne_zero, one_mul, intervalIntegral.integral_of_le Real.pi_pos.le]
  have h1 : ∀ i, f i ≤ sqDiff z i (jp i) / |muu α i (jp i)| := fun i => by
    obtain ⟨a, b, d⟩ := first_next hP hα (hjp i) (hp i)
    simp only [hf, sqDiff]
    rw [a, lbl_apply hu, ← neg_sq, neg_sub]
    exact div_le_div_of_nonneg_left (sq_nonneg _) d b
  have h2 : ∀ i, f (jm i) ≤ sqDiff z i (jm i) / |muu α i (jm i)| := fun i => by
    obtain ⟨a, b, d⟩ := first_prev hP hα (hjm i) (hm i)
    simp only [hf, sqDiff]
    rw [a, lbl_apply hu]
    exact div_le_div_of_nonneg_left (sq_nonneg _) d b
  have hinj : Function.Injective jm := fun i i' h => hu (by
    rw [← (first_prev hP hα (hjm i) (hm i)).1, ← (first_prev hP hα (hjm i') (hm i')).1, h])
  have e : ∑ i, f (jm i) = ∑ i, f i := (Finite.injective_iff_bijective.1 hinj).sum_comp f
  rw [Finset.sum_add_distrib]
  linarith [Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 i, Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h2 i]

end InverseConstants
