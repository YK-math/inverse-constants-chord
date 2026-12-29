module

public import InverseConstants.StretchSecond

@[expose] public section

/-!
# The square with its four corners cut off

The body `|x| ≤ 1`, `|y| ≤ 1`, `|x ± y| ≤ s`, its stretched images and the change of its chord integrals with `s`.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal Pointwise

namespace InverseConstants

variable {K L : Set Plane} {q r R s s' t : ℝ}

/-- The chord integrals do not change under a linear isometry. -/
lemma IsBody.chordInt_isometry (hK : IsBody K) (e : Plane ≃ₗᵢ[ℝ] Plane) (hq : 1 ≤ q) (hL : IsBody (e ⁻¹' K)) :
    chordInt q (e ⁻¹' K) = chordInt q K := by
  have hmp : MeasurePreserving e := e.measurePreserving
  have hme : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  rcases hq.eq_or_lt with rfl | hq
  · rw [hK.chordInt_one, hL.chordInt_one, hmp.measure_preimage_emb hme]
  · have hc : ∀ d, cov (e ⁻¹' K) d = cov K (e d) := fun d => by
      rw [cov, cov, ← hmp.lintegral_comp_emb hme (fun x => K.indicator 1 x * K.indicator 1 (x + e d))]
      refine lintegral_congr fun x => ?_
      rw [← map_add]; rfl
    have h1 := hK.ofReal_chordInt_eq hq
    have h2 := hL.ofReal_chordInt_eq hq
    have h3 : ∫⁻ d, ENNReal.ofReal (‖d‖ ^ (q - 3)) * cov (e ⁻¹' K) d = ∫⁻ d, ENNReal.ofReal (‖d‖ ^ (q - 3)) * cov K d := by
      rw [← hmp.lintegral_comp_emb hme (fun d => ENNReal.ofReal (‖d‖ ^ (q - 3)) * cov K d)]
      refine lintegral_congr fun d => ?_
      rw [hc, LinearIsometryEquiv.norm_map]
    rw [h3, ← h1] at h2
    have h0 : ∀ A, 0 ≤ chordInt q A := fun A => integral_nonneg fun p => Real.rpow_nonneg (chord_nonneg _ _ _) _
    exact (ENNReal.ofReal_eq_ofReal_iff (h0 _) (h0 _)).1 h2

/-- The power of the chord length is Lipschitz, so the chord integrals change at most as the area. -/
lemma IsBody.chordInt_sub_le (hK : IsBody K) (hL : IsBody L) (h : K ⊆ L) (hq : q ∈ Icc (1 : ℝ) 3) (hR1 : 1 ≤ 2 * R)
    (hR : ∀ x ∈ L, ‖x‖ ≤ R) :
    chordInt q L - chordInt q K ≤ 3 * (2 * R) ^ 2 * Real.pi * ((volume L).toReal - (volume K).toReal) := by
  have hq0 : 0 < q := by linarith [hq.1]
  have hR0 : 0 ≤ R := by linarith
  have iK := integrableOn_chord hK.measurableSet hq0 hR0 fun x hx => hR x (h hx)
  have iL := integrableOn_chord hL.measurableSet hq0 hR0 hR
  have jK := integrableOn_chord hK.measurableSet one_pos hR0 fun x hx => hR x (h hx)
  have jL := integrableOn_chord hL.measurableSet one_pos hR0 hR
  have e : 3 * (2 * R) ^ 2 * Real.pi * ((volume L).toReal - (volume K).toReal) = 3 * (2 * R) ^ 2 * (chordInt 1 L - chordInt 1 K) := by
    rw [hK.chordInt_one, hL.chordInt_one]; ring
  rw [e, chordInt, chordInt, chordInt, chordInt, ← integral_sub iL iK, ← integral_sub jL jK, ← integral_const_mul]
  refine integral_mono (iL.sub iK) ((jL.sub jK).const_mul _) fun p => ?_
  simp only [Real.rpow_one]
  set a := chord L p.1 p.2 with ha
  set b := chord K p.1 p.2 with hb
  have hb0 : 0 ≤ b := chord_nonneg _ _ _
  have hab : b ≤ a := chord_mono h hR _ _
  have ha2 : a ≤ 2 * R := chord_le hR0 hR _ _
  have ha0 : 0 ≤ a := hb0.trans hab
  rcases ha0.eq_or_lt with h0 | h0
  · have : b = 0 := le_antisymm (h0 ▸ hab) hb0
    rw [← h0, this]; simp
  have key : a ^ q - b ^ q ≤ q * a ^ (q - 1) * (a - b) := by
    have h1 := one_add_mul_self_le_rpow_one_add (s := b / a - 1) (by have := div_nonneg hb0 ha0; linarith) hq.1
    rw [add_sub_cancel, Real.div_rpow hb0 ha0, le_div_iff₀ (Real.rpow_pos_of_pos h0 _)] at h1
    have h2 : a ^ q = a ^ (q - 1) * a := by rw [← Real.rpow_add_one h0.ne']; congr 1; ring
    have h3 : (1 + q * (b / a - 1)) * a ^ q = a ^ q + q * a ^ (q - 1) * (b - a) := by
      rw [h2]; field_simp
    linarith
  have h4 : a ^ (q - 1) ≤ (2 * R) ^ 2 := by
    calc a ^ (q - 1) ≤ (2 * R) ^ (q - 1) := Real.rpow_le_rpow ha0 ha2 (by linarith [hq.1])
      _ ≤ (2 * R) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hR1 (by linarith [hq.2])
      _ = _ := by norm_num
  have h5 : q * a ^ (q - 1) ≤ 3 * (2 * R) ^ 2 := mul_le_mul hq.2 h4 (Real.rpow_nonneg ha0 _) (by norm_num)
  exact key.trans (mul_le_mul_of_nonneg_right h5 (sub_nonneg.2 hab))

/-- The square `|x| ≤ 1`, `|y| ≤ 1` with the corners cut off by `|x ± y| ≤ s`. -/
def cutSquare (s : ℝ) : Set Plane := {x | |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ |x 0 + x 1| ≤ s ∧ |x 0 - x 1| ≤ s}

lemma cutSquare_norm_le {x : Plane} (hx : x ∈ cutSquare s) : ‖x‖ ≤ 2 := by
  refine abs_le_of_sq_le_sq' ?_ two_pos.le |>.2
  rw [norm_sq_coord]
  have h1 := (sq_le_one_iff_abs_le_one _).2 hx.1
  have h2 := (sq_le_one_iff_abs_le_one _).2 hx.2.1
  linarith

lemma cutSquare_sq_le {x : Plane} (hx : x ∈ cutSquare s) : ‖x‖ ^ 2 ≤ 1 + (s - 1) ^ 2 := by
  rw [norm_sq_coord]
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have a : |x 0| + |x 1| ≤ s := by
    rcases abs_cases (x 0) with h | h <;> rcases abs_cases (x 1) with h' | h' <;> rw [h.1, h'.1] <;>
      linarith [(abs_le.1 h3).1, (abs_le.1 h3).2, (abs_le.1 h4).1, (abs_le.1 h4).2]
  rw [← sq_abs (x 0), ← sq_abs (x 1)]
  have := abs_nonneg (x 0)
  have := abs_nonneg (x 1)
  have hp := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)
  rcases le_total 1 (|x 0| + |x 1|) with h | h
  · have : (|x 0| + |x 1| - 1) ^ 2 ≤ (s - 1) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith
  · nlinarith [sq_nonneg (s - 1), mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 1))]

lemma closedBall_subset_cutSquare (hs : 1 ≤ s) (hs2 : 2 ≤ s ^ 2) : Metric.closedBall 0 1 ⊆ cutSquare s := fun x hx => by
  have h1 : ‖x‖ ^ 2 ≤ 1 := by
    have := mem_closedBall_zero_iff.1 hx
    nlinarith [norm_nonneg x]
  rw [norm_sq_coord] at h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (x 1)]) one_pos.le
  · exact abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (x 0)]) one_pos.le
  · exact abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (x 0 - x 1)]) (by linarith)
  · exact abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (x 0 + x 1)]) (by linarith)

lemma cutSquare_mono (h : s ≤ s') : cutSquare s ⊆ cutSquare s' := fun _ hx => ⟨hx.1, hx.2.1, hx.2.2.1.trans h, hx.2.2.2.trans h⟩

lemma isBody_cutSquare (hs : 0 < s) : IsBody (cutSquare s) where
  convex := by
    intro x hx y hy a b ha hb hab
    have key : ∀ {u v m : ℝ}, |u| ≤ m → |v| ≤ m → |a * u + b * v| ≤ m := fun {u v m} h1 h2 => by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      calc _ ≤ a * m + b * m := add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
        _ = m := by rw [← add_mul, hab, one_mul]
    refine ⟨by simpa using key hx.1 hy.1, by simpa using key hx.2.1 hy.2.1, ?_, ?_⟩
    · have := key hx.2.2.1 hy.2.2.1
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; convert this using 2; ring
    · have := key hx.2.2.2 hy.2.2.2
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; convert this using 2; ring
  compact := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ (Metric.isBounded_closedBall (x := (0 : Plane)) (r := 2) |>.subset fun x hx =>
      mem_closedBall_zero_iff.2 (cutSquare_norm_le hx))
    have c0 : Continuous fun x : Plane => x 0 := by fun_prop
    have c1 : Continuous fun x : Plane => x 1 := by fun_prop
    exact (isClosed_le c0.abs continuous_const).inter ((isClosed_le c1.abs continuous_const).inter
      ((isClosed_le (c0.add c1).abs continuous_const).inter (isClosed_le (c0.sub c1).abs continuous_const)))
  symm := fun x hx => by
    refine ⟨by simpa using hx.1, by simpa using hx.2.1, ?_, ?_⟩
    · have := hx.2.2.1; rw [← abs_neg] at this
      simp only [PiLp.neg_apply]; convert this using 2; ring
    · have := hx.2.2.2; rw [← abs_neg] at this
      simp only [PiLp.neg_apply]; convert this using 2; ring
  interior_nonempty := by
    have hm : 0 < min 1 (s / 2) := by positivity
    refine ⟨0, mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset (Metric.closedBall_mem_nhds _ hm) fun x hx => ?_)⟩
    have hn := mem_closedBall_zero_iff.1 hx
    have h1 := hn.trans (min_le_left _ _)
    have h2 := hn.trans (min_le_right _ _)
    have a0 : |x 0| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x 0
    have a1 : |x 1| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x 1
    exact ⟨a0.trans h1, a1.trans h1, (abs_add_le _ _).trans (by linarith), (abs_sub _ _).trans (by linarith)⟩

/-- The strip between two parallel cuts. -/
lemma volume_strip_le (θ a b m : ℝ) :
    volume {x : Plane | a < |x 0 * Real.cos θ + x 1 * Real.sin θ| ∧ |x 0 * Real.cos θ + x 1 * Real.sin θ| ≤ b ∧
      |x 1 * Real.cos θ - x 0 * Real.sin θ| ≤ m} ≤ 2 * ENNReal.ofReal (b - a) * ENNReal.ofReal (2 * m) := by
  have hmp := measurePreserving_linePt θ
  set S := {x : Plane | a < |x 0 * Real.cos θ + x 1 * Real.sin θ| ∧ |x 0 * Real.cos θ + x 1 * Real.sin θ| ≤ b ∧
      |x 1 * Real.cos θ - x 0 * Real.sin θ| ≤ m} with hS
  have c1 : Measurable fun x : Plane => |x 0 * Real.cos θ + x 1 * Real.sin θ| := by fun_prop
  have c2 : Measurable fun x : Plane => |x 1 * Real.cos θ - x 0 * Real.sin θ| := by fun_prop
  have hSm : MeasurableSet S := (measurableSet_lt measurable_const c1).inter
    ((measurableSet_le c1 measurable_const).inter (measurableSet_le c2 measurable_const))
  rw [← hmp.measure_preimage hSm.nullMeasurableSet]
  have hsub : (fun p : ℝ × ℝ => linePt θ p.1 p.2) ⁻¹' S ⊆ (Ioc a b ∪ Ico (-b) (-a)) ×ˢ Icc (-m) m := fun p hp => by
    have hcs := Real.sin_sq_add_cos_sq θ
    have e1 : linePt θ p.1 p.2 0 * Real.cos θ + linePt θ p.1 p.2 1 * Real.sin θ = p.1 := by
      simp only [linePt, unitVec, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination p.1 * hcs
    have e2 : linePt θ p.1 p.2 1 * Real.cos θ - linePt θ p.1 p.2 0 * Real.sin θ = p.2 := by
      simp only [linePt, unitVec, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination p.2 * hcs
    rw [mem_preimage, hS, mem_ofPred_eq, e1, e2] at hp
    refine ⟨?_, abs_le.1 hp.2.2⟩
    rcases abs_cases p.1 with h | h <;> rw [h.1] at hp
    · exact Or.inl ⟨hp.1, hp.2.1⟩
    · exact Or.inr ⟨by linarith [hp.2.1], by linarith [hp.1]⟩
  refine (measure_mono hsub).trans ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
  refine mul_le_mul' ((measure_union_le _ _).trans ?_) (by rw [sub_neg_eq_add, ← two_mul])
  rw [Real.volume_Ioc, Real.volume_Ico, two_mul, show -a - -b = b - a by ring]

lemma volume_cutSquare_sub_le (h : s ≤ s') (hs2 : s ≤ 2) (hs0 : 0 < s) :
    (volume (cutSquare s')).toReal - (volume (cutSquare s)).toReal ≤ 4 * (2 - s) * (s' - s) := by
  have hK := isBody_cutSquare hs0
  have hL := isBody_cutSquare (hs0.trans_le h)
  set c := √2 / 2 with hc
  have hc0 : 0 < c := by positivity
  have hc2 : c * c = 1 / 2 := by rw [hc]; nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have c1 : Real.cos (Real.pi / 4) = c := Real.cos_pi_div_four
  have c2 : Real.sin (Real.pi / 4) = c := Real.sin_pi_div_four
  have c3 : Real.cos (-(Real.pi / 4)) = c := by rw [Real.cos_neg, c1]
  have c4 : Real.sin (-(Real.pi / 4)) = -c := by rw [Real.sin_neg, c2]
  have v1 := volume_strip_le (Real.pi / 4) (c * s) (c * s') (c * (2 - s))
  have v2 := volume_strip_le (-(Real.pi / 4)) (c * s) (c * s') (c * (2 - s))
  rw [c1, c2] at v1
  rw [c3, c4] at v2
  have hsub : cutSquare s' ⊆ cutSquare s ∪ ({x : Plane | c * s < |x 0 * c + x 1 * c| ∧ |x 0 * c + x 1 * c| ≤ c * s' ∧
      |x 1 * c - x 0 * c| ≤ c * (2 - s)} ∪ {x : Plane | c * s < |x 0 * c + x 1 * -c| ∧ |x 0 * c + x 1 * -c| ≤ c * s' ∧
      |x 1 * c - x 0 * -c| ≤ c * (2 - s)}) := fun x hx => by
    have a1 : |x 0 * c + x 1 * c| = c * |x 0 + x 1| := by rw [← add_mul, abs_mul, abs_of_pos hc0, mul_comm]
    have a2 : |x 1 * c - x 0 * c| = c * |x 0 - x 1| := by rw [← sub_mul, abs_mul, abs_of_pos hc0, mul_comm, abs_sub_comm]
    have a3 : |x 0 * c + x 1 * -c| = c * |x 0 - x 1| := by
      rw [mul_neg, ← sub_eq_add_neg, ← sub_mul, abs_mul, abs_of_pos hc0, mul_comm]
    have a4 : |x 1 * c - x 0 * -c| = c * |x 0 + x 1| := by
      rw [mul_neg, sub_neg_eq_add, ← add_mul, abs_mul, abs_of_pos hc0, mul_comm, add_comm]
    obtain ⟨h1, h2, h3, h4⟩ := hx
    have h1' := abs_le.1 h1
    have h2' := abs_le.1 h2
    by_cases k1 : |x 0 + x 1| ≤ s
    · by_cases k2 : |x 0 - x 1| ≤ s
      · exact Or.inl ⟨h1, h2, k1, k2⟩
      · refine Or.inr (Or.inr ?_)
        rw [mem_ofPred_eq, a3, a4]
        refine ⟨mul_lt_mul_of_pos_left (not_le.1 k2) hc0, mul_le_mul_of_nonneg_left h4 hc0.le, mul_le_mul_of_nonneg_left ?_ hc0.le⟩
        rcases lt_abs.1 (not_le.1 k2) with k | k <;> rw [abs_le] <;> constructor <;> linarith
    · refine Or.inr (Or.inl ?_)
      rw [mem_ofPred_eq, a1, a2]
      refine ⟨mul_lt_mul_of_pos_left (not_le.1 k1) hc0, mul_le_mul_of_nonneg_left h3 hc0.le, mul_le_mul_of_nonneg_left ?_ hc0.le⟩
      rcases lt_abs.1 (not_le.1 k1) with k | k <;> rw [abs_le] <;> constructor <;> linarith
  have h5 := (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add_right ((measure_union_le _ _).trans (add_le_add v1 v2)) _))
  have p1 : 0 ≤ c * s' - c * s := by rw [← mul_sub]; exact mul_nonneg hc0.le (sub_nonneg.2 h)
  have p2 : 0 ≤ 2 * (c * (2 - s)) := by have := sub_nonneg.2 hs2; positivity
  have e : 2 * ENNReal.ofReal (c * s' - c * s) * ENNReal.ofReal (2 * (c * (2 - s))) +
      2 * ENNReal.ofReal (c * s' - c * s) * ENNReal.ofReal (2 * (c * (2 - s))) = ENNReal.ofReal (4 * (2 - s) * (s' - s)) := by
    rw [← two_mul, mul_assoc, ← ENNReal.ofReal_mul p1, ← mul_assoc, show (2 : ℝ≥0∞) * 2 = ENNReal.ofReal 4 by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, ENNReal.ofReal_mul two_pos.le]; simp, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    linear_combination 8 * (s' - s) * (2 - s) * hc2
  rw [e] at h5
  have h6 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hK.volume_ne_top, ENNReal.ofReal_ne_top⟩) h5
  rw [ENNReal.toReal_add hK.volume_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by have := sub_nonneg.2 hs2; have := sub_nonneg.2 h; positivity)] at h6
  linarith

end InverseConstants
