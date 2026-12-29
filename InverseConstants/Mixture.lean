module

public import InverseConstants.Chord
public import InverseConstants.Defs
public import InverseConstants.Polygon

@[expose] public section

/-!
# The averaged logarithmic chord functional

For a probability law `ν` on `[1, 3]` we consider `logChord ν K = ∫ log (chordInt q K) / (q + 1) dν(q)` and prove its
monotonicity, its behaviour under dilation and, from the logarithmic Brunn–Minkowski inequality for each single exponent,
its concavity.
-/

open Set Filter Topology MeasureTheory
open scoped Pointwise

namespace InverseConstants

variable {K L : Set Plane} {q : ℝ}

lemma IsBody.exists_norm_le (hK : IsBody K) : ∃ R, 0 < R ∧ ∀ x ∈ K, ‖x‖ ≤ R := by
  obtain ⟨R, hR⟩ := hK.compact.isBounded.exists_norm_le
  exact ⟨max R 1, by positivity, fun x hx => (hR x hx).trans (le_max_left _ _)⟩

lemma IsBody.measurableSet (hK : IsBody K) : MeasurableSet K := hK.compact.measurableSet

/-- Uniform positive bounds of the chord integrals. -/
lemma IsBody.chordInt_bounds (hK : IsBody K) : ∃ a b, 0 < a ∧ ∀ q ∈ Icc (1 : ℝ) 3, a ≤ chordInt q K ∧ chordInt q K ≤ b := by
  obtain ⟨R, hR0, hR⟩ := hK.exists_norm_le
  obtain ⟨r, hr, h⟩ := hK.exists_ball
  have hr1 : 0 < min r 1 := lt_min hr one_pos
  have pw : ∀ q ∈ Icc (1 : ℝ) 3, min r 1 ^ (3 : ℝ) ≤ min r 1 ^ q := fun q hq =>
    Real.rpow_le_rpow_of_exponent_ge hr1 (min_le_right _ _) hq.2
  have pw2 : ∀ q ∈ Icc (1 : ℝ) 3, (2 * R) ^ q ≤ (2 * R + 1) ^ (3 : ℝ) := fun q hq =>
    (Real.rpow_le_rpow (by positivity) (by linarith) (by linarith [hq.1])).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) hq.2)
  refine ⟨Real.pi * min r 1 * min r 1 ^ (3 : ℝ), Real.pi * (2 * R) * (2 * R + 1) ^ (3 : ℝ), by positivity,
    fun q hq => ⟨?_, ?_⟩⟩
  · have h1 := le_chordInt hK.measurableSet (q := q) (by linarith [hq.1]) hR0.le hR (r := min r 1 / 2) (by positivity)
      (by rw [mul_div_cancel₀ _ two_ne_zero]; exact (Metric.closedBall_subset_closedBall (min_le_left _ _)).trans h)
    rw [mul_div_cancel₀ _ two_ne_zero] at h1
    exact (mul_le_mul_of_nonneg_left (pw q hq) (by positivity)).trans h1
  · exact (chordInt_le hK.measurableSet (by linarith [hq.1]) hR0.le hR).trans
      (mul_le_mul_of_nonneg_left (pw2 q hq) (by positivity))

lemma IsBody.chordInt_pos (hK : IsBody K) (hq : q ∈ Icc (1 : ℝ) 3) : 0 < chordInt q K := by
  obtain ⟨a, b, ha, h⟩ := hK.chordInt_bounds
  exact ha.trans_le (h q hq).1

lemma IsBody.chordInt_exp_smul (hK : IsBody K) (hq : q ∈ Icc (1 : ℝ) 3) (s : ℝ) :
    Real.log (chordInt q (Real.exp s • K)) / (q + 1) = Real.log (chordInt q K) / (q + 1) + s := by
  obtain ⟨R, hR0, hR⟩ := hK.exists_norm_le
  have h1 : 0 < q + 1 := by linarith [hq.1]
  rw [chordInt_smul (Real.exp_pos s) K hK.measurableSet (by linarith [hq.1]) hR0.le hR,
    Real.log_mul (by positivity) (hK.chordInt_pos hq).ne', Real.log_rpow (Real.exp_pos s), Real.log_exp]
  field_simp; ring

lemma IsBody.chordInt_mono (hK : IsBody K) (hL : IsBody L) (h : K ⊆ L) (hq : q ∈ Icc (1 : ℝ) 3) :
    chordInt q K ≤ chordInt q L := by
  obtain ⟨R, hR0, hR⟩ := hL.exists_norm_le
  exact InverseConstants.chordInt_mono hK.measurableSet hL.measurableSet h (by linarith [hq.1]) hR0.le hR

lemma measurable_chordInt (hK : IsBody K) : Measurable fun q => chordInt q K := by
  have h : StronglyMeasurable fun p : ℝ × ℝ × ℝ => chord K p.2.1 p.2.2 ^ p.1 :=
    (measurable_chord_rpow hK.measurableSet).stronglyMeasurable
  exact h.integral_prod_right.measurable

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

lemma integrable_logChord (hν : ∀ᵐ q ∂ν, q ∈ Icc (1 : ℝ) 3) (hK : IsBody K) :
    Integrable (fun q => Real.log (chordInt q K) / (q + 1)) ν := by
  obtain ⟨a, b, ha, h⟩ := hK.chordInt_bounds
  refine Integrable.of_bound (C := |Real.log a| + |Real.log b|)
    (((measurable_chordInt hK).log).div (measurable_id.add_const 1)).aestronglyMeasurable (hν.mono fun q hq => ?_)
  have h1 := Real.log_le_log ha (h q hq).1
  have h2 := Real.log_le_log (ha.trans_le (h q hq).1) (h q hq).2
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by linarith [hq.1] : 0 < q + 1)]
  refine (div_le_self (abs_nonneg _) (by linarith [hq.1])).trans ?_
  rw [abs_le]
  constructor <;> linarith [neg_abs_le (Real.log a), le_abs_self (Real.log b), abs_nonneg (Real.log a),
    abs_nonneg (Real.log b)]

lemma logChord_mono (hν : ∀ᵐ q ∂ν, q ∈ Icc (1 : ℝ) 3) (hK : IsBody K) (hL : IsBody L) (h : K ⊆ L) :
    logChord ν K ≤ logChord ν L :=
  integral_mono_ae (integrable_logChord hν hK) (integrable_logChord hν hL) (hν.mono fun q hq =>
    div_le_div_of_nonneg_right (Real.log_le_log (hK.chordInt_pos hq) (hK.chordInt_mono hL h hq)) (by linarith [hq.1]))

lemma logChord_exp_smul (hν : ∀ᵐ q ∂ν, q ∈ Icc (1 : ℝ) 3) (hK : IsBody K) (s : ℝ) :
    logChord ν (Real.exp s • K) = logChord ν K + s := by
  unfold logChord
  rw [integral_congr_ae (hν.mono fun q hq => hK.chordInt_exp_smul hq s),
    integral_add (integrable_logChord hν hK) (integrable_const s)]
  simp

/-- The averaged functional is concave along logarithmic interpolation. -/
lemma logChord_concave (hν : ∀ᵐ q ∂ν, q ∈ Icc (1 : ℝ) 3) (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (hK : IsBody K)
    (hL : IsBody L) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (1 - t) * logChord ν K + t * logChord ν L ≤ logChord ν (wulff id (interp (logSupp K) (logSupp L) t)) := by
  have hB : IsBody (wulff id (interp (logSupp K) (logSupp L) t)) := isBody_wulff_id (by
    have := hK.continuous_logSupp; have := hL.continuous_logSupp; unfold interp; fun_prop)
  unfold logChord
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrable_logChord hν hK).const_mul _) ((integrable_logChord hν hL).const_mul _)]
  refine integral_mono_ae (((integrable_logChord hν hK).const_mul _).add ((integrable_logChord hν hL).const_mul _))
    (integrable_logChord hν hB) (hν.mono fun q hq => ?_)
  have p1 := hK.chordInt_pos hq
  have p2 := hL.chordInt_pos hq
  have h := Real.log_le_log (by positivity) (hBM q hq K L hK hL t ⟨h0, h1⟩)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow p1, Real.log_rpow p2] at h
  have h3 : 0 < q + 1 := by linarith [hq.1]
  dsimp only
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right h h3.le

end InverseConstants
