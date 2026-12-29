/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.Relative
public import InverseConstants.NetDefect

@[expose] public section

/-!
# The increments of the chord functionals and of the area

For a body and a slightly larger one, the increments of the logarithmic chord integrals and of the logarithm of the area are
comparable, with constants that depend only on a lower bound for the ratio of the smaller body.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal Pointwise

namespace InverseConstants

variable {K L D : Set Plane} {k κ r R q : ℝ}

/-- The directions whose strip of half width `r` contains a given point fill a definite part of all directions. -/
lemma volume_strip_ge (hr : 0 ≤ r) (hrR : r ≤ R) (hR : 0 < R) {x : Plane} (hx : ‖x‖ ≤ R) :
    ENNReal.ofReal (r / R) ≤ volume (Ioc 0 Real.pi ∩ {θ | |x 0 * Real.cos θ + x 1 * Real.sin θ| ≤ r}) := by
  set g : ℝ → ℝ := fun θ => x 0 * Real.cos θ + x 1 * Real.sin θ with hg
  have hp := Real.pi_gt_three
  have hc : Continuous g := by fun_prop
  have hn : x 0 ^ 2 + x 1 ^ 2 ≤ R ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg x) hx 2
    rw [EuclideanSpace.norm_sq_eq] at this
    simpa [Fin.sum_univ_two] using this
  have hd : ∀ θ, HasDerivAt g (-(x 0 * Real.sin θ) + x 1 * Real.cos θ) θ := fun θ => by
    convert ((Real.hasDerivAt_cos θ).const_mul (x 0)).add ((Real.hasDerivAt_sin θ).const_mul (x 1)) using 1
    ring
  have hlip : ∀ a b, |g b - g a| ≤ R * |b - a| := fun a b => by
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (s := univ) (C := R)
      (fun θ _ => (hd θ).hasDerivWithinAt) (fun θ _ => by
        rw [Real.norm_eq_abs]
        refine abs_le_of_sq_le_sq ?_ hR.le
        nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (x 0 * Real.cos θ + x 1 * Real.sin θ)]) convex_univ (mem_univ a) (mem_univ b)
    simpa [Real.norm_eq_abs] using this
  obtain ⟨a, ha, h0⟩ : ∃ a ∈ Icc 0 Real.pi, g a = 0 := by
    have e0 : g 0 = x 0 := by simp [hg]
    have e1 : g Real.pi = -x 0 := by simp [hg]
    rcases le_total (x 0) 0 with h | h
    · exact intermediate_value_Icc Real.pi_pos.le hc.continuousOn ⟨by rw [e0]; exact h, by rw [e1]; linarith⟩
    · exact intermediate_value_Icc' Real.pi_pos.le hc.continuousOn ⟨by rw [e1]; linarith, by rw [e0]; exact h⟩
  have hd0 : 0 ≤ r / R := by positivity
  have hd1 : r / R ≤ 1 := by rw [div_le_one hR]; exact hrR
  have key : ∀ b c, 0 ≤ b → c ≤ Real.pi → c - b = r / R → (∀ θ ∈ Ioc b c, |θ - a| ≤ r / R) →
      ENNReal.ofReal (r / R) ≤ volume (Ioc 0 Real.pi ∩ {θ | |x 0 * Real.cos θ + x 1 * Real.sin θ| ≤ r}) := by
    intro b c hb hc e h
    rw [← e, ← Real.volume_Ioc]
    refine measure_mono fun θ hθ => ⟨⟨hb.trans_lt hθ.1, hθ.2.trans hc⟩, ?_⟩
    have h1 := hlip a θ
    rw [h0, sub_zero] at h1
    have h2 := mul_le_mul_of_nonneg_left (h θ hθ) hR.le
    rw [mul_div_cancel₀ _ hR.ne'] at h2
    exact h1.trans h2
  rcases le_total a 1 with h | h
  · refine key a (a + r / R) ha.1 (by linarith) (by ring) fun θ hθ => ?_
    rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2]
  · refine key (a - r / R) a (by linarith) ha.2 (by ring) fun θ hθ => ?_
    rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2]

/-- The area of a set is controlled by its chords on the lines that meet a small disk. -/
lemma volume_le_strip (hD : MeasurableSet D) (hr : 0 ≤ r) (hrR : r ≤ R) (hR : 0 < R) (hDR : ∀ x ∈ D, ‖x‖ ≤ R) :
    ENNReal.ofReal (r / R) * volume D ≤
      ∫⁻ θ in Ioc 0 Real.pi, ∫⁻ s, (Icc (-r) r).indicator (fun s => volume {τ | linePt θ s τ ∈ D}) s := by
  set A : ℝ → Set Plane := fun θ => {x | |x 0 * Real.cos θ + x 1 * Real.sin θ| ≤ r} with hA
  have mA : MeasurableSet {p : ℝ × Plane | |p.2 0 * Real.cos p.1 + p.2 1 * Real.sin p.1| ≤ r} := by
    refine measurableSet_le ?_ measurable_const
    fun_prop
  have hin : ∀ θ, ∫⁻ s, (Icc (-r) r).indicator (fun s => volume {τ | linePt θ s τ ∈ D}) s =
      ∫⁻ x, (D ∩ A θ).indicator 1 x := by
    intro θ
    have mAθ : MeasurableSet (A θ) := by
      refine measurableSet_le ?_ measurable_const
      fun_prop
    rw [← lintegral_linePt θ ((measurable_one).indicator (hD.inter mAθ))]
    refine lintegral_congr fun s => ?_
    have mτ : MeasurableSet {τ | linePt θ s τ ∈ D} :=
      hD.preimage (continuous_linePt.comp (by fun_prop : Continuous fun τ : ℝ => ((θ, s), τ))).measurable
    have hs : ∀ τ, linePt θ s τ ∈ A θ ↔ s ∈ Icc (-r) r := fun τ => by
      have : linePt θ s τ 0 * Real.cos θ + linePt θ s τ 1 * Real.sin θ = s := by
        rw [linePt_zero, linePt_one]; linear_combination s * Real.sin_sq_add_cos_sq θ
      simp only [hA, mem_ofPred_eq, this, mem_Icc, abs_le]
    by_cases h : s ∈ Icc (-r) r
    · rw [indicator_of_mem h, ← lintegral_indicator_one mτ]
      refine lintegral_congr fun τ => ?_
      by_cases h' : linePt θ s τ ∈ D
      · rw [indicator_of_mem (by exact h'), indicator_of_mem (s := D ∩ A θ) ⟨h', (hs τ).2 h⟩]; rfl
      · rw [indicator_of_notMem (by exact h'), indicator_of_notMem (s := D ∩ A θ) fun h'' => h' h''.1]
    · rw [indicator_of_notMem h]
      symm
      rw [lintegral_eq_zero_iff']
      · exact ae_of_all _ fun τ => indicator_of_notMem (s := D ∩ A θ) (fun h'' => h ((hs τ).1 h''.2)) _
      · exact ((measurable_one.indicator (hD.inter mAθ)).comp
          (continuous_linePt.comp (by fun_prop : Continuous fun τ : ℝ => ((θ, s), τ))).measurable).aemeasurable
  simp only [hin]
  rw [lintegral_lintegral_swap]
  · rw [← lintegral_indicator_one hD, ← lintegral_const_mul _ (measurable_one.indicator hD)]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ D
    · rw [indicator_of_mem hx, Pi.one_apply, mul_one]
      refine (volume_strip_ge hr hrR hR (hDR x hx)).trans (le_of_eq ?_)
      have m1 : MeasurableSet {θ : ℝ | |x 0 * Real.cos θ + x 1 * Real.sin θ| ≤ r} :=
        measurableSet_le (by fun_prop) measurable_const
      rw [inter_comm, ← Measure.restrict_apply m1, ← lintegral_indicator_one m1]
      refine lintegral_congr fun θ => ?_
      by_cases h : |x 0 * Real.cos θ + x 1 * Real.sin θ| ≤ r
      · rw [indicator_of_mem (by exact h), indicator_of_mem (s := D ∩ A θ) ⟨hx, h⟩]; rfl
      · rw [indicator_of_notMem (by exact h), indicator_of_notMem (s := D ∩ A θ) fun h'' => h h''.2]
    · simp [indicator_of_notMem hx]
  · have m2 : MeasurableSet {p : ℝ × Plane | p.2 ∈ D ∩ A p.1} := (hD.preimage measurable_snd).inter mA
    refine Measurable.aemeasurable ?_
    exact (measurable_one.indicator m2 : Measurable ({p : ℝ × Plane | p.2 ∈ D ∩ A p.1}.indicator (1 : ℝ × Plane → ℝ≥0∞)))

lemma rpow_sub_ge {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hq : 1 ≤ q) : a ^ (q - 1) * (b - a) ≤ b ^ q - a ^ q := by
  have hb := ha.trans_le hab
  have e : ∀ {x : ℝ}, 0 < x → x ^ q = x ^ (q - 1) * x := fun {x} hx => by
    rw [← Real.rpow_add_one hx.ne', sub_add_cancel]
  rw [e ha, e hb]
  have := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ha.le hab (by linarith : 0 ≤ q - 1)) hb.le
  linarith

/-- The increment of a chord integral is at most a multiple of the increment of the area. -/
lemma chordInt_sub_le (hK : IsBody K) (hL : IsBody L) (h : K ⊆ L) (hR : ∀ x ∈ L, ‖x‖ ≤ 3) (hq : q ∈ Icc (1 : ℝ) 3) :
    chordInt q L - chordInt q K ≤ 108 * (Real.pi * ((volume L).toReal - (volume K).toReal)) := by
  have q0 : 0 < q := by linarith [hq.1]
  have hRK : ∀ x ∈ K, ‖x‖ ≤ 3 := fun x hx => hR x (h hx)
  have i1 := integrableOn_chord (q := q) hK.measurableSet q0 (by norm_num) hRK
  have i2 := integrableOn_chord (q := q) hL.measurableSet q0 (by norm_num) hR
  have i3 := integrableOn_chord (q := 1) hK.measurableSet one_pos (by norm_num) hRK
  have i4 := integrableOn_chord (q := 1) hL.measurableSet one_pos (by norm_num) hR
  rw [mul_sub, ← hK.chordInt_one, ← hL.chordInt_one]
  unfold chordInt
  rw [← integral_sub i2 i1, ← integral_sub i4 i3, ← integral_const_mul]
  refine integral_mono (i2.sub i1) ((i4.sub i3).const_mul _) fun p => ?_
  have c1 := chord_nonneg K p.1 p.2
  have c2 := chord_mono h hR p.1 p.2
  have c3 := chord_le (by norm_num) hR p.1 p.2
  simp only [Real.rpow_one]
  refine (rpow_sub_le c1 c2 hq.1).trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
  have h1 : chord L p.1 p.2 ^ (q - 1) ≤ 36 := by
    calc _ ≤ (6 : ℝ) ^ (q - 1) := Real.rpow_le_rpow (c1.trans c2) (by linarith) (by linarith [hq.1])
      _ ≤ 6 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hq.2])
      _ = 36 := by norm_num
  calc _ ≤ 3 * (36 : ℝ) := mul_le_mul hq.2 h1 (Real.rpow_nonneg (c1.trans c2) _) (by norm_num)
    _ = 108 := by norm_num

/-- The increment of a chord integral is at least a multiple of the increment of the area. -/
lemma le_chordInt_sub (hK : IsBody K) (hL : IsBody L) (hk : 0 < k) (hk1 : k ≤ 1) (hb : Metric.closedBall 0 k ⊆ K)
    (h : K ⊆ L) (hR : ∀ x ∈ L, ‖x‖ ≤ 3) (hq : q ∈ Icc (1 : ℝ) 3) :
    k ^ 3 / 6 * ((volume L).toReal - (volume K).toReal) ≤ chordInt q L - chordInt q K := by
  have q0 : 0 < q := by linarith [hq.1]
  have hRK : ∀ x ∈ K, ‖x‖ ≤ 3 := fun x hx => hR x (h hx)
  have i1 := integrableOn_chord (q := q) hK.measurableSet q0 (by norm_num) hRK
  have i2 := integrableOn_chord (q := q) hL.measurableSet q0 (by norm_num) hR
  have e0 : chordInt q L - chordInt q K = ∫ p in Ioc 0 Real.pi ×ˢ univ, (chord L p.1 p.2 ^ q - chord K p.1 p.2 ^ q) := by
    unfold chordInt; rw [← integral_sub i2 i1]
  have hn : ∀ p : ℝ × ℝ, 0 ≤ chord L p.1 p.2 ^ q - chord K p.1 p.2 ^ q := fun p =>
    sub_nonneg.2 (Real.rpow_le_rpow (chord_nonneg _ _ _) (chord_mono h hR _ _) q0.le)
  have hm : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (chord L p.1 p.2 ^ q - chord K p.1 p.2 ^ q) :=
    (((measurable_chord hL.measurableSet).pow_const q).sub ((measurable_chord hK.measurableSet).pow_const q)).ennreal_ofReal
  have hv : (volume (L \ K)).toReal = (volume L).toReal - (volume K).toReal := by
    rw [measure_sdiff h hK.measurableSet.nullMeasurableSet hK.volume_ne_top,
      ENNReal.toReal_sub_of_le (measure_mono h) hL.volume_ne_top]
  have hs := volume_le_strip (hL.measurableSet.diff hK.measurableSet) (r := k / 2) (R := 3) (by positivity) (by linarith)
    (by norm_num) (fun x hx => hR x hx.1)
  have i3 : IntegrableOn (fun p : ℝ × ℝ => chord L p.1 p.2 ^ q - chord K p.1 p.2 ^ q) (Ioc 0 Real.pi ×ˢ univ) := i2.sub i1
  rw [e0, ← hv, ← ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun p => hn p),
    ofReal_integral_eq_lintegral_ofReal i3 (ae_of_all _ hn), Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod _ hm.aemeasurable, Measure.restrict_univ,
    show k ^ 3 / 6 * (volume (L \ K)).toReal = k ^ 2 * (k / 2 / 3 * (volume (L \ K)).toReal) by ring,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_toReal ((measure_mono sdiff_subset).trans_lt hL.compact.measure_lt_top).ne]
  refine (mul_le_mul_right hs _).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun θ => ?_
  dsimp only
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun s => ?_
  dsimp only
  by_cases hs : s ∈ Icc (-(k / 2)) (k / 2)
  swap
  · rw [indicator_of_notMem hs]; simp
  rw [indicator_of_mem hs]
  have hck : k ≤ chord K θ s := by
    have hsub : Icc (-(k / 2)) (k / 2) ⊆ {τ | linePt θ s τ ∈ K} := fun τ hτ => hb (by
      rw [mem_closedBall_zero_iff]
      refine (sq_le_sq₀ (norm_nonneg _) hk.le).1 ?_
      rw [norm_sq_linePt]
      nlinarith [sq_le_sq' hs.1 hs.2, sq_le_sq' hτ.1 hτ.2])
    have := ENNReal.toReal_mono (chord_set_ne_top hRK θ s) (measure_mono hsub)
    rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at this
    unfold chord; linarith
  have hd : volume {τ | linePt θ s τ ∈ L \ K} = ENNReal.ofReal (chord L θ s - chord K θ s) := by
    have e : {τ | linePt θ s τ ∈ L \ K} = {τ | linePt θ s τ ∈ L} \ {τ | linePt θ s τ ∈ K} := rfl
    have mK : MeasurableSet {τ | linePt θ s τ ∈ K} := (isClosed_chord_set hK.compact.isClosed θ s).measurableSet
    have hKL : {τ | linePt θ s τ ∈ K} ⊆ {τ | linePt θ s τ ∈ L} := fun τ hτ => h hτ
    rw [e, measure_sdiff hKL mK.nullMeasurableSet (chord_set_ne_top hRK θ s), chord, chord,
      ← ENNReal.toReal_sub_of_le (measure_mono hKL) (chord_set_ne_top hR θ s),
      ENNReal.ofReal_toReal (ENNReal.sub_ne_top (chord_set_ne_top hR θ s))]
  rw [hd, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 (chord_mono h hR θ s))).trans
    (rpow_sub_ge (hk.trans_le hck) (chord_mono h hR θ s) hq.1))
  calc k ^ 2 = k ^ (2 : ℝ) := by norm_num
    _ ≤ k ^ (q - 1) := Real.rpow_le_rpow_of_exponent_ge hk hk1 (by linarith [hq.2])
    _ ≤ _ := Real.rpow_le_rpow hk.le hck (by linarith [hq.1])

lemma log_sub_le_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Real.log b - Real.log a ≤ (b - a) / a := by
  rw [← Real.log_div hb.ne' ha.ne', sub_div, div_self ha.ne']
  exact Real.log_le_sub_one_of_pos (by positivity)

lemma div_le_log_sub {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : (b - a) / b ≤ Real.log b - Real.log a := by
  have := log_sub_le_div hb ha
  rw [← neg_sub b a, neg_div] at this
  linarith

/-- Both comparisons for a normalized body. -/
lemma chord_area_increment (hK : IsBody K) (hL : IsBody L) (hk : 0 < k) (hk1 : k ≤ 1) (hb : Metric.closedBall 0 k ⊆ K)
    (h : K ⊆ L) (hR : ∀ x ∈ L, ‖x‖ ≤ 3) (q : Icc (1 : ℝ) 3) :
    k ^ 5 / 15552 * (areaFun L - areaFun K) ≤ logChord (ExpLaw.single q).law L - logChord (ExpLaw.single q).law K ∧
    k ^ 4 / 3888 * (logChord (ExpLaw.single q).law L - logChord (ExpLaw.single q).law K) ≤ areaFun L - areaFun K := by
  have hp := Real.pi_pos
  have q0 : 0 < (q : ℝ) := by linarith [q.2.1]
  have hRK : ∀ x ∈ K, ‖x‖ ≤ 3 := fun x hx => hR x (h hx)
  have vK := hK.volume_toReal_pos
  have vL := hL.volume_toReal_pos
  have iK := hK.chordInt_pos q.2
  have iL := hL.chordInt_pos q.2
  have v0 : 0 ≤ (volume L).toReal - (volume K).toReal := sub_nonneg.2 (ENNReal.toReal_mono hL.volume_ne_top (measure_mono h))
  have i0 : 0 ≤ chordInt q L - chordInt q K := sub_nonneg.2 (hK.chordInt_mono hL h q.2)
  have u1 := chordInt_sub_le hK hL h hR q.2
  have u2 := le_chordInt_sub hK hL hk hk1 hb h hR q.2
  -- sizes
  have w1 : Real.pi * k ^ 2 ≤ (volume K).toReal := by
    rw [← volume_closedBall_toReal hk.le]; exact ENNReal.toReal_mono hK.volume_ne_top (measure_mono hb)
  have w2 : (volume L).toReal ≤ Real.pi * 9 := by
    have hs : L ⊆ Metric.closedBall 0 3 := fun x hx => mem_closedBall_zero_iff.2 (hR x hx)
    have := ENNReal.toReal_mono (isCompact_closedBall (0 : Plane) 3).measure_lt_top.ne (measure_mono (μ := volume) hs)
    rw [volume_closedBall_toReal (by norm_num)] at this
    linarith
  have w3 : chordInt q L ≤ Real.pi * 1296 := by
    refine (chordInt_le hL.measurableSet q0 (by norm_num) hR).trans ?_
    have : (2 * 3 : ℝ) ^ (q : ℝ) ≤ 6 ^ (3 : ℝ) := by
      rw [show (2 * 3 : ℝ) = 6 by norm_num]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) q.2.2
    have h2 : (6 : ℝ) ^ (3 : ℝ) = 216 := by norm_num
    rw [h2] at this
    nlinarith
  have w4 : Real.pi * k ^ 4 ≤ chordInt q K := by
    refine le_trans ?_ (le_chordInt hK.measurableSet q0 (by norm_num) hRK (r := k / 2) (by positivity)
      (by rw [mul_div_cancel₀ _ two_ne_zero]; exact hb))
    rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)]
    have : k ^ (3 : ℝ) ≤ k ^ (q : ℝ) := Real.rpow_le_rpow_of_exponent_ge hk hk1 q.2.2
    have h2 : k ^ (3 : ℝ) = k ^ 3 := by norm_cast
    rw [h2] at this
    calc _ = Real.pi * k * k ^ 3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
  -- logarithms
  have a1 : areaFun L - areaFun K = (Real.log (volume L).toReal - Real.log (volume K).toReal) / 2 := by
    rw [areaFun_eq hK, areaFun_eq hL, Real.log_mul hp.ne' vK.ne', Real.log_mul hp.ne' vL.ne']; ring
  have a2 : logChord (ExpLaw.single q).law L - logChord (ExpLaw.single q).law K =
      (Real.log (chordInt q L) - Real.log (chordInt q K)) / ((q : ℝ) + 1) := by
    rw [logChord_single, logChord_single]; ring
  set V := (volume L).toReal - (volume K).toReal with hV
  set I := chordInt q L - chordInt q K with hI
  have b1 : areaFun L - areaFun K ≤ V / (2 * (Real.pi * k ^ 2)) := by
    rw [a1, div_le_iff₀ two_pos]
    refine (log_sub_le_div vK vL).trans ?_
    calc _ ≤ V / (Real.pi * k ^ 2) := div_le_div_of_nonneg_left v0 (by positivity) w1
      _ = _ := by field_simp
  have b2 : V / (2 * (Real.pi * 9)) ≤ areaFun L - areaFun K := by
    rw [a1, le_div_iff₀ two_pos]
    refine le_trans ?_ (div_le_log_sub vK vL)
    calc _ = V / (Real.pi * 9) := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left v0 vL w2
  have b3 : I / (4 * (Real.pi * 1296)) ≤ logChord (ExpLaw.single q).law L - logChord (ExpLaw.single q).law K := by
    rw [a2]
    have h1 : I / (Real.pi * 1296) ≤ Real.log (chordInt q L) - Real.log (chordInt q K) :=
      (div_le_div_of_nonneg_left i0 iL w3).trans (div_le_log_sub iK iL)
    have h0 : 0 ≤ I / (Real.pi * 1296) := by positivity
    calc _ = I / (Real.pi * 1296) / 4 := by field_simp
      _ ≤ I / (Real.pi * 1296) / ((q : ℝ) + 1) := div_le_div_of_nonneg_left h0 (by linarith) (by linarith [q.2.2])
      _ ≤ _ := div_le_div_of_nonneg_right h1 (by linarith)
  have b4 : logChord (ExpLaw.single q).law L - logChord (ExpLaw.single q).law K ≤ I / (2 * (Real.pi * k ^ 4)) := by
    rw [a2]
    have h1 : Real.log (chordInt q L) - Real.log (chordInt q K) ≤ I / (Real.pi * k ^ 4) :=
      (log_sub_le_div iK iL).trans (div_le_div_of_nonneg_left i0 (by positivity) w4)
    have h0 : 0 ≤ I / (Real.pi * k ^ 4) := by positivity
    calc _ ≤ I / (Real.pi * k ^ 4) / ((q : ℝ) + 1) := div_le_div_of_nonneg_right h1 (by linarith)
      _ ≤ I / (Real.pi * k ^ 4) / 2 := div_le_div_of_nonneg_left h0 (by linarith) (by linarith [q.2.1])
      _ = _ := by field_simp
  constructor
  · refine le_trans ?_ b3
    calc _ ≤ k ^ 5 / 15552 * (V / (2 * (Real.pi * k ^ 2))) := mul_le_mul_of_nonneg_left b1 (by positivity)
      _ = k ^ 3 / 6 * V / (4 * (Real.pi * 1296)) := by field_simp; ring
      _ ≤ _ := div_le_div_of_nonneg_right u2 (by positivity)
  · refine le_trans ?_ b2
    calc _ ≤ k ^ 4 / 3888 * (I / (2 * (Real.pi * k ^ 4))) := mul_le_mul_of_nonneg_left b4 (by positivity)
      _ = I / (7776 * Real.pi) := by field_simp; ring
      _ ≤ 108 * (Real.pi * V) / (7776 * Real.pi) := div_le_div_of_nonneg_right u1 (by positivity)
      _ = V / 72 := by field_simp; ring
      _ ≤ _ := div_le_div_of_nonneg_left v0 (by positivity) (by linarith [Real.pi_le_four])

/-- **The increments of the chord functionals and of the area dominate each other**, uniformly in the exponent. -/
theorem dominates_area (hk : 0 < k) (hkκ : k ≤ κ) (hκ1 : κ < 1) (q : Icc (1 : ℝ) 3) :
    Dominates κ (k ^ 5 / 15552) (logChord (ExpLaw.single q).law) areaFun ∧
    Dominates κ (k ^ 4 / 3888) areaFun (logChord (ExpLaw.single q).law) := by
  have dil : ∀ (q : Icc (1 : ℝ) 3) {K : Set Plane}, IsBody K → ∀ s,
      logChord (ExpLaw.single q).law (Real.exp s • K) = logChord (ExpLaw.single q).law K + s := fun q K hK s =>
    logChord_exp_smul (ExpLaw.single q).mem hK s
  have main : ∀ {K L : Set Plane}, IsBody K → IsBody L → StrictRound κ K → K ⊆ L → L ⊆ Real.exp 1 • K →
      k ^ 5 / 15552 * (areaFun L - areaFun K) ≤ logChord (ExpLaw.single q).law L - logChord (ExpLaw.single q).law K ∧
      k ^ 4 / 3888 * (logChord (ExpLaw.single q).law L - logChord (ExpLaw.single q).law K) ≤ areaFun L - areaFun K := by
    intro K L hK hL hr h h'
    obtain ⟨θ, -, hθ, -, -⟩ := exists_extreme hK.continuous_supp
    set s := -logSupp K θ with hs
    have es : Real.exp s * supp K θ = 1 := by
      rw [hs, Real.exp_neg, hK.exp_logSupp, inv_mul_cancel₀ (hK.supp_pos θ).ne']
    have hK' := hK.exp_smul s
    have hL' := hL.exp_smul s
    have hsupp : ∀ φ, supp (Real.exp s • K) φ = Real.exp s * supp K φ := fun φ => by
      refine le_antisymm (supp_le_of_subset hK' hK subset_rfl φ) ?_
      have := supp_le_of_subset hK hK' (s := -s)
        (by rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]) φ
      rwa [Real.exp_neg, le_inv_mul_iff₀ (Real.exp_pos s)] at this
    have r1 : Metric.closedBall 0 k ⊆ Real.exp s • K := closedBall_subset hK' fun φ => by
      rw [hsupp]
      have := mul_le_mul_of_nonneg_left (hr θ φ).le (Real.exp_pos s).le
      nlinarith
    have r2 : Real.exp s • K ⊆ Metric.closedBall 0 1 := subset_closedBall hK' fun φ => by
      rw [hsupp, ← es]; exact mul_le_mul_of_nonneg_left (hθ φ) (Real.exp_pos s).le
    have r3 : ∀ x ∈ Real.exp s • L, ‖x‖ ≤ 3 := by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨w, hw, rfl⟩ := h' hy
      have h1 := mem_closedBall_zero_iff.1 (r2 (smul_mem_smul_set hw))
      dsimp only
      rw [smul_comm, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      nlinarith [Real.exp_one_lt_three, Real.exp_pos 1, norm_nonneg (Real.exp s • w)]
    have := chord_area_increment hK' hL' hk (hkκ.trans hκ1.le) r1 (smul_set_mono h) r3 q
    simpa only [areaFun, dil _ hK, dil _ hL, add_sub_add_right_eq_sub] using this
  exact ⟨fun hK hL hr h h' => (main hK hL hr h h').1, fun hK hL hr h h' => (main hK hL hr h h').2⟩

end InverseConstants
