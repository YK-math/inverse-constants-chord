/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module


public import InverseConstants.Octagon
public import InverseConstants.OneExponentUpper

@[expose] public section

/-!
# The critical ratio: the square root cannot be improved

For a law concentrated at the two end exponents and the critical ratio `1 / √2`, the two octagons `cutBox (2 - 8 * t) t` and
`cutBox (2 - 8 * t) (-t)` have distance at least `2 * t`, while the observations differ by at most `18 * t²` in total variation
and in the dual norm, and the deficit of the area is at most `9 * t³`.
-/

open Set Filter Topology MeasureTheory

namespace InverseConstants

variable {m t : ℝ} {V : Dir → ℝ}

/-- The observation of the area. -/
noncomputable abbrev areaCone (K : Set Plane) : Measure Dir := (ExpLaw.single expOne).cone K

/-- The function `cos (2 * θ)`. -/
noncomputable def axisFun (θ : Dir) : ℝ := proj θ !₂[1, 0] ^ 2 - proj θ !₂[0, 1] ^ 2

lemma continuous_axisFun : Continuous axisFun := ((continuous_proj_left _).pow 2).sub ((continuous_proj_left _).pow 2)

lemma axisFun_coe (θ : ℝ) : axisFun (θ : Dir) = Real.cos θ ^ 2 - Real.sin θ ^ 2 := by
  simp [axisFun, proj_coe]

lemma axisFun_octNormals (i : Fin 4) : axisFun (octNormals i) = (![1, -1, 0, 0] : Fin 4 → ℝ) i := by
  fin_cases i
  · exact (axisFun_coe 0).trans (by simp)
  · exact (axisFun_coe (Real.pi / 2)).trans (by simp)
  · exact (axisFun_coe (Real.pi / 4)).trans (by simp)
  · exact (axisFun_coe (-(Real.pi / 4))).trans (by simp)

/-- The variation of the area of an octagon. -/
lemma hasDerivAt_area_cutBox (hV : Continuous V) :
    HasDerivAt (fun s : ℝ => areaFun (oct (t + s * V ((0 : ℝ) : Dir)) (-t + s * V ((Real.pi / 2 : ℝ) : Dir))
      (Real.log (m / √2) + s * V ((Real.pi / 4 : ℝ) : Dir)) (Real.log (m / √2) + s * V ((-(Real.pi / 4) : ℝ) : Dir))))
      (∫ φ, V φ ∂areaCone (cutBox m t)) 0 := by
  have hK := isBody_cutBox m t
  rw [areaCone, ExpLaw.cone_eq _ hK]
  have h := hasDerivAt_logChord (u := octNormals) (c := ![t, -t, Real.log (m / √2), Real.log (m / √2)]) (V := V)
    (ExpLaw.single expOne).mem continuous_of_discreteTopology continuous_of_discreteTopology hV hK
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  have : (fun i => (![t, -t, Real.log (m / √2), Real.log (m / √2)] : Fin 4 → ℝ) i + s * V (octNormals i)) =
      ![t + s * V ((0 : ℝ) : Dir), -t + s * V ((Real.pi / 2 : ℝ) : Dir),
        Real.log (m / √2) + s * V ((Real.pi / 4 : ℝ) : Dir), Real.log (m / √2) + s * V ((-(Real.pi / 4) : ℝ) : Dir)] := by
    funext i; fin_cases i <;> rfl
  simp only [this, oct]

/-- The exchange of the coordinates carries the observation of one octagon to the one of the other. -/
lemma integral_cutBox_neg (hV : Continuous V) : ∫ φ, V φ ∂areaCone (cutBox m t) =
    ∫ φ, V φ ∂areaCone (cutBox m (-t)) -
      (V ((0 : ℝ) : Dir) - V ((Real.pi / 2 : ℝ) : Dir)) * ∫ φ, axisFun φ ∂areaCone (cutBox m (-t)) := by
  set a := V ((0 : ℝ) : Dir)
  set b := V ((Real.pi / 2 : ℝ) : Dir)
  have hL := isBody_cutBox m (-t)
  have := isProbabilityMeasure_cone (ExpLaw.single expOne) hL
  have cW : Continuous fun φ => V φ - (a - b) * axisFun φ := hV.sub (continuous_axisFun.const_mul _)
  have ii : ∀ {f : Dir → ℝ}, Continuous f → Integrable f (areaCone (cutBox m (-t))) := fun hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← integral_const_mul, ← integral_sub (ii hV) (ii (continuous_axisFun.const_mul _))]
  refine (hasDerivAt_area_cutBox (m := m) (t := t) hV).unique ?_
  refine (hasDerivAt_area_cutBox (m := m) (t := -t) cW).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  have e0 : axisFun ((0 : ℝ) : Dir) = 1 := axisFun_octNormals 0
  have e1 : axisFun ((Real.pi / 2 : ℝ) : Dir) = -1 := axisFun_octNormals 1
  have e2 : axisFun ((Real.pi / 4 : ℝ) : Dir) = 0 := axisFun_octNormals 2
  have e3 : axisFun ((-(Real.pi / 4) : ℝ) : Dir) = 0 := axisFun_octNormals 3
  simp only [e0, e1, e2, e3]
  rw [show V ((0 : ℝ) : Dir) - (a - b) * 1 = b by ring, show V ((Real.pi / 2 : ℝ) : Dir) - (a - b) * -1 = a by ring, neg_neg,
    mul_zero, sub_zero, sub_zero, areaFun_eq (isBody_oct _ _ _ _), areaFun_eq (isBody_oct _ _ _ _), volume_oct_swap]

lemma integral_axisFun (hm : 0 < m) (h1 : Real.exp t < m) (h2 : Real.exp (-t) < m) (h3 : m ≤ 2) :
    ∫ φ, axisFun φ ∂areaCone (cutBox m t) = -(2 * (Real.exp t + Real.exp (-t) - m) * (Real.exp t - Real.exp (-t))) /
      (4 - 2 * (Real.exp t + Real.exp (-t) - m) ^ 2) := by
  have hV := (isBody_cutBox m t).area_pos
  rw [volume_cutBox hm h1.le h2.le h3] at hV
  refine (hasDerivAt_area_cutBox (m := m) (t := t) continuous_axisFun).unique ?_
  have e0 : axisFun ((0 : ℝ) : Dir) = 1 := axisFun_octNormals 0
  have e1 : axisFun ((Real.pi / 2 : ℝ) : Dir) = -1 := axisFun_octNormals 1
  have e2 : axisFun ((Real.pi / 4 : ℝ) : Dir) = 0 := axisFun_octNormals 2
  have e3 : axisFun ((-(Real.pi / 4) : ℝ) : Dir) = 0 := axisFun_octNormals 3
  have d1 : HasDerivAt (fun s : ℝ => Real.exp (t + s)) (Real.exp t) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add t).exp
  have d2 : HasDerivAt (fun s : ℝ => Real.exp (-(t + s))) (-Real.exp (-t)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add t).neg.exp
  have d3 := (((d1.add d2).sub_const m).pow 2).const_mul 2 |>.const_sub 4 |>.const_mul Real.pi
  have d4 := (d3.log (by simpa using hV.ne')).div_const 2
  have n1 : ∀ᶠ s in 𝓝 (0 : ℝ), Real.exp (t + s) < m :=
    d1.continuousAt.eventually_lt continuousAt_const (by simpa using h1)
  have n2 : ∀ᶠ s in 𝓝 (0 : ℝ), Real.exp (-(t + s)) < m :=
    d2.continuousAt.eventually_lt continuousAt_const (by simpa using h2)
  refine HasDerivAt.congr_of_eventuallyEq (f := fun s : ℝ =>
    Real.log (Real.pi * (4 - 2 * (Real.exp (t + s) + Real.exp (-(t + s)) - m) ^ 2)) / 2) ?_ ?_
  · refine d4.congr_deriv ?_
    simp only [Pi.add_apply, Pi.pow_apply, add_zero]
    have := Real.pi_pos.ne'
    have := hV.ne'
    field_simp
    ring
  · filter_upwards [n1, n2] with s hs1 hs2
    rw [e0, e1, e2, e3, mul_one, mul_zero, add_zero, show -t + s * -1 = -(t + s) by ring, areaFun_eq (isBody_oct _ _ _ _)]
    change Real.log (Real.pi * (volume (cutBox m (t + s))).toReal) / 2 = _
    rw [volume_cutBox hm hs1.le hs2.le h3]

/-! ### The pair -/

/-- The amount of mass carried from one axis to the other. -/
noncomputable def shiftMass (t : ℝ) : ℝ := 2 * (Real.exp t + Real.exp (-t) - (2 - 8 * t)) * (Real.exp t - Real.exp (-t)) /
  (4 - 2 * (Real.exp t + Real.exp (-t) - (2 - 8 * t)) ^ 2)

lemma exp_pair_bounds (ht : 0 < t) (ht1 : t ≤ 1 / 100) :
    1 + t ≤ Real.exp t ∧ Real.exp t ≤ 1 + t + t ^ 2 ∧ 1 - t ≤ Real.exp (-t) ∧ Real.exp (-t) ≤ 1 - t + t ^ 2 := by
  have h1 := abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := t) (by rw [abs_of_pos ht]; linarith))
  have h2 := abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := -t) (by rw [abs_neg, abs_of_pos ht]; linarith))
  refine ⟨by linarith [Real.add_one_le_exp t], by linarith [h1.2], by linarith [Real.add_one_le_exp (-t)], by nlinarith [h2.2]⟩

lemma shiftMass_bounds (ht : 0 < t) (ht1 : t ≤ 1 / 100) : 0 ≤ shiftMass t ∧ shiftMass t ≤ 9 * t ^ 2 := by
  obtain ⟨a1, a2, b1, b2⟩ := exp_pair_bounds ht ht1
  have t2 : t ^ 2 ≤ t / 100 := by nlinarith
  have w0 : 0 ≤ Real.exp t + Real.exp (-t) - (2 - 8 * t) := by linarith
  have w1 : Real.exp t + Real.exp (-t) - (2 - 8 * t) ≤ 802 / 100 * t := by linarith
  have d0 : 0 ≤ Real.exp t - Real.exp (-t) := by linarith
  have d1 : Real.exp t - Real.exp (-t) ≤ 201 / 100 * t := by linarith
  set w := Real.exp t + Real.exp (-t) - (2 - 8 * t)
  set d := Real.exp t - Real.exp (-t)
  have w2 : w ^ 2 ≤ 1 / 100 := by nlinarith
  have p : w * d ≤ 802 / 100 * t * (201 / 100 * t) := mul_le_mul w1 d1 d0 (by positivity)
  constructor
  · exact div_nonneg (by positivity) (by linarith)
  · rw [shiftMass, div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg t]

lemma integral_sub_cutBox (ht : 0 < t) (ht1 : t ≤ 1 / 100) (hV : Continuous V) :
    ∫ φ, V φ ∂areaCone (cutBox (2 - 8 * t) t) - ∫ φ, V φ ∂areaCone (cutBox (2 - 8 * t) (-t)) =
      (V ((Real.pi / 2 : ℝ) : Dir) - V ((0 : ℝ) : Dir)) * shiftMass t := by
  obtain ⟨a1, a2, b1, b2⟩ := exp_pair_bounds ht ht1
  have t2 : t ^ 2 ≤ t / 100 := by nlinarith
  rw [integral_cutBox_neg hV, integral_axisFun (by linarith) (by linarith) (by rw [neg_neg]; linarith) (by linarith), neg_neg, shiftMass,
    add_comm (Real.exp (-t)), show Real.exp (-t) - Real.exp t = -(Real.exp t - Real.exp (-t)) by ring]
  ring

lemma supp_cutBox_zero (hm : 0 < m) (h : Real.exp t ≤ m) : supp (cutBox m t) ((0 : ℝ) : Dir) = Real.exp t := by
  have hK := isBody_cutBox m t
  refine le_antisymm (hK.supp_le fun x hx => ?_) ?_
  · rw [proj_coe]; simpa using ((mem_cutBox hm).1 hx).1
  · have hx : (!₂[Real.exp t, 0] : Plane) ∈ cutBox m t := (mem_cutBox hm).2 (by simp [h, (Real.exp_pos _).le])
    refine le_trans ?_ (hK.proj_le_supp hx _)
    rw [proj_coe]; simp

lemma supp_cutBox_half (hm : 0 < m) (h : Real.exp (-t) ≤ m) :
    supp (cutBox m t) ((Real.pi / 2 : ℝ) : Dir) = Real.exp (-t) := by
  have hK := isBody_cutBox m t
  refine le_antisymm (hK.supp_le fun x hx => ?_) ?_
  · rw [proj_coe]; simpa using ((mem_cutBox hm).1 hx).2.1
  · have hx : (!₂[0, Real.exp (-t)] : Plane) ∈ cutBox m t := (mem_cutBox hm).2 (by simp [h, (Real.exp_pos _).le])
    refine le_trans ?_ (hK.proj_le_supp hx _)
    rw [proj_coe]; simp

lemma round_cutBox (ht : 0 < t) (ht1 : t ≤ 1 / 100) {s : ℝ} (hs : s = t ∨ s = -t) : Round (1 / √2) (cutBox (2 - 8 * t) s) := fun θ φ => by
  obtain ⟨a1, a2, b1, b2⟩ := exp_pair_bounds ht ht1
  have t2 : t ^ 2 ≤ t / 100 := by nlinarith
  have hm : 0 < 2 - 8 * t := by linarith
  have hK := isBody_cutBox (2 - 8 * t) s
  have r0 : 0 < √2 := by positivity
  have r2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs1 : Real.exp s ≤ Real.exp t ∧ Real.exp (-s) ≤ Real.exp t ∧ Real.exp (-t) ≤ Real.exp s ∧ Real.exp (-t) ≤ Real.exp (-s) := by
    rcases hs with rfl | rfl
    · refine ⟨le_rfl, ?_, ?_, le_rfl⟩ <;> linarith
    · rw [neg_neg]; refine ⟨?_, le_rfl, le_rfl, ?_⟩ <;> linarith
  have h1 : supp (cutBox (2 - 8 * t) s) θ ≤ √2 * Real.exp (-t) := by
    refine hK.supp_le fun x hx => (proj_le_norm θ x).trans ?_
    obtain ⟨c0, c1, c2, c3⟩ := (mem_cutBox hm).1 hx
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [norm_sq_coord, mul_pow, r2, ← sq_abs (x 0), ← sq_abs (x 1)]
    have p0 := abs_nonneg (x 0)
    have q0 := abs_nonneg (x 1)
    have p1 := c0.trans hs1.1
    have q1 := c1.trans hs1.2.1
    have pq : |x 0| + |x 1| ≤ 2 - 8 * t := by
      rw [abs_le] at c2 c3
      rcases abs_cases (x 0) with h | h <;> rcases abs_cases (x 1) with h' | h' <;> rw [h.1, h'.1] <;> linarith
    set p := |x 0|
    set q := |x 1|
    set A := Real.exp t
    have g1 : p ^ 2 + q ^ 2 ≤ A ^ 2 + (p + q - A) ^ 2 := by
      linear_combination 2 * mul_nonneg (sub_nonneg.2 p1) (sub_nonneg.2 q1)
    have g2 : p ^ 2 + q ^ 2 ≤ A ^ 2 + (1 - 9 * t) ^ 2 := by
      rcases le_total (p + q) A with h | h
      · have g5 := pow_le_pow_left₀ (add_nonneg p0 q0) h 2
        have g6 := mul_nonneg p0 q0
        have g7 := sq_nonneg (1 - 9 * t)
        linarith [add_sq p q]
      · have := pow_le_pow_left₀ (sub_nonneg.2 h) (by linarith : p + q - A ≤ 1 - 9 * t) 2
        linarith
    have g3 : A ^ 2 ≤ (1 + 101 / 100 * t) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have g4 : (1 - t) ^ 2 ≤ Real.exp (-t) ^ 2 := pow_le_pow_left₀ (by linarith) b1 2
    linarith [show (1 + 101 / 100 * t) ^ 2 + (1 - 9 * t) ^ 2 ≤ 2 * (1 - t) ^ 2 by nlinarith]
  have h2 : Metric.closedBall (0 : Plane) (Real.exp (-t)) ⊆ cutBox (2 - 8 * t) s := fun x hx => by
    rw [mem_closedBall_zero_iff] at hx
    have n := norm_sq_coord x
    have hx2 := pow_le_pow_left₀ (norm_nonneg x) hx 2
    have b3 : Real.exp (-t) ≤ 1 := by linarith
    have b4 : 0 < Real.exp (-t) := Real.exp_pos _
    have k1 : |x 0| ≤ Real.exp (-t) := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (x 1)]) b4.le
    have k2 : |x 1| ≤ Real.exp (-t) := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (x 0)]) b4.le
    have b5 : Real.exp (-t) ^ 2 ≤ 1 := pow_le_one₀ b4.le b3
    refine (mem_cutBox hm).2 ⟨k1.trans hs1.2.2.1, k2.trans hs1.2.2.2, ?_, ?_⟩
    · exact abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (x 0 - x 1)]) hm.le
    · exact abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (x 0 + x 1)]) hm.le
  calc 1 / √2 * supp (cutBox (2 - 8 * t) s) θ ≤ 1 / √2 * (√2 * Real.exp (-t)) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = Real.exp (-t) := by field_simp
    _ ≤ _ := hK.le_supp (Real.exp_pos _).le h2 φ

lemma logSupp_cutBox (ht : 0 < t) (ht1 : t ≤ 1 / 100) :
    logSupp (cutBox (2 - 8 * t) t) ((0 : ℝ) : Dir) = t ∧ logSupp (cutBox (2 - 8 * t) t) ((Real.pi / 2 : ℝ) : Dir) = -t ∧
      logSupp (cutBox (2 - 8 * t) (-t)) ((0 : ℝ) : Dir) = -t ∧ logSupp (cutBox (2 - 8 * t) (-t)) ((Real.pi / 2 : ℝ) : Dir) = t := by
  obtain ⟨a1, a2, b1, b2⟩ := exp_pair_bounds ht ht1
  have t2 : t ^ 2 ≤ t / 100 := by nlinarith
  have hm : 0 < 2 - 8 * t := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [logSupp]
  · rw [supp_cutBox_zero hm (by linarith), Real.log_exp]
  · rw [supp_cutBox_half hm (by linarith), Real.log_exp]
  · rw [supp_cutBox_zero hm (by linarith), Real.log_exp]
  · rw [supp_cutBox_half hm (by rw [neg_neg]; linarith), Real.log_exp, neg_neg]

theorem le_logDist_cutBox (ht : 0 < t) (ht1 : t ≤ 1 / 100) : 2 * t ≤ logDist (cutBox (2 - 8 * t) t) (cutBox (2 - 8 * t) (-t)) := by
  obtain ⟨e1, e2, e3, e4⟩ := logSupp_cutBox ht ht1
  have h := le_halfOsc_dir ((isBody_cutBox (2 - 8 * t) (-t)).continuous_logSupp.sub (isBody_cutBox (2 - 8 * t) t).continuous_logSupp)
    ((Real.pi / 2 : ℝ) : Dir) ((0 : ℝ) : Dir)
  simp only [Pi.sub_apply, e1, e2, e3, e4] at h
  exact le_trans (le_of_eq (by ring)) h

theorem admissible_cutBox (ht : 0 < t) (ht1 : t ≤ 1 / 100) :
    Admissible (1 / √2) (cutBox (2 - 8 * t) t) (cutBox (2 - 8 * t) (-t)) :=
  ⟨isBody_cutBox _ _, isBody_cutBox _ _, round_cutBox ht ht1 (.inl rfl), round_cutBox ht ht1 (.inr rfl),
    (by positivity : 0 < 2 * t).trans_le (le_logDist_cutBox ht ht1)⟩

/-- The observations of the two octagons differ by a multiple of `t²` in total variation. -/
theorem tvDist_cutBox_le (P : ExpLaw) (h : endDefect P = 0) (ht : 0 < t) (ht1 : t ≤ 1 / 100) :
    tvDist (P.cone (cutBox (2 - 8 * t) t)) (P.cone (cutBox (2 - 8 * t) (-t))) ≤ 18 * t ^ 2 := by
  have h' := (endDefect_eq_zero_iff P).1 h
  have hK := isBody_cutBox (2 - 8 * t) t
  have hL := isBody_cutBox (2 - 8 * t) (-t)
  obtain ⟨n0, n1⟩ := shiftMass_bounds ht ht1
  set n := shiftMass t with hn
  set a : Dir := ((0 : ℝ) : Dir) with ha
  set b : Dir := ((Real.pi / 2 : ℝ) : Dir) with hb
  have eK := cone_eq_area P h' hK
  have eL := cone_eq_area P h' hL
  set μ := P.cone (cutBox (2 - 8 * t) t)
  set η := P.cone (cutBox (2 - 8 * t) (-t))
  have fin : ∀ c : Dir, IsFiniteMeasure (ENNReal.ofReal n • Measure.dirac c) := fun c =>
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  have fa := fin a
  have fb := fin b
  have key : μ + ENNReal.ofReal n • Measure.dirac a = η + ENNReal.ofReal n • Measure.dirac b := by
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
    have ii : ∀ (ν : Measure Dir) [IsFiniteMeasure ν], Integrable f ν := fun ν _ => f.integrable ν
    rw [integral_add_measure (ii _) ((ii _).smul_measure ENNReal.ofReal_ne_top),
      integral_add_measure (ii _) ((ii _).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, ENNReal.toReal_ofReal n0, smul_eq_mul, smul_eq_mul, eK, eL]
    linear_combination integral_sub_cutBox ht ht1 f.continuous
  have val : ∀ S : Set Dir, MeasurableSet S → |μ.real S - η.real S| ≤ n := fun S hS => by
    have e : (μ + ENNReal.ofReal n • Measure.dirac a).real S = (η + ENNReal.ofReal n • Measure.dirac b).real S := by rw [key]
    rw [measureReal_add_apply, measureReal_add_apply, measureReal_ennreal_smul_apply, measureReal_ennreal_smul_apply,
      ENNReal.toReal_ofReal n0] at e
    have u1 : (Measure.dirac a).real S ∈ Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
    have u2 : (Measure.dirac b).real S ∈ Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
    have e' : μ.real S - η.real S = n * ((Measure.dirac b).real S - (Measure.dirac a).real S) := by linear_combination e
    rw [e', abs_mul, abs_of_nonneg n0]
    exact mul_le_of_le_one_right n0 (abs_le.2 ⟨by linarith [u1.2, u2.1], by linarith [u1.1, u2.2]⟩)
  obtain ⟨S, hS, e⟩ := exists_tvDist_eq μ η
  rw [e]
  linarith [(abs_le.1 (val S hS)).1, (abs_le.1 (val _ hS.compl)).2]

/-- The observations of the two octagons differ by a multiple of `t²` in the dual norm. -/
theorem dualNorm_cutBox_le (P : ExpLaw) (h : endDefect P = 0) (ht : 0 < t) (ht1 : t ≤ 1 / 100) :
    dualNorm (P.cone (cutBox (2 - 8 * t) t)) (P.cone (cutBox (2 - 8 * t) (-t))) ≤ 18 * t ^ 2 := by
  have h' := (endDefect_eq_zero_iff P).1 h
  obtain ⟨n0, n1⟩ := shiftMass_bounds ht ht1
  refine csSup_le ⟨0, fun _ => 0, dirLip_const 0, by rw [slopeSq_const]; exact zero_le_one, by simp⟩ ?_
  rintro r ⟨u, hu, hs, rfl⟩
  rw [cone_eq_area P h' (isBody_cutBox _ _), cone_eq_area P h' (isBody_cutBox _ _), integral_sub_cutBox ht ht1 hu.continuous]
  have h1 := hu.sq_sub_le ((Real.pi / 2 : ℝ) : Dir) ((0 : ℝ) : Dir)
  have h2 : u ((Real.pi / 2 : ℝ) : Dir) - u ((0 : ℝ) : Dir) ≤ 2 := by
    refine abs_le_of_sq_le_sq' (h1.trans ?_) two_pos.le |>.2
    nlinarith [Real.pi_pos, Real.pi_lt_four, mul_le_mul_of_nonneg_left hs Real.pi_pos.le]
  nlinarith [mul_le_mul_of_nonneg_right h2 n0]

/-- The deficit of the area of the two octagons is at most a multiple of `t³`. -/
theorem deficit_cutBox_le (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (ht : 0 < t) (ht1 : t ≤ 1 / 100) :
    deficit areaFun (cutBox (2 - 8 * t) t) (cutBox (2 - 8 * t) (-t)) ≤ 9 * t ^ 3 := by
  have hK := isBody_cutBox (2 - 8 * t) t
  have hL := isBody_cutBox (2 - 8 * t) (-t)
  obtain ⟨n0, n1⟩ := shiftMass_bounds ht ht1
  obtain ⟨e1, e2, e3, e4⟩ := logSupp_cutBox ht ht1
  have h : 4 * deficit areaFun (cutBox (2 - 8 * t) t) (cutBox (2 - 8 * t) (-t)) ≤ _ :=
    (logFunctional_logChord (ExpLaw.single expOne) hBM).four_deficit_le hK hL
  have e := integral_sub_cutBox ht ht1 (dirLip_sub hK hL).continuous
  simp only [e1, e2, e3, e4] at e
  change _ ≤ ∫ θ, _ ∂areaCone _ - ∫ θ, _ ∂areaCone _ at h
  rw [e] at h
  nlinarith [mul_le_mul_of_nonneg_left n1 ht.le]

/-- **The square root at the critical ratio is optimal.** For a law at the two end exponents no inverse estimate at the ratio
`1 / √2` holds with a power of the total variation, or of the dual norm, larger than `1 / 2`. -/
theorem exists_critical_pair (P : ExpLaw) (h : endDefect P = 0) {α : ℝ} (hα : 1 / 2 < α) (C : ℝ) :
    ∃ K L : Set Plane, Admissible (1 / √2) K L ∧ logDist K L ≤ shapeDist K L ∧
      C * tvDist (P.cone K) (P.cone L) ^ α < logDist K L ∧ C * dualNorm (P.cone K) (P.cone L) ^ α < logDist K L := by
  have lim : Tendsto (fun t : ℝ => |C| * 18 ^ α * t ^ (2 * α - 1)) (𝓝[>] 0) (𝓝 0) := by
    have := ((Real.continuousAt_rpow_const 0 (2 * α - 1) (.inr (by linarith))).tendsto.const_mul (|C| * 18 ^ α))
    rw [Real.zero_rpow (by linarith), mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨t, h1, h2, h3⟩ := ((lim.eventually (gt_mem_nhds two_pos)).and
    (Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 100))).exists
  have hK := isBody_cutBox (2 - 8 * t) t
  have hL := isBody_cutBox (2 - 8 * t) (-t)
  have := isProbabilityMeasure_cone P hK
  have := isProbabilityMeasure_cone P hL
  have fin : ∀ y : ℝ, 0 ≤ y → y ≤ 18 * t ^ 2 → C * y ^ α < logDist (cutBox (2 - 8 * t) t) (cutBox (2 - 8 * t) (-t)) := fun y y0 y1 => by
    refine lt_of_lt_of_le ?_ (le_logDist_cutBox h2 h3)
    have a1 : y ^ α ≤ 18 ^ α * t ^ (2 * α - 1) * t := by
      refine (Real.rpow_le_rpow y0 y1 (by linarith)).trans (le_of_eq ?_)
      rw [Real.mul_rpow (by norm_num) (sq_nonneg t), mul_assoc, ← Real.rpow_add_one h2.ne', sub_add_cancel, ← Real.rpow_natCast,
        ← Real.rpow_mul h2.le]
      norm_num
    calc C * y ^ α ≤ |C| * y ^ α := mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg y0 _)
      _ ≤ |C| * (18 ^ α * t ^ (2 * α - 1) * t) := mul_le_mul_of_nonneg_left a1 (abs_nonneg C)
      _ = |C| * 18 ^ α * t ^ (2 * α - 1) * t := by ring
      _ < 2 * t := mul_lt_mul_of_pos_right h1 h2
  exact ⟨_, _, admissible_cutBox h2 h3, logDist_le_shapeDist hK hL, fin _ ENNReal.toReal_nonneg (tvDist_cutBox_le P h h2 h3),
    fin _ (dualNorm_nonneg _ _) (dualNorm_cutBox_le P h h2 h3)⟩

end InverseConstants
