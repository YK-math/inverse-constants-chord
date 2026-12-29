module

public import InverseConstants.AreaDegree
public import InverseConstants.NearDiskLimit

@[expose] public section

/-!
# The degree of the best constant for the area

The hexagons `|x| + ρ |y| ≤ 1`, `|y| ≤ 1` are close to the square `|x| ≤ 1`, `|y| ≤ 1`. Their second variation in the
direction `(1, 1, -1)` is `4 ρ / (2 - ρ)²`. This is the matching upper bound for `bestConst_area_ge`: for the area the best
constant vanishes exactly up to the ratio `1 / √2` and grows linearly from there.
-/

open Set Filter Topology MeasureTheory Matrix

namespace InverseConstants

/-- The angles of the normals of the hexagon. -/
noncomputable def hexAng (ρ : ℝ) : Fin 3 → ℝ := ![Real.arctan ρ, -Real.arctan ρ, Real.pi / 2]

/-- The normals of the hexagon. -/
noncomputable def hexDir (ρ : ℝ) (i : Fin 3) : Dir := (hexAng ρ i : Dir)

/-- The logarithmic support numbers of the hexagon. -/
noncomputable def hexNum (ρ : ℝ) : Fin 3 → ℝ :=
  ![Real.log (Real.cos (Real.arctan ρ)), Real.log (Real.cos (Real.arctan ρ)), 0]

lemma sin_arctan_eq (ρ : ℝ) : Real.sin (Real.arctan ρ) = ρ * Real.cos (Real.arctan ρ) := by
  rw [Real.sin_arctan, Real.cos_arctan]; ring

lemma cos_arctan_sq_mul (ρ : ℝ) : Real.cos (Real.arctan ρ) ^ 2 * (1 + ρ ^ 2) = 1 := by
  rw [Real.cos_sq_arctan]; field_simp

lemma proj_hex (ρ : ℝ) (x : Plane) :
    proj (hexDir ρ 0) x = Real.cos (Real.arctan ρ) * |x 0 + ρ * x 1| ∧
      proj (hexDir ρ 1) x = Real.cos (Real.arctan ρ) * |x 0 - ρ * x 1| ∧ proj (hexDir ρ 2) x = |x 1| := by
  have hk := Real.cos_arctan_pos ρ
  refine ⟨?_, ?_, ?_⟩
  · change proj ((Real.arctan ρ : ℝ) : Dir) x = _
    rw [proj_coe, sin_arctan_eq, ← abs_of_pos hk, ← abs_mul, abs_of_pos hk]; congr 1; ring
  · change proj ((-Real.arctan ρ : ℝ) : Dir) x = _
    rw [proj_coe, Real.cos_neg, Real.sin_neg, sin_arctan_eq, ← abs_of_pos hk, ← abs_mul, abs_of_pos hk]; congr 1; ring
  · change proj ((Real.pi / 2 : ℝ) : Dir) x = _
    rw [proj_coe]; simp

lemma exp_hexNum (ρ : ℝ) : Real.exp (hexNum ρ 0) = Real.cos (Real.arctan ρ) ∧
    Real.exp (hexNum ρ 1) = Real.cos (Real.arctan ρ) ∧ Real.exp (hexNum ρ 2) = 1 := by
  have hk := Real.cos_arctan_pos ρ
  refine ⟨Real.exp_log hk, Real.exp_log hk, Real.exp_zero⟩

lemma mem_hex {ρ : ℝ} {x : Plane} :
    x ∈ wulff (hexDir ρ) (hexNum ρ) ↔ |x 0 + ρ * x 1| ≤ 1 ∧ |x 0 - ρ * x 1| ≤ 1 ∧ |x 1| ≤ 1 := by
  have hk := Real.cos_arctan_pos ρ
  obtain ⟨p0, p1, p2⟩ := proj_hex ρ x
  obtain ⟨e0, e1, e2⟩ := exp_hexNum ρ
  change (∀ i, _) ↔ _
  have hall : (∀ i, proj (hexDir ρ i) x ≤ Real.exp (hexNum ρ i)) ↔ proj (hexDir ρ 0) x ≤ Real.exp (hexNum ρ 0) ∧
      proj (hexDir ρ 1) x ≤ Real.exp (hexNum ρ 1) ∧ proj (hexDir ρ 2) x ≤ Real.exp (hexNum ρ 2) :=
    ⟨fun h => ⟨h 0, h 1, h 2⟩, fun h i => by fin_cases i; exacts [h.1, h.2.1, h.2.2]⟩
  rw [hall, p0, p1, p2, e0, e1, e2, mul_le_iff_le_one_right hk, mul_le_iff_le_one_right hk]

lemma norm_sq_le_of_mem_hex {ρ : ℝ} (h1 : ρ ≤ 1 / 2) {x : Plane} (hx : x ∈ wulff (hexDir ρ) (hexNum ρ)) :
    ‖x‖ ^ 2 ≤ 1 + (1 - ρ) ^ 2 := by
  obtain ⟨h2, h3, h4⟩ := mem_hex.1 hx
  rw [norm_sq_plane]
  set a := x 0
  set b := x 1
  have h5 : |a| + ρ * |b| ≤ 1 := by
    rw [abs_le] at h2 h3
    rcases abs_cases a with ⟨e, -⟩ | ⟨e, -⟩ <;> rcases abs_cases b with ⟨f, -⟩ | ⟨f, -⟩ <;> rw [e, f] <;> linarith
  rw [← sq_abs a, ← sq_abs b]
  have ha := abs_nonneg a
  have hb := abs_nonneg b
  have h6 : |a| ^ 2 ≤ (1 - ρ * |b|) ^ 2 := by gcongr; linarith
  have h7 : 0 ≤ (1 - |b|) * (1 + |b| - 2 * ρ + ρ ^ 2 * (1 + |b|)) := by
    refine mul_nonneg (by linarith) ?_
    have : 0 ≤ ρ ^ 2 * (1 + |b|) := by positivity
    linarith
  nlinarith

lemma isPolygon_hex {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1 / 2) : IsPolygon (hexDir ρ) (hexNum ρ) where
  bounded := by
    refine Metric.isBounded_closedBall.subset fun x hx => (?_ : x ∈ Metric.closedBall 0 2)
    have := norm_sq_le_of_mem_hex h1 hx
    rw [mem_closedBall_zero_iff]
    nlinarith [norm_nonneg x]
  edge := by
    have hk := Real.cos_arctan_pos ρ
    obtain ⟨e0, e1, e2⟩ := exp_hexNum ρ
    have key : ∀ a b : ℝ, |a + ρ * b| = |(!₂[a, b] : Plane) 0 + ρ * (!₂[a, b] : Plane) 1| := fun a b => by simp
    intro i
    fin_cases i
    · obtain ⟨p0, p1, p2⟩ := proj_hex ρ !₂[1, 1]
      refine ⟨!₂[1, 1], fun j hj => ?_, ?_⟩
      · fin_cases j
        · exact absurd rfl hj
        · change proj (hexDir ρ 1) _ ≤ Real.exp (hexNum ρ 1)
          rw [p1, e1, mul_le_iff_le_one_right hk, abs_le]; constructor <;> simp <;> linarith
        · change proj (hexDir ρ 2) _ ≤ Real.exp (hexNum ρ 2)
          rw [p2, e2]; simp
      · change Real.exp (hexNum ρ 0) < proj (hexDir ρ 0) _
        rw [p0, e0, lt_mul_iff_one_lt_right hk, lt_abs]; left; simp; linarith
    · obtain ⟨p0, p1, p2⟩ := proj_hex ρ !₂[1, -1]
      refine ⟨!₂[1, -1], fun j hj => ?_, ?_⟩
      · fin_cases j
        · change proj (hexDir ρ 0) _ ≤ Real.exp (hexNum ρ 0)
          rw [p0, e0, mul_le_iff_le_one_right hk, abs_le]; constructor <;> simp <;> linarith
        · exact absurd rfl hj
        · change proj (hexDir ρ 2) _ ≤ Real.exp (hexNum ρ 2)
          rw [p2, e2]; simp
      · change Real.exp (hexNum ρ 1) < proj (hexDir ρ 1) _
        rw [p1, e1, lt_mul_iff_one_lt_right hk, lt_abs]; left; simp; linarith
    · obtain ⟨p0, p1, p2⟩ := proj_hex ρ !₂[0, 2]
      refine ⟨!₂[0, 2], fun j hj => ?_, ?_⟩
      · fin_cases j
        · change proj (hexDir ρ 0) _ ≤ Real.exp (hexNum ρ 0)
          rw [p0, e0, mul_le_iff_le_one_right hk, abs_le]; constructor <;> simp <;> linarith
        · change proj (hexDir ρ 1) _ ≤ Real.exp (hexNum ρ 1)
          rw [p1, e1, mul_le_iff_le_one_right hk, abs_le]; constructor <;> simp <;> linarith
        · exact absurd rfl hj
      · change Real.exp (hexNum ρ 2) < proj (hexDir ρ 2) _
        rw [p2, e2]; simp

lemma le_supp_hex {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1 / 2) (φ : Dir) :
    Real.cos (Real.arctan ρ) ≤ supp (wulff (hexDir ρ) (hexNum ρ)) φ := by
  have hk := Real.cos_arctan_pos ρ
  obtain ⟨e0, e1, e2⟩ := exp_hexNum ρ
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective φ
  have hB := (isPolygon_hex h0 h1).isBody
  have hn := norm_smul_unitVec hk t
  have hm : Real.cos (Real.arctan ρ) • unitVec t ∈ wulff (hexDir ρ) (hexNum ρ) := fun i => by
    refine (proj_le_norm _ _).trans (hn.le.trans ?_)
    fin_cases i
    · exact e0.ge
    · exact e1.ge
    · exact (Real.cos_le_one _).trans e2.ge
  refine le_trans (le_of_eq ?_) (hB.proj_le_supp hm (t : Dir))
  rw [proj_coe]
  simp only [unitVec, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show Real.cos (Real.arctan ρ) * Real.cos t * Real.cos t + Real.cos (Real.arctan ρ) * Real.sin t * Real.sin t =
    Real.cos (Real.arctan ρ) * (Real.sin t ^ 2 + Real.cos t ^ 2) by ring, Real.sin_sq_add_cos_sq, mul_one, abs_of_pos hk]

lemma strictRound_hex {ρ κ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1 / 4) (hκ : 0 ≤ κ) (h : √2 * κ ≤ 1 + ρ / 4) :
    StrictRound κ (wulff (hexDir ρ) (hexNum ρ)) := fun θ φ => by
  have hk := Real.cos_arctan_pos ρ
  have hB := (isPolygon_hex h0 (by linarith)).isBody
  refine lt_of_lt_of_le ?_ (le_supp_hex h0 (by linarith) φ)
  have h2 : supp (wulff (hexDir ρ) (hexNum ρ)) θ ≤ √(1 + (1 - ρ) ^ 2) := hB.supp_le fun x hx =>
    (proj_le_norm _ _).trans (Real.le_sqrt_of_sq_le (norm_sq_le_of_mem_hex (by linarith) hx))
  refine (mul_le_mul_of_nonneg_left h2 hκ).trans_lt ?_
  refine lt_of_pow_lt_pow_left₀ 2 hk.le ?_
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  have h3 : 2 * κ ^ 2 ≤ (1 + ρ / 4) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h 2
    rwa [mul_pow, Real.sq_sqrt (by norm_num)] at this
  have h4 := cos_arctan_sq_mul ρ
  have h5 : (1 + ρ / 4) ^ 2 * (1 + (1 - ρ) ^ 2) * (1 + ρ ^ 2) < 2 := by
    nlinarith [mul_pos h0 h0, mul_pos (mul_pos h0 h0) h0, mul_nonneg h0.le (sub_nonneg.2 h1),
      mul_nonneg (mul_pos h0 h0).le (sub_nonneg.2 h1), mul_nonneg (mul_pos (mul_pos h0 h0) h0).le (sub_nonneg.2 h1),
      mul_nonneg (mul_pos (mul_pos h0 h0) (mul_pos h0 h0)).le (sub_nonneg.2 h1),
      mul_nonneg (mul_pos (mul_pos h0 h0) (mul_pos (mul_pos h0 h0) h0)).le (sub_nonneg.2 h1)]
  have h6 : 2 * κ ^ 2 * ((1 + (1 - ρ) ^ 2) * (1 + ρ ^ 2)) ≤ (1 + ρ / 4) ^ 2 * ((1 + (1 - ρ) ^ 2) * (1 + ρ ^ 2)) := by gcongr
  refine lt_of_mul_lt_mul_right (a := 1 + ρ ^ 2) ?_ (by positivity)
  rw [h4]; linarith

lemma halfOsc_hex : halfOsc (![1, 1, -1] : Fin 3 → ℝ) = 1 := by
  rw [halfOsc_eq_of (i := 0) (j := 2) (fun k => by fin_cases k <;> simp) (fun k => by fin_cases k <;> simp)]
  simp

/-- The second variation of the area on the hexagon. -/
lemma curv_hex (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1 / 2) :
    curv areaFun (hexDir ρ) (hexNum ρ) ![1, 1, -1] = 4 * ρ / (2 - ρ) ^ 2 := by
  have H := logFunctional_logChord (ExpLaw.single expOne) hBM
  have hP := isPolygon_hex h0 h1
  have hk := Real.cos_arctan_pos ρ
  have hp := Real.pi_pos
  obtain ⟨e0, e1, e2⟩ := exp_hexNum ρ
  have hα : ∀ k, (hexAng ρ k : Dir) = hexDir ρ k := fun _ => rfl
  set A := hess areaFun (hexDir ρ) (hexNum ρ) with hA
  set μ := weight areaFun (hexDir ρ) (hexNum ρ) with hμ
  have hE : 0 < chordInt 1 (wulff (hexDir ρ) (hexNum ρ)) := chordInt_one_pos hP
  set T := areaKer (hexAng ρ) (hexDir ρ) (hexNum ρ) with hT
  have sy : ∀ i j, T i j = T j i := areaKer_symm
  have dg : ∀ i, T i i = 0 := areaKer_self
  have ay : ∀ i j, A i j = A j i := fun i j => congrFun (congrFun (H.hess_symm hP) j) i
  -- the entries of the kernel
  have t02 : T 0 2 = chordInt 1 (wulff (hexDir ρ) (hexNum ρ)) / (2 * Real.pi) := by
    rw [hT, areaKer, e0, e2]
    change |Real.sin (Real.arctan ρ - Real.pi / 2)| * _ / _ = _
    rw [Real.sin_sub_pi_div_two, abs_neg, abs_of_pos hk]; field_simp
  have t12 : T 1 2 = T 0 2 := by
    rw [t02, hT, areaKer, e1, e2]
    change |Real.sin (-Real.arctan ρ - Real.pi / 2)| * _ / _ = _
    rw [Real.sin_sub_pi_div_two, Real.cos_neg, abs_neg, abs_of_pos hk]; field_simp
  have t01 : T 0 1 = 2 * ρ * T 0 2 := by
    rw [t02, hT, areaKer, e0, e1]
    change |Real.sin (Real.arctan ρ - -Real.arctan ρ)| * _ / _ = _
    rw [sub_neg_eq_add, ← two_mul, Real.sin_two_mul, sin_arctan_eq, abs_of_pos (by positivity)]; field_simp
  have hb : 0 < T 0 2 := by rw [t02]; positivity
  set b := T 0 2
  have s0 := sum_areaKer hP hα 0
  have s1 := sum_areaKer hP hα 1
  have s2 := sum_areaKer hP hα 2
  have r1 := areaKer_balance hBM hP hα (fun _ => 1) 2
  have r2 := areaKer_balance hBM hP hα (Pi.single 2 1) 2
  have o := congrFun (H.hess_one hP)
  have o2 := o 2
  rw [H.hess_one hP] at r1
  simp only [← hT, ← hμ, ← hA, Fin.sum_univ_three, dg, sy 1 0, sy 2 0, sy 2 1, t12, t01, mulVec, dotProduct, Pi.single_apply,
    Pi.zero_apply] at s0 s1 s2 r1 r2 o2
  simp at r1 r2 o2
  rw [H.curv_eq hP]
  have o0 := o 0
  have o1 := o 1
  simp only [← hA, mulVec, dotProduct, Fin.sum_univ_three, Pi.zero_apply, mul_one] at o0 o1
  have c1 : (![1, 1, -1] : Fin 3 → ℝ) ⬝ᵥ A *ᵥ ![1, 1, -1] = 4 * A 2 2 := by
    simp [mulVec, dotProduct, Fin.sum_univ_three]
    rw [ay 2 0, ay 2 1] at o2 ⊢
    linarith
  rw [← hA, c1]
  rw [ay 2 0, ay 2 1] at o2
  have b1 : b * μ 2 = 1 - ρ := by linear_combination (s0 + s1) / 2 - ρ * s2
  have b2 : b = 2 - ρ := by linear_combination b * (r1 - s2) / 2 + s2 + b1
  have b3 : b * A 2 2 = 1 - 2 * μ 2 := by linear_combination b * o2 - r2
  have hb2 : (2 - ρ) ≠ 0 := by linarith
  rw [b2] at b1 b3
  field_simp
  linear_combination (2 - ρ) * b3 - 2 * b1

/-- The upper bound for the area close to the ratio `1 / √2`. -/
theorem bestConst_area_le (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) {ρ κ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1 / 4)
    (hκ : 0 ≤ κ) (hκ1 : κ < 1) (h : √2 * κ ≤ 1 + ρ / 4) :
    bestConst (ExpLaw.single expOne) κ ≤ 4 * ρ / (2 - ρ) ^ 2 := by
  have H := logFunctional_logChord (ExpLaw.single expOne) hBM
  rw [(threeInfima _ hBM hκ hκ1).2.2, ← curv_hex hBM h0 (by linarith)]
  exact polygonBound_sInf H κ (isPolygon_hex h0 (by linarith)) (strictRound_hex h0 h1 hκ h) _ halfOsc_hex

/-- For the area the best constant vanishes exactly up to the ratio `1 / √2`. -/
theorem bestConst_area_eq_zero_iff (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ < 1) :
    bestConst (ExpLaw.single expOne) κ = 0 ↔ √2 * κ ≤ 1 := by
  constructor
  · intro h
    by_contra hn
    have hk : 0 < κ := by
      rcases hκ.eq_or_lt with rfl | h'
      · simp at hn
      · exact h'
    have := bestConst_area_ge hBM hκ hκ1
    rw [h] at this
    have h2 : 0 < 2 * κ ^ 2 / Real.pi * (√2 * κ - 1) := mul_pos (by have := Real.pi_pos; positivity) (by linarith)
    linarith
  · intro h
    refine le_antisymm ?_ (bestConst_nonneg hBM _ hκ hκ1)
    refine le_of_forall_pos_le_add fun e he => ?_
    have hm : 0 < min e (1 / 4) := lt_min he (by norm_num)
    have h4 : min e (1 / 4) ≤ 1 / 4 := min_le_right _ _
    have := bestConst_area_le hBM (ρ := min e (1 / 4) / 2) (by linarith) (by linarith) hκ hκ1 (by linarith)
    refine this.trans ?_
    rw [div_le_iff₀ (by nlinarith), zero_add]
    have h5 : min e (1 / 4) ≤ e := min_le_left _ _
    have h6 : 3 ≤ (2 - min e (1 / 4) / 2) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h6 he.le]

/-- **The degree of the best constant for the area.** It is comparable with the excess of the ratio over `1 / √2`. -/
theorem bestConst_area_degree (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ κ, 0 ≤ κ → κ < 1 →
      c * max (√2 * κ - 1) 0 ≤ bestConst (ExpLaw.single expOne) κ ∧
        bestConst (ExpLaw.single expOne) κ ≤ C * max (√2 * κ - 1) 0 := by
  have hD := diskValue_pos (ExpLaw.single expOne)
  have hp := Real.pi_pos
  refine ⟨1 / Real.pi, 6 + 16 * diskValue (ExpLaw.single expOne), by positivity, by positivity, fun κ hκ hκ1 => ?_⟩
  rcases le_or_gt (√2 * κ) 1 with h | h
  · rw [(bestConst_area_eq_zero_iff hBM hκ hκ1).2 h, max_eq_right (by linarith)]; simp
  rw [max_eq_left (by linarith)]
  constructor
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ (by linarith)) (bestConst_area_ge hBM hκ hκ1)
    have h2 : 1 ≤ 2 * κ ^ 2 := by
      have := pow_le_pow_left₀ zero_le_one h.le 2
      rwa [one_pow, mul_pow, Real.sq_sqrt (by norm_num)] at this
    gcongr
  · set s := √2 * κ - 1 with hs
    have hs0 : 0 < s := by linarith
    rcases le_or_gt s (1 / 16) with h3 | h3
    · refine (bestConst_area_le hBM (ρ := 4 * s) (by linarith) (by linarith) hκ hκ1 (by linarith)).trans ?_
      have h4 : 4 * (4 * s) / (2 - 4 * s) ^ 2 ≤ 6 * s := by
        rw [div_le_iff₀ (by nlinarith)]
        have : 3 ≤ (2 - 4 * s) ^ 2 := by nlinarith
        nlinarith
      nlinarith [mul_pos hD hs0]
    · refine (bestConst_le_diskValue hBM _ hκ hκ1).trans ?_
      nlinarith [mul_pos hD hs0]

end InverseConstants
