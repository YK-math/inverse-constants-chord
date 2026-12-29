module

public import InverseConstants.EdgeLength
public import InverseConstants.CurvForm
public import InverseConstants.Observation
public import InverseConstants.NearDiskLaw

@[expose] public section

/-!
# The best constant for the area grows linearly beyond the parallelograms

At the exponent `1` the observation is the normalized cone area measure. For a polygon and a minimal velocity the second
variation is carried by two normals `i`, `j`. The formula of the support function by the edge lengths shows that a small
second variation forces almost all other edges to be almost parallel to one of these two edges. The polygon is then
close to a parallelogram, and the ratio of its support numbers is at most slightly larger than `1 / √2`.
-/

open Set Filter Topology MeasureTheory Matrix

namespace InverseConstants

/-- The exponent `1`. -/
noncomputable def expOne : Icc (1 : ℝ) 3 := ⟨1, by norm_num⟩

/-- The support function of a segment is almost reproduced from its values at two directions. -/
lemma sin_exchange (a g x t : ℝ) :
    |Real.sin (a - x)| * |Real.sin (t - g)| + |Real.sin (g - x)| * |Real.sin (t - a)| ≤
      |Real.sin (a - g)| * |Real.sin (x - t)| + 2 * min |Real.sin (x - a)| |Real.sin (x - g)| := by
  have h : Real.sin (a - x) * Real.sin (t - g) - Real.sin (g - x) * Real.sin (t - a) =
      -(Real.sin (a - g) * Real.sin (x - t)) := by
    simp only [Real.sin_sub]
    ring
  have e1 : |Real.sin (x - a)| = |Real.sin (a - x)| := by rw [← abs_neg, ← Real.sin_neg, neg_sub]
  have e2 : |Real.sin (x - g)| = |Real.sin (g - x)| := by rw [← abs_neg, ← Real.sin_neg, neg_sub]
  have h1 : |Real.sin (a - x)| * |Real.sin (t - g)| ≤ |Real.sin (a - x)| :=
    mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  have h2 : |Real.sin (g - x)| * |Real.sin (t - a)| ≤ |Real.sin (g - x)| :=
    mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  have h3 : |Real.sin (a - x) * Real.sin (t - g) - Real.sin (g - x) * Real.sin (t - a)| =
      |Real.sin (a - g)| * |Real.sin (x - t)| := by rw [h, abs_neg, abs_mul]
  rw [← abs_mul] at h1 h2
  rw [← abs_mul, ← abs_mul (Real.sin (g - x))]
  rw [← h3, e1, e2]
  have h4 := abs_sub_abs_le_abs_sub (Real.sin (a - x) * Real.sin (t - g)) (Real.sin (g - x) * Real.sin (t - a))
  have h5 := abs_sub_abs_le_abs_sub (Real.sin (g - x) * Real.sin (t - a)) (Real.sin (a - x) * Real.sin (t - g))
  rw [abs_sub_comm] at h5
  rcases min_cases |Real.sin (a - x)| |Real.sin (g - x)| with ⟨m, -⟩ | ⟨m, -⟩ <;> rw [m] <;> linarith

/-- One of the two bisectors of two directions sees both of them well. -/
lemma exists_bisector (a g : ℝ) : ∃ t, |Real.sin (t - a)| = |Real.sin (t - g)| ∧ 1 / 2 ≤ Real.sin (t - g) ^ 2 := by
  by_cases h : 1 / 2 ≤ Real.sin ((a - g) / 2) ^ 2
  · refine ⟨(a + g) / 2, ?_, ?_⟩
    · rw [show (a + g) / 2 - a = -((a - g) / 2) by ring, show (a + g) / 2 - g = (a - g) / 2 by ring, Real.sin_neg, abs_neg]
    · rwa [show (a + g) / 2 - g = (a - g) / 2 by ring]
  · refine ⟨(a + g) / 2 + Real.pi / 2, ?_, ?_⟩
    · rw [show (a + g) / 2 + Real.pi / 2 - a = -((a - g) / 2) + Real.pi / 2 by ring,
        show (a + g) / 2 + Real.pi / 2 - g = (a - g) / 2 + Real.pi / 2 by ring, Real.sin_add_pi_div_two,
        Real.sin_add_pi_div_two, Real.cos_neg]
    · rw [show (a + g) / 2 + Real.pi / 2 - g = (a - g) / 2 + Real.pi / 2 by ring, Real.sin_add_pi_div_two]
      nlinarith [Real.sin_sq_add_cos_sq ((a - g) / 2)]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {u : ι → Dir} {α : ι → ℝ} {c : ι → ℝ}

/-- The functional of the area. -/
noncomputable abbrev areaFun : Set Plane → ℝ := logChord (ExpLaw.single expOne).law

lemma edgeLen_weight (hP : IsPolygon u c) (hα : ∀ k, (α k : Dir) = u k) (i : ι) :
    Real.pi * Real.exp (c i) * edgeLen α u c i = chordInt 1 (wulff u c) * weight areaFun u c i := by
  choose b hb hb1 hb0 using exists_bump hP.injective
  have h1 := rateSum_eq expOne hP.bounded hb hb1 hb0 i c
  have h2 := rate_one_edge hP hα (hb i) (hb1 i) (hb0 i)
  have e : (expOne : ℝ) = 1 := rfl
  rw [rateSum, e] at h1
  linarith

/-- The derivative of the formula of the support function by the edge lengths. -/
lemma edge_balance (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (hP : IsPolygon u c) (hα : ∀ k, (α k : Dir) = u k)
    (z : ι → ℝ) (k : ι) :
    ∑ i, |Real.sin (α i - α k)| * Real.exp (-c i) * chordInt 1 (wulff u c) *
      (-(hess areaFun u c *ᵥ z) i + (2 * ∑ j, weight areaFun u c j * z j) * weight areaFun u c i - weight areaFun u c i * z i) =
      2 * Real.pi * Real.exp (c k) * z k := by
  choose b hb hb1 hb0 using exists_bump hP.injective
  have e1 : (expOne : ℝ) = 1 := rfl
  have ev : (fun t : ℝ => ∑ i, |Real.sin (α i - α k)| * (Real.exp (-(c i + t * z i)) *
      rateSum 1 u b i fun j => c j + t * z j)) =ᶠ[𝓝 0] fun t => 4 * Real.pi * Real.exp (c k + t * z k) := by
    filter_upwards [eventually_line hP.eventually z] with t ht
    have h := sum_edgeLen ht hα (α k)
    rw [hα, ← ht.isBody.exp_logSupp, ht.logSupp_eq] at h
    rw [mul_assoc, show 4 * (Real.pi * Real.exp (c k + t * z k)) = 2 * Real.pi * (2 * Real.exp (c k + t * z k)) by ring, ← h,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [rateSum, rate_one_edge ht hα (hb i) (hb1 i) (hb0 i), Real.exp_neg]
    field_simp
  have d1 : ∀ i, HasDerivAt (fun t : ℝ => |Real.sin (α i - α k)| * (Real.exp (-(c i + t * z i)) *
      rateSum 1 u b i fun j => c j + t * z j)) (|Real.sin (α i - α k)| * (Real.exp (-c i) * -z i * rateSum 1 u b i c +
        Real.exp (-c i) * (2 * chordInt 1 (wulff u c) * (-(hess areaFun u c *ᵥ z) i +
        2 * weight areaFun u c i * ∑ j, weight areaFun u c j * z j)))) 0 := fun i => by
    have h1 := hasDerivAt_rateSum expOne hBM hP hb hb1 hb0 i z
    rw [e1] at h1
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-(c i + t * z i))) (Real.exp (-c i) * -z i) 0 := by
      have := (((hasDerivAt_id' (0 : ℝ)).mul_const (z i)).const_add (c i)).neg.exp
      simpa using this
    have h3 := (h2.mul h1).const_mul |Real.sin (α i - α k)|
    refine h3.congr_deriv ?_
    norm_num
  have d2 : HasDerivAt (fun t : ℝ => 4 * Real.pi * Real.exp (c k + t * z k)) (4 * Real.pi * (Real.exp (c k) * z k)) 0 := by
    have := (((hasDerivAt_id' (0 : ℝ)).mul_const (z k)).const_add (c k)).exp.const_mul (4 * Real.pi)
    simpa using this
  have d3 := (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => d1 i).unique (d2.congr_of_eventuallyEq ev)
  have hr : ∀ i, rateSum 1 u b i c = 2 * chordInt 1 (wulff u c) * weight areaFun u c i := fun i => by
    have := rateSum_eq expOne hP.bounded hb hb1 hb0 i c
    rw [e1] at this; rw [this]; norm_num
  have d4 : 2 * ∑ i, |Real.sin (α i - α k)| * Real.exp (-c i) * chordInt 1 (wulff u c) *
      (-(hess areaFun u c *ᵥ z) i + (2 * ∑ j, weight areaFun u c j * z j) * weight areaFun u c i - weight areaFun u c i * z i) =
      4 * Real.pi * (Real.exp (c k) * z k) := by
    rw [← d3, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hr]; ring
  linarith

/-- The matrix of the area form in the coordinates of the logarithmic support numbers. -/
noncomputable def areaKer (α : ι → ℝ) (u : ι → Dir) (c : ι → ℝ) (i k : ι) : ℝ :=
  |Real.sin (α i - α k)| * chordInt 1 (wulff u c) / (2 * Real.pi * Real.exp (c i) * Real.exp (c k))

omit [Fintype ι] [DecidableEq ι] in
lemma areaKer_symm (i k : ι) : areaKer α u c i k = areaKer α u c k i := by
  rw [areaKer, areaKer, ← abs_neg (Real.sin (α i - α k)), ← Real.sin_neg, neg_sub]; ring

omit [Fintype ι] [DecidableEq ι] in
lemma areaKer_self (i : ι) : areaKer α u c i i = 0 := by simp [areaKer]

omit [DecidableEq ι] in
lemma chordInt_one_pos (hP : IsPolygon u c) : 0 < chordInt 1 (wulff u c) := hP.isBody.chordInt_pos (by norm_num)

lemma sum_areaKer (hP : IsPolygon u c) (hα : ∀ k, (α k : Dir) = u k) (k : ι) :
    ∑ i, areaKer α u c i k * weight areaFun u c i = 1 := by
  have h := sum_edgeLen hP hα (α k)
  rw [hα, ← hP.isBody.exp_logSupp, hP.logSupp_eq] at h
  have hk := Real.exp_pos (c k)
  have hp := Real.pi_pos
  have e : ∀ i, areaKer α u c i k * weight areaFun u c i =
      edgeLen α u c i * |Real.sin (α i - α k)| * (1 / (2 * Real.exp (c k))) := fun i => by
    have h1 := edgeLen_weight hP hα i
    have hi := Real.exp_pos (c i)
    rw [areaKer, div_mul_eq_mul_div, mul_assoc, ← h1]
    field_simp
  rw [Finset.sum_congr rfl fun i _ => e i, ← Finset.sum_mul, h]
  field_simp

lemma areaKer_balance (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (hP : IsPolygon u c) (hα : ∀ k, (α k : Dir) = u k)
    (z : ι → ℝ) (k : ι) :
    z k = 2 * (∑ j, weight areaFun u c j * z j) - ∑ i, areaKer α u c i k * (hess areaFun u c *ᵥ z) i -
      ∑ i, areaKer α u c i k * weight areaFun u c i * z i := by
  have h := edge_balance hBM hP hα z k
  have hk := Real.exp_pos (c k)
  have hp := Real.pi_pos
  set M := ∑ j, weight areaFun u c j * z j with hM
  have e : ∀ i, |Real.sin (α i - α k)| * Real.exp (-c i) * chordInt 1 (wulff u c) *
      (-(hess areaFun u c *ᵥ z) i + (2 * M) * weight areaFun u c i - weight areaFun u c i * z i) =
      2 * Real.pi * Real.exp (c k) * (2 * M * (areaKer α u c i k * weight areaFun u c i) -
        areaKer α u c i k * (hess areaFun u c *ᵥ z) i - areaKer α u c i k * weight areaFun u c i * z i) := fun i => by
    have hi := Real.exp_pos (c i)
    rw [areaKer, Real.exp_neg]; field_simp; ring
  rw [Finset.sum_congr rfl fun i _ => e i, ← Finset.mul_sum] at h
  have h' := mul_left_cancel₀ (by positivity) h
  rw [← h', Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_areaKer hP hα, mul_one]

/-- A small second variation forces the other edges to be parallel to one of two edges. -/
lemma exists_two_edges [Nontrivial ι] (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (hP : IsPolygon u c)
    (hα : ∀ k, (α k : Dir) = u k) {z₀ : ι → ℝ} (hz₀ : halfOsc z₀ = 1) :
    ∃ i j, i ≠ j ∧ 2 * ∑ l, weight areaFun u c l * min (areaKer α u c l i) (areaKer α u c l j) ≤
      areaKer α u c i j * curv areaFun u c z₀ := by
  have H := logFunctional_logChord (ExpLaw.single expOne) hBM
  obtain ⟨z, hz, hmin⟩ := exists_minimizer (H.hess_symm hP) (H.hess_one hP)
  obtain ⟨i, j, hij, h2, hA, -⟩ := twoNormals (H.hess_posSemidef hP) hz hmin
  set m := z ⬝ᵥ hess areaFun u c *ᵥ z with hm
  have hle : m ≤ curv areaFun u c z₀ := by rw [H.curv_eq hP]; exact hmin z₀ hz₀
  refine ⟨i, j, hij, le_trans ?_ (mul_le_mul_of_nonneg_left hle ?_)⟩
  swap
  · have := chordInt_one_pos hP
    unfold areaKer; positivity
  have hzi : ∀ l, z l ≤ z i := fun l => by
    have := le_halfOsc z l j; linarith
  have hzj : ∀ l, z j ≤ z l := fun l => by
    have := le_halfOsc z i l; linarith
  have b1 := areaKer_balance hBM hP hα z i
  have b2 := areaKer_balance hBM hP hα z j
  have r1 := sum_areaKer hP hα i
  have r2 := sum_areaKer hP hα j
  have a : ∀ k, ∑ l, areaKer α u c l k * (hess areaFun u c *ᵥ z) l = m / 2 * (areaKer α u c i k - areaKer α u c j k) := fun k => by
    have e : ∀ l, areaKer α u c l k * (hess areaFun u c *ᵥ z) l =
        m / 2 * (areaKer α u c l k * (Pi.single i (1 : ℝ) : ι → ℝ) l - areaKer α u c l k * (Pi.single j (1 : ℝ) : ι → ℝ) l) := fun l => by
      rw [hA]; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
    rw [Finset.sum_congr rfl fun l _ => e l, ← Finset.mul_sum, Finset.sum_sub_distrib]
    simp [Pi.single_apply]
  rw [a, areaKer_self, areaKer_symm j i] at b1
  rw [a, areaKer_self] at b2
  have key : areaKer α u c i j * m = ∑ l, weight areaFun u c l *
      (areaKer α u c l i * (z l - z j) + areaKer α u c l j * (z i - z l)) := by
    have e : ∀ l, weight areaFun u c l * (areaKer α u c l i * (z l - z j) + areaKer α u c l j * (z i - z l)) =
        areaKer α u c l i * weight areaFun u c l * z l - areaKer α u c l j * weight areaFun u c l * z l -
          z j * (areaKer α u c l i * weight areaFun u c l) + z i * (areaKer α u c l j * weight areaFun u c l) := fun l => by ring
    rw [Finset.sum_congr rfl fun l _ => e l, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, r1, r2]
    linarith
  rw [key, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  have hw := H.weight_nonneg hP l
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ hw
  have h3 := mul_le_mul_of_nonneg_right (min_le_left (areaKer α u c l i) (areaKer α u c l j)) (sub_nonneg.2 (hzj l))
  have h4 := mul_le_mul_of_nonneg_right (min_le_right (areaKer α u c l i) (areaKer α u c l j)) (sub_nonneg.2 (hzi l))
  have h5 : z l - z j + (z i - z l) = 2 := by linarith
  calc _ = min (areaKer α u c l i) (areaKer α u c l j) * (z l - z j + (z i - z l)) := by rw [h5, mul_comm]
    _ ≤ _ := by rw [mul_add]; exact add_le_add h3 h4

/-- **A lower bound for the second variation of the area.** -/
theorem curv_area_ge (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (hP : IsPolygon u c) {κ : ℝ} (hκ : 0 < κ)
    (hr : Round κ (wulff u c)) {z : ι → ℝ} (hz : halfOsc z = 1) :
    √2 * κ - 1 ≤ Real.pi / (2 * κ ^ 2) * curv areaFun u c z := by
  have H := logFunctional_logChord (ExpLaw.single expOne) hBM
  have hB := hP.isBody
  have hnt : Nontrivial ι := by
    by_contra hn
    rw [not_nontrivial_iff_subsingleton] at hn
    have : halfOsc z = 0 := by
      rcases isEmpty_or_nonempty ι with h | ⟨⟨i⟩⟩
      · simp [halfOsc]
      · rw [halfOsc_eq_of (i := i) (j := i) (fun k => by rw [Subsingleton.elim k i]) (fun k => by rw [Subsingleton.elim k i])]
        simp
    rw [this] at hz; exact zero_ne_one hz
  choose α hα using fun i => QuotientAddGroup.mk_surjective (u i)
  replace hα : ∀ k, (α k : Dir) = u k := hα
  obtain ⟨i, j, -, hij⟩ := exists_two_edges hBM hP hα hz
  obtain ⟨θ₁, -, hmax, -, -⟩ := exists_extreme hB.continuous_supp
  set R := supp (wulff u c) θ₁ with hR
  have hR0 : 0 < R := hB.supp_pos _
  have hlow : ∀ φ, κ * R ≤ supp (wulff u c) φ := fun φ => hr θ₁ φ
  have hs : ∀ k, supp (wulff u c) (u k) = Real.exp (c k) := fun k => by rw [← hB.exp_logSupp, hP.logSupp_eq]
  have hlo : ∀ k, κ * R ≤ Real.exp (c k) := fun k => by rw [← hs]; exact hlow _
  have hhi : ∀ k, Real.exp (c k) ≤ R := fun k => by rw [← hs]; exact hmax _
  set E := chordInt 1 (wulff u c) with hE
  have hE0 : 0 < E := chordInt_one_pos hP
  have hEle : E ≤ Real.pi ^ 2 * R ^ 2 := by
    rw [hE, hB.chordInt_one]
    have h1 : (volume (wulff u c)).toReal ≤ Real.pi * R ^ 2 := by
      refine (ENNReal.toReal_mono measure_closedBall_lt_top.ne (measure_mono (subset_closedBall hB hmax))).trans (le_of_eq ?_)
      rw [EuclideanSpace.volume_closedBall_fin_two]
      simp [ENNReal.toReal_ofReal hR0.le, Real.pi_pos.le, mul_comm]
    nlinarith [Real.pi_pos]
  have hC := H.curv_nonneg hP z
  set C := curv areaFun u c z with hCdef
  obtain ⟨t, ht1, ht2⟩ := exists_bisector (α i) (α j)
  set S := |Real.sin (α i - α j)| with hS
  have hp := Real.pi_pos
  -- the parallelogram of the two directions
  have h1 : Real.exp (c i) * |Real.sin (t - α j)| + Real.exp (c j) * |Real.sin (t - α i)| ≤
      S * supp (wulff u c) (t : Dir) + ∑ l, edgeLen α u c l * min |Real.sin (α l - α i)| |Real.sin (α l - α j)| := by
    have w1 := sum_edgeLen hP hα (α i)
    have w2 := sum_edgeLen hP hα (α j)
    have w3 := sum_edgeLen hP hα t
    rw [hα, hs] at w1 w2
    have : ∑ l, edgeLen α u c l * (|Real.sin (α i - α l)| * |Real.sin (t - α j)| + |Real.sin (α j - α l)| * |Real.sin (t - α i)|) ≤
        ∑ l, edgeLen α u c l * (S * |Real.sin (α l - t)| + 2 * min |Real.sin (α l - α i)| |Real.sin (α l - α j)|) :=
      Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (sin_exchange _ _ _ _) (edgeLen_nonneg l)
    have e1 : ∑ l, edgeLen α u c l * (|Real.sin (α i - α l)| * |Real.sin (t - α j)| + |Real.sin (α j - α l)| * |Real.sin (t - α i)|) =
        2 * (Real.exp (c i) * |Real.sin (t - α j)| + Real.exp (c j) * |Real.sin (t - α i)|) := by
      rw [mul_add, ← mul_assoc, ← mul_assoc, ← w1, ← w2, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← abs_neg (Real.sin (α i - α l)), ← Real.sin_neg, neg_sub, ← abs_neg (Real.sin (α j - α l)), ← Real.sin_neg, neg_sub]
      ring
    have e2 : ∑ l, edgeLen α u c l * (S * |Real.sin (α l - t)| + 2 * min |Real.sin (α l - α i)| |Real.sin (α l - α j)|) =
        2 * (S * supp (wulff u c) (t : Dir) + ∑ l, edgeLen α u c l * min |Real.sin (α l - α i)| |Real.sin (α l - α j)|) := by
      rw [mul_add, mul_left_comm, ← w3, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    linarith
  have h2 : ∑ l, edgeLen α u c l * min |Real.sin (α l - α i)| |Real.sin (α l - α j)| ≤ R * (areaKer α u c i j * C) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hij hR0.le)
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    have hl := Real.exp_pos (c l)
    have hw := H.weight_nonneg hP l
    have e1 : edgeLen α u c l = E * weight areaFun u c l / (Real.pi * Real.exp (c l)) := by
      rw [← edgeLen_weight hP hα]; field_simp
    have e2 : ∀ k, |Real.sin (α l - α k)| ≤ areaKer α u c l k * (2 * Real.pi * Real.exp (c l) * R / E) := fun k => by
      have hk := Real.exp_pos (c k)
      rw [areaKer, ← hE, show |Real.sin (α l - α k)| * E / (2 * Real.pi * Real.exp (c l) * Real.exp (c k)) *
        (2 * Real.pi * Real.exp (c l) * R / E) = |Real.sin (α l - α k)| * (R / Real.exp (c k)) by field_simp]
      exact le_mul_of_one_le_right (abs_nonneg _) ((one_le_div hk).2 (hhi k))
    have e3 : min |Real.sin (α l - α i)| |Real.sin (α l - α j)| ≤
        min (areaKer α u c l i) (areaKer α u c l j) * (2 * Real.pi * Real.exp (c l) * R / E) := by
      rw [min_mul_of_nonneg _ _ (by positivity)]
      exact min_le_min (e2 i) (e2 j)
    refine (mul_le_mul_of_nonneg_left e3 (edgeLen_nonneg l)).trans (le_of_eq ?_)
    rw [e1]; field_simp
  have h3 : areaKer α u c i j ≤ Real.pi / (2 * κ ^ 2) := by
    have hi := hlo i; have hj := hlo j
    have hκR : 0 < κ * R := by positivity
    have h4 : (κ * R) * (κ * R) ≤ Real.exp (c i) * Real.exp (c j) := mul_le_mul hi hj hκR.le (Real.exp_pos _).le
    rw [areaKer, div_le_div_iff₀ (by positivity) (by positivity)]
    calc |Real.sin (α i - α j)| * E * (2 * κ ^ 2) ≤ 1 * (Real.pi ^ 2 * R ^ 2) * (2 * κ ^ 2) := by
          gcongr; exact Real.abs_sin_le_one _
      _ = Real.pi * (2 * Real.pi * ((κ * R) * (κ * R))) := by ring
      _ ≤ Real.pi * (2 * Real.pi * (Real.exp (c i) * Real.exp (c j))) := by gcongr
      _ = _ := by ring
  have h5 : √2 ≤ 2 * |Real.sin (t - α j)| := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, sq_abs]; linarith
  have h6 : √2 * (κ * R) ≤ Real.exp (c i) * |Real.sin (t - α j)| + Real.exp (c j) * |Real.sin (t - α i)| := by
    rw [ht1, ← add_mul]
    have h7 : 2 * (κ * R) ≤ Real.exp (c i) + Real.exp (c j) := by linarith [hlo i, hlo j]
    have := mul_le_mul_of_nonneg_right h7 (abs_nonneg (Real.sin (t - α j)))
    have := mul_le_mul_of_nonneg_right h5 (by positivity : 0 ≤ κ * R)
    linarith
  have h8 : S * supp (wulff u c) (t : Dir) ≤ 1 * R :=
    mul_le_mul (Real.abs_sin_le_one _) (hmax _) (hB.supp_pos _).le zero_le_one
  have h9 : R * (areaKer α u c i j * C) ≤ R * (Real.pi / (2 * κ ^ 2) * C) := by gcongr
  have h10 : (√2 * κ) * R ≤ (1 + Real.pi / (2 * κ ^ 2) * C) * R := by linarith
  linarith [le_of_mul_le_mul_right h10 hR0]

/-- The lower half of the degree formula for the area, with an explicit constant. -/
theorem bestConst_area_ge (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ < 1) :
    2 * κ ^ 2 / Real.pi * (√2 * κ - 1) ≤ bestConst (ExpLaw.single expOne) κ := by
  rw [(threeInfima _ hBM hκ hκ1).2.2]
  refine le_csInf (nonempty_polygonValues hκ hκ1) ?_
  rintro _ ⟨ι, _, u, c, z, hP, hr, hz, rfl⟩
  classical
  rcases hκ.eq_or_lt with rfl | h0
  · simpa using (logFunctional_logChord (ExpLaw.single expOne) hBM).curv_nonneg hP z
  have h := curv_area_ge hBM hP h0 (fun θ φ => (hr θ φ).le) hz
  have hp := Real.pi_pos
  calc _ ≤ 2 * κ ^ 2 / Real.pi * (Real.pi / (2 * κ ^ 2) * curv areaFun u c z) := by gcongr
    _ = _ := by field_simp

end InverseConstants
