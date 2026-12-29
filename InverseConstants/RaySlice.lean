/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.NetDefect

/-!
# The intersection with a translate along a ray

For every translation the intersection of a polygon with its translate is given by the same normals. When the edges move with
logarithmic velocities `z` and the translation is stretched by `exp r`, the area of the intersection has a loss which is
quadratic in `t * z i - r`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal Pointwise

namespace InverseConstants

variable {ι : Type} {u : ι → Dir} {α c c' z x y : ι → ℝ} {i : ι} {d : Plane} {t r : ℝ}

/-- The intersection of the polygon with its translate by `d` has interior points. -/
def CutOpen (u : ι → Dir) (c : ι → ℝ) (d : Plane) : Prop := ∀ i, proj (u i) d / 2 < Real.exp (c i)

lemma CutOpen.exp_cutC (h : CutOpen u c d) (i : ι) : Real.exp (cutC u c d i) = Real.exp (c i) - proj (u i) d / 2 :=
  Real.exp_log (sub_pos.2 (h i))

lemma CutOpen.sliceBody_eq (h : CutOpen u c d) : sliceBody (wulff u c) d = wulff u (cutC u c d) := by
  ext x
  constructor
  · intro hx i
    rw [h.exp_cutC i]
    linarith [proj_add_half_le (hx.1 i) (hx.2 i)]
  · intro hx
    have e : ∀ i, proj (u i) ((1 / 2 : ℝ) • d) = proj (u i) d / 2 := fun i => by
      rw [proj_smul, abs_of_pos (by norm_num)]; ring
    refine ⟨fun i => ?_, fun i => ?_⟩ <;> have h1 := hx i <;> rw [h.exp_cutC i] at h1
    · linarith [proj_add_le (u i) x ((1 / 2 : ℝ) • d), e i]
    · have := proj_add_le (u i) x (-((1 / 2 : ℝ) • d))
      rw [proj_neg, ← sub_eq_add_neg] at this
      linarith [e i]

/-- The lines through the origin are null sets. -/
lemma volume_proj_le_zero (θ : Dir) : volume {x : Plane | proj θ x ≤ 0} = 0 := by
  obtain ⟨e, he, h⟩ := exists_proj_eq θ
  have : {x : Plane | proj θ x ≤ 0} = ((ℝ ∙ e)ᗮ : Submodule ℝ Plane) := by
    ext x
    simp only [mem_ofPred_eq, h, abs_nonpos_iff, SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
  rw [this]
  refine Measure.addHaar_submodule _ _ fun h1 => ?_
  have h2 : e ∈ (ℝ ∙ e)ᗮ := h1 ▸ Submodule.mem_top
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_self_eq_norm_sq, he] at h2
  norm_num at h2

variable [Fintype ι]

lemma IsNet.covR_eq (H : IsNet α u c) (h : CutOpen u c d) : covR (wulff u c) d = (volume (wulff u (cutC u c d))).toReal := by
  rw [← H.isBody.volume_sliceBody, h.sliceBody_eq]

lemma IsNet.covR_eq_zero (H : IsNet α u c) (h : ¬CutOpen u c d) : covR (wulff u c) d = 0 := by
  simp only [CutOpen, not_forall, not_lt] at h
  obtain ⟨i, hi⟩ := h
  rw [← H.isBody.volume_sliceBody, measure_mono_null (fun x hx => ?_) (volume_proj_le_zero (u i))]
  · simp
  · have := proj_add_half_le (hx.1 i) (hx.2 i)
    show proj (u i) x ≤ 0
    linarith

omit [Fintype ι] in
lemma IsBody.volume_pos' {K : Set Plane} (hK : IsBody K) : 0 < (volume K).toReal :=
  ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior _ hK.interior_nonempty).ne' hK.volume_ne_top

/-- The reversed Cauchy–Schwarz inequality for a pair of numbers. -/
lemma minkowski_real {X Y V W p : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hV : 0 ≤ V) (hW : 0 ≤ W) (h1 : V ≤ X ^ 2) (h2 : W ≤ Y ^ 2)
    (h : (X * Y - p) ^ 2 ≤ (X ^ 2 - V) * (Y ^ 2 - W)) : √(V * W) ≤ p := by
  obtain ⟨v, hv, rfl⟩ : ∃ v, 0 ≤ v ∧ V = v ^ 2 := ⟨√V, Real.sqrt_nonneg _, (Real.sq_sqrt hV).symm⟩
  obtain ⟨w, hw, rfl⟩ : ∃ w, 0 ≤ w ∧ W = w ^ 2 := ⟨√W, Real.sqrt_nonneg _, (Real.sq_sqrt hW).symm⟩
  have hvX : v ≤ X := le_of_sq_le_sq h1 hX
  have hwY : w ≤ Y := le_of_sq_le_sq h2 hY
  rw [← mul_pow, Real.sqrt_sq (by positivity)]
  have h3 : (X * Y - p) ^ 2 ≤ (X * Y - v * w) ^ 2 := by nlinarith [sq_nonneg (X * w - Y * v)]
  have h4 : 0 ≤ X * Y - v * w := by nlinarith [mul_le_mul hvX hwY hw hX]
  linarith [(abs_le_of_sq_le_sq' h3 h4).2]

/-- **Minkowski's inequality** for two polygons with the same normals. -/
lemma IsNet.sqrt_le_pol (H : IsNet α u c) (c' : ι → ℝ) :
    √((volume (wulff u c)).toReal * (volume (wulff u c')).toReal) ≤ pol α (edgeLen α u c) (edgeLen α u c') := by
  have H' := H.congr c'
  have e1 := energy_le (α := α) (x := edgeLen α u c)
  have e2 := energy_le (α := α) (x := edgeLen α u c')
  have n1 := derivEnergy_nonneg (α := α) (x := edgeLen α u c)
  have n2 := derivEnergy_nonneg (α := α) (x := edgeLen α u c')
  have cs := cross_sq_le (α := α) (x := edgeLen α u c) (y := edgeLen α u c')
  rw [H.area_eq] at e1 cs
  rw [H'.area_eq] at e2 cs
  have hπ := Real.pi_pos
  have hs : 0 < √Real.pi := Real.sqrt_pos.2 hπ
  have es : √Real.pi ^ 2 = Real.pi := Real.sq_sqrt hπ.le
  have s1 : 0 ≤ ∑ i, edgeLen α u c i := Finset.sum_nonneg fun i _ => edgeLen_nonneg i
  have s2 : 0 ≤ ∑ i, edgeLen α u c' i := Finset.sum_nonneg fun i _ => edgeLen_nonneg i
  refine minkowski_real (X := (∑ i, edgeLen α u c i) / √Real.pi) (Y := (∑ i, edgeLen α u c' i) / √Real.pi) (by positivity)
    (by positivity) ENNReal.toReal_nonneg ENNReal.toReal_nonneg ?_ ?_ ?_
  · rw [div_pow, es]; linarith
  · rw [div_pow, es]; linarith
  · rw [div_pow, div_pow, es, div_mul_div_comm, ← pow_two, es]; exact cs

/-- The square root of the product of the areas is at most the mixed sum. -/
lemma IsNet.sqrt_le_sum (H : IsNet α u c) (c' : ι → ℝ) :
    √((volume (wulff u c)).toReal * (volume (wulff u c')).toReal) ≤ ∑ i, edgeLen α u c i * Real.exp (c' i) :=
  (H.sqrt_le_pol c').trans ((H.congr c').pol_le fun i => edgeLen_nonneg i)

lemma IsNet.volume_eq_sum (H : IsNet α u c) : (volume (wulff u c)).toReal = ∑ i, edgeLen α u c i * Real.exp (c i) := by
  rw [← H.area_eq, H.sum_mul_exp]

/-- Logarithmic concavity of the area for polygons with the same normals. -/
lemma IsNet.volume_mul_le (hBM : LogBrunnMinkowski 1) (H : IsNet α u c) (c₁ c₂ : ι → ℝ) :
    (volume (wulff u c₁)).toReal * (volume (wulff u c₂)).toReal ≤ (volume (wulff u fun i => (c₁ i + c₂ i) / 2)).toReal ^ 2 := by
  have h1 := (H.congr c₁).isBody
  have h2 := (H.congr c₂).isBody
  have h3 := (H.congr fun i => (c₁ i + c₂ i) / 2).isBody
  refine (volume_mul_le_interp hBM h1 h2).trans (pow_le_pow_left₀ ENNReal.toReal_nonneg
    (ENNReal.toReal_mono h3.volume_ne_top (measure_mono ?_)) 2)
  refine (wulff_interp_subset h1 h2 (t := 1 / 2) (by norm_num) (by norm_num)).trans (wulff_mono fun i => le_of_eq (by ring))

lemma cosh_ge (x : ℝ) : 1 + x ^ 2 / 2 ≤ Real.cosh x := by
  have h1 : Real.cosh x = 1 + 2 * Real.sinh (x / 2) ^ 2 := by
    have := Real.cosh_two_mul (x / 2)
    rw [show 2 * (x / 2) = x by ring] at this
    rw [this, Real.cosh_sq]; ring
  have h2 : (x / 2) ^ 2 ≤ Real.sinh (x / 2) ^ 2 := by
    rcases le_total 0 (x / 2) with h | h
    · exact pow_le_pow_left₀ h (Real.self_le_sinh_iff.2 h) 2
    · have := Real.sinh_le_self_iff.2 h
      nlinarith
  rw [h1]; linarith

/-- One pair of constraints. -/
lemma pair_real {h a x p q : ℝ} (ha : 0 ≤ a) (hah : a < h) (hp : 0 < p) (hq : 0 < q)
    (e : p * q = h ^ 2 + a ^ 2 - 2 * h * a * Real.cosh x) :
    Real.exp ((Real.log p + Real.log q) / 2) ≤ h - a - a * x ^ 2 / 2 := by
  have e1 : Real.exp ((Real.log p + Real.log q) / 2) ^ 2 = p * q := by
    rw [← Real.exp_natCast_mul, show ((2 : ℕ) : ℝ) * ((Real.log p + Real.log q) / 2) = Real.log p + Real.log q by push_cast; ring,
      Real.exp_add, Real.exp_log hp, Real.exp_log hq]
  set E := Real.exp ((Real.log p + Real.log q) / 2) with hE
  have E0 : 0 < E := Real.exp_pos _
  have hc := cosh_ge x
  have h0 : 0 < h := by linarith
  have h1 : E ^ 2 ≤ (h - a) ^ 2 - h * a * x ^ 2 := by
    rw [e1, e]; nlinarith [mul_nonneg h0.le ha]
  have k0 : 0 < h - a := by linarith
  have h2 : E ≤ h - a - h * a * x ^ 2 / (2 * (h - a)) := by
    have : E * (h - a) ≤ (h - a) ^ 2 - h * a * x ^ 2 / 2 := by nlinarith [sq_nonneg (E - (h - a))]
    rw [show h - a - h * a * x ^ 2 / (2 * (h - a)) = ((h - a) ^ 2 - h * a * x ^ 2 / 2) / (h - a) by field_simp]
    exact (le_div_iff₀ k0).2 this
  refine h2.trans (sub_le_sub_left ?_ _)
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith [mul_nonneg ha (sq_nonneg x), mul_nonneg (mul_nonneg ha ha) (sq_nonneg x)]

/-- **The loss along a ray.** The areas of the two moved intersections, against the area of the intersection for the polygon. -/
theorem IsNet.sqrt_covR_le (hBM : LogBrunnMinkowski 1) (H : IsNet α u c) (t r : ℝ) (d : Plane) {g : ℝ}
    (hgV : t ^ 2 * g ≤ 4 * covR (wulff u c) d)
    (hG : CutOpen u c d → t ^ 2 * g ≤ ∑ i, edgeLen α u (cutC u c d) i * proj (u i) d * (t * z i - r) ^ 2) :
    covR (wulff u (lineC c z t)) (Real.exp r • d) * covR (wulff u (lineC c z (-t))) (Real.exp (-r) • d) ≤
      ((covR (wulff u c) d - t ^ 2 * g / 4) ^ 2 / covR (wulff u c) d) ^ 2 := by
  by_cases h1 : CutOpen u (lineC c z t) (Real.exp r • d)
  swap
  · rw [(H.congr _).covR_eq_zero h1, zero_mul]; positivity
  by_cases h2 : CutOpen u (lineC c z (-t)) (Real.exp (-r) • d)
  swap
  · rw [(H.congr _).covR_eq_zero h2, mul_zero]; positivity
  have hp : ∀ i, ∀ s : ℝ, proj (u i) (Real.exp s • d) = Real.exp s * proj (u i) d := fun i s => by
    rw [proj_smul, abs_of_pos (Real.exp_pos _)]
  have pn : ∀ i, 0 ≤ proj (u i) d := fun i => proj_nonneg _ _
  have p1 : ∀ i, 0 < Real.exp (c i) * Real.exp (t * z i) - Real.exp r * (proj (u i) d / 2) := fun i => by
    have := h1 i; rw [hp, Real.exp_add] at this; linarith
  have p2 : ∀ i, 0 < Real.exp (c i) * Real.exp (-(t * z i)) - Real.exp (-r) * (proj (u i) d / 2) := fun i => by
    have := h2 i; rw [hp, Real.exp_add, neg_mul] at this; linarith
  have e0 : ∀ i, Real.exp (t * z i) * Real.exp (-r) + Real.exp r * Real.exp (-(t * z i)) = 2 * Real.cosh (t * z i - r) := fun i => by
    rw [Real.cosh_eq, ← Real.exp_add, ← Real.exp_add, neg_sub, ← sub_eq_add_neg, ← sub_eq_add_neg]; ring
  have e1 : ∀ i, (Real.exp (c i) * Real.exp (t * z i) - Real.exp r * (proj (u i) d / 2)) *
      (Real.exp (c i) * Real.exp (-(t * z i)) - Real.exp (-r) * (proj (u i) d / 2)) =
      Real.exp (c i) ^ 2 + (proj (u i) d / 2) ^ 2 - 2 * Real.exp (c i) * (proj (u i) d / 2) * Real.cosh (t * z i - r) := fun i => by
    have a1 : Real.exp (t * z i) * Real.exp (-(t * z i)) = 1 := by rw [← Real.exp_add]; simp
    have a2 : Real.exp r * Real.exp (-r) = 1 := by rw [← Real.exp_add]; simp
    linear_combination Real.exp (c i) ^ 2 * a1 + (proj (u i) d / 2) ^ 2 * a2 - Real.exp (c i) * (proj (u i) d / 2) * e0 i
  have ho : CutOpen u c d := fun i => by
    by_contra h
    push Not at h
    have b1 := p1 i; have b2 := p2 i
    have c1 : Real.exp r < Real.exp (t * z i) := by
      have : Real.exp r * (proj (u i) d / 2) < Real.exp (t * z i) * (proj (u i) d / 2) := by
        nlinarith [Real.exp_pos (t * z i)]
      exact lt_of_mul_lt_mul_right this (by linarith [pn i])
    have c2 : Real.exp (-r) < Real.exp (-(t * z i)) := by
      have : Real.exp (-r) * (proj (u i) d / 2) < Real.exp (-(t * z i)) * (proj (u i) d / 2) := by
        nlinarith [Real.exp_pos (-(t * z i))]
      exact lt_of_mul_lt_mul_right this (by linarith [pn i])
    rw [Real.exp_lt_exp] at c1 c2; linarith
  have hG := hG ho
  rw [H.covR_eq ho] at hgV ⊢
  rw [(H.congr _).covR_eq h1, (H.congr _).covR_eq h2]
  set L := edgeLen α u (cutC u c d) with hL
  set V := (volume (wulff u (cutC u c d))).toReal with hV
  have HN := H.congr (cutC u c d)
  have V0 : 0 < V := HN.isBody.volume_pos'
  have b1 := H.volume_mul_le hBM (cutC u (lineC c z t) (Real.exp r • d)) (cutC u (lineC c z (-t)) (Real.exp (-r) • d))
  set W := (volume (wulff u fun i => (cutC u (lineC c z t) (Real.exp r • d) i + cutC u (lineC c z (-t)) (Real.exp (-r) • d) i) / 2)).toReal
  have W0 : 0 ≤ W := ENNReal.toReal_nonneg
  have b2 := HN.sqrt_le_sum fun i => (cutC u (lineC c z t) (Real.exp r • d) i + cutC u (lineC c z (-t)) (Real.exp (-r) • d) i) / 2
  have b3 : ∑ i, L i * Real.exp ((cutC u (lineC c z t) (Real.exp r • d) i + cutC u (lineC c z (-t)) (Real.exp (-r) • d) i) / 2) ≤
      V - t ^ 2 * g / 4 := by
    have : ∀ i, L i * Real.exp ((cutC u (lineC c z t) (Real.exp r • d) i + cutC u (lineC c z (-t)) (Real.exp (-r) • d) i) / 2) ≤
        L i * Real.exp (cutC u c d i) - L i * proj (u i) d * (t * z i - r) ^ 2 / 4 := fun i => by
      have h3 := pair_real (x := t * z i - r) (h := Real.exp (c i)) (a := proj (u i) d / 2) (by linarith [pn i]) (ho i) (p1 i) (p2 i) (e1 i)
      have e3 : cutC u (lineC c z t) (Real.exp r • d) i = Real.log (Real.exp (c i) * Real.exp (t * z i) - Real.exp r * (proj (u i) d / 2)) := by
        rw [cutC, hp, Real.exp_add]; congr 1; ring
      have e4 : cutC u (lineC c z (-t)) (Real.exp (-r) • d) i =
          Real.log (Real.exp (c i) * Real.exp (-(t * z i)) - Real.exp (-r) * (proj (u i) d / 2)) := by
        rw [cutC, hp, Real.exp_add, neg_mul]; congr 1; ring
      rw [e3, e4, ho.exp_cutC i]
      nlinarith [mul_le_mul_of_nonneg_left h3 (edgeLen_nonneg (α := α) (u := u) (c := cutC u c d) i)]
    refine (Finset.sum_le_sum fun i _ => this i).trans ?_
    rw [Finset.sum_sub_distrib, ← HN.volume_eq_sum, ← Finset.sum_div]
    linarith
  have b4 := b2.trans b3
  rw [Real.sqrt_le_left (by linarith)] at b4
  refine b1.trans (pow_le_pow_left₀ W0 ?_ 2)
  rw [le_div_iff₀ V0]; linarith

end InverseConstants
