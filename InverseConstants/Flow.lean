/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.RayVar

/-!
# The motion of the sides of an intersection

The horizontal sections of a polygon are intervals. If some of the constraints are relaxed with the speeds given by the
width in the direction of a translation, then the length of the sections grows, and for two directions with the midpoint
`(r₀, 1)` the sum of the growths is bounded from below by the distance of the directions.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal Pointwise

namespace InverseConstants

variable {ι : Type} {g m G G' : ι → ℝ} {I : Finset ι} {h h' r r₀ ρ y b t l : ℝ}

/-! ### The end of a section -/

/-- The smallest of the affine functions `G k - m k * y`. -/
noncomputable def cap (hI : I.Nonempty) (G m : ι → ℝ) (y : ℝ) : ℝ := I.inf' hI fun k => G k - m k * y

lemma continuous_cap (hI : I.Nonempty) (G m : ι → ℝ) : Continuous (cap hI G m) :=
  Continuous.finset_inf'_apply hI fun k _ => by fun_prop

lemma cap_le (hI : I.Nonempty) {k : ι} (hk : k ∈ I) (y : ℝ) : cap hI G m y ≤ G k - m k * y := Finset.inf'_le _ hk

lemma le_cap_iff (hI : I.Nonempty) {a : ℝ} : a ≤ cap hI G m y ↔ ∀ k ∈ I, a ≤ G k - m k * y := Finset.le_inf'_iff hI _

lemma exists_cap (hI : I.Nonempty) (G m : ι → ℝ) (y : ℝ) : ∃ k ∈ I, cap hI G m y = G k - m k * y := Finset.exists_mem_eq_inf' hI _

/-- The points of a section. -/
lemma section_iff (hI : I.Nonempty) (G m : ι → ℝ) (x y : ℝ) :
    (∀ k ∈ I, |x + m k * y| ≤ G k) ↔ -cap hI G m (-y) ≤ x ∧ x ≤ cap hI G m y := by
  rw [neg_le, le_cap_iff, le_cap_iff, ← forall₂_and]
  refine forall₂_congr fun k _ => ?_
  rw [abs_le]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- If every constraint is relaxed by `a`, then the end of the section moves at least by `a`. -/
lemma cap_add_le (hI : I.Nonempty) {a : ℝ} (h : ∀ k ∈ I, G k + a ≤ G' k) (y : ℝ) : cap hI G m y + a ≤ cap hI G' m y :=
  (le_cap_iff hI).2 fun k hk => by linarith [cap_le hI hk y (G := G) (m := m), h k hk]

lemma cap_shift (hI : I.Nonempty) (g m : ι → ℝ) (hh : 0 ≤ h) (r y : ℝ) :
    cap hI (fun k => g k - h * |r + m k|) m y = min (cap hI g m (y + h) - r * h) (cap hI g m (y - h) + r * h) := by
  refine le_antisymm (le_min ?_ ?_) ?_
  · rw [le_sub_iff_add_le, le_cap_iff]
    intro k hk
    have := cap_le hI hk y (G := fun k => g k - h * |r + m k|) (m := m)
    have := mul_le_mul_of_nonneg_left (le_abs_self (r + m k)) hh
    linarith
  · rw [← sub_le_iff_le_add, le_cap_iff]
    intro k hk
    have := cap_le hI hk y (G := fun k => g k - h * |r + m k|) (m := m)
    have := mul_le_mul_of_nonneg_left (neg_abs_le (r + m k)) hh
    linarith
  · rw [le_cap_iff]
    intro k hk
    have h1 := cap_le hI hk (y + h) (G := g) (m := m)
    have h2 := cap_le hI hk (y - h) (G := g) (m := m)
    rcases abs_cases (r + m k) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by linarith)

/-- **One side of a section, for two directions.** -/
lemma cap_pair (hI : I.Nonempty) (g m : ι → ℝ) (hh' : 0 < h') (hh : h' < h) (r₀ ρ y : ℝ) :
    2 * ρ * (h - h') ≤
      (cap hI (fun k => g k - h' * |r₀ + ρ + m k|) m y - cap hI (fun k => g k - h * |r₀ + ρ + m k|) m y) +
        (cap hI (fun k => g k - h' * |r₀ - ρ + m k|) m y - cap hI (fun k => g k - h * |r₀ - ρ + m k|) m y) := by
  have h0 : 0 < h := hh'.trans hh
  set R := cap hI g m with hR
  set D := (R (y + h') - R (y - h')) / (2 * h') with hD
  have eD : R (y + h') - R (y - h') = D * (2 * h') := by rw [hD]; field_simp
  have c1 : R (y + h) ≤ R (y + h') + D * (h - h') := by
    obtain ⟨k, hk, e⟩ := exists_cap hI g m (y + h')
    have a1 := cap_le hI hk (y + h) (G := g) (m := m)
    have a2 := cap_le hI hk (y - h') (G := g) (m := m)
    rw [← hR] at e a1 a2
    have a3 : D ≥ -m k := by
      have : -m k * (2 * h') ≤ D * (2 * h') := by rw [← eD]; linarith
      exact le_of_mul_le_mul_right this (by linarith)
    nlinarith
  have c2 : R (y - h) ≤ R (y - h') - D * (h - h') := by
    obtain ⟨k, hk, e⟩ := exists_cap hI g m (y - h')
    have a1 := cap_le hI hk (y - h) (G := g) (m := m)
    have a2 := cap_le hI hk (y + h') (G := g) (m := m)
    rw [← hR] at e a1 a2
    have a3 : D ≤ -m k := by
      have : D * (2 * h') ≤ -m k * (2 * h') := by rw [← eD]; linarith
      exact le_of_mul_le_mul_right this (by linarith)
    nlinarith
  have key : ∀ r, (h - h') * |r - D| ≤ cap hI (fun k => g k - h' * |r + m k|) m y - cap hI (fun k => g k - h * |r + m k|) m y := fun r => by
    rw [cap_shift hI g m hh'.le, cap_shift hI g m h0.le, ← hR]
    rcases le_total D r with hr | hr
    · have e1 : min (R (y + h') - r * h') (R (y - h') + r * h') = R (y + h') - r * h' := min_eq_left (by nlinarith)
      rw [abs_of_nonneg (by linarith), e1]
      have := min_le_left (R (y + h) - r * h) (R (y - h) + r * h)
      nlinarith
    · have e1 : min (R (y + h') - r * h') (R (y - h') + r * h') = R (y - h') + r * h' := min_eq_right (by nlinarith)
      rw [abs_of_nonpos (by linarith), e1]
      have := min_le_right (R (y + h) - r * h) (R (y - h) + r * h)
      nlinarith
  have k1 := key (r₀ + ρ)
  have k2 := key (r₀ - ρ)
  have k3 : 2 * ρ ≤ |r₀ + ρ - D| + |r₀ - ρ - D| := by
    have := le_abs_self (r₀ + ρ - D); have := neg_abs_le (r₀ - ρ - D); linarith
  nlinarith [mul_le_mul_of_nonneg_left k3 (sub_nonneg.2 hh.le)]

/-! ### The areas -/

/-- The growth of the area is at least the growth of the sections in a band. -/
lemma band_volume {A B : Set (ℝ × ℝ)} (mA : MeasurableSet A) (mB : MeasurableSet B) (AB : A ⊆ B) (fB : volume B ≠ ∞) {f g : ℝ → ℝ}
    (cf : Continuous f) (cg : Continuous g) (hb : 0 ≤ b) (hf : ∀ y ∈ Icc (-b) b, ∀ x, (x, y) ∈ A → -f (-y) ≤ x ∧ x ≤ f y)
    (hg : ∀ y ∈ Icc (-b) b, ∀ x, -g (-y) ≤ x → x ≤ g y → (x, y) ∈ B) (fg : ∀ y ∈ Icc (-b) b, f y ≤ g y)
    (f0 : ∀ y ∈ Icc (-b) b, 0 ≤ f y + f (-y)) :
    (volume A).toReal + 2 * ∫ y in (-b)..b, (g y - f y) ≤ (volume B).toReal := by
  have fA : volume A ≠ ∞ := ((measure_mono AB).trans_lt fB.lt_top).ne
  have neg : ∀ y ∈ Icc (-b) b, -y ∈ Icc (-b) b := fun y hy => ⟨by linarith [hy.2], by linarith [hy.1]⟩
  set F : ℝ → ℝ := fun y => (g y - f y) + (g (-y) - f (-y)) with hF
  have F0 : ∀ y ∈ Icc (-b) b, 0 ≤ F y := fun y hy => add_nonneg (sub_nonneg.2 (fg y hy)) (sub_nonneg.2 (fg _ (neg y hy)))
  have cF : Continuous F := by fun_prop
  have h1 : ENNReal.ofReal (∫ y in Icc (-b) b, F y) ≤ volume (B \ A) := by
    rw [ofReal_integral_eq_lintegral_ofReal cF.integrableOn_Icc ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ F0)),
      Measure.volume_eq_prod, Measure.prod_apply_symm (mB.diff mA)]
    refine (setLIntegral_mono' measurableSet_Icc fun y hy => ?_).trans (setLIntegral_le_lintegral _ _)
    calc ENNReal.ofReal (F y) = volume (Icc (-g (-y)) (g y)) - volume (Icc (-f (-y)) (f y)) := by
          rw [Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_sub _ (by linarith [f0 y hy])]
          congr 1; rw [hF]; ring
      _ ≤ volume (Icc (-g (-y)) (g y) \ Icc (-f (-y)) (f y)) := le_measure_sdiff
      _ ≤ volume ((fun x => (x, y)) ⁻¹' (B \ A)) :=
        measure_mono fun x hx => show (x, y) ∈ B \ A from ⟨hg y hy x hx.1.1 hx.1.2, fun h => hx.2 (hf y hy x h)⟩
  have h2 : ∫ y in Icc (-b) b, F y = 2 * ∫ y in (-b)..b, (g y - f y) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith), hF]
    have c1 : Continuous fun y => g y - f y := by fun_prop
    have c2 : Continuous fun y => g (-y) - f (-y) := by fun_prop
    rw [intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
      intervalIntegral.integral_comp_neg fun y => g y - f y, neg_neg]
    ring
  rw [h2] at h1
  have h3 := (ENNReal.ofReal_le_iff_le_toReal ((measure_mono sdiff_subset).trans_lt fB.lt_top).ne).1 h1
  have h4 : volume B = volume A + volume (B \ A) := by rw [measure_add_sdiff mA.nullMeasurableSet, union_eq_self_of_subset_left AB]
  rw [h4, ENNReal.toReal_add fA ((measure_mono sdiff_subset).trans_lt fB.lt_top).ne]
  linarith

/-! ### The relaxed polygons -/

/-- Coordinates of the plane. -/
structure Coords (ψ : Plane → ℝ × ℝ) (pt : ℝ × ℝ → Plane) : Prop where
  mp : MeasurePreserving ψ
  meas : Measurable pt
  inv : ∀ x, pt (ψ x) = x

section Relax

variable [Fintype ι] {u : ι → Dir} {α c c₁ c₂ A v v₁ v₂ : ι → ℝ} {ψ : Plane → ℝ × ℝ} {pt : ℝ × ℝ → Plane}

open Classical in
/-- The polygon with the constraints of `I` relaxed with the speeds `A k * v k`. -/
noncomputable def relax (I : Finset ι) (c A v : ι → ℝ) (t : ℝ) (k : ι) : ℝ := if k ∈ I then Real.log (Real.exp (c k) + t * (A k * v k)) else c k

/-- The constraints outside of `I` do not matter in the band `|y| ≤ b`. -/
def Inactive (u : ι → Dir) (pt : ℝ × ℝ → Plane) (I : Finset ι) (c A m : ι → ℝ) (b : ℝ) : Prop :=
  ∃ τ > 0, ∀ y ∈ Icc (-b) b, ∀ x, (∀ k ∈ I, |x + m k * y| ≤ Real.exp (c k) / A k + τ) → ∀ k ∉ I, proj (u k) (pt (x, y)) ≤ Real.exp (c k)

omit [Fintype ι] in
lemma exp_relax (hA : ∀ k ∈ I, 0 < A k) (hv : ∀ k ∈ I, 0 ≤ v k) (ht : 0 ≤ t) {k : ι} (hk : k ∈ I) :
    Real.exp (relax I c A v t k) = Real.exp (c k) + t * (A k * v k) := by
  rw [relax, ite_eq_left hk, Real.exp_log]
  have := hA k hk; have := hv k hk; positivity

lemma relax_volume (C : Coords ψ pt) (H : IsNet α u c) (hI : I.Nonempty) (hA : ∀ k ∈ I, 0 < A k)
    (hp : ∀ k ∈ I, ∀ p : ℝ × ℝ, proj (u k) (pt p) = A k * |p.1 + m k * p.2|) (hb : 0 ≤ b) (hin : ∀ y ∈ Icc (-b) b, pt (0, y) ∈ wulff u c)
    (ho : Inactive u pt I c A m b) (hv : ∀ k ∈ I, 0 ≤ v k) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), (volume (wulff u c)).toReal + 2 * ∫ y in (-b)..b,
      (cap hI (fun k => Real.exp (c k) / A k + t * v k) m y - cap hI (fun k => Real.exp (c k) / A k) m y) ≤
        (volume (wulff u (relax I c A v t))).toReal := by
  obtain ⟨τ, hτ, ho⟩ := ho
  have e1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ k, t * v k < τ := by
    rw [eventually_all]; intro k
    have : ContinuousAt (fun t : ℝ => t * v k) 0 := Continuous.continuousAt (by fun_prop)
    exact nhdsWithin_le_nhds (this.eventually (gt_mem_nhds (by simpa using hτ)))
  filter_upwards [e1, self_mem_nhdsWithin] with t h1 h2
  have t0 : 0 < t := h2
  have vol : ∀ c' : ι → ℝ, IsNet α u c' → volume (pt ⁻¹' wulff u c') = volume (wulff u c') := fun c' H' => by
    rw [← C.mp.measure_preimage (C.meas H'.isBody.measurableSet).nullMeasurableSet, ← preimage_comp]
    congr 1; ext x; simp [C.inv]
  have Ht : IsNet α u (relax I c A v t) := H.congr _
  have mI : ∀ k ∈ I, ∀ x y a : ℝ, proj (u k) (pt (x, y)) ≤ A k * a ↔ |x + m k * y| ≤ a := fun k hk x y a => by
    rw [hp k hk, mul_le_mul_iff_right₀ (hA k hk)]
  have eA : ∀ k ∈ I, Real.exp (c k) = A k * (Real.exp (c k) / A k) := fun k hk => (mul_div_cancel₀ _ (hA k hk).ne').symm
  have eB : ∀ k ∈ I, Real.exp (relax I c A v t k) = A k * (Real.exp (c k) / A k + t * v k) := fun k hk => by
    rw [exp_relax hA hv t0.le hk]; have := hA k hk; field_simp
  have tv : ∀ k ∈ I, 0 ≤ t * v k := fun k hk => mul_nonneg t0.le (hv k hk)
  rw [← vol c H, ← vol _ Ht]
  refine band_volume (C.meas H.isBody.measurableSet) (C.meas Ht.isBody.measurableSet) (preimage_mono (wulff_mono fun k => ?_))
    (by rw [vol _ Ht]; exact Ht.isBody.volume_ne_top) (continuous_cap _ _ _) (continuous_cap _ _ _) hb (fun y hy x hx => ?_) (fun y hy x a1 a2 => ?_)
    (fun y hy => ?_) fun y hy => ?_
  · by_cases hk : k ∈ I
    · rw [← Real.exp_le_exp, exp_relax hA hv t0.le hk]
      have := hA k hk; have := hv k hk
      have : 0 ≤ t * (A k * v k) := by positivity
      linarith
    · rw [relax, ite_eq_right hk]
  · refine (section_iff hI _ _ x y).1 fun k hk => ?_
    rw [← mI k hk, ← eA k hk]; exact hx k
  · have a3 := (section_iff hI _ _ x y).2 ⟨a1, a2⟩
    intro k
    by_cases hk : k ∈ I
    · rw [eB k hk, mI k hk]; exact a3 k hk
    · rw [relax, ite_eq_right hk]
      exact ho y hy x (fun k hk => (a3 k hk).trans (by linarith [h1 k])) k hk
  · have := cap_add_le hI (G := fun k => Real.exp (c k) / A k) (G' := fun k => Real.exp (c k) / A k + t * v k) (m := m) (a := 0)
      (fun k hk => by linarith [tv k hk]) y
    rwa [add_zero] at this
  · have := (section_iff hI (fun k => Real.exp (c k) / A k) m 0 y).1 fun k hk => by
      rw [← mI k hk, ← eA k hk]; exact hin y hy k
    linarith [this.1, this.2]

lemma relax_deriv (H : IsNet α u c) :
    Tendsto (fun t => ((volume (wulff u (relax I c A v t))).toReal - (volume (wulff u c)).toReal) / t) (𝓝[>] 0)
      (𝓝 (2 * ∑ k ∈ I, edgeLen α u c k * (A k * v k))) := by
  classical
  have r0 : relax I c A v 0 = c := by funext k; by_cases hk : k ∈ I <;> simp [relax, hk]
  have d0 : ∀ k, HasDerivAt (fun t : ℝ => Real.exp (c k) + t * (A k * v k)) (A k * v k) 0 := fun k => by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (A k * v k)).const_add (Real.exp (c k))
  have hd : ∀ k, HasDerivAt (fun t => relax I c A v t k) (if k ∈ I then A k * v k / Real.exp (c k) else 0) 0 := fun k => by
    by_cases hk : k ∈ I
    · have := (d0 k).log (by simp)
      simpa [relax, hk] using this
    · simpa [relax, hk] using hasDerivAt_const (0 : ℝ) (c k)
  have hd' : ∀ k, HasDerivAt (fun t => Real.exp (relax I c A v t k)) (if k ∈ I then A k * v k else 0) 0 := fun k => by
    refine (hd k).exp.congr_deriv ?_
    rw [congrFun r0 k]
    by_cases hk : k ∈ I
    · rw [ite_eq_left hk, ite_eq_left hk]; field_simp
    · rw [ite_eq_right hk, ite_eq_right hk, mul_zero]
  have := H.hasDerivAt_volume r0 (continuousAt_pi.2 fun k => (hd k).continuousAt) hd'
  have T := (hasDerivAt_iff_tendsto_slope.1 this).mono_left (nhdsGT_le_nhdsNE 0)
  have e : 2 * ∑ k, edgeLen α u c k * (if k ∈ I then A k * v k else 0) = 2 * ∑ k ∈ I, edgeLen α u c k * (A k * v k) := by
    congr 1
    simp only [mul_ite, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
  rw [e] at T
  refine T.congr fun t => ?_
  rw [slope_def_field, r0, sub_zero]

/-- **The motion of the sides, one direction.** -/
theorem flow_single (C : Coords ψ pt) (H : IsNet α u c) (hI : I.Nonempty) (hA : ∀ k ∈ I, 0 < A k)
    (hp : ∀ k ∈ I, ∀ p : ℝ × ℝ, proj (u k) (pt p) = A k * |p.1 + m k * p.2|) (hb : 0 ≤ b) (hin : ∀ y ∈ Icc (-b) b, pt (0, y) ∈ wulff u c)
    (ho : Inactive u pt I c A m b) (hl : 0 ≤ l) (hv : ∀ k ∈ I, l ≤ v k) : 2 * b * l ≤ ∑ k ∈ I, edgeLen α u c k * (A k * v k) := by
  have T := relax_deriv (I := I) (A := A) (v := v) H
  have E := relax_volume C H hI hA hp hb hin ho fun k hk => hl.trans (hv k hk)
  have : 2 * (2 * b * l) ≤ 2 * ∑ k ∈ I, edgeLen α u c k * (A k * v k) := by
    refine ge_of_tendsto T ?_
    filter_upwards [E, self_mem_nhdsWithin] with t ht t0
    have t0 : 0 < t := t0
    rw [le_div_iff₀ t0]
    have : ∫ _ in (-b)..b, t * l ≤ ∫ y in (-b)..b,
        (cap hI (fun k => Real.exp (c k) / A k + t * v k) m y - cap hI (fun k => Real.exp (c k) / A k) m y) := by
      refine intervalIntegral.integral_mono_on (by linarith) (Continuous.intervalIntegrable (by fun_prop) _ _)
        (((continuous_cap _ _ _).sub (continuous_cap _ _ _)).intervalIntegrable _ _) fun y _ => ?_
      rw [le_sub_iff_add_le, add_comm]
      exact cap_add_le hI (fun k hk => by have := mul_le_mul_of_nonneg_left (hv k hk) t0.le; linarith) y
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  linarith

/-- **The motion of the sides, two directions.** -/
theorem flow_pair (C : Coords ψ pt) (H₁ : IsNet α u c₁) (H₂ : IsNet α u c₂) (hI : I.Nonempty) (hA : ∀ k ∈ I, 0 < A k)
    (hp : ∀ k ∈ I, ∀ p : ℝ × ℝ, proj (u k) (pt p) = A k * |p.1 + m k * p.2|) (hb : 0 ≤ b) (hin₁ : ∀ y ∈ Icc (-b) b, pt (0, y) ∈ wulff u c₁)
    (hin₂ : ∀ y ∈ Icc (-b) b, pt (0, y) ∈ wulff u c₂) (ho₁ : Inactive u pt I c₁ A m b) (ho₂ : Inactive u pt I c₂ A m b) (hh : 0 < h)
    (h₁ : ∀ k ∈ I, Real.exp (c₁ k) / A k = g k - h * |r₀ + ρ + m k|) (h₂ : ∀ k ∈ I, Real.exp (c₂ k) / A k = g k - h * |r₀ - ρ + m k|) :
    4 * b * ρ ≤ ∑ k ∈ I, edgeLen α u c₁ k * (A k * |r₀ + ρ + m k|) + ∑ k ∈ I, edgeLen α u c₂ k * (A k * |r₀ - ρ + m k|) := by
  have T := (relax_deriv (I := I) (A := A) (v := fun k => |r₀ + ρ + m k|) H₁).add (relax_deriv (I := I) (A := A) (v := fun k => |r₀ - ρ + m k|) H₂)
  have E₁ := relax_volume (v := fun k => |r₀ + ρ + m k|) C H₁ hI hA hp hb hin₁ ho₁ fun k hk => abs_nonneg _
  have E₂ := relax_volume (v := fun k => |r₀ - ρ + m k|) C H₂ hI hA hp hb hin₂ ho₂ fun k hk => abs_nonneg _
  have : 2 * (4 * b * ρ) ≤ 2 * ∑ k ∈ I, edgeLen α u c₁ k * (A k * |r₀ + ρ + m k|) + 2 * ∑ k ∈ I, edgeLen α u c₂ k * (A k * |r₀ - ρ + m k|) := by
    refine ge_of_tendsto T ?_
    filter_upwards [E₁, E₂, Ioo_mem_nhdsGT hh] with t e₁ e₂ ht
    have t0 := ht.1
    rw [← add_div, le_div_iff₀ t0]
    have cc : ∀ {G G' : ι → ℝ}, (∀ k ∈ I, G k = G' k) → cap hI G m = cap hI G' m := fun {G G'} hG => by
      funext y; exact Finset.inf'_congr hI rfl fun k hk => by rw [hG k hk]
    have a1 : cap hI (fun k => Real.exp (c₁ k) / A k + t * |r₀ + ρ + m k|) m = cap hI (fun k => g k - (h - t) * |r₀ + ρ + m k|) m :=
      cc fun k hk => by simp only [h₁ k hk]; ring
    have a2 : cap hI (fun k => Real.exp (c₂ k) / A k + t * |r₀ - ρ + m k|) m = cap hI (fun k => g k - (h - t) * |r₀ - ρ + m k|) m :=
      cc fun k hk => by simp only [h₂ k hk]; ring
    have a3 : cap hI (fun k => Real.exp (c₁ k) / A k) m = cap hI (fun k => g k - h * |r₀ + ρ + m k|) m := cc h₁
    have a4 : cap hI (fun k => Real.exp (c₂ k) / A k) m = cap hI (fun k => g k - h * |r₀ - ρ + m k|) m := cc h₂
    rw [a1, a3] at e₁
    rw [a2, a4] at e₂
    have i1 : ∀ G G' : ι → ℝ, IntervalIntegrable (fun y => cap hI G m y - cap hI G' m y) volume (-b) b := fun G G' =>
      ((continuous_cap _ _ _).sub (continuous_cap _ _ _)).intervalIntegrable _ _
    have : ∫ _ in (-b)..b, 2 * ρ * t ≤ (∫ y in (-b)..b, (cap hI (fun k => g k - (h - t) * |r₀ + ρ + m k|) m y - cap hI (fun k => g k - h * |r₀ + ρ + m k|) m y)) +
        ∫ y in (-b)..b, (cap hI (fun k => g k - (h - t) * |r₀ - ρ + m k|) m y - cap hI (fun k => g k - h * |r₀ - ρ + m k|) m y) := by
      rw [← intervalIntegral.integral_add (i1 _ _) (i1 _ _)]
      refine intervalIntegral.integral_mono_on (by linarith) (Continuous.intervalIntegrable (by fun_prop) _ _) ((i1 _ _).add (i1 _ _)) fun y _ => ?_
      have := cap_pair hI g m (h' := h - t) (h := h) (by linarith [ht.2]) (by linarith) r₀ ρ y
      rwa [show h - (h - t) = t by ring] at this
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  linarith

end Relax

end InverseConstants
