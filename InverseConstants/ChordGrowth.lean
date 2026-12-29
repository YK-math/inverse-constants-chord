module

public import InverseConstants.EdgeInt
public import InverseConstants.Smooth
public import InverseConstants.PolarEdge

@[expose] public section

/-!
# Growth of the weight of an edge

The line of the edge `i` is fixed and all other constraints move outwards. Then the edge and all chords through its points
grow, and the derivative of the weight of the edge has an explicit lower bound.
-/

open Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal

namespace InverseConstants

variable {ι : Type} [Fintype ι] {u : ι → Dir} {α : ι → ℝ} {c v : ι → ℝ}

/-- The second end point of the chord through the point `x` of the edge `i`. -/
noncomputable def farEnd (α : ι → ℝ) (i : ι) (K : Set Plane) (x : Plane) (θ : ℝ) : Plane :=
  x + (-sg (Real.sin (α i - θ)) * chord K θ (inner ℝ (unitVec θ) x)) • along θ

omit [Fintype ι] in
lemma wulff_grow (hv : ∀ k, 0 ≤ v k) {t : ℝ} (ht : 0 ≤ t) : wulff u c ⊆ wulff u fun k => c k + t * v k :=
  wulff_mono fun k => by nlinarith [mul_nonneg ht (hv k)]

omit [Fintype ι] in
lemma exp_grow (t : ℝ) (k : ι) :
    Real.exp (c k) + t * (Real.exp (c k) * v k) ≤ Real.exp (c k + t * v k) := by
  rw [Real.exp_add]
  nlinarith [Real.exp_pos (c k), Real.add_one_le_exp (t * v k)]

lemma chord_growth (hα : ∀ k, (α k : Dir) = u k) {i : ι} (hv : ∀ k, 0 ≤ v k) (hvi : v i = 0) {x : Plane}
    (hx : x ∈ wulff u c) (hi : inner ℝ (unitVec (α i)) x = Real.exp (c i)) {θ : ℝ} (hθ : ∀ k, Real.sin (α k - θ) ≠ 0)
    {g : ℝ} (hg : ∀ k, |inner ℝ (unitVec (α k)) (farEnd α i (wulff u c) x θ)| = Real.exp (c k) →
      g ≤ Real.exp (c k) * v k / |Real.sin (α k - θ)|) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), chord (wulff u c) θ (inner ℝ (unitVec θ) x) + t * g ≤
      chord (wulff u fun k => c k + t * v k) θ (inner ℝ (unitVec θ) x) := by
  have hne : (Finset.univ : Finset ι).Nonempty := ⟨i, Finset.mem_univ i⟩
  set D := -sg (Real.sin (α i - θ)) with hD
  set ℓ := chord (wulff u c) θ (inner ℝ (unitVec θ) x) with hℓ
  have hℓ0 := chord_through hα hne hx hi hθ
  rw [← hD, ← hℓ] at hℓ0
  have pos : ∀ k, 0 < |Real.sin (α k - θ)| := fun k => abs_pos.2 (hθ k)
  have habsD : |D| = 1 := by rcases sg_eq (Real.sin (α i - θ)) with h | h <;> rw [hD, h] <;> simp
  have key : ∀ k, ∀ᶠ t in 𝓝[>] (0 : ℝ), ℓ + t * g ≤ (Real.exp (c k + t * v k) -
      sg (D * Real.sin (α k - θ)) * inner ℝ (unitVec (α k)) x) / |Real.sin (α k - θ)| := fun k => by
    have h1 : ℓ ≤ (Real.exp (c k) - sg (D * Real.sin (α k - θ)) * inner ℝ (unitVec (α k)) x) / |Real.sin (α k - θ)| := by
      rw [hℓ0]; exact Finset.inf'_le _ (Finset.mem_univ k)
    have grow : ∀ t : ℝ, 0 < t → (Real.exp (c k) - sg (D * Real.sin (α k - θ)) * inner ℝ (unitVec (α k)) x) /
        |Real.sin (α k - θ)| + t * (Real.exp (c k) * v k / |Real.sin (α k - θ)|) ≤ (Real.exp (c k + t * v k) -
      sg (D * Real.sin (α k - θ)) * inner ℝ (unitVec (α k)) x) / |Real.sin (α k - θ)| := fun t ht => by
      rw [mul_div_assoc', ← add_div]
      gcongr
      linarith [exp_grow (c := c) (v := v) t k]
    rcases h1.eq_or_lt with h | h
    · have hk : |inner ℝ (unitVec (α k)) (farEnd α i (wulff u c) x θ)| = Real.exp (c k) := by
        rw [eq_div_iff (pos k).ne'] at h
        rw [farEnd, ← hD, ← hℓ, inner_add_right, inner_smul_right, inner_unitVec_along,
          ← abs_sg_mul (D * Real.sin (α k - θ))]
        have e : |Real.sin (α k - θ)| = sg (D * Real.sin (α k - θ)) * (D * Real.sin (α k - θ)) := by
          rw [sg_mul_self, abs_mul, habsD, one_mul]
        rw [e] at h
        rw [show sg (D * Real.sin (α k - θ)) * (inner ℝ (unitVec (α k)) x + D * ℓ * Real.sin (α k - θ)) = Real.exp (c k) by
          linear_combination h, abs_of_pos (Real.exp_pos _)]
      filter_upwards [self_mem_nhdsWithin] with t ht
      have := mul_le_mul_of_nonneg_left (hg k hk) (mem_Ioi.1 ht).le
      exact le_trans (by rw [h]; gcongr) (grow t ht)
    · have hc : ContinuousAt (fun t : ℝ => ℓ + t * g) 0 := by fun_prop
      have h2 := hc.eventually (eventually_lt_nhds (b := (Real.exp (c k) - sg (D * Real.sin (α k - θ)) *
        inner ℝ (unitVec (α k)) x) / |Real.sin (α k - θ)|) (by simpa using h))
      filter_upwards [self_mem_nhdsWithin, h2.filter_mono nhdsWithin_le_nhds] with t ht h3
      refine h3.le.trans (le_trans ?_ (grow t ht))
      have := mul_nonneg (mem_Ioi.1 ht).le (div_nonneg (mul_nonneg (Real.exp_pos (c k)).le (hv k)) (pos k).le)
      linarith
  filter_upwards [self_mem_nhdsWithin, eventually_all.2 key] with t ht h
  have hi' : inner ℝ (unitVec (α i)) x = Real.exp (c i + t * v i) := by rw [hvi, mul_zero, add_zero, hi]
  rw [chord_through hα hne (wulff_grow hv (mem_Ioi.1 ht).le hx) hi' hθ, Finset.le_inf'_iff]
  exact fun k _ => h k

/-- The quotients of the powers of the chord length. -/
lemma le_liminf_rpow {ℓ g r : ℝ} {L : ℝ → ℝ} (hℓ : 0 < ℓ) (hg : 0 ≤ g) (hr : 0 ≤ r)
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), ℓ + t * g ≤ L t) {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝[>] 0)) :
    ENNReal.ofReal (r * ℓ ^ (r - 1) * g) ≤ liminf (fun n => ENNReal.ofReal ((L (s n) ^ r - ℓ ^ r) / s n)) atTop := by
  have hd : HasDerivAt (fun t : ℝ => (ℓ + t * g) ^ r) (r * ℓ ^ (r - 1) * g) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => ℓ + t * g) g 0 := by simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const g).const_add ℓ
    have := h1.rpow_const (p := r) (Or.inl (by simpa using hℓ.ne'))
    convert this using 1
    simp; ring
  have h2 := hd.tendsto_slope_zero_right.comp hs
  have h3 : Tendsto (fun n => ENNReal.ofReal (((ℓ + s n * g) ^ r - ℓ ^ r) / s n)) atTop
      (𝓝 (ENNReal.ofReal (r * ℓ ^ (r - 1) * g))) := by
    refine (ENNReal.continuous_ofReal.tendsto _).comp (h2.congr fun n => ?_)
    simp [div_eq_inv_mul]
  rw [← h3.liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [hs.eventually h, hs.eventually self_mem_nhdsWithin] with n h4 h5
  have h5 : 0 < s n := h5
  refine ENNReal.ofReal_le_ofReal ?_
  gcongr

end InverseConstants
