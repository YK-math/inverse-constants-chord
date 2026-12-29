module

public import Mathlib
public import InverseConstants.Defs

@[expose] public section

/-!
# One-variable calculus

A second order expansion, and a criterion for `φ + a t² / 2` to be concave when `φ` has at every interior point a smooth
local majorant that touches it and has second derivative at most `-a`.
-/

open Set Filter Topology

namespace InverseConstants

lemma iteratedDeriv_two (h : ℝ → ℝ) : iteratedDeriv 2 h = deriv (deriv h) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]

lemma twiceDiffAt_of_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : E → ℝ} {c : E}
    (h : ContDiffAt ℝ 2 G c) : TwiceDiffAt G c :=
  ⟨(h.eventually (by simp)).mono fun _ hx => hx.differentiableAt (by simp),
    (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by decide)⟩

lemma TwiceDiffAt.deriv {h : ℝ → ℝ} {t : ℝ} (hh : TwiceDiffAt h t) : DifferentiableAt ℝ (deriv h) t := by
  have : _root_.deriv h = fun s => fderiv ℝ h s 1 := by funext s; exact fderiv_apply_one_eq_deriv.symm
  rw [this]
  exact hh.second.clm_apply (differentiableAt_const _)

lemma TwiceDiffAt.add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G G' : E → ℝ} {c : E} (h : TwiceDiffAt G c)
    (h' : TwiceDiffAt G' c) : TwiceDiffAt (G + G') c := by
  refine ⟨(h.near.and h'.near).mono fun x hx => hx.1.add hx.2, (h.second.add h'.second).congr_of_eventuallyEq ?_⟩
  exact (h.near.and h'.near).mono fun x hx => fderiv_add hx.1 hx.2

lemma TwiceDiffAt.iteratedDeriv_add {g r : ℝ → ℝ} {t : ℝ} (h : TwiceDiffAt g t) (h' : TwiceDiffAt r t) :
    iteratedDeriv 2 (g + r) t = iteratedDeriv 2 g t + iteratedDeriv 2 r t := by
  simp only [iteratedDeriv_two]
  have e : _root_.deriv (g + r) =ᶠ[𝓝 t] _root_.deriv g + _root_.deriv r :=
    (h.near.and h'.near).mono fun x hx => deriv_add hx.1 hx.2
  rw [e.deriv_eq, deriv_add h.deriv h'.deriv]

/-- Second order expansion at the origin. -/
lemma tendsto_taylor_two {h : ℝ → ℝ} (hh : TwiceDiffAt h 0) :
    Tendsto (fun t => (h t - h 0 - deriv h 0 * t) / t ^ 2) (𝓝[≠] 0) (𝓝 (iteratedDeriv 2 h 0 / 2)) := by
  have hd : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ h t := hh.near
  have h2 : HasDerivAt (deriv h) (iteratedDeriv 2 h 0) 0 := by
    rw [iteratedDeriv_two]; exact hh.deriv.hasDerivAt
  have hs := h2.tendsto_slope
  refine HasDerivAt.lhopital_zero_nhdsNE (f' := fun t => deriv h t - deriv h 0) (g' := fun t => 2 * t) ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [hd.filter_mono nhdsWithin_le_nhds] with t ht
    have := (ht.hasDerivAt.sub_const (h 0)).sub ((hasDerivAt_id' t).const_mul (deriv h 0))
    rw [mul_one] at this
    exact this
  · filter_upwards with t
    simpa using hasDerivAt_pow 2 t
  · filter_upwards [self_mem_nhdsWithin] with t ht
    simpa using ht
  · have : ContinuousAt (fun t => h t - h 0 - deriv h 0 * t) 0 := by
      have := hd.self_of_nhds.continuousAt; fun_prop
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  · have : ContinuousAt (fun t : ℝ => t ^ 2) 0 := by fun_prop
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  · refine (hs.div_const 2).congr fun t => ?_
    rw [slope_def_field, sub_zero]
    ring

/-- The symmetric-free second difference used for midpoints. -/
lemma tendsto_midpoint {h : ℝ → ℝ} (hh : TwiceDiffAt h 0) :
    Tendsto (fun t => 8 * (h (t / 2) - (h 0 + h t) / 2) / t ^ 2) (𝓝[≠] 0) (𝓝 (-iteratedDeriv 2 h 0)) := by
  have h1 := tendsto_taylor_two hh
  have hhalf : Tendsto (fun t : ℝ => t / 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : ContinuousAt (fun t : ℝ => t / 2) 0 := by fun_prop
      simpa using this.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa using ht
  have h2 := ((h1.comp hhalf).const_mul 2).sub (h1.const_mul 4)
  have : 2 * (iteratedDeriv 2 h 0 / 2) - 4 * (iteratedDeriv 2 h 0 / 2) = -iteratedDeriv 2 h 0 := by ring
  rw [this] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht : t ≠ 0 := ht
  simp only [Function.comp]
  field_simp
  ring

/-- At a local minimum the second derivative is nonnegative. -/
lemma iteratedDeriv_two_nonneg_of_isLocalMin {h : ℝ → ℝ} {t : ℝ} (hh : TwiceDiffAt h t) (hm : IsLocalMin h t) :
    0 ≤ iteratedDeriv 2 h t := by
  have hh' : TwiceDiffAt (fun s => h (t + s)) 0 := by
    have hl : Tendsto (fun s : ℝ => t + s) (𝓝 0) (𝓝 t) := by
      have : ContinuousAt (fun s : ℝ => t + s) 0 := by fun_prop
      simpa using this.tendsto
    refine ⟨(hl.eventually hh.near).mono fun s hs => hs.comp s (by fun_prop), ?_⟩
    have e : fderiv ℝ (fun s => h (t + s)) = fun s => fderiv ℝ h (t + s) := by
      funext s; exact fderiv_comp_add_left t
    have h0 : DifferentiableAt ℝ (fderiv ℝ h) (t + 0) := by rw [add_zero]; exact hh.second
    rw [e]
    exact h0.comp (0 : ℝ) (by fun_prop : DifferentiableAt ℝ (fun s : ℝ => t + s) 0)
  have hT := tendsto_taylor_two hh'
  have e1 : iteratedDeriv 2 (fun s => h (t + s)) 0 = iteratedDeriv 2 h t := by
    simpa using congrFun (iteratedDeriv_comp_const_add 2 h t) 0
  have e2 : deriv (fun s => h (t + s)) 0 = 0 := by
    rw [deriv_comp_const_add, add_zero]; exact hm.deriv_eq_zero
  rw [e1, e2] at hT
  have hm' : ∀ᶠ s in 𝓝[≠] (0 : ℝ), h t ≤ h (t + s) := by
    have hc : Tendsto (fun s : ℝ => t + s) (𝓝 0) (𝓝 t) := by
      have : ContinuousAt (fun s : ℝ => t + s) 0 := by fun_prop
      simpa using this.tendsto
    exact (hc.eventually hm).filter_mono nhdsWithin_le_nhds
  have := ge_of_tendsto hT (by
    filter_upwards [hm'] with s hs
    have : 0 ≤ h (t + s) - h (t + 0) - 0 * s := by simpa using hs
    positivity)
  linarith

/-- **Concavity from touching majorants.** -/
lemma concaveOn_of_touching {φ : ℝ → ℝ} {a : ℝ} (hc : ContinuousOn φ (Icc 0 1))
    (ht : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ g : ℝ → ℝ, TwiceDiffAt g t ∧ g t = φ t ∧ (∀ᶠ s in 𝓝 t, φ s ≤ g s) ∧
      iteratedDeriv 2 g t ≤ -a) :
    ConcaveOn ℝ (Icc 0 1) fun t => φ t + a * t ^ 2 / 2 := by
  refine LinearOrder.concaveOn_of_lt (convex_Icc 0 1) fun y hy x hx hxy q p hq hp hpq => ?_
  simp only [smul_eq_mul]
  by_contra hlt
  push Not at hlt
  set ψ : ℝ → ℝ := fun t => φ t + a * t ^ 2 / 2 with hψ
  set z := q * y + p * x with hz
  replace hlt : ψ z < q * ψ y + p * ψ x := hlt
  have hq' : q = 1 - p := by linarith
  have hxz : x < z := by rw [hz, hq']; nlinarith
  have hzy : z < y := by rw [hz, hq']; nlinarith
  set k := (ψ y - ψ x) / (y - x) with hk
  have hyx : 0 < y - x := by linarith
  have hkz : q * ψ y + p * ψ x = ψ x + k * (z - x) := by
    rw [hk, hz, hq']; field_simp; ring
  set gap := ψ x + k * (z - x) - ψ z with hgap
  have hgap0 : 0 < gap := by rw [hgap, ← hkz]; linarith
  set e := gap / (2 * (z - x) * (y - z)) with he
  have hzx' : 0 < z - x := by linarith
  have hyz' : 0 < y - z := by linarith
  have he0 : 0 < e := by positivity
  set h : ℝ → ℝ := fun t => ψ t - (ψ x + k * (t - x)) - e * ((t - x) * (t - y)) with hh
  have hsub : Icc x y ⊆ Icc 0 1 := Icc_subset_Icc hx.1 hy.2
  have hcont : ContinuousOn h (Icc x y) := by
    have := hc.mono hsub
    simp only [hh, hψ]
    fun_prop
  obtain ⟨t, htm, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨x, left_mem_Icc.2 hxy.le⟩ hcont
  have hzneg : h z < 0 := by
    have : e * ((z - x) * (z - y)) = -(gap / 2) := by rw [he]; field_simp; ring
    simp only [hh]; rw [this]; linarith
  have htneg : h t < 0 := (hmin ⟨hxz.le, hzy.le⟩ : h t ≤ h z).trans_lt hzneg
  have hx0 : h x = 0 := by simp [hh]
  have hy0 : h y = 0 := by
    have : k * (y - x) = ψ y - ψ x := by rw [hk]; field_simp
    simp only [hh, sub_self, mul_zero, sub_zero]; linarith
  have htx : t ≠ x := by rintro rfl; linarith
  have hty : t ≠ y := by rintro rfl; linarith
  have htI : t ∈ Ioo x y := ⟨lt_of_le_of_ne htm.1 htx.symm, lt_of_le_of_ne htm.2 hty⟩
  obtain ⟨g, hg, hgt, hgm, hg2⟩ := ht t ⟨hx.1.trans_lt htI.1, htI.2.trans_le hy.2⟩
  set r : ℝ → ℝ := fun s => a * s ^ 2 / 2 - (ψ x + k * (s - x)) - e * ((s - x) * (s - y)) with hr
  have hrC : TwiceDiffAt r t := twiceDiffAt_of_contDiffAt (by
    have : ContDiff ℝ 2 r := by simp only [hr]; fun_prop
    exact this.contDiffAt)
  have hmin' : IsLocalMin (g + r) t := by
    filter_upwards [hgm, Icc_mem_nhds htI.1 htI.2] with s hs hsI
    have h1 : h t ≤ h s := hmin hsI
    simp only [Pi.add_apply, hr, hgt]
    simp only [hh, hψ] at h1
    simp only [hψ]
    linarith
  have h2 : 0 ≤ iteratedDeriv 2 (g + r) t := iteratedDeriv_two_nonneg_of_isLocalMin (hg.add hrC) hmin'
  rw [hg.iteratedDeriv_add hrC] at h2
  have hr2 : iteratedDeriv 2 r t = a - 2 * e := by
    have d1 : deriv r = fun s => a * s - k - e * (2 * s - x - y) := by
      funext s
      have : HasDerivAt r (a * (2 * s) / 2 - (k * 1) - e * (1 * (s - y) + (s - x) * 1)) s := by
        have h0 := hasDerivAt_id' s
        have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
        exact (((hp.const_mul a).div_const 2).sub (((h0.sub_const x).const_mul k).const_add (ψ x))).sub
          (((h0.sub_const x).mul (h0.sub_const y)).const_mul e)
      rw [this.deriv]; ring
    rw [iteratedDeriv_two, d1]
    have : HasDerivAt (fun s => a * s - k - e * (2 * s - x - y)) (a * 1 - e * (2 * 1)) t := by
      have h0 := hasDerivAt_id' t
      exact ((h0.const_mul a).sub_const k).sub ((((h0.const_mul 2).sub_const x).sub_const y).const_mul e)
    rw [this.deriv]; ring
  rw [hr2] at h2
  linarith

/-- Uniform limits of concave functions are concave. -/
lemma concaveOn_of_approx {s : Set ℝ} (hs : Convex ℝ s) {f : ℝ → ℝ}
    (h : ∀ e > 0, ∃ F : ℝ → ℝ, ConcaveOn ℝ s F ∧ ∀ t ∈ s, |F t - f t| ≤ e) : ConcaveOn ℝ s f := by
  refine ⟨hs, fun x hx y hy p q hp hq hpq => ?_⟩
  refine le_of_forall_pos_le_add fun e he => ?_
  obtain ⟨F, hF, hFf⟩ := h (e / 2) (by positivity)
  have h1 := hF.2 hx hy hp hq hpq
  have h2 := abs_le.1 (hFf x hx)
  have h3 := abs_le.1 (hFf y hy)
  have h4 := abs_le.1 (hFf _ (hs hx hy hp hq hpq))
  simp only [smul_eq_mul] at *
  nlinarith [mul_le_mul_of_nonneg_left h2.1 hp, mul_le_mul_of_nonneg_left h3.1 hq]

/-- For a concave function on `[0,1]` the derivative at `0` is at least the derivative at `1`. -/
lemma deriv_one_le_deriv_zero {f : ℝ → ℝ} {a b : ℝ} (hf : ConcaveOn ℝ (Icc 0 1) f) (h0 : HasDerivAt f a 0)
    (h1 : HasDerivAt f b 1) : b ≤ a := by
  have e0 : f 1 - f 0 ≤ a := by
    have ht : Tendsto (slope f 0) (𝓝[>] 0) (𝓝 a) :=
      h0.tendsto_slope.mono_left (nhdsWithin_mono _ fun x hx => ne_of_gt hx)
    refine ge_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with t ht
    have := hf.2 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) (sub_nonneg.2 ht.2.le) ht.1.le (by ring)
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at this
    rw [slope_def_field, le_div_iff₀ (by simpa using ht.1)]
    linarith
  have e1 : b ≤ f 1 - f 0 := by
    have ht : Tendsto (slope f 1) (𝓝[<] 1) (𝓝 b) :=
      h1.tendsto_slope.mono_left (nhdsWithin_mono _ fun x hx => ne_of_lt hx)
    refine le_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with t ht
    have := hf.2 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) (sub_nonneg.2 ht.2.le) ht.1.le (by ring)
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at this
    rw [slope_def_field, div_le_iff_of_neg (by linarith [ht.2])]
    linarith
  linarith

end InverseConstants
