/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module


public import InverseConstants.CubeLocal
public import InverseConstants.Lower

@[expose] public section

/-!
# Two times with a small second variation

If the midpoint deficit of the area is small compared with the square of the distance, then the second variation is small at a time in
the first quarter of the segment and at a time in the last quarter. The two normals found at these times cannot separate much when the
ratios of the bodies are close to the critical value.
-/

open Set Filter Topology MeasureTheory

namespace InverseConstants

variable {Φ : Set Plane → ℝ} {η : Set Plane → Measure Dir} {κ T a b : ℝ} {K L : Set Plane}

/-- **Concavity from touching majorants on an interval.** -/
lemma concaveOn_of_touching_Icc {φ : ℝ → ℝ} {a p₀ r₀ : ℝ} (hc : ContinuousOn φ (Icc p₀ r₀))
    (ht : ∀ t ∈ Ioo p₀ r₀, ∃ g : ℝ → ℝ, TwiceDiffAt g t ∧ g t = φ t ∧ (∀ᶠ s in 𝓝 t, φ s ≤ g s) ∧
      iteratedDeriv 2 g t ≤ -a) :
    ConcaveOn ℝ (Icc p₀ r₀) fun t => φ t + a * t ^ 2 / 2 := by
  refine LinearOrder.concaveOn_of_lt (convex_Icc p₀ r₀) fun y hy x hx hxy q p hq hp hpq => ?_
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
  have hsub : Icc x y ⊆ Icc p₀ r₀ := Icc_subset_Icc hx.1 hy.2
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

/-- The deficit on a quarter at the ends is at most the deficit on the whole interval. -/
lemma quarter_le {φ : ℝ → ℝ} (h : ConcaveOn ℝ (Icc 0 1) φ) :
    φ (1 / 8) - (φ 0 + φ (1 / 4)) / 2 ≤ φ (1 / 2) - (φ 0 + φ 1) / 2 ∧
      φ (7 / 8) - (φ (3 / 4) + φ 1) / 2 ≤ φ (1 / 2) - (φ 0 + φ 1) / 2 := by
  have I : ∀ {x : ℝ}, 0 ≤ x → x ≤ 1 → x ∈ Icc (0 : ℝ) 1 := fun h0 h1 => ⟨h0, h1⟩
  have a1 := h.2 (I (x := 1 / 8) (by norm_num) (by norm_num)) (I (x := 1) (by norm_num) (by norm_num))
    (by norm_num : (0 : ℝ) ≤ 6 / 7) (by norm_num : (0 : ℝ) ≤ 1 / 7) (by norm_num)
  have a2 := h.2 (I (x := 1 / 8) (by norm_num) (by norm_num)) (I (x := 1) (by norm_num) (by norm_num))
    (by norm_num : (0 : ℝ) ≤ 4 / 7) (by norm_num : (0 : ℝ) ≤ 3 / 7) (by norm_num)
  have b1 := h.2 (I (x := 7 / 8) (by norm_num) (by norm_num)) (I (x := 0) (by norm_num) (by norm_num))
    (by norm_num : (0 : ℝ) ≤ 6 / 7) (by norm_num : (0 : ℝ) ≤ 1 / 7) (by norm_num)
  have b2 := h.2 (I (x := 7 / 8) (by norm_num) (by norm_num)) (I (x := 0) (by norm_num) (by norm_num))
    (by norm_num : (0 : ℝ) ≤ 4 / 7) (by norm_num : (0 : ℝ) ≤ 3 / 7) (by norm_num)
  norm_num [smul_eq_mul] at a1 a2 b1 b2 ⊢
  constructor <;> linarith

/-- If the deficit on an interval is small, then the second variation is small at a time of the interval. -/
lemma LogFunctional.exists_time (H : LogFunctional Φ η) (hK : IsBody K) (hL : IsBody L) {S : Finset Dir}
    (hb : Bornology.IsBounded (net S (interp (logSupp K) (logSupp L) 0))) {p r : ℝ} (hpr : p < r)
    (h : Φ (net S (interp (logSupp K) (logSupp L) ((p + r) / 2))) - (Φ (net S (interp (logSupp K) (logSupp L) p)) +
      Φ (net S (interp (logSupp K) (logSupp L) r))) / 2 < a * (r - p) ^ 2 / 8) :
    ∃ t ∈ Ioo p r, ∃ S₀ ⊆ S, net S₀ (interp (logSupp K) (logSupp L) t) = net S (interp (logSupp K) (logSupp L) t) ∧
      IsPolygon (fun k : S₀ => (k : Dir)) (fun k : S₀ => interp (logSupp K) (logSupp L) t k) ∧
      curv Φ (fun k : S₀ => (k : Dir)) (fun k : S₀ => interp (logSupp K) (logSupp L) t k)
        (fun k : S₀ => logSupp L k - logSupp K k) < a := by
  by_contra hcon
  push Not at hcon
  have hf := hK.continuous_logSupp
  have hg := hL.continuous_logSupp
  have hc : ConcaveOn ℝ (Icc p r) fun t => Φ (net S (interp (logSupp K) (logSupp L) t)) + a * t ^ 2 / 2 := by
    refine concaveOn_of_touching_Icc (H.continuous_net hf hg hb).continuousOn fun t ht => ?_
    obtain ⟨S₀, hS₀, h1, hP⟩ := exists_reduced S (interp (logSupp K) (logSupp L) t) (isBody_net hf hg hb t).compact.isBounded
    have ha := hcon t ht S₀ hS₀ h1 hP
    set c : S₀ → ℝ := fun k => interp (logSupp K) (logSupp L) t k with hc
    set z : S₀ → ℝ := fun k => logSupp L k - logSupp K k with hz
    have hline : ∀ s, wulff (fun k : S₀ => (k : Dir)) (c + (s - t) • z) = net S₀ (interp (logSupp K) (logSupp L) s) := by
      intro s; congr 1; funext k
      have := interp_add (logSupp K) (logSupp L) t (s - t) k
      rw [add_sub_cancel] at this
      simp [hc, hz, this]
    refine ⟨fun s => Φ (wulff (fun k : S₀ => (k : Dir)) (c + (s - t) • z)), twiceDiffAt_line (H.smooth hP) z t, ?_, ?_, ?_⟩
    · simp only [hline, h1]
    · refine Eventually.of_forall fun s => ?_
      simp only [hline]
      refine H.mono (isBody_net hf hg hb s) (isBody_net hf hg (t := t) hP.bounded s) fun x hx => ?_
      rw [mem_net] at hx ⊢
      exact fun k hk => hx k (hS₀ hk)
    · rw [iteratedDeriv_line (H.smooth hP) z t, le_neg, ← H.curv_eq_fderiv hP z]
      exact ha
  have h2 := hc.2 (left_mem_Icc.2 hpr.le) (right_mem_Icc.2 hpr.le) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h2
  rw [show 1 / 2 * p + 1 / 2 * r = (p + r) / 2 by ring] at h2
  nlinarith

/-- The two normals at a time with a small second variation: their speeds are almost extremal and their support numbers are almost minimal. -/
lemma exists_two_normals (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (hK : IsBody K) (hL : IsBody L) {S S₀ : Finset Dir}
    {t A δ : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hκ : 1 / 2 ≤ κ) (hb0 : 0 ≤ b) (hb : 1 / κ ^ 2 ≤ 2 + b)
    (hr : StrictRound κ (net S (interp (logSupp K) (logSupp L) t))) {i j : Dir} (hi : i ∈ S) (hj : j ∈ S)
    (hi' : ∀ k, logSupp L k - logSupp K k ≤ logSupp L i - logSupp K i)
    (hj' : ∀ k, logSupp L j - logSupp K j ≤ logSupp L k - logSupp K k)
    (hδ : δ = ((logSupp L i - logSupp K i) - (logSupp L j - logSupp K j)) / 2) (hδ0 : 0 < δ) (hS : S₀ ⊆ S)
    (h1 : net S₀ (interp (logSupp K) (logSupp L) t) = net S (interp (logSupp K) (logSupp L) t))
    (hP : IsPolygon (fun k : S₀ => (k : Dir)) (fun k : S₀ => interp (logSupp K) (logSupp L) t k))
    (hA : curv areaFun (fun k : S₀ => (k : Dir)) (fun k : S₀ => interp (logSupp K) (logSupp L) t k)
        (fun k : S₀ => logSupp L k - logSupp K k) ≤ A * δ ^ 2) (hA1 : A ≤ 1 / 4608) :
    ∃ i' ∈ S, ∃ j' ∈ S, logSupp L i - logSupp K i - δ / 4 ≤ logSupp L i' - logSupp K i' ∧
      logSupp L j' - logSupp K j' ≤ logSupp L j - logSupp K j + δ / 4 ∧
      ∀ φ, Real.exp (interp (logSupp K) (logSupp L) t i') ≤ (1 + (b + 32 * A)) * supp (net S (interp (logSupp K) (logSupp L) t)) φ ∧
        Real.exp (interp (logSupp K) (logSupp L) t j') ≤ (1 + (b + 32 * A)) * supp (net S (interp (logSupp K) (logSupp L) t)) φ := by
  classical
  have H := logFunctional_logChord (ExpLaw.single expOne) hBM
  set c : S₀ → ℝ := fun k => interp (logSupp K) (logSupp L) t k with hc
  set z : S₀ → ℝ := fun k => logSupp L k - logSupp K k with hz
  have hne : S₀.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    rintro rfl
    refine NormedSpace.unbounded_univ ℝ Plane (hP.bounded.subset fun x _ i => ?_)
    exact absurd i.2 (Finset.notMem_empty _)
  obtain ⟨i₁, hi0, hi1⟩ := exists_max_mem hL ht.2 hi' hi hne h1
  obtain ⟨j₁, hj0, hj1⟩ := exists_min_mem hK ht.1 hj' hj hne h1
  have hosc : halfOsc z = δ := by
    rw [halfOsc_eq_of (z := z) (i := ⟨i₁, hi0⟩) (j := ⟨j₁, hj0⟩)
      (fun k => by simp only [hz, hi1]; exact hi' k) (fun k => by simp only [hz, hj1]; exact hj' k)]
    simp only [hz, hi1, hj1, hδ]
  have : Nonempty S₀ := hne.to_subtype
  have hw : halfOsc (δ⁻¹ • z) = 1 := by rw [halfOsc_smul (inv_nonneg.2 hδ0.le), hosc, inv_mul_cancel₀ hδ0.ne']
  have hcv : curv areaFun (fun k : S₀ => (k : Dir)) c (δ⁻¹ • z) ≤ A := by
    have h2 : curv areaFun (fun k : S₀ => (k : Dir)) c (δ⁻¹ • z) = δ⁻¹ ^ 2 * curv areaFun (fun k : S₀ => (k : Dir)) c z := by
      rw [H.curv_eq_fderiv hP, H.curv_eq_fderiv hP]
      simp only [map_smul, _root_.smul_apply, smul_eq_mul]; ring
    rw [h2, inv_pow, inv_mul_le_iff₀ (by positivity)]; linarith
  have A0 : 0 ≤ A := (H.curv_nonneg hP _).trans hcv
  have hκ0 : 0 < κ := by linarith
  have hr0 : StrictRound κ (wulff (fun k : S₀ => (k : Dir)) c) := by rw [← h1] at hr; exact hr
  have hr' : Round κ (wulff (fun k : S₀ => (k : Dir)) c) := fun θ φ => (hr0 θ φ).le
  have hB := hP.isBody
  have hG : Real.pi / (2 * κ ^ 2) ≤ 32 / 5 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [Real.pi_lt_d2, pow_le_pow_left₀ (by norm_num) hκ 2]
  have hGA : Real.pi / (2 * κ ^ 2) * A ≤ 32 / 5 * A := mul_le_mul_of_nonneg_right hG A0
  obtain ⟨θ₁, θ₂, hmax, hmin, -⟩ := exists_extreme hB.continuous_supp
  obtain ⟨i', j', q1, q2, q3⟩ := exists_parallel_lin hBM hP hκ0 hr' hw hcv (s := 1 / 48)
    (Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩) (by linarith) le_rfl hmax
  have sc : ∀ k, (δ⁻¹ • z) k = z k / δ := fun k => by simp [div_eq_inv_mul]
  refine ⟨i', hS i'.2, j', hS j'.2, ?_, ?_, ?_⟩
  · have := q1 ⟨i₁, hi0⟩
    rw [sc, sc, div_le_iff₀ hδ0, add_mul, div_mul_cancel₀ _ hδ0.ne'] at this
    simp only [hz, hi1] at this; linarith
  · have := q2 ⟨j₁, hj0⟩
    rw [sc, sc, le_div_iff₀ hδ0, sub_mul, div_mul_cancel₀ _ hδ0.ne'] at this
    simp only [hz, hj1] at this; linarith
  set m := supp (wulff (fun k : S₀ => (k : Dir)) c) θ₂ with hm
  set R := supp (wulff (fun k : S₀ => (k : Dir)) c) θ₁ with hR
  have m0 : 0 < m := hB.supp_pos _
  have R0 : 0 < R := hB.supp_pos _
  have hs : ∀ k : S₀, m ≤ Real.exp (c k) := fun k => (hmin _).trans (supp_wulff_le hB k)
  have hRm : R ^ 2 ≤ (2 + b) * m ^ 2 := by
    have h3 : κ * R ≤ m := hr' _ _
    have h4 := pow_le_pow_left₀ (by positivity) h3 2
    have h5 : R ^ 2 = 1 / κ ^ 2 * (κ * R) ^ 2 := by field_simp
    rw [h5]; exact mul_le_mul hb h4 (by positivity) (by linarith)
  set g := Real.pi / (2 * κ ^ 2) * A with hg
  have g0 : 0 ≤ g := by have := Real.pi_pos; positivity
  have key : ∀ x y : ℝ, m ≤ y → 0 < x → x ^ 2 + y ^ 2 ≤ ((1 + 2 * g) * R) ^ 2 → x ≤ (1 + (b + 32 * A)) * m := fun x y hy hx h => by
    refine le_of_sq_le_sq ?_ (by positivity)
    have h3 := pow_le_pow_left₀ m0.le hy 2
    have h4 : (1 + 2 * g) ^ 2 * R ^ 2 ≤ (1 + 5 * g) * ((2 + b) * m ^ 2) :=
      mul_le_mul (by nlinarith) hRm (by positivity) (by positivity)
    have h5 : (1 + 5 * g) * (2 + b) - 1 ≤ (1 + (b + 32 * A)) ^ 2 := by nlinarith [mul_nonneg hb0 A0]
    have h6 := mul_le_mul_of_nonneg_right h5 (sq_nonneg m)
    nlinarith
  have hE : 0 ≤ 1 + (b + 32 * A) := by positivity
  intro φ
  rw [← h1]
  exact ⟨(key _ _ (hs j') (Real.exp_pos _) q3).trans (mul_le_mul_of_nonneg_left (hmin φ) hE),
    (key _ _ (hs i') (Real.exp_pos _) (by linarith)).trans (mul_le_mul_of_nonneg_left (hmin φ) hE)⟩

/-- **The critical estimate on a net.** -/
lemma logDist_le_of_net (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (hK : IsBody K) (hL : IsBody L) {S : Finset Dir}
    {A δ : ℝ} (hκ : 1 / 2 ≤ κ) (hb0 : 0 ≤ b) (hb : 1 / κ ^ 2 ≤ 2 + b)
    (hr : ∀ t ∈ Icc (0 : ℝ) 1, StrictRound κ (net S (interp (logSupp K) (logSupp L) t)))
    (hbd : Bornology.IsBounded (net S (interp (logSupp K) (logSupp L) 0))) {i j : Dir} (hi : i ∈ S) (hj : j ∈ S)
    (hi' : ∀ k, logSupp L k - logSupp K k ≤ logSupp L i - logSupp K i)
    (hj' : ∀ k, logSupp L j - logSupp K j ≤ logSupp L k - logSupp K k)
    (hδ : δ = ((logSupp L i - logSupp K i) - (logSupp L j - logSupp K j)) / 2) (hδ0 : 0 < δ) (hA1 : A ≤ 1 / 4608)
    (hJ : areaFun (net S (interp (logSupp K) (logSupp L) (1 / 2))) - (areaFun (net S (interp (logSupp K) (logSupp L) 0)) +
      areaFun (net S (interp (logSupp K) (logSupp L) 1))) / 2 < A * δ ^ 2 / 128) :
    δ ≤ 3 * (b + 32 * A) := by
  have H := logFunctional_logChord (ExpLaw.single expOne) hBM
  have hc : ConcaveOn ℝ (Icc 0 1) fun t => areaFun (net S (interp (logSupp K) (logSupp L) t)) := by
    have := H.concaveOn_net (T := 0) (κ := κ) (fun hP _ z _ => H.curv_nonneg hP z) hK hL hr hbd hi hj hi' hj'
    simpa using this
  obtain ⟨e1, e2⟩ := quarter_le hc
  obtain ⟨t₀, ht₀, S₀, a1, a2, a3, a4⟩ := H.exists_time (a := A * δ ^ 2) hK hL hbd (p := 0) (r := 1 / 4) (by norm_num) (by
    rw [show (0 + 1 / 4 : ℝ) / 2 = 1 / 8 by norm_num]; refine e1.trans_lt (hJ.trans_le (le_of_eq (by ring))))
  obtain ⟨t₁, ht₁, S₁, b1, b2, b3, b4⟩ := H.exists_time (a := A * δ ^ 2) hK hL hbd (p := 3 / 4) (r := 1) (by norm_num) (by
    rw [show (3 / 4 + 1 : ℝ) / 2 = 7 / 8 by norm_num]; refine e2.trans_lt (hJ.trans_le (le_of_eq (by ring))))
  have T0 : t₀ ∈ Ioo (0 : ℝ) 1 := ⟨ht₀.1, by linarith [ht₀.2]⟩
  have T1 : t₁ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht₁.1], ht₁.2⟩
  obtain ⟨i₀, -, j₀, hj₀, -, c1, c2⟩ := exists_two_normals hBM hK hL T0 hκ hb0 hb (hr _ ⟨T0.1.le, T0.2.le⟩) hi hj hi' hj' hδ hδ0 a1 a2 a3 a4.le hA1
  obtain ⟨i₁, hi₁, j₁, -, d1, -, d2⟩ := exists_two_normals hBM hK hL T1 hκ hb0 hb (hr _ ⟨T1.1.le, T1.2.le⟩) hi hj hi' hj' hδ hδ0 b1 b2 b3 b4.le hA1
  have hf := hK.continuous_logSupp
  have hg := hL.continuous_logSupp
  have B := fun t => isBody_net hf hg hbd t
  have s0 := supp_wulff_le (B t₀) ⟨i₁, hi₁⟩
  have s1 := supp_wulff_le (B t₁) ⟨j₀, hj₀⟩
  have g0 := (c2 i₁).2
  have g1 := (d2 j₀).1
  set E := b + 32 * A with hE
  have E0 : 0 < 1 + E := by
    by_contra h
    push Not at h
    have := (Real.exp_pos _).trans_le g0
    have := (B t₀).supp_pos i₁
    nlinarith
  have k0 := g0.trans (mul_le_mul_of_nonneg_left s0 E0.le)
  have k1 := g1.trans (mul_le_mul_of_nonneg_left s1 E0.le)
  have l1 : 1 + E ≤ Real.exp E := by linarith [Real.add_one_le_exp E]
  have k0' := k0.trans (mul_le_mul_of_nonneg_right l1 (Real.exp_pos _).le)
  have k1' := k1.trans (mul_le_mul_of_nonneg_right l1 (Real.exp_pos _).le)
  rw [← Real.exp_add, Real.exp_le_exp] at k0' k1'
  simp only [interp] at k0' k1'
  have h5 : (t₁ - t₀) * ((logSupp L i₁ - logSupp K i₁) - (logSupp L j₀ - logSupp K j₀)) ≤ 2 * E := by linarith
  have h6 : 3 / 2 * δ ≤ (logSupp L i₁ - logSupp K i₁) - (logSupp L j₀ - logSupp K j₀) := by linarith
  have h7 : 1 / 2 ≤ t₁ - t₀ := by linarith [ht₀.2, ht₁.1]
  nlinarith

/-- **The critical estimate for two bodies whose ratios have some room.** -/
lemma logDist_le_of_deficit (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) {κ' : ℝ} (hK : IsBody K) (hL : IsBody L) {A : ℝ}
    (hκ : 1 / 2 ≤ κ) (hκκ : κ < κ') (rK : Round κ' K) (rL : Round κ' L) (hb0 : 0 ≤ b) (hb : 1 / κ ^ 2 ≤ 2 + b)
    (hδ0 : 0 < logDist K L) (hA1 : A ≤ 1 / 4608) (hJ : deficit areaFun K L < A * logDist K L ^ 2 / 128) :
    logDist K L ≤ 3 * (b + 32 * A) := by
  have H := logFunctional_logChord (ExpLaw.single expOne) hBM
  have hf := hK.continuous_logSupp
  have hg := hL.continuous_logSupp
  have hκ' : 0 < κ' := by linarith
  obtain ⟨i, j, hi, hj, hd⟩ := exists_extreme (hg.sub hf)
  simp only [Pi.sub_apply] at hi hj hd
  change logDist K L = _ at hd
  obtain ⟨e, h1, h2, h3⟩ : ∃ e, κ * Real.exp e < κ' ∧ 0 < e ∧ e < A * logDist K L ^ 2 / 128 - deficit areaFun K L := by
    have h : Continuous fun e => κ * Real.exp e := by fun_prop
    have h' := ((h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))).eventually
      (eventually_lt_nhds (b := κ') (by simpa using hκκ))
    exact (h'.and (Ioo_mem_nhdsGT (sub_pos.2 hJ))).exists
  classical
  obtain ⟨S, hS1, hS⟩ := exists_net_subset hf hg h2 {i, j}
  have hbr := fun (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) => strictRound_net (continuous_interp hf hg t) (by linarith) hκ'
    (Round.interp_le hκ' hK hL rK rL ht.1 ht.2) (hS t ht) h1
  have e0 : wulff id (interp (logSupp K) (logSupp L) 0) = K := by
    convert hK.wulff_logSupp using 2; funext θ; simp [interp]
  have e1 : wulff id (interp (logSupp K) (logSupp L) 1) = L := by
    convert hL.wulff_logSupp using 2; funext θ; simp [interp]
  refine logDist_le_of_net hBM hK hL hκ hb0 hb (fun t ht => (hbr t ht).2) (hbr 0 (by simp)).1.compact.isBounded
    (hS1 (by simp : i ∈ _)) (hS1 (by simp : j ∈ _)) hi hj hd hδ0 hA1 ?_
  have a0 := H.mono (isBody_wulff_id (continuous_interp hf hg 0)) (hbr 0 (by simp)).1 (wulff_subset_net S _)
  have a1 := H.mono (isBody_wulff_id (continuous_interp hf hg 1)) (hbr 1 (by simp)).1 (wulff_subset_net S _)
  have hh : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have a2 := H.le_add (hbr _ hh).1 (isBody_wulff_id (continuous_interp hf hg _)) (hS _ hh)
  rw [e0] at a0; rw [e1] at a1
  change areaFun _ ≤ areaFun _ at a0
  change areaFun _ ≤ areaFun _ at a1
  change areaFun _ ≤ areaFun _ + _ at a2
  rw [deficit] at h3
  linarith

lemma IsBody.logDist_nonneg (hK : IsBody K) (hL : IsBody L) : 0 ≤ logDist K L := by
  obtain ⟨i, j, hi, -, hd⟩ := exists_extreme (hL.continuous_logSupp.sub hK.continuous_logSupp)
  change logDist K L = _ at hd
  linarith [hi j]

/-- The distance of two bodies whose ratios are at least `3/5` is at most one. -/
lemma logDist_le_one (hK : IsBody K) (hL : IsBody L) (hκ : 3 / 5 ≤ κ) (rK : Round κ K) (rL : Round κ L) : logDist K L ≤ 1 := by
  obtain ⟨i, j, -, -, hd⟩ := exists_extreme (hL.continuous_logSupp.sub hK.continuous_logSupp)
  simp only [Pi.sub_apply] at hd
  change logDist K L = _ at hd
  have key : ∀ {M : Set Plane}, IsBody M → Round κ M → ∀ θ φ, logSupp M θ ≤ logSupp M φ + 1 := fun {M} hM rM θ φ => by
    rw [← Real.exp_le_exp, Real.exp_add, hM.exp_logSupp, hM.exp_logSupp]
    have h1 := rM θ φ
    have h2 := hM.supp_pos θ
    have h3 := hM.supp_pos φ
    have h4 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    nlinarith
  linarith [key hK rK j i, key hL rL i j]

/-- **The cubic lower bound for the deficit of the area at the critical ratio.** Here `b` measures how far the ratios are below the
critical value `1/√2`. -/
theorem logDist_cube_le (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (hK : IsBody K) (hL : IsBody L) (hκ : 3 / 5 ≤ κ)
    (rK : Round κ K) (rL : Round κ L) (hb0 : 0 ≤ b) (hb : 1 / κ ^ 2 ≤ 2 + b) :
    logDist K L ^ 3 ≤ 3 * b * logDist K L ^ 2 + 600000 * deficit areaFun K L := by
  have H := logFunctional_logChord (ExpLaw.single expOne) hBM
  have hκ0 : 0 < κ := by linarith
  set δ := logDist K L with hδ
  have d0 : 0 ≤ δ := hK.logDist_nonneg hL
  have d1 := logDist_le_one hK hL hκ rK rL
  have J0 : 0 ≤ deficit areaFun K L := by
    have h := H.concave hK hL (t := 1 / 2) (by norm_num) (by norm_num)
    change _ ≤ areaFun _ at h
    change (1 - 1 / 2) * areaFun K + 1 / 2 * areaFun L ≤ _ at h
    rw [deficit]; linarith
  set J := deficit areaFun K L with hJ
  rcases d0.eq_or_lt with h0 | h0
  · rw [← h0]; norm_num; exact J0
  by_cases hs : 128 * J / δ ^ 2 < 1 / 4608
  · have h1 : δ ≤ 3 * (b + 32 * (128 * J / δ ^ 2)) := by
      have hl : Tendsto (fun e : ℝ => 3 * (b + e + 32 * (128 * J / δ ^ 2 + e))) (𝓝[>] 0) (𝓝 (3 * (b + 32 * (128 * J / δ ^ 2)))) := by
        have h : Continuous fun e : ℝ => 3 * (b + e + 32 * (128 * J / δ ^ 2 + e)) := by fun_prop
        simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
      refine ge_of_tendsto hl ?_
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hs)] with e he
      have he0 : 0 < e := he.1
      obtain ⟨κ₁, k1, k2, k3⟩ : ∃ κ₁, 1 / 2 ≤ κ₁ ∧ κ₁ < κ ∧ 1 / κ₁ ^ 2 ≤ 2 + (b + e) := by
        have hc : ContinuousAt (fun x : ℝ => 1 / x ^ 2) κ := by
          refine ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)
        have h2 := (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio κ))).eventually
          (eventually_lt_nhds (b := 2 + (b + e)) (by linarith))
        obtain ⟨x, hx1, hx2⟩ := (h2.and (Ioo_mem_nhdsLT (by linarith : (1 : ℝ) / 2 < κ))).exists
        exact ⟨x, hx2.1.le, hx2.2, hx1.le⟩
      refine logDist_le_of_deficit hBM hK hL k1 k2 rK rL (by linarith) k3 h0 (A := 128 * J / δ ^ 2 + e) (by linarith [he.2]) ?_
      have : (128 * J / δ ^ 2 + e) * δ ^ 2 / 128 = J + e * δ ^ 2 / 128 := by field_simp
      rw [← hδ, this]
      have : 0 < e * δ ^ 2 / 128 := by positivity
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg δ)
    have h3 : 3 * (b + 32 * (128 * J / δ ^ 2)) * δ ^ 2 = 3 * b * δ ^ 2 + 12288 * J := by field_simp; ring
    rw [h3] at h2
    calc δ ^ 3 = δ * δ ^ 2 := by ring
      _ ≤ _ := h2
      _ ≤ _ := by linarith
  · push Not at hs
    rw [div_le_div_iff₀ (by norm_num) (by positivity)] at hs
    have h2 : δ ^ 3 ≤ δ ^ 2 := pow_le_pow_of_le_one d0 d1 (by norm_num)
    have : 0 ≤ 3 * b * δ ^ 2 := by positivity
    linarith

end InverseConstants
