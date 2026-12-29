/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.Lower

@[expose] public section

/-!
# From polygons to two arbitrary bodies, for the difference of two functionals

A comparison `m curv Ψ + T osc² ≤ curv Φ` on polygons gives the same comparison of the midpoint deficits of two arbitrary
bodies, provided that the increments of `Φ` dominate those of `m Ψ`.
-/

open Set Filter Topology MeasureTheory
open scoped Pointwise

namespace InverseConstants

variable {Φ Ψ : Set Plane → ℝ} {η μ : Set Plane → Measure Dir} {κ κ' m T : ℝ} {K L : Set Plane}

lemma TwiceDiffAt.const_mul {h : ℝ → ℝ} {t : ℝ} (hh : TwiceDiffAt h t) (a : ℝ) : TwiceDiffAt (fun s => a * h s) t := by
  have e : (fderiv ℝ fun s => a * h s) =ᶠ[𝓝 t] fun s => a • fderiv ℝ h s :=
    hh.near.mono fun s hs => fderiv_const_mul hs a
  exact ⟨hh.near.mono fun s hs => hs.const_mul a, (hh.second.const_smul a).congr_of_eventuallyEq e⟩

/-- The increments of `Φ` are at least `m` times those of `Ψ`, for a body and a slightly larger one. -/
def Dominates (κ m : ℝ) (Φ Ψ : Set Plane → ℝ) : Prop :=
  ∀ {K L : Set Plane}, IsBody K → IsBody L → StrictRound κ K → K ⊆ L → L ⊆ Real.exp 1 • K → m * (Ψ L - Ψ K) ≤ Φ L - Φ K

/-- The comparison of the second variations on polygons with ratio larger than `κ`. -/
def RelativeBound (κ m T : ℝ) (Φ Ψ : Set Plane → ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] {u : ι → Dir} {c : ι → ℝ}, IsPolygon u c → StrictRound κ (wulff u c) →
    ∀ z, m * curv Ψ u c z + T * halfOsc z ^ 2 ≤ curv Φ u c z

/-- It suffices to check normalized velocities. -/
lemma RelativeBound.of_normalized (H : LogFunctional Φ η) (H' : LogFunctional Ψ μ)
    (h : ∀ {ι : Type} [Fintype ι] {u : ι → Dir} {c : ι → ℝ}, IsPolygon u c → StrictRound κ (wulff u c) →
      ∀ z, halfOsc z = 1 → m * curv Ψ u c z + T ≤ curv Φ u c z) : RelativeBound κ m T Φ Ψ := by
  intro ι _ u c hP hr z
  classical
  have hs : ∀ {Φ : Set Plane → ℝ} {η : Set Plane → Measure Dir}, LogFunctional Φ η → ∀ (a : ℝ) (z : ι → ℝ),
      curv Φ u c (a • z) = a ^ 2 * curv Φ u c z := fun H a z => by
    rw [H.curv_eq_fderiv hP, H.curv_eq_fderiv hP]
    simp only [map_smul, _root_.smul_apply, smul_eq_mul]; ring
  have hc : ∀ {Φ : Set Plane → ℝ} {η : Set Plane → Measure Dir}, LogFunctional Φ η → ∀ (z : ι → ℝ), halfOsc z = 0 →
      curv Φ u c z = 0 := fun {Φ η} H z h0 => by
    cases isEmpty_or_nonempty ι
    · rw [Subsingleton.elim z ((0 : ℝ) • z), hs H]; ring
    obtain ⟨i, j, hi, hj, e⟩ := exists_halfOsc_eq z
    have h1 : z = fun _ => z i := funext fun l => by linarith [hi l, hj l]
    have h2 : z = z i • fun _ => (1 : ℝ) := by rw [h1]; funext l; simp
    rw [h2, hs H, H.curv_eq hP, H.hess_one hP]; simp
  have hn : 0 ≤ halfOsc z := by
    cases isEmpty_or_nonempty ι
    · simp [halfOsc]
    · exact halfOsc_nonneg z
  rcases hn.eq_or_lt with h0 | h0
  · rw [hc H z h0.symm, hc H' z h0.symm, ← h0]; simp
  have : Nonempty ι := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    simp [halfOsc] at h0
  set a := halfOsc z with ha
  have h1 := h hP hr (a⁻¹ • z) (by rw [halfOsc_smul (inv_nonneg.2 h0.le), ← ha, inv_mul_cancel₀ h0.ne'])
  rw [hs H, hs H'] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg a)
  have h3 : a ^ 2 * a⁻¹ ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ h0.ne', one_pow]
  calc _ = a ^ 2 * a⁻¹ ^ 2 * (m * curv Ψ u c z) + T * a ^ 2 := by rw [h3]; ring
    _ = a ^ 2 * (m * (a⁻¹ ^ 2 * curv Ψ u c z) + T) := by ring
    _ ≤ _ := h2
    _ = a ^ 2 * a⁻¹ ^ 2 * curv Φ u c z := by ring
    _ = _ := by rw [h3, one_mul]

lemma net_interp_subset {S : Finset Dir} {f g : Dir → ℝ} (hf : Continuous f) (hg : Continuous g) :
    ∃ M, 0 ≤ M ∧ ∀ s t, net S (interp f g s) ⊆ Real.exp (|s - t| * M) • net S (interp f g t) := by
  obtain ⟨M, hM⟩ := (isCompact_range (hg.sub hf).abs).bddAbove
  refine ⟨M, (abs_nonneg _).trans (hM (mem_range_self 0)), fun s t => ?_⟩
  rw [net, net, smul_wulff]
  refine wulff_mono fun i => ?_
  have h1 := interp_add f g t (s - t) i
  rw [add_sub_cancel] at h1
  rw [h1]
  have h2 : (s - t) * (g i - f i) ≤ |s - t| * |g i - f i| := by rw [← abs_mul]; exact le_abs_self _
  have h3 := mul_le_mul_of_nonneg_left (hM (mem_range_self (i : Dir))) (abs_nonneg (s - t))
  simp only [Pi.sub_apply] at h3
  linarith

/-- Relative concavity for a net of constraints that contains the two normals with extreme speeds. -/
lemma concaveOn_net_sub (H : LogFunctional Φ η) (H' : LogFunctional Ψ μ) (hT : RelativeBound κ m T Φ Ψ)
    (hD : Dominates κ m Φ Ψ) (hK : IsBody K) (hL : IsBody L)
    {S : Finset Dir} (hr : ∀ t ∈ Icc (0 : ℝ) 1, StrictRound κ (net S (interp (logSupp K) (logSupp L) t)))
    (hb : Bornology.IsBounded (net S (interp (logSupp K) (logSupp L) 0))) {i j : Dir} (hi : i ∈ S) (hj : j ∈ S)
    (hi' : ∀ k, logSupp L k - logSupp K k ≤ logSupp L i - logSupp K i)
    (hj' : ∀ k, logSupp L j - logSupp K j ≤ logSupp L k - logSupp K k) :
    ConcaveOn ℝ (Icc 0 1) fun t => Φ (net S (interp (logSupp K) (logSupp L) t)) +
      -m * Ψ (net S (interp (logSupp K) (logSupp L) t)) +
      T * halfOsc (fun θ => logSupp L θ - logSupp K θ) ^ 2 * t ^ 2 / 2 := by
  have hf := hK.continuous_logSupp
  have hg := hL.continuous_logSupp
  refine concaveOn_of_touching (((H.continuous_net hf hg hb).add
    ((H'.continuous_net hf hg hb).const_mul _)).continuousOn) fun t ht => ?_
  obtain ⟨S₀, hS₀, h1, hP⟩ := exists_reduced S (interp (logSupp K) (logSupp L) t) (isBody_net hf hg hb t).compact.isBounded
  set c : S₀ → ℝ := fun k => interp (logSupp K) (logSupp L) t k with hc
  set z : S₀ → ℝ := fun k => logSupp L k - logSupp K k with hz
  have hne : S₀.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    rintro rfl
    refine NormedSpace.unbounded_univ ℝ Plane (hP.bounded.subset fun x _ i => ?_)
    exact absurd i.2 (Finset.notMem_empty _)
  have hline : ∀ s, wulff (fun k : S₀ => (k : Dir)) (c + (s - t) • z) = net S₀ (interp (logSupp K) (logSupp L) s) := by
    intro s; congr 1; funext k
    have := interp_add (logSupp K) (logSupp L) t (s - t) k
    rw [add_sub_cancel] at this
    simp [hc, hz, this]
  have d1 := twiceDiffAt_line (H.smooth hP) z t
  have d2 := (twiceDiffAt_line (H'.smooth hP) z t).const_mul (-m)
  refine ⟨fun s => Φ (wulff (fun k : S₀ => (k : Dir)) (c + (s - t) • z)) +
    -m * Ψ (wulff (fun k : S₀ => (k : Dir)) (c + (s - t) • z)), d1.add d2, ?_, ?_, ?_⟩
  · simp only [hline, h1]
  · obtain ⟨M, hM, hM1⟩ := net_interp_subset (S := S) hf hg
    obtain ⟨M', hM', hM2⟩ := net_interp_subset (S := S₀) hf hg
    have hsmall : ∀ᶠ s in 𝓝 t, |s - t| * (M + M') < 1 := by
      have : Continuous fun s => |s - t| * (M + M') := by fun_prop
      exact (this.tendsto t).eventually (eventually_lt_nhds (by simp))
    filter_upwards [hsmall, Ioo_mem_nhds ht.1 ht.2] with s hs hs01
    simp only [hline]
    have b1 := isBody_net hf hg hb s
    have b2 := isBody_net hf hg (t := t) hP.bounded s
    have := hD b1 b2 (hr s ⟨hs01.1.le, hs01.2.le⟩) (fun x hx => by
      rw [mem_net] at hx ⊢
      exact fun k hk => hx k (hS₀ hk)) (by
      refine (hM2 s t).trans ?_
      rw [h1]
      refine (smul_set_mono (hM1 t s)).trans ?_
      rw [smul_smul, ← Real.exp_add]
      rw [net, smul_wulff, smul_wulff]
      refine wulff_mono fun i => ?_
      rw [abs_sub_comm t s]; linarith)
    linarith
  · refine le_of_eq_of_le (d1.iteratedDeriv_add d2) ?_
    have e2 : iteratedDeriv 2 (fun s => -m * Ψ (wulff (fun k : S₀ => (k : Dir)) (c + (s - t) • z))) t =
        -m * iteratedDeriv 2 (fun s => Ψ (wulff (fun k : S₀ => (k : Dir)) (c + (s - t) • z))) t := by
      exact iteratedDeriv_const_mul_field _ _
    rw [e2, iteratedDeriv_line (H.smooth hP) z t, iteratedDeriv_line (H'.smooth hP) z t]
    have hr' : StrictRound κ (wulff (fun k : S₀ => (k : Dir)) c) := by
      have := hr t ⟨ht.1.le, ht.2.le⟩
      rw [← h1] at this; exact this
    have h3 := hT hP hr' z
    rw [H.curv_eq_fderiv hP z, H'.curv_eq_fderiv hP z] at h3
    obtain ⟨i', hi0, hi1⟩ := exists_max_mem hL ht.2 hi' hi hne h1
    obtain ⟨j', hj0, hj1⟩ := exists_min_mem hK ht.1 hj' hj hne h1
    have h4 : halfOsc (fun θ => logSupp L θ - logSupp K θ) = halfOsc z := by
      rw [halfOsc_eq_of (i := i) (j := j) hi' hj', halfOsc_eq_of (z := z) (i := ⟨i', hi0⟩) (j := ⟨j', hj0⟩)
        (fun k => by simp only [hz, hi1]; exact hi' k) (fun k => by simp only [hz, hj1]; exact hj' k)]
      simp only [hz, hi1, hj1]
    rw [h4]
    linarith

/-- Relative concavity between two bodies whose ratios have some room. -/
lemma concaveOn_sub_of_lt (H : LogFunctional Φ η) (H' : LogFunctional Ψ μ) (hm : 0 ≤ m) (hκ : 0 ≤ κ) (hκκ : κ < κ')
    (hT : RelativeBound κ m T Φ Ψ) (hD : Dominates κ m Φ Ψ)
    (hK : IsBody K) (hL : IsBody L) (rK : Round κ' K) (rL : Round κ' L) :
    ConcaveOn ℝ (Icc 0 1) fun t => Φ (wulff id (interp (logSupp K) (logSupp L) t)) +
      -m * Ψ (wulff id (interp (logSupp K) (logSupp L) t)) +
      T * halfOsc (fun θ => logSupp L θ - logSupp K θ) ^ 2 * t ^ 2 / 2 := by
  have hf := hK.continuous_logSupp
  have hg := hL.continuous_logSupp
  have hκ' : 0 < κ' := hκ.trans_lt hκκ
  obtain ⟨i, j, hi, hj, -⟩ := exists_extreme (hg.sub hf)
  refine concaveOn_of_approx (convex_Icc 0 1) fun e he => ?_
  obtain ⟨e', h1, h2, h3⟩ : ∃ e', κ * Real.exp e' < κ' ∧ 0 < e' ∧ e' < e / (1 + m) := by
    have h : Continuous fun e => κ * Real.exp e := by fun_prop
    have h' := ((h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))).eventually
      (eventually_lt_nhds (b := κ') (by simpa using hκκ))
    exact (h'.and (Ioo_mem_nhdsGT (by positivity))).exists
  classical
  obtain ⟨S, hS1, hS⟩ := exists_net_subset hf hg h2 {i, j}
  have hbr := fun (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) => strictRound_net (continuous_interp hf hg t) hκ hκ'
    (Round.interp_le hκ' hK hL rK rL ht.1 ht.2) (hS t ht) h1
  refine ⟨_, concaveOn_net_sub H H' hT hD hK hL (S := S) (fun t ht => (hbr t ht).2)
    (hbr 0 (by simp)).1.compact.isBounded (hS1 (by simp : i ∈ _)) (hS1 (by simp : j ∈ _)) hi hj, fun t ht => ?_⟩
  have hB := isBody_wulff_id (continuous_interp hf hg t)
  have a := H.mono hB (hbr t ht).1 (wulff_subset_net S _)
  have b := H.le_add (hbr t ht).1 hB (hS t ht)
  have a' := mul_le_mul_of_nonneg_left (H'.mono hB (hbr t ht).1 (wulff_subset_net S _)) hm
  have b' := mul_le_mul_of_nonneg_left (H'.le_add (hbr t ht).1 hB (hS t ht)) hm
  rw [lt_div_iff₀ (by positivity)] at h3
  have := mul_nonneg h2.le hm
  rw [add_sub_add_right_eq_sub, abs_le]
  constructor <;> nlinarith

/-- The functional is continuous under thickening. -/
lemma LogFunctional.tendsto_thick (H : LogFunctional Φ η) (hK : IsBody K) (hL : IsBody L) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun a => Φ (wulff id (interp (logSupp (thick K a)) (logSupp (thick L a)) t))) (𝓝[>] 0)
      (𝓝 (Φ (wulff id (interp (logSupp K) (logSupp L) t)))) := by
  obtain ⟨C, hC, hCK⟩ := exists_logSupp_thick hK
  obtain ⟨D, hD, hDL⟩ := exists_logSupp_thick hL
  have hf := hK.continuous_logSupp
  have hg := hL.continuous_logSupp
  have lin : ∀ E : ℝ, Tendsto (fun a : ℝ => E * a) (𝓝[>] 0) (𝓝 0) := fun E => by
    have h : Continuous fun a : ℝ => E * a := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (lin (C + D)).const_add (Φ (wulff id (interp (logSupp K) (logSupp L) t)))) ?_ ?_
  all_goals
    filter_upwards [self_mem_nhdsWithin] with a ha
    have ha : 0 < a := ha
    have b1 := isBody_wulff_id (continuous_interp hf hg t)
    have b2 := isBody_wulff_id (continuous_interp (hK.thick ha.le).continuous_logSupp
      (hL.thick ha.le).continuous_logSupp t)
  · refine H.mono b1 b2 (wulff_mono fun θ => ?_)
    exact add_le_add (mul_le_mul_of_nonneg_left (hCK a ha.le θ).1 (sub_nonneg.2 ht.2))
      (mul_le_mul_of_nonneg_left (hDL a ha.le θ).1 ht.1)
  · refine H.wulff_le_add b2 b1 fun θ => ?_
    have e1 := mul_le_mul_of_nonneg_left (hCK a ha.le θ).2 (sub_nonneg.2 ht.2)
    have e2 := mul_le_mul_of_nonneg_left (hDL a ha.le θ).2 ht.1
    have e3 : (1 - t) * (C * a) ≤ C * a := mul_le_of_le_one_left (by positivity) (by linarith [ht.1])
    have e4 : t * (D * a) ≤ D * a := mul_le_of_le_one_left (by positivity) ht.2
    unfold interp; linarith

/-- The distance is continuous under thickening. -/
lemma tendsto_logDist_thick (hK : IsBody K) (hL : IsBody L) :
    Tendsto (fun a => halfOsc fun θ => logSupp (thick L a) θ - logSupp (thick K a) θ) (𝓝[>] 0)
      (𝓝 (halfOsc fun θ => logSupp L θ - logSupp K θ)) := by
  obtain ⟨C, hC, hCK⟩ := exists_logSupp_thick hK
  obtain ⟨D, hD, hDL⟩ := exists_logSupp_thick hL
  have hf := hK.continuous_logSupp
  have hg := hL.continuous_logSupp
  have lin : ∀ E : ℝ, Tendsto (fun a : ℝ => E * a) (𝓝[>] 0) (𝓝 0) := fun E => by
    have h : Continuous fun a : ℝ => E * a := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using (lin (-(C + D))).const_add (halfOsc fun θ => logSupp L θ - logSupp K θ))
    (by simpa using (lin (C + D)).const_add (halfOsc fun θ => logSupp L θ - logSupp K θ)) ?_ ?_
  all_goals
    filter_upwards [self_mem_nhdsWithin] with a ha
    have ha : 0 < a := ha
    obtain ⟨i, j, hi, hj, e⟩ := exists_extreme (hg.sub hf)
    obtain ⟨i', j', hi', hj', e'⟩ := exists_extreme
      ((hL.thick ha.le).continuous_logSupp.sub (hK.thick ha.le).continuous_logSupp)
    simp only [Pi.sub_apply] at hi hj hi' hj'
    have e : halfOsc (fun θ => logSupp L θ - logSupp K θ) = _ := e
    have e' : halfOsc (fun θ => logSupp (thick L a) θ - logSupp (thick K a) θ) = _ := e'
    simp only [Pi.sub_apply] at e e'
    rw [e, e']
    have p1 := hCK a ha.le i; have p2 := hCK a ha.le j; have p3 := hCK a ha.le i'; have p4 := hCK a ha.le j'
    have q1 := hDL a ha.le i; have q2 := hDL a ha.le j; have q3 := hDL a ha.le i'; have q4 := hDL a ha.le j'
    have := hi i'; have := hj j'; have := hi' i; have := hj' j
    have := mul_pos hC ha; have := mul_pos hD ha
    linarith [p1.1, p1.2, p2.1, p2.2, p3.1, p3.2, p4.1, p4.2, q1.1, q1.2, q2.1, q2.2, q3.1, q3.2, q4.1, q4.2]

/-- Relative concavity between two arbitrary bodies of the class. -/
theorem concaveOn_sub (H : LogFunctional Φ η) (H' : LogFunctional Ψ μ) (hm : 0 ≤ m) (hκ : 0 ≤ κ) (hκ1 : κ < 1)
    (hT : RelativeBound κ m T Φ Ψ) (hD : Dominates κ m Φ Ψ)
    (hK : IsBody K) (hL : IsBody L) (rK : Round κ K) (rL : Round κ L) :
    ConcaveOn ℝ (Icc 0 1) fun t => Φ (wulff id (interp (logSupp K) (logSupp L) t)) +
      -m * Ψ (wulff id (interp (logSupp K) (logSupp L) t)) +
      T * halfOsc (fun θ => logSupp L θ - logSupp K θ) ^ 2 * t ^ 2 / 2 := by
  refine concaveOn_of_tendsto (l := 𝓝[>] (0 : ℝ)) (convex_Icc 0 1) (F := fun a t =>
    Φ (wulff id (interp (logSupp (thick K a)) (logSupp (thick L a)) t)) +
      -m * Ψ (wulff id (interp (logSupp (thick K a)) (logSupp (thick L a)) t)) +
      T * halfOsc (fun θ => logSupp (thick L a) θ - logSupp (thick K a) θ) ^ 2 * t ^ 2 / 2) ?_ fun t ht => ?_
  · filter_upwards [self_mem_nhdsWithin] with a ha
    have ha : 0 < a := ha
    have bK := hK.thick ha.le
    have bL := hL.thick ha.le
    obtain ⟨k1, h1, r1⟩ := (strictRound_thick hK rK hκ1 ha).exists_lt bK
    obtain ⟨k2, h2, r2⟩ := (strictRound_thick hL rL hκ1 ha).exists_lt bL
    exact concaveOn_sub_of_lt H H' hm hκ (lt_min h1 h2) hT hD bK bL (r1.mono bK (min_le_left _ _))
      (r2.mono bL (min_le_right _ _))
  exact ((H.tendsto_thick hK hL ht).add ((H'.tendsto_thick hK hL ht).const_mul _)).add
    (((((tendsto_logDist_thick hK hL).pow 2).const_mul T).mul_const (t ^ 2)).div_const 2)

/-- **The comparison of the midpoint deficits.** -/
theorem deficit_sub_le (H : LogFunctional Φ η) (H' : LogFunctional Ψ μ) (hm : 0 ≤ m) (hκ : 0 ≤ κ) (hκ1 : κ < 1)
    (hT : RelativeBound κ m T Φ Ψ) (hD : Dominates κ m Φ Ψ)
    (hK : IsBody K) (hL : IsBody L) (rK : Round κ K) (rL : Round κ L) :
    m * deficit Ψ K L + T * logDist K L ^ 2 / 8 ≤ deficit Φ K L := by
  have h := (concaveOn_sub H H' hm hκ hκ1 hT hD hK hL rK rL).2 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have e0 : wulff id (interp (logSupp K) (logSupp L) 0) = K := by
    convert hK.wulff_logSupp using 2; funext θ; simp [interp]
  have e1 : wulff id (interp (logSupp K) (logSupp L) 1) = L := by
    convert hL.wulff_logSupp using 2; funext θ; simp [interp]
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, e0, e1] at h
  unfold deficit logDist
  linarith

end InverseConstants
