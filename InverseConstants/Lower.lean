module

public import InverseConstants.Round

@[expose] public section

/-!
# From polygons to two arbitrary bodies

If the second variation on all polygons is at least `T` on velocities of half oscillation one, then along the logarithmic
segment between two bodies the functional plus `T δ² t² / 2` is concave.
-/

open Set Filter Topology MeasureTheory
open scoped Pointwise

namespace InverseConstants

variable {Φ : Set Plane → ℝ} {η : Set Plane → Measure Dir} {κ κ' T : ℝ} {K L : Set Plane}

/-- `T` is a lower bound of the second variation on polygons with ratio larger than `κ`. -/
def PolygonBound (Φ : Set Plane → ℝ) (κ T : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] {u : ι → Dir} {c : ι → ℝ}, IsPolygon u c → StrictRound κ (wulff u c) →
    ∀ z, halfOsc z = 1 → T ≤ curv Φ u c z

lemma PolygonBound.le (H : LogFunctional Φ η) (hT : PolygonBound Φ κ T) {ι : Type} [Fintype ι] {u : ι → Dir} {c : ι → ℝ}
    (hP : IsPolygon u c) (hr : StrictRound κ (wulff u c)) (z : ι → ℝ) : T * halfOsc z ^ 2 ≤ curv Φ u c z := by
  cases isEmpty_or_nonempty ι
  · have : halfOsc z = 0 := by simp [halfOsc]
    rw [this]; simpa using H.curv_nonneg hP z
  rcases (halfOsc_nonneg z).eq_or_lt with h0 | h0
  · rw [← h0]; simpa using H.curv_nonneg hP z
  set a := halfOsc z with ha
  have h1 := hT hP hr (a⁻¹ • z) (by rw [halfOsc_smul (inv_nonneg.2 h0.le), ← ha, inv_mul_cancel₀ h0.ne'])
  have h2 : curv Φ u c (a⁻¹ • z) = a⁻¹ ^ 2 * curv Φ u c z := by
    rw [H.curv_eq_fderiv hP, H.curv_eq_fderiv hP]
    simp only [map_smul, _root_.smul_apply, smul_eq_mul]; ring
  rw [h2, inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)] at h1
  exact h1

/-- If a net of constraints is bounded at one time, it defines a body at all times. -/
lemma isBody_net {S : Finset Dir} {f g : Dir → ℝ} (hf : Continuous f) (hg : Continuous g) {t : ℝ}
    (hb : Bornology.IsBounded (net S (interp f g t))) (s : ℝ) : IsBody (net S (interp f g s)) := by
  obtain ⟨M, hM⟩ := (isCompact_range (hg.sub hf).abs).bddAbove
  refine isBody_of_finite (isBounded_wulff_of_le (s := |s - t| * M) hb fun i => ?_)
  have h1 := interp_add f g t (s - t) i
  rw [add_sub_cancel] at h1
  rw [h1]
  have h2 : (s - t) * (g i - f i) ≤ |s - t| * |g i - f i| := by rw [← abs_mul]; exact le_abs_self _
  have h3 := mul_le_mul_of_nonneg_left (hM (mem_range_self (i : Dir))) (abs_nonneg (s - t))
  simp only [Pi.sub_apply] at h3
  linarith

lemma LogFunctional.continuous_net (H : LogFunctional Φ η) {S : Finset Dir} {f g : Dir → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hb : Bornology.IsBounded (net S (interp f g 0))) :
    Continuous fun t => Φ (net S (interp f g t)) := by
  obtain ⟨M, hM⟩ := (isCompact_range (hg.sub hf).abs).bddAbove
  refine (LipschitzWith.of_le_add_mul' M fun s t => ?_).continuous
  refine H.wulff_le_add (isBody_net hf hg hb s) (isBody_net hf hg hb t) fun i => ?_
  have h1 := interp_add f g t (s - t) i
  rw [add_sub_cancel] at h1
  rw [h1, Real.dist_eq]
  have h2 : (s - t) * (g i - f i) ≤ |s - t| * |g i - f i| := by rw [← abs_mul]; exact le_abs_self _
  have h3 := mul_le_mul_of_nonneg_left (hM (mem_range_self (i : Dir))) (abs_nonneg (s - t))
  simp only [Pi.sub_apply] at h3
  linarith

/-- Strengthened concavity for a net of constraints that contains the two normals with extreme speeds. -/
lemma LogFunctional.concaveOn_net (H : LogFunctional Φ η) (hT : PolygonBound Φ κ T) (hK : IsBody K) (hL : IsBody L)
    {S : Finset Dir} (hr : ∀ t ∈ Icc (0 : ℝ) 1, StrictRound κ (net S (interp (logSupp K) (logSupp L) t)))
    (hb : Bornology.IsBounded (net S (interp (logSupp K) (logSupp L) 0))) {i j : Dir} (hi : i ∈ S) (hj : j ∈ S)
    (hi' : ∀ k, logSupp L k - logSupp K k ≤ logSupp L i - logSupp K i)
    (hj' : ∀ k, logSupp L j - logSupp K j ≤ logSupp L k - logSupp K k) :
    ConcaveOn ℝ (Icc 0 1) fun t => Φ (net S (interp (logSupp K) (logSupp L) t)) +
      T * halfOsc (fun θ => logSupp L θ - logSupp K θ) ^ 2 * t ^ 2 / 2 := by
  have hf := hK.continuous_logSupp
  have hg := hL.continuous_logSupp
  refine concaveOn_of_touching (H.continuous_net hf hg hb).continuousOn fun t ht => ?_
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
  refine ⟨fun s => Φ (wulff (fun k : S₀ => (k : Dir)) (c + (s - t) • z)), twiceDiffAt_line (H.smooth hP) z t, ?_, ?_, ?_⟩
  · simp only [hline, h1]
  · refine Eventually.of_forall fun s => ?_
    simp only [hline]
    refine H.mono (isBody_net hf hg hb s) (isBody_net hf hg (t := t) hP.bounded s) fun x hx => ?_
    rw [mem_net] at hx ⊢
    exact fun k hk => hx k (hS₀ hk)
  · rw [iteratedDeriv_line (H.smooth hP) z t, le_neg, ← H.curv_eq_fderiv hP z]
    have hr' : StrictRound κ (wulff (fun k : S₀ => (k : Dir)) c) := by
      have := hr t ⟨ht.1.le, ht.2.le⟩
      rw [← h1] at this; exact this
    refine le_of_eq_of_le ?_ (hT.le H hP hr' z)
    obtain ⟨i', hi0, hi1⟩ := exists_max_mem hL ht.2 hi' hi hne h1
    obtain ⟨j', hj0, hj1⟩ := exists_min_mem hK ht.1 hj' hj hne h1
    rw [halfOsc_eq_of (i := i) (j := j) hi' hj', halfOsc_eq_of (z := z) (i := ⟨i', hi0⟩) (j := ⟨j', hj0⟩)
      (fun k => by simp only [hz, hi1]; exact hi' k) (fun k => by simp only [hz, hj1]; exact hj' k)]
    simp only [hz, hi1, hj1]

/-- Strengthened concavity between two bodies whose ratios have some room. -/
lemma LogFunctional.concaveOn_of_lt (H : LogFunctional Φ η) (hκ : 0 ≤ κ) (hκκ : κ < κ') (hT : PolygonBound Φ κ T)
    (hK : IsBody K) (hL : IsBody L) (rK : Round κ' K) (rL : Round κ' L) :
    ConcaveOn ℝ (Icc 0 1) fun t => Φ (wulff id (interp (logSupp K) (logSupp L) t)) +
      T * halfOsc (fun θ => logSupp L θ - logSupp K θ) ^ 2 * t ^ 2 / 2 := by
  have hf := hK.continuous_logSupp
  have hg := hL.continuous_logSupp
  have hκ' : 0 < κ' := hκ.trans_lt hκκ
  obtain ⟨i, j, hi, hj, -⟩ := exists_extreme (hg.sub hf)
  refine concaveOn_of_approx (convex_Icc 0 1) fun e he => ?_
  obtain ⟨e', h1, h2, h3⟩ : ∃ e', κ * Real.exp e' < κ' ∧ 0 < e' ∧ e' < e := by
    have h : Continuous fun e => κ * Real.exp e := by fun_prop
    have h' := ((h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))).eventually
      (eventually_lt_nhds (b := κ') (by simpa using hκκ))
    exact (h'.and (Ioo_mem_nhdsGT he)).exists
  classical
  obtain ⟨S, hS1, hS⟩ := exists_net_subset hf hg h2 {i, j}
  have hbr := fun (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) => strictRound_net (continuous_interp hf hg t) hκ hκ'
    (Round.interp_le hκ' hK hL rK rL ht.1 ht.2) (hS t ht) h1
  refine ⟨_, H.concaveOn_net hT hK hL (S := S) (fun t ht => (hbr t ht).2)
    (hbr 0 (by simp)).1.compact.isBounded (hS1 (by simp : i ∈ _)) (hS1 (by simp : j ∈ _)) hi hj, fun t ht => ?_⟩
  have hB := isBody_wulff_id (continuous_interp hf hg t)
  have a := H.mono hB (hbr t ht).1 (wulff_subset_net S _)
  have b := H.le_add (hbr t ht).1 hB (hS t ht)
  rw [add_sub_add_right_eq_sub, abs_of_nonneg (by linarith)]
  linarith

lemma concaveOn_of_tendsto {α : Type*} {l : Filter α} [l.NeBot] {s : Set ℝ} (hs : Convex ℝ s) {F : α → ℝ → ℝ} {f : ℝ → ℝ}
    (hF : ∀ᶠ a in l, ConcaveOn ℝ s (F a)) (h : ∀ t ∈ s, Tendsto (fun a => F a t) l (𝓝 (f t))) : ConcaveOn ℝ s f := by
  refine ⟨hs, fun x hx y hy p q hp hq hpq => ?_⟩
  exact le_of_tendsto_of_tendsto (((h x hx).const_mul p).add ((h y hy).const_mul q)) (h _ (hs hx hy hp hq hpq))
    (hF.mono fun a ha => ha.2 hx hy hp hq hpq)

/-- Strengthened concavity between two arbitrary bodies of the class. -/
theorem LogFunctional.concaveOn (H : LogFunctional Φ η) (hκ : 0 ≤ κ) (hκ1 : κ < 1) (hT : PolygonBound Φ κ T)
    (hK : IsBody K) (hL : IsBody L) (rK : Round κ K) (rL : Round κ L) :
    ConcaveOn ℝ (Icc 0 1) fun t => Φ (wulff id (interp (logSupp K) (logSupp L) t)) +
      T * halfOsc (fun θ => logSupp L θ - logSupp K θ) ^ 2 * t ^ 2 / 2 := by
  obtain ⟨C, hC, hCK⟩ := exists_logSupp_thick hK
  obtain ⟨D, hD, hDL⟩ := exists_logSupp_thick hL
  have hf := hK.continuous_logSupp
  have hg := hL.continuous_logSupp
  refine concaveOn_of_tendsto (l := 𝓝[>] (0 : ℝ)) (convex_Icc 0 1) (F := fun a t =>
    Φ (wulff id (interp (logSupp (thick K a)) (logSupp (thick L a)) t)) +
      T * halfOsc (fun θ => logSupp (thick L a) θ - logSupp (thick K a) θ) ^ 2 * t ^ 2 / 2) ?_ fun t ht => ?_
  · filter_upwards [self_mem_nhdsWithin] with a ha
    have ha : 0 < a := ha
    have bK := hK.thick ha.le
    have bL := hL.thick ha.le
    obtain ⟨k1, h1, r1⟩ := (strictRound_thick hK rK hκ1 ha).exists_lt bK
    obtain ⟨k2, h2, r2⟩ := (strictRound_thick hL rL hκ1 ha).exists_lt bL
    exact H.concaveOn_of_lt hκ (lt_min h1 h2) hT bK bL (r1.mono bK (min_le_left _ _)) (r2.mono bL (min_le_right _ _))
  have lin : ∀ E : ℝ, Tendsto (fun a : ℝ => E * a) (𝓝[>] 0) (𝓝 0) := fun E => by
    have h : Continuous fun a : ℝ => E * a := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun a => Φ (wulff id (interp (logSupp (thick K a)) (logSupp (thick L a)) t))) (𝓝[>] 0)
      (𝓝 (Φ (wulff id (interp (logSupp K) (logSupp L) t)))) := by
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
  have h2 : Tendsto (fun a => halfOsc fun θ => logSupp (thick L a) θ - logSupp (thick K a) θ) (𝓝[>] 0)
      (𝓝 (halfOsc fun θ => logSupp L θ - logSupp K θ)) := by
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
  exact h1.add ((((h2.pow 2).const_mul T).mul_const (t ^ 2)).div_const 2)

/-- The lower bound for the midpoint deficit. -/
theorem LogFunctional.le_midpoint (H : LogFunctional Φ η) (hκ : 0 ≤ κ) (hκ1 : κ < 1) (hT : PolygonBound Φ κ T)
    (hK : IsBody K) (hL : IsBody L) (rK : Round κ K) (rL : Round κ L) :
    T * halfOsc (fun θ => logSupp L θ - logSupp K θ) ^ 2 ≤
      8 * (Φ (wulff id (interp (logSupp K) (logSupp L) (1 / 2))) - (Φ K + Φ L) / 2) := by
  have h := (H.concaveOn hκ hκ1 hT hK hL rK rL).2 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have e0 : wulff id (interp (logSupp K) (logSupp L) 0) = K := by
    convert hK.wulff_logSupp using 2; funext θ; simp [interp]
  have e1 : wulff id (interp (logSupp K) (logSupp L) 1) = L := by
    convert hL.wulff_logSupp using 2; funext θ; simp [interp]
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, e0, e1] at h
  linarith

/-- The lower bound for the pairing of the logarithmic velocity with the difference of the measures. -/
theorem LogFunctional.le_pairing (H : LogFunctional Φ η) (hκ : 0 ≤ κ) (hκ1 : κ < 1) (hT : PolygonBound Φ κ T)
    (hK : IsBody K) (hL : IsBody L) (rK : Round κ K) (rL : Round κ L) :
    T * halfOsc (fun θ => logSupp L θ - logSupp K θ) ^ 2 ≤
      ∫ θ, (logSupp L θ - logSupp K θ) ∂η K - ∫ θ, (logSupp L θ - logSupp K θ) ∂η L := by
  have hw : Continuous fun θ => logSupp L θ - logSupp K θ := hL.continuous_logSupp.sub hK.continuous_logSupp
  set A := T * halfOsc (fun θ => logSupp L θ - logSupp K θ) ^ 2 with hA
  have d0 : HasDerivAt (fun t => Φ (wulff id (interp (logSupp K) (logSupp L) t)))
      (∫ θ, (logSupp L θ - logSupp K θ) ∂η K) 0 := by
    convert H.deriv hK hw using 1
    funext t; congr 2; funext θ; unfold interp; ring
  have d1 : HasDerivAt (fun t => Φ (wulff id (interp (logSupp K) (logSupp L) t)))
      (∫ θ, (logSupp L θ - logSupp K θ) ∂η L) 1 := by
    have h := H.deriv hL hw
    rw [show (0 : ℝ) = 1 - 1 by ring] at h
    convert h.comp_sub_const 1 1 using 1
    funext t; congr 2; funext θ; unfold interp; ring
  have q : ∀ x : ℝ, HasDerivAt (fun t : ℝ => A * t ^ 2 / 2) (A * x) x := fun x => by
    have := (((hasDerivAt_id x).pow 2).const_mul A).div_const 2
    refine this.congr_deriv ?_
    simp; ring
  have := deriv_one_le_deriv_zero (H.concaveOn hκ hκ1 hT hK hL rK rL) (d0.add (q 0)) (d1.add (q 1))
  linarith

/-- The pairing is at most `δ` times the total variation. -/
theorem LogFunctional.pairing_le [∀ K, IsFiniteMeasure (η K)] (H : LogFunctional Φ η) (hK : IsBody K) (hL : IsBody L) :
    ∫ θ, (logSupp L θ - logSupp K θ) ∂η K - ∫ θ, (logSupp L θ - logSupp K θ) ∂η L ≤
      halfOsc (fun θ => logSupp L θ - logSupp K θ) * tvDist (η K) (η L) := by
  have hw : Continuous fun θ => logSupp L θ - logSupp K θ := hL.continuous_logSupp.sub hK.continuous_logSupp
  obtain ⟨i, j, hi, hj, e⟩ := exists_extreme hw
  have := H.prob hK
  have := H.prob hL
  refine integral_sub_le_mul_tvDist hw.measurable
    (a := ((logSupp L i - logSupp K i) + (logSupp L j - logSupp K j)) / 2) fun θ => ?_
  rw [e, abs_le]
  constructor <;> linarith [hi θ, hj θ]

end InverseConstants
