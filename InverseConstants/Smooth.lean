module

public import InverseConstants.EdgeInt
public import InverseConstants.Numer

@[expose] public section

/-!
# Twice differentiable dependence on the logarithmic support numbers of a polygon
-/

open Set Filter Topology MeasureTheory
open scoped Pointwise

namespace InverseConstants

/-- A measurable property of pairs that holds for almost every first coordinate. -/
lemma ae_prod_of_forall {P : ℝ × ℝ → Prop} (hP : MeasurableSet {p | P p}) {S T : Set ℝ} (hT : MeasurableSet T)
    (h : ∀ σ ∈ T, ∀ᵐ θ : ℝ, P (θ, σ)) : ∀ᵐ p ∂(volume.restrict S).prod (volume.restrict T), P p := by
  rw [Measure.ae_prod_iff_ae_ae hP]
  refine (Measure.ae_ae_comm (p := fun θ σ => P (θ, σ)) hP).2 ?_
  filter_upwards [ae_restrict_mem hT] with σ hσ
  exact ae_restrict_of_ae (h σ hσ)

variable {ι : Type} [Fintype ι] {u : ι → Dir} {α : ι → ℝ} {c : ι → ℝ}

/-- The signs of the constraints in the direction in which a line enters the polygon. -/
noncomputable def side (α : ι → ℝ) (i : ι) (θ : ℝ) (k : ι) : Bool :=
  decide (0 < -sg (Real.sin (α i - θ)) * Real.sin (α k - θ))

omit [Fintype ι] in
lemma side_self (i : ι) (θ : ℝ) : side α i θ i = false := by
  have : ¬ 0 < -sg (Real.sin (α i - θ)) * Real.sin (α i - θ) := by
    rw [neg_mul, sg_mul_self]; linarith [abs_nonneg (Real.sin (α i - θ))]
  simp only [side, this, decide_false]

omit [Fintype ι] in
lemma sb_side (i k : ι) (θ : ℝ) : |Real.sin (α k - θ)| =
    -sg (Real.sin (α i - θ)) * (sb (side α i θ k) * Real.sin (α k - θ)) := by
  rw [side, ← sg_eq_sb, mul_left_comm, sg_mul_self, abs_mul, abs_neg]
  have : |sg (Real.sin (α i - θ))| = 1 := by rcases sg_eq (Real.sin (α i - θ)) with h | h <;> rw [h] <;> simp
  rw [this, one_mul]

/-- The generic directions: no line of normal `θ` through the dividing point meets two constraints at once. -/
def Generic (α : ι → ℝ) (i jp jm : ι) (c : ι → ℝ) (p : ℝ × ℝ) : Prop :=
  (∀ k, Real.sin (α k - p.1) ≠ 0) ∧ ∀ j k, ∀ b b' : Bool, j ≠ k → (j = i → b = false) → (k = i → b' = false) →
    num (kap α i) (muu α i) i jp jm b j p.2 c * (sb b' * Real.sin (α k - p.1)) ≠
      num (kap α i) (muu α i) i jp jm b' k p.2 c * (sb b * Real.sin (α j - p.1))

lemma measurableSet_generic (i jp jm : ι) : MeasurableSet {p | Generic α i jp jm c p} := by
  have h1 : ∀ k, MeasurableSet {p : ℝ × ℝ | Real.sin (α k - p.1) ≠ 0} := fun k =>
    (isOpen_ne_fun (by fun_prop) continuous_const).measurableSet
  have h2 : ∀ b k, Continuous fun p : ℝ × ℝ => num (kap α i) (muu α i) i jp jm b k p.2 c := fun b k => by
    unfold num edgeCoord; fun_prop
  have h3 : ∀ j k b b', MeasurableSet {p : ℝ × ℝ | num (kap α i) (muu α i) i jp jm b j p.2 c * (sb b' * Real.sin (α k - p.1)) ≠
      num (kap α i) (muu α i) i jp jm b' k p.2 c * (sb b * Real.sin (α j - p.1))} := fun j k b b' =>
    (isOpen_ne_fun ((h2 b j).mul (by fun_prop)) ((h2 b' k).mul (by fun_prop))).measurableSet
  unfold Generic
  simp only [ofPred_and, ofPred_forall]
  exact (MeasurableSet.iInter h1).inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun k =>
    MeasurableSet.iInter fun b => MeasurableSet.iInter fun b' => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun _ => h3 j k b b')

lemma ae_generic (hinj : Function.Injective u) (hα : ∀ k, (α k : Dir) = u k) {i jp jm : ι}
    (h0 : ∀ k b, (k = i → b = false) → ∀ σ ∈ Ioo (0 : ℝ) 1, 0 < num (kap α i) (muu α i) i jp jm b k σ c) :
    ∀ᵐ p ∂(volume.restrict (Ioc 0 Real.pi)).prod (volume.restrict (Ioo (0 : ℝ) 1)), Generic α i jp jm c p := by
  refine ae_prod_of_forall (measurableSet_generic i jp jm) measurableSet_Ioo fun σ hσ => ?_
  refine (ae_all_iff.2 fun k => ae_sin_ne (α k)).and (ae_all_iff.2 fun j => ae_all_iff.2 fun k => ae_all_iff.2 fun b =>
    ae_all_iff.2 fun b' => ?_)
  by_cases hjk : j = k
  · exact ae_of_all _ fun θ h => absurd hjk h
  by_cases hb : j = i → b = false
  swap; · exact ae_of_all _ fun θ _ h => absurd h hb
  by_cases hb' : k = i → b' = false
  swap; · exact ae_of_all _ fun θ _ _ h => absurd h hb'
  set n := num (kap α i) (muu α i) i jp jm b j σ c with hn
  set n' := num (kap α i) (muu α i) i jp jm b' k σ c with hn'
  have hn0 : 0 < n := h0 j b hb σ hσ
  have hsb : ∀ b, sb b ≠ 0 := fun b => by cases b <;> simp [sb]
  have hin : ∀ θ, inner ℝ ((n * sb b') • unitVec (α k) - (n' * sb b) • unitVec (α j)) (along θ) =
      n * (sb b' * Real.sin (α k - θ)) - n' * (sb b * Real.sin (α j - θ)) := fun θ => by
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, inner_unitVec_along, inner_unitVec_along]; ring
  have hv : (n * sb b') • unitVec (α k) - (n' * sb b) • unitVec (α j) ≠ 0 := fun h => by
    have h1 := hin (α j)
    rw [h, inner_zero_left, sub_self, Real.sin_zero, mul_zero, mul_zero, sub_zero] at h1
    have h2 : Real.sin (α k - α j) = 0 := by
      have := mul_eq_zero.1 h1.symm
      exact (mul_eq_zero.1 (this.resolve_left hn0.ne')).resolve_left (hsb b')
    exact hjk (hinj (by rw [← hα, ← hα]; exact (dir_eq_of_sin h2).symm))
  filter_upwards [ae_inner_along hv] with θ hθ _ _ _ h
  exact hθ (by rw [hin]; exact sub_eq_zero.2 h)

/-- The chord through the dividing point. -/
lemma chord_edge (hα : ∀ k, (α k : Dir) = u k) {i jp jm : ι} (hne : (Finset.univ : Finset ι).Nonempty) {σ θ : ℝ}
    (hx : pt α i c (edgeCoord (kap α i) (muu α i) i jp jm c σ) ∈ wulff u c) (hθ : ∀ k, Real.sin (α k - θ) ≠ 0) :
    chord (wulff u c) θ (inner ℝ (unitVec θ) (pt α i c (edgeCoord (kap α i) (muu α i) i jp jm c σ))) =
      Finset.univ.inf' hne fun k => |Real.sin (α k - θ)|⁻¹ * num (kap α i) (muu α i) i jp jm (side α i θ k) k σ c := by
  rw [chord_through hα (i := i) hne hx (by rw [inner_pt]; simp [kap, muu]) hθ]
  refine Finset.inf'_congr _ rfl fun k _ => ?_
  rw [inner_pt, sg_eq_sb, div_eq_inv_mul]; rfl

/-- The integrand of the weight of an edge. -/
noncomputable def edgeKer (u : ι → Dir) (α : ι → ℝ) (i jp jm : ι) (c' : ι → ℝ) (a : ℝ × ℝ × ℝ) : ℝ :=
  2 * a.1 * chord (wulff u c') a.2.1 (inner ℝ (unitVec a.2.1) (pt α i c' (edgeCoord (kap α i) (muu α i) i jp jm c' a.2.2))) ^
    (a.1 - 1) / ((a.1 + 1) * chordInt a.1 (wulff u c'))

omit [Fintype ι] in
lemma measurable_edgeKer {c' : ι → ℝ} (hB : IsBody (wulff u c')) (i jp jm : ι) : Measurable (edgeKer u α i jp jm c') := by
  have h : Continuous fun a : ℝ × ℝ × ℝ => inner ℝ (unitVec a.2.1) (pt α i c' (edgeCoord (kap α i) (muu α i) i jp jm c' a.2.2)) := by
    unfold pt linePt edgeCoord
    have := continuous_unitVec
    fun_prop
  exact hB.measurable_kernel.comp (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk h.measurable))

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

/-- The measure on the exponent, the direction and the position on the edge. -/
noncomputable def edgeMeas (ν : Measure ℝ) : Measure (ℝ × ℝ × ℝ) :=
  ν.prod ((volume.restrict (Ioc 0 Real.pi)).prod (volume.restrict (Ioo (0 : ℝ) 1)))

instance : IsFiniteMeasure (edgeMeas ν) := by unfold edgeMeas; infer_instance

/-- The weight of an edge as one integral. -/
lemma weight_eq (hν : ∀ᵐ q ∂ν, q ∈ Icc (1 : ℝ) 3) (hP : IsPolygon u c) (hα : ∀ k, (α k : Dir) = u k) {i jp jm : ι}
    (hlt : -bnd (kap α i) (fun k => -muu α i k) i jm c < bnd (kap α i) (muu α i) i jp c)
    (hE : ∀ X, pt α i c X ∈ wulff u c ↔
      X ∈ Icc (-bnd (kap α i) (fun k => -muu α i k) i jm c) (bnd (kap α i) (muu α i) i jp c))
    {b : Dir → ℝ} (hb : Continuous b) (hb1 : b (u i) = 1) (hb0 : ∀ j, j ≠ i → b (u j) = 0) :
    ∫ φ, b φ ∂coneChord ν (wulff u c) = Real.exp (c i) *
      (bnd (kap α i) (muu α i) i jp c - -bnd (kap α i) (fun k => -muu α i k) i jm c) *
        ∫ a, edgeKer u α i jp jm c a ∂edgeMeas ν := by
  have hB := hP.isBody
  obtain ⟨C, hC0, hC⟩ := hB.kernel_bound
  have hq : ∀ᵐ a ∂edgeMeas ν, a.1 ∈ Icc (1 : ℝ) 3 := Measure.quasiMeasurePreserving_fst.ae hν
  have hi : Integrable (edgeKer u α i jp jm c) (edgeMeas ν) := by
    refine Integrable.of_bound (measurable_edgeKer hB i jp jm).aestronglyMeasurable C ?_
    filter_upwards [hq] with a ha
    have := hC a.1 ha (a.2.1, inner ℝ (unitVec a.2.1) (pt α i c (edgeCoord (kap α i) (muu α i) i jp jm c a.2.2)))
    rw [edgeKer, Real.norm_of_nonneg this.1]; exact this.2
  rw [← hB.integral_rate_law hν hb]
  rw [edgeMeas, integral_prod _ hi, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hν, hi.prod_right_ae] with q hq hi2
  rw [integral_rate_edge hP hα hlt hE hb hb1 hb0 hq.1, integral_prod _ hi2]
  have e : ∀ θ σ, edgeKer u α i jp jm c (q, θ, σ) = 2 * q / ((q + 1) * chordInt q (wulff u c)) *
      chord (wulff u c) θ (inner ℝ (unitVec θ) (pt α i c (edgeCoord (kap α i) (muu α i) i jp jm c σ))) ^ (q - 1) :=
    fun θ σ => by rw [edgeKer]; ring
  simp only [e, integral_const_mul, edgeCoord]
  ring

/-- The weights are differentiable in the logarithmic support numbers. -/
theorem differentiableAt_weight (hν : ∀ᵐ q ∂ν, q ∈ Icc (1 : ℝ) 3) (hP : IsPolygon u c) (i : ι) {b : Dir → ℝ}
    (hb : Continuous b) (hb1 : b (u i) = 1) (hb0 : ∀ j, j ≠ i → b (u j) = 0) :
    DifferentiableAt ℝ (fun c' : ι → ℝ => ∫ φ, b φ ∂coneChord ν (wulff u c')) c := by
  choose α hα using fun k => (QuotientAddGroup.mk_surjective (u k) : ∃ t : ℝ, (t : Dir) = u k)
  have hinj := hP.injective
  have hne : (Finset.univ : Finset ι).Nonempty := ⟨i, Finset.mem_univ i⟩
  have C := config_of_polygon hP hinj hα i
  obtain ⟨jp, hjp, hp⟩ := C.exists_first
  obtain ⟨jm, hjm, hm⟩ := C.neg.exists_first
  obtain ⟨τ, hτ⟩ := C.exists_between
  have hlt : -bnd (kap α i) (fun k => -muu α i k) i jm c < bnd (kap α i) (muu α i) i jp c := by
    linarith [(hτ jp hjp).1, (hτ jm hjm).2]
  have cp := contDiff_bnd (kap α i) (muu α i) i jp
  have cm := contDiff_bnd (kap α i) (fun k => -muu α i k) i jm
  have hltev : ∀ᶠ c' in 𝓝 c, -bnd (kap α i) (fun k => -muu α i k) i jm c' < bnd (kap α i) (muu α i) i jp c' :=
    cm.neg.continuous.continuousAt.eventually_lt cp.continuous.continuousAt hlt
  -- the good neighbourhood
  have hN : ∀ᶠ c' in 𝓝 c, IsPolygon u c' ∧
      -bnd (kap α i) (fun k => -muu α i k) i jm c' < bnd (kap α i) (muu α i) i jp c' ∧
      ∀ X, pt α i c' X ∈ wulff u c' ↔
        X ∈ Icc (-bnd (kap α i) (fun k => -muu α i k) i jm c') (bnd (kap α i) (muu α i) i jp c') := by
    filter_upwards [hP.eventually, hltev, eventually_first hp, eventually_first hm] with c' h1 h2 h3 h4
    exact ⟨h1, h2, fun X => pt_mem_iff hα C.μ0 hjp hjm h3 h4⟩
  obtain ⟨M, hM0, hM, hpos⟩ := C.exists_num hjp hjm hp hm
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff_ball.1 hN
  obtain ⟨r, hMr, hr0, hr1⟩ := (hM.and (Ioo_mem_nhdsGT hr₀)).exists
  have hball' : ∀ c' ∈ Metric.ball c r, _ := fun c' h => hball c' (Metric.ball_subset_ball hr1.le h)
  have hcr := Metric.mem_ball_self (x := c) hr0
  -- the representation of the chord
  have hrep : ∀ c' ∈ Metric.ball c r, ∀ σ ∈ Ioo (0 : ℝ) 1, ∀ θ, (∀ k, Real.sin (α k - θ) ≠ 0) →
      chord (wulff u c') θ (inner ℝ (unitVec θ) (pt α i c' (edgeCoord (kap α i) (muu α i) i jp jm c' σ))) =
        Finset.univ.inf' hne fun k =>
          |Real.sin (α k - θ)|⁻¹ * num (kap α i) (muu α i) i jp jm (side α i θ k) k σ c' := fun c' h σ hσ θ hθ => by
    obtain ⟨-, h2, h3⟩ := hball' c' h
    refine chord_edge hα hne ((h3 _).2 ⟨?_, ?_⟩) hθ <;> unfold edgeCoord <;> nlinarith [hσ.1, hσ.2]
  have hside : ∀ θ k, k = i → side α i θ k = false := fun θ k h => by rw [h, side_self]
  obtain ⟨B, hB0, hB⟩ := hP.isBody.kernel_bound
  have hae : ∀ᵐ a ∂edgeMeas ν, a.1 ∈ Icc (1 : ℝ) 3 ∧ a.2.2 ∈ Ioo (0 : ℝ) 1 ∧ Generic α i jp jm c a.2 := by
    refine (Measure.quasiMeasurePreserving_fst.ae hν).and ?_
    refine Measure.quasiMeasurePreserving_snd.ae (p := fun p : ℝ × ℝ => p.2 ∈ Ioo (0 : ℝ) 1 ∧ Generic α i jp jm c p) ?_
    exact (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)).and (ae_generic hinj hα hpos)
  have hlip : ∀ᵐ a ∂edgeMeas ν, LogLip (Metric.ball c r) (2 * M + 4) (edgeKer u α i jp jm · a) := by
    filter_upwards [hae] with ⟨q, θ, σ⟩ ⟨hq, hσ, hg⟩
    dsimp only at hq hσ hg
    have hq1 : 0 ≤ q - 1 := by linarith [hq.1]
    have l1 : LogLip (Metric.ball c r) M fun c' =>
        chord (wulff u c') θ (inner ℝ (unitVec θ) (pt α i c' (edgeCoord (kap α i) (muu α i) i jp jm c' σ))) :=
      (LogLip.inf' hne fun k _ => (hMr k _ (hside θ k) σ hσ).const_mul (inv_nonneg.2 (abs_nonneg (Real.sin (α k - θ))))).congr
        fun c' h => hrep c' h σ hσ θ hg.1
    have l2 := l1.rpow hM0 hq1 (by linarith [hq.2] : q - 1 ≤ 2)
    have l3 : LogLip (Metric.ball c r) 4 fun c' => (chordInt q (wulff u c'))⁻¹ := by
      refine ⟨fun x _ => inv_nonneg.2 ((isBody_all hP.bounded x).chordInt_pos hq).le, fun x _ y _ => ?_⟩
      have p1 := (isBody_all hP.bounded x).chordInt_pos hq
      have p2 := (isBody_all hP.bounded y).chordInt_pos hq
      have := chordInt_le_exp hq hP.bounded y x
      rw [dist_comm] at this
      rw [← div_eq_mul_inv, le_div_iff₀ p2, inv_mul_le_iff₀ p1, mul_comm]
      exact this
    have h2 : 0 ≤ 2 * q / (q + 1) := div_nonneg (by linarith [hq.1]) (by linarith [hq.1])
    refine ((l2.mul l3).const_mul h2).congr fun c' _ => ?_
    simp only [edgeKer]; rw [div_eq_mul_inv, mul_inv]; ring
  have hint : DifferentiableAt ℝ (fun c' => ∫ a, edgeKer u α i jp jm c' a ∂edgeMeas ν) c := by
    refine differentiableAt_integral (r := r) (M := 2 * M + 4) (B := Real.exp ((2 * M + 4) * r) * B) hr0 (by positivity)
      (by positivity) (fun c' _ => (measurable_edgeKer (isBody_all hP.bounded c') i jp jm).aestronglyMeasurable) ?_ hlip ?_
    · filter_upwards [hlip, hae] with a h1 h2 c' hc'
      have h3 := hB a.1 h2.1 (a.2.1, inner ℝ (unitVec a.2.1) (pt α i c (edgeCoord (kap α i) (muu α i) i jp jm c a.2.2)))
      refine (h1.2 c' hc' c hcr).trans (mul_le_mul (Real.exp_le_exp.2 ?_) h3.2 h3.1 (Real.exp_pos _).le)
      exact mul_le_mul_of_nonneg_left (Metric.mem_ball.1 hc').le (by positivity)
    · filter_upwards [hae] with ⟨q, θ, σ⟩ ⟨hq, hσ, hg⟩
      dsimp only at hq hσ hg
      have hd0 : ∀ k, 0 < |Real.sin (α k - θ)| := fun k => abs_pos.2 (hg.1 k)
      set D := -sg (Real.sin (α i - θ)) with hD
      have hD0 : D ≠ 0 := by rcases sg_eq (Real.sin (α i - θ)) with h | h <;> rw [hD, h] <;> norm_num
      have d1 : DifferentiableAt ℝ (fun c' => Finset.univ.inf' hne fun k =>
          |Real.sin (α k - θ)|⁻¹ * num (kap α i) (muu α i) i jp jm (side α i θ k) k σ c') c := by
        refine differentiableAt_inf' hne (F := fun k c' =>
          |Real.sin (α k - θ)|⁻¹ * num (kap α i) (muu α i) i jp jm (side α i θ k) k σ c')
          (fun k => ((contDiff_num jp jm _ k σ).differentiable one_ne_zero c).const_mul _) fun j k hjk h => ?_
        refine hg.2 j k (side α i θ j) (side α i θ k) hjk (hside θ j) (hside θ k) ?_
        dsimp only at h ⊢
        rw [inv_mul_eq_div, inv_mul_eq_div, div_eq_div_iff (hd0 j).ne' (hd0 k).ne', sb_side i k, sb_side i j, ← hD] at h
        refine mul_left_cancel₀ hD0 ?_
        linear_combination h
      have d2 : DifferentiableAt ℝ (fun c' =>
          chord (wulff u c') θ (inner ℝ (unitVec θ) (pt α i c' (edgeCoord (kap α i) (muu α i) i jp jm c' σ)))) c :=
        d1.congr_of_eventuallyEq (eventually_of_mem (Metric.ball_mem_nhds c hr0) fun c' h => hrep c' h σ hσ θ hg.1)
      have h0 : chord (wulff u c) θ (inner ℝ (unitVec θ) (pt α i c (edgeCoord (kap α i) (muu α i) i jp jm c σ))) ≠ 0 := by
        rw [hrep c hcr σ hσ θ hg.1]
        refine ne_of_gt ((Finset.lt_inf'_iff _).2 fun k _ => ?_)
        exact mul_pos (inv_pos.2 (hd0 k)) (hpos k _ (hside θ k) σ hσ)
      have d3 := differentiableAt_chordInt hq hP
      have h3 : (q + 1) * chordInt q (wulff u c) ≠ 0 :=
        mul_ne_zero (by linarith [hq.1]) (hP.isBody.chordInt_pos hq).ne'
      have d4 : DifferentiableAt ℝ (fun c' : ι → ℝ => (q + 1) * chordInt q (wulff u c')) c := d3.const_mul _
      simp only [edgeKer]
      have d5 := (d2.rpow_const (p := q - 1) (Or.inl h0)).const_mul (2 * q)
      simp only [div_eq_mul_inv]
      exact d5.fun_mul (d4.fun_inv h3)
  have hfac : DifferentiableAt ℝ (fun c' : ι → ℝ => Real.exp (c' i) *
      (bnd (kap α i) (muu α i) i jp c' - -bnd (kap α i) (fun k => -muu α i k) i jm c')) c := by
    have := cp.differentiable one_ne_zero c
    have := cm.differentiable one_ne_zero c
    fun_prop
  refine (hfac.fun_mul hint).congr_of_eventuallyEq (hN.mono fun c' ⟨h1, h2, h3⟩ => ?_)
  exact weight_eq hν h1 hα h2 h3 hb hb1 hb0

/-- The averaged logarithmic chord integral is twice differentiable in the logarithmic support numbers of a polygon. -/
theorem twiceDiffAt_logChord_polygon (hν : ∀ᵐ q ∂ν, q ∈ Icc (1 : ℝ) 3) (hP : IsPolygon u c) :
    TwiceDiffAt (fun c' : ι → ℝ => logChord ν (wulff u c')) c := by
  choose b hb hb1 hb0 using exists_bump hP.injective
  exact twiceDiffAt_logChord hν hP.bounded hb hb1 hb0 fun i => differentiableAt_weight hν hP i (hb i) (hb1 i) (hb0 i)

end InverseConstants
