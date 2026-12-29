module

public import InverseConstants.Endpoint

@[expose] public section

/-!
# Almost every chord ends at a smooth boundary point

For almost every line that meets the interior of a planar body, the outer normal at the upper end point of the chord is
unique, and the normal depends measurably on the line.
-/

open Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal

namespace InverseConstants

/-- A direction is determined by a nonzero vector orthogonal to it. -/
lemma dir_eq_of_proj_eq_zero {φ ψ : Dir} {w : Plane} (hw : w ≠ 0) (h1 : proj φ w = 0) (h2 : proj ψ w = 0) : φ = ψ := by
  induction φ using QuotientAddGroup.induction_on with
  | H a =>
  induction ψ using QuotientAddGroup.induction_on with
  | H b =>
    have h1' : w 0 * Real.cos a + w 1 * Real.sin a = 0 := abs_eq_zero.1 h1
    have h2' : w 0 * Real.cos b + w 1 * Real.sin b = 0 := abs_eq_zero.1 h2
    have e0 : w 0 * Real.sin (a - b) = 0 := by
      rw [Real.sin_sub]; linear_combination Real.sin a * h2' - Real.sin b * h1'
    have e1 : w 1 * Real.sin (a - b) = 0 := by
      rw [Real.sin_sub]; linear_combination Real.cos b * h1' - Real.cos a * h2'
    have hs : Real.sin (a - b) = 0 := by
      by_contra hne
      refine hw ?_
      ext i; fin_cases i
      · simpa [hne] using e0
      · simpa [hne] using e1
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 hs
    rw [← sub_eq_zero]
    exact (AddCircle.coe_eq_zero_iff Real.pi).2 ⟨n, by rw [zsmul_eq_mul]; exact hn⟩

variable {K : Set Plane}

lemma IsBody.concaveOn_top (hK : IsBody K) (θ : ℝ) : ConcaveOn ℝ (Metric.ball 0 (supp K (θ : Dir))) (top K θ) := by
  refine ⟨convex_ball _ _, fun a ha b hb x y hx hy hxy => ?_⟩
  rw [mem_ball_zero_iff, Real.norm_eq_abs] at ha hb
  have h1 := hK.top_mem (hK.exists_mem ha)
  have h2 := hK.top_mem (hK.exists_mem hb)
  refine hK.le_top ?_
  have : linePt θ (x • a + y • b) (x • top K θ a + y • top K θ b) =
      x • linePt θ a (top K θ a) + y • linePt θ b (top K θ b) := by
    unfold linePt; simp only [smul_add, add_smul, smul_eq_mul, mul_smul]; abel
  rw [this]; exact hK.convex h1 h2 hx hy hxy

lemma IsBody.ae_differentiableAt_top (hK : IsBody K) (θ : ℝ) :
    ∀ᵐ s : ℝ, |s| < supp K (θ : Dir) → DifferentiableAt ℝ (top K θ) s := by
  obtain ⟨R, hR⟩ := hK.compact.isBounded.exists_norm_le
  have key : ∀ n : ℕ, ∀ᵐ s : ℝ, s ∈ Metric.ball (0 : ℝ) (supp K (θ : Dir) - 1 / ((n : ℝ) + 1)) →
      DifferentiableAt ℝ (top K θ) s := fun n => by
    have hlt : supp K (θ : Dir) - 1 / ((n : ℝ) + 1) < supp K (θ : Dir) := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    obtain ⟨C, hC⟩ := (hK.concaveOn_top θ).exists_lipschitzOnWith_of_isBounded hlt (by
      refine (Metric.isBounded_Icc (-R) R).subset ?_
      rintro _ ⟨s, hs, rfl⟩
      rw [mem_ball_zero_iff, Real.norm_eq_abs] at hs
      exact abs_le.1 (hK.abs_top_le hR (hK.exists_mem hs)))
    filter_upwards [hC.ae_differentiableWithinAt_of_mem_real] with s hs hmem
    exact (hs hmem).differentiableAt (Metric.isOpen_ball.mem_nhds hmem)
  filter_upwards [ae_all_iff.2 key] with s hs hlt
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
  exact hs n (by rw [mem_ball_zero_iff, Real.norm_eq_abs]; linarith)

lemma IsBody.unique_normal (hK : IsBody K) {θ s : ℝ} (hs : |s| < supp K (θ : Dir)) (hd : DifferentiableAt ℝ (top K θ) s)
    {φ ψ : Dir} (hφ : IsNormal K θ s φ) (hψ : IsNormal K θ s ψ) : φ = ψ := by
  set w := unitVec θ + _root_.deriv (top K θ) s • along θ with hw
  have hd' : HasDerivAt (fun s' => linePt θ s' (top K θ s')) w s := by
    have h1 := ((hasDerivAt_id s).smul_const (unitVec θ)).add (hd.hasDerivAt.smul_const (along θ))
    rw [one_smul] at h1
    exact h1
  have hw0 : w ≠ 0 := fun h => by
    have h1 : inner ℝ (unitVec θ) w = (1 : ℝ) := by
      rw [hw, inner_add_right, inner_smul_right, along, inner_unitVec, inner_unitVec]
      simp
    rw [h, inner_zero_right] at h1; exact zero_ne_one h1
  have hev : ∀ᶠ s' in 𝓝 s, |s'| < supp K (θ : Dir) := continuous_abs.continuousAt.tendsto.eventually (gt_mem_nhds hs)
  have key : ∀ φ, IsNormal K θ s φ → proj φ w = 0 := fun φ hφ => by
    obtain ⟨e, -, he⟩ := exists_proj_eq φ
    have hg : HasDerivAt (fun s' => inner ℝ e (linePt θ s' (top K θ s'))) (inner ℝ e w) s := by
      simpa using (hasDerivAt_const s e).inner ℝ hd'
    have hle : ∀ᶠ s' in 𝓝 s, |inner ℝ e (linePt θ s' (top K θ s'))| ≤ |inner ℝ e (linePt θ s (top K θ s))| := by
      filter_upwards [hev] with s' hs'
      rw [← he, ← he, hφ]; exact hK.proj_le_supp (hK.top_mem (hK.exists_mem hs')) φ
    rw [he]
    have : inner ℝ e w = 0 := by
      rcases le_total 0 (inner ℝ e (linePt θ s (top K θ s))) with h0 | h0
      · refine IsLocalMax.hasDerivAt_eq_zero (hle.mono fun s' hs' => ?_) hg
        rw [abs_of_nonneg h0] at hs'; exact (le_abs_self _).trans hs'
      · refine IsLocalMin.hasDerivAt_eq_zero (hle.mono fun s' hs' => ?_) hg
        rw [abs_of_nonpos h0] at hs'; exact neg_le_neg_iff.1 ((neg_le_abs _).trans hs')
    rw [this, abs_zero]
  exact dir_eq_of_proj_eq_zero hw0 (key φ hφ) (key ψ hψ)

/-! ### Measurability -/

/-- The lines that meet the interior. -/
def cross (K : Set Plane) : Set (ℝ × ℝ) := {p | |p.2| < supp K (p.1 : Dir)}

lemma IsBody.isOpen_cross (hK : IsBody K) : IsOpen (cross K) :=
  isOpen_lt (continuous_abs.comp continuous_snd) (hK.continuous_supp.comp ((AddCircle.continuous_mk' _).comp continuous_fst))

lemma IsBody.measurableSet_cross (hK : IsBody K) : MeasurableSet (cross K) := hK.isOpen_cross.measurableSet

/-- The point at `τ` is an upper end point with normal `φ`. -/
def Up (K : Set Plane) (p : ℝ × ℝ) (τ : ℝ) (φ : Dir) : Prop :=
  linePt p.1 p.2 τ ∈ K ∧ proj φ (linePt p.1 p.2 τ) = supp K φ ∧
    proj φ (linePt p.1 p.2 τ - along p.1) ≤ proj φ (linePt p.1 p.2 τ + along p.1)

lemma proj_lt_of_growth {φ : Dir} {x d : Plane} {δ₀ : ℝ} (h0 : 0 < δ₀) (h : proj φ (x - δ₀ • d) < proj φ x) :
    proj φ (x - d) < proj φ (x + d) := by
  obtain ⟨e, -, he⟩ := exists_proj_eq φ
  simp only [he, inner_sub_right, inner_add_right, inner_smul_right] at h ⊢
  have h2 := sq_lt_sq.2 h
  rw [← sq_lt_sq]
  set A := inner ℝ e x
  set B := inner ℝ e d
  have : 0 < A * B := by
    by_contra hcon
    nlinarith [sq_nonneg (δ₀ * B), mul_nonneg h0.le (neg_nonneg.2 (not_lt.1 hcon))]
  nlinarith

lemma IsBody.up_iff (hK : IsBody K) {p : ℝ × ℝ} (hp : p ∈ cross K) {τ : ℝ} {φ : Dir} :
    Up K p τ φ ↔ τ = top K p.1 p.2 ∧ IsNormal K p.1 p.2 φ := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨τ₀, hτ₀⟩ := hK.exists_inside hp
    have hlt := hτ₀ φ
    rw [← h2] at hlt
    have hτ : τ₀ < τ := by
      by_contra hcon
      rcases (not_lt.1 hcon).eq_or_lt with e | e
      · rw [e] at hlt; exact lt_irrefl _ hlt
      · have := proj_lt_of_growth (φ := φ) (x := linePt p.1 p.2 τ) (d := -along p.1) (sub_pos.2 e) (by
          rw [smul_neg, sub_neg_eq_add, ← linePt_add, add_sub_cancel]; exact hlt)
        rw [sub_neg_eq_add, ← sub_eq_add_neg] at this
        exact absurd h3 (not_le.2 this)
    have hgr := proj_growth (φ := φ) (x := linePt p.1 p.2 τ) (d := along p.1) (sub_pos.2 hτ) (by
      have : linePt p.1 p.2 τ - (τ - τ₀) • along p.1 = linePt p.1 p.2 τ₀ := by
        rw [sub_eq_iff_eq_add, ← linePt_add]; ring_nf
      rw [this]; exact hlt)
    have hle := hK.le_top h1
    have heq : τ = top K p.1 p.2 := by
      by_contra hne
      have h4 := hgr.2 _ (sub_nonneg.2 hle)
      rw [← linePt_add, add_sub_cancel, h2] at h4
      have h5 := hK.proj_le_supp (hK.top_mem ⟨τ, h1⟩) φ
      have h6 := mul_pos (sub_pos.2 (lt_of_le_of_ne hle hne)) hgr.1
      linarith
    exact ⟨heq, by rw [IsNormal, ← heq]; exact h2⟩
  · rintro ⟨rfl, h⟩
    refine ⟨hK.top_mem (hK.exists_mem hp), h, ?_⟩
    have h1 := (h.growth hK hp).2 1 zero_le_one
    rw [linePt_add, one_smul] at h1
    rw [h1, sub_eq_add_neg, ← h]
    refine (proj_add_le _ _ _).trans ?_
    rw [proj_neg, one_mul]

lemma IsBody.isClosed_up (hK : IsBody K) : IsClosed {q : (ℝ × ℝ) × ℝ × Dir | Up K q.1 q.2.1 q.2.2} := by
  have hl : Continuous fun q : (ℝ × ℝ) × ℝ × Dir => linePt q.1.1 q.1.2 q.2.1 :=
    continuous_linePt.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ × Dir => (q.1, q.2.1))
  have ha : Continuous fun q : (ℝ × ℝ) × ℝ × Dir => along q.1.1 := continuous_unitVec.comp (by fun_prop)
  have hφ : Continuous fun q : (ℝ × ℝ) × ℝ × Dir => q.2.2 := by fun_prop
  have e : {q : (ℝ × ℝ) × ℝ × Dir | Up K q.1 q.2.1 q.2.2} =
      (fun q : (ℝ × ℝ) × ℝ × Dir => linePt q.1.1 q.1.2 q.2.1) ⁻¹' K ∩
        ({q | proj q.2.2 (linePt q.1.1 q.1.2 q.2.1) = supp K q.2.2} ∩
          {q | proj q.2.2 (linePt q.1.1 q.1.2 q.2.1 - along q.1.1) ≤
            proj q.2.2 (linePt q.1.1 q.1.2 q.2.1 + along q.1.1)}) := by ext q; rfl
  rw [e]
  refine (hK.compact.isClosed.preimage hl).inter (IsClosed.inter ?_ ?_)
  · exact isClosed_eq (continuous_proj.comp (hφ.prodMk hl)) (hK.continuous_supp.comp hφ)
  · exact isClosed_le (continuous_proj.comp (hφ.prodMk (hl.sub ha))) (continuous_proj.comp (hφ.prodMk (hl.add ha)))

lemma isClosed_image_fst {X : Type*} [TopologicalSpace X] [CompactSpace X] {C : Set ((ℝ × ℝ) × ℝ × X)} (hC : IsClosed C)
    {R : ℝ} (hR : ∀ q ∈ C, q.2.1 ∈ Icc (-R) R) : IsClosed {p | ∃ y, (p, y) ∈ C} := by
  have hm : Continuous fun q : (ℝ × ℝ) × (Icc (-R) R × X) => (q.1, ((q.2.1 : ℝ), q.2.2)) := by fun_prop
  have h := isClosedMap_fst_of_compactSpace (X := ℝ × ℝ) (Y := Icc (-R) R × X) _ (hC.preimage hm)
  convert h using 1
  ext p
  constructor
  · rintro ⟨⟨τ, x⟩, h⟩
    exact ⟨(p, (⟨τ, hR _ h⟩, x)), h, rfl⟩
  · rintro ⟨⟨p', ⟨τ, x⟩⟩, h, rfl⟩
    exact ⟨_, h⟩

/-- The lines whose upper end point has more than one normal. -/
def corner (K : Set Plane) : Set (ℝ × ℝ) := {p ∈ cross K | ∃ φ ψ, IsNormal K p.1 p.2 φ ∧ IsNormal K p.1 p.2 ψ ∧ φ ≠ ψ}

lemma IsBody.up_bound (hK : IsBody K) : ∃ R, ∀ p τ φ, Up K p τ φ → τ ∈ Icc (-R) R := by
  obtain ⟨R, hR⟩ := hK.compact.isBounded.exists_norm_le
  exact ⟨R, fun p τ φ h => abs_le.1 ((abs_le_norm_linePt _ _ _).2.trans (hR _ h.1))⟩

lemma IsBody.measurableSet_corner (hK : IsBody K) : MeasurableSet (corner K) := by
  obtain ⟨R, hR⟩ := hK.up_bound
  have h : corner K = cross K ∩ ⋃ n : ℕ, {p | ∃ y : ℝ × Dir × Dir, (p, y) ∈
      {q : (ℝ × ℝ) × ℝ × Dir × Dir | (Up K q.1 q.2.1 q.2.2.1 ∧ Up K q.1 q.2.1 q.2.2.2) ∧
        1 / ((n : ℝ) + 1) ≤ dist q.2.2.1 q.2.2.2}} := by
    ext p
    simp only [corner, mem_ofPred_eq, mem_inter_iff, mem_iUnion]
    refine and_congr_right fun hp => ⟨?_, ?_⟩
    · rintro ⟨φ, ψ, h1, h2, h3⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.2 h3)
      exact ⟨n, (top K p.1 p.2, φ, ψ), ⟨(hK.up_iff hp).2 ⟨rfl, h1⟩, (hK.up_iff hp).2 ⟨rfl, h2⟩⟩, hn.le⟩
    · rintro ⟨n, ⟨τ, φ, ψ⟩, ⟨h1, h2⟩, h3⟩
      refine ⟨φ, ψ, ((hK.up_iff hp).1 h1).2, ((hK.up_iff hp).1 h2).2, fun e => ?_⟩
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      simp only [e, dist_self] at h3; linarith
  rw [h]
  refine hK.measurableSet_cross.inter (MeasurableSet.iUnion fun n => (isClosed_image_fst (R := R) ?_ ?_).measurableSet)
  · have hd : Continuous fun q : (ℝ × ℝ) × ℝ × Dir × Dir => dist q.2.2.1 q.2.2.2 := by fun_prop
    have e : {q : (ℝ × ℝ) × ℝ × Dir × Dir | (Up K q.1 q.2.1 q.2.2.1 ∧ Up K q.1 q.2.1 q.2.2.2) ∧
        1 / ((n : ℝ) + 1) ≤ dist q.2.2.1 q.2.2.2} =
        ({q | Up K q.1 q.2.1 q.2.2.1} ∩ {q | Up K q.1 q.2.1 q.2.2.2}) ∩
          {q | 1 / ((n : ℝ) + 1) ≤ dist q.2.2.1 q.2.2.2} := by ext q; rfl
    rw [e]
    refine IsClosed.inter (IsClosed.inter ?_ ?_) (isClosed_le continuous_const hd)
    · exact hK.isClosed_up.preimage
        (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ × Dir × Dir => (q.1, (q.2.1, q.2.2.1)))
    · exact hK.isClosed_up.preimage
        (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ × Dir × Dir => (q.1, (q.2.1, q.2.2.2)))
  · rintro q ⟨⟨h1, -⟩, -⟩; exact hR _ _ _ h1

/-- Almost every line has a unique normal at its upper end point. -/
lemma IsBody.ae_notMem_corner (hK : IsBody K) : ∀ᵐ p : ℝ × ℝ, p ∉ corner K := by
  rw [Measure.volume_eq_prod, Measure.ae_prod_iff_ae_ae hK.measurableSet_corner.compl]
  refine ae_of_all _ fun θ => ?_
  filter_upwards [hK.ae_differentiableAt_top θ] with s hs
  rintro ⟨hp, φ, ψ, h1, h2, h3⟩
  exact h3 (hK.unique_normal hp (hs hp) h1 h2)

open Classical in
/-- The outer normal at the upper end point of the chord. -/
noncomputable def normal (K : Set Plane) (p : ℝ × ℝ) : Dir :=
  if h : ∃ φ, IsNormal K p.1 p.2 φ then h.choose else 0

lemma IsBody.isNormal_normal (hK : IsBody K) {p : ℝ × ℝ} (hp : p ∈ cross K) : IsNormal K p.1 p.2 (normal K p) := by
  have h := hK.exists_isNormal (hK.exists_mem hp)
  rw [normal, dite_eq_left h]; exact h.choose_spec

lemma IsBody.eq_normal (hK : IsBody K) {p : ℝ × ℝ} (hp : p ∈ cross K) (hc : p ∉ corner K) {φ : Dir}
    (h : IsNormal K p.1 p.2 φ) : φ = normal K p := by
  by_contra hne
  exact hc ⟨hp, _, _, h, hK.isNormal_normal hp, hne⟩

lemma IsBody.aemeasurable_normal (hK : IsBody K) : AEMeasurable (normal K) (volume.restrict (cross K)) := by
  classical
  obtain ⟨R, hR⟩ := hK.up_bound
  have hG : MeasurableSet (cross K \ corner K) := hK.measurableSet_cross.diff hK.measurableSet_corner
  refine ⟨(cross K \ corner K).piecewise (normal K) fun _ => 0, measurable_of_isClosed fun F hF => ?_, ?_⟩
  · rw [piecewise_preimage, Set.ite]
    refine MeasurableSet.union ?_ ((measurable_const hF.measurableSet).diff hG)
    have hcl : IsClosed {p : ℝ × ℝ | ∃ y : ℝ × Dir, (p, y) ∈ {q : (ℝ × ℝ) × ℝ × Dir | Up K q.1 q.2.1 q.2.2 ∧ q.2.2 ∈ F}} :=
      isClosed_image_fst (R := R) (hK.isClosed_up.inter (hF.preimage (by fun_prop))) fun q hq => hR _ _ _ hq.1
    convert hcl.measurableSet.inter hG using 1
    ext p
    refine and_congr_left fun hp => ⟨fun h => ?_, ?_⟩
    · exact ⟨(top K p.1 p.2, normal K p), (hK.up_iff hp.1).2 ⟨rfl, hK.isNormal_normal hp.1⟩, h⟩
    · rintro ⟨⟨τ, φ⟩, h1, h2⟩
      show normal K p ∈ F
      rw [← hK.eq_normal hp.1 hp.2 ((hK.up_iff hp.1).1 h1).2]; exact h2
  · filter_upwards [ae_restrict_mem hK.measurableSet_cross, ae_restrict_of_ae hK.ae_notMem_corner] with p hp hc
    exact (piecewise_eq_of_mem _ _ _ (show p ∈ cross K \ corner K from ⟨hp, hc⟩)).symm

end InverseConstants
