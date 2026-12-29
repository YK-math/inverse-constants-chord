module

public import InverseConstants.NearDiskLaw

@[expose] public section

/-!
# Bodies with a smooth support function

For a body whose support function `h` satisfies `h + h'' > 0` the upper end points of the chords are parametrized by the normal
angle. The lengths of the chords are bounded above by the supporting lines.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace InverseConstants

/-! ### A comparison for `f + f''` -/

/-- The error of the extension of `f` by the solution of `f + f'' = 0` with the same value and derivative at `φ`. -/
noncomputable def gap (f f1 : ℝ → ℝ) (φ t : ℝ) : ℝ := f (φ + t) - f φ * Real.cos t - f1 φ * Real.sin t

lemma sturm {G G1 G2 : ℝ → ℝ} (h1 : ∀ x, HasDerivAt G (G1 x) x) (h2 : ∀ x, HasDerivAt G1 (G2 x) x) (h0 : G 0 = 0)
    (h10 : G1 0 = 0) (hG : ∀ x, 0 ≤ G x + G2 x) {t : ℝ} (ht : 0 ≤ t) (htp : t ≤ Real.pi) : 0 ≤ G t := by
  have hd : ∀ x, HasDerivAt (fun σ => G1 σ * Real.sin (t - σ) + G σ * Real.cos (t - σ)) ((G x + G2 x) * Real.sin (t - x)) x := by
    intro x
    have hs : HasDerivAt (fun σ : ℝ => t - σ) (-1) x := by simpa using (hasDerivAt_id' x).const_sub t
    have := ((h2 x).mul hs.sin).add ((h1 x).mul hs.cos)
    exact this.congr_deriv (by ring)
  have hm : MonotoneOn (fun σ => G1 σ * Real.sin (t - σ) + G σ * Real.cos (t - σ)) (Icc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hd x).deriv]
    exact mul_nonneg (hG x) (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.2]) (by linarith [hx.1]))
  have := hm (left_mem_Icc.2 ht) (right_mem_Icc.2 ht) ht
  simpa [h0, h10] using this

/-- A lower bound for `f + f''` gives a lower bound for the gap. -/
lemma gap_ge {f f1 f2 : ℝ → ℝ} (h1 : ∀ x, HasDerivAt f (f1 x) x) (h2 : ∀ x, HasDerivAt f1 (f2 x) x)
    (hp : ∀ x, f (x + 2 * Real.pi) = f x) {m : ℝ} (hm : ∀ x, m ≤ f x + f2 x) (φ t : ℝ) :
    m * (1 - Real.cos t) ≤ gap f f1 φ t := by
  -- nonnegative angles up to `π`
  have key : ∀ {f f1 f2 : ℝ → ℝ}, (∀ x, HasDerivAt f (f1 x) x) → (∀ x, HasDerivAt f1 (f2 x) x) → (∀ x, m ≤ f x + f2 x) →
      ∀ φ t, 0 ≤ t → t ≤ Real.pi → m * (1 - Real.cos t) ≤ gap f f1 φ t := by
    intro f f1 f2 h1 h2 hm φ t h0 hpi
    have a1 : ∀ x, HasDerivAt (fun t => gap f f1 φ t - m * (1 - Real.cos t))
        (f1 (φ + x) + f φ * Real.sin x - f1 φ * Real.cos x - m * Real.sin x) x := by
      intro x
      have e1 := (h1 (φ + x)).comp_const_add φ x
      have e2 := (Real.hasDerivAt_cos x).const_mul (f φ)
      have e3 := (Real.hasDerivAt_sin x).const_mul (f1 φ)
      have e4 := ((Real.hasDerivAt_cos x).const_sub 1).const_mul m
      exact (((e1.sub e2).sub e3).sub e4).congr_deriv (by ring)
    have a2 : ∀ x, HasDerivAt (fun x => f1 (φ + x) + f φ * Real.sin x - f1 φ * Real.cos x - m * Real.sin x)
        (f2 (φ + x) + f φ * Real.cos x + f1 φ * Real.sin x - m * Real.cos x) x := by
      intro x
      have e1 := (h2 (φ + x)).comp_const_add φ x
      have e2 := (Real.hasDerivAt_sin x).const_mul (f φ)
      have e3 := (Real.hasDerivAt_cos x).const_mul (f1 φ)
      have e4 := (Real.hasDerivAt_sin x).const_mul m
      exact (((e1.add e2).sub e3).sub e4).congr_deriv (by ring)
    have := sturm a1 a2 (by simp [gap]) (by simp) (fun x => by have := hm (φ + x); unfold gap; linarith) h0 hpi
    linarith
  have hper : Function.Periodic (fun t => gap f f1 φ t - m * (1 - Real.cos t)) (2 * Real.pi) := fun t => by
    simp only [gap, Real.cos_add_two_pi, Real.sin_add_two_pi, ← add_assoc, hp]
  obtain ⟨y, hy, e⟩ := hper.exists_mem_Ioc (by positivity) t (-Real.pi)
  have hy2 : y ≤ Real.pi := by linarith [hy.2]
  suffices m * (1 - Real.cos y) ≤ gap f f1 φ y by linarith
  rcases le_total 0 y with h | h
  · exact key h1 h2 hm φ y h hy2
  · have b1 : ∀ x, HasDerivAt (fun x => f (-x)) (-f1 (-x)) x := fun x => by
      exact ((h1 (-x)).comp x (hasDerivAt_neg x)).congr_deriv (by ring)
    have b2 : ∀ x, HasDerivAt (fun x => -f1 (-x)) (f2 (-x)) x := fun x => by
      exact (((h2 (-x)).comp x (hasDerivAt_neg x)).neg).congr_deriv (by ring)
    have := key b1 b2 (fun x => hm (-x)) (-φ) (-y) (by linarith) (by linarith [hy.1])
    simp only [gap, Real.cos_neg, Real.sin_neg, neg_neg, neg_add_rev] at this
    rw [add_comm y φ] at this
    unfold gap; linarith

/-- A bound for `|f + f''|` bounds the gap. -/
lemma abs_gap_le {f f1 f2 : ℝ → ℝ} (h1 : ∀ x, HasDerivAt f (f1 x) x) (h2 : ∀ x, HasDerivAt f1 (f2 x) x)
    (hp : ∀ x, f (x + 2 * Real.pi) = f x) {m : ℝ} (hm : ∀ x, |f x + f2 x| ≤ m) (φ t : ℝ) :
    |gap f f1 φ t| ≤ m * (1 - Real.cos t) := by
  have a := gap_ge h1 h2 hp (m := -m) (fun x => (abs_le.1 (hm x)).1) φ t
  have b := gap_ge (f := fun x => -f x) (f1 := fun x => -f1 x) (f2 := fun x => -f2 x) (fun x => (h1 x).neg) (fun x => (h2 x).neg)
    (fun x => by rw [hp]) (m := -m) (fun x => by linarith [(abs_le.1 (hm x)).2]) φ t
  have e : gap (fun x => -f x) (fun x => -f1 x) φ t = -gap f f1 φ t := by unfold gap; ring
  rw [e] at b
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-! ### The boundary -/

/-- A positive smooth function `h` of the undirected normal with `h + h'' > 0`. -/
structure IsSmoothSupp (h h1 h2 : ℝ → ℝ) : Prop where
  d1 : ∀ x, HasDerivAt h (h1 x) x
  d2 : ∀ x, HasDerivAt h1 (h2 x) x
  cont : Continuous h2
  per : ∀ x, h (x + Real.pi) = h x
  pos : ∀ x, 0 < h x
  curv : ∀ x, 0 < h x + h2 x

/-- The boundary point with normal angle `φ`. -/
noncomputable def bdPt (h h1 : ℝ → ℝ) (φ : ℝ) : Plane := linePt φ (h φ) (h1 φ)

/-- The signed distance from the origin to the line of direction `θ` through the boundary point. -/
noncomputable def offs (h h1 : ℝ → ℝ) (θ φ : ℝ) : ℝ := h φ * Real.cos (φ - θ) - h1 φ * Real.sin (φ - θ)

variable {h h1 h2 : ℝ → ℝ} {K : Set Plane}

lemma IsSmoothSupp.per1 (H : IsSmoothSupp h h1 h2) (x : ℝ) : h1 (x + Real.pi) = h1 x := by
  have a := (H.d1 (x + Real.pi)).comp_add_const x Real.pi
  have e : (fun x => h (x + Real.pi)) = h := funext H.per
  rw [e] at a
  exact a.unique (H.d1 x)

lemma IsSmoothSupp.per2 (H : IsSmoothSupp h h1 h2) (x : ℝ) : h2 (x + Real.pi) = h2 x := by
  have a := (H.d2 (x + Real.pi)).comp_add_const x Real.pi
  have e : (fun x => h1 (x + Real.pi)) = h1 := funext H.per1
  rw [e] at a
  exact a.unique (H.d2 x)

lemma IsSmoothSupp.continuous (H : IsSmoothSupp h h1 h2) : Continuous h :=
  continuous_iff_continuousAt.2 fun x => (H.d1 x).continuousAt

lemma IsSmoothSupp.continuous1 (H : IsSmoothSupp h h1 h2) : Continuous h1 :=
  continuous_iff_continuousAt.2 fun x => (H.d2 x).continuousAt

lemma IsSmoothSupp.per_two (H : IsSmoothSupp h h1 h2) (x : ℝ) : h (x + 2 * Real.pi) = h x := by
  rw [two_mul, ← add_assoc, H.per, H.per]

lemma IsSmoothSupp.exists_min (H : IsSmoothSupp h h1 h2) : ∃ m, 0 < m ∧ ∀ x, m ≤ h x + h2 x := by
  have hp : Function.Periodic (fun x => h x + h2 x) Real.pi := fun x => by simp only [H.per, H.per2]
  obtain ⟨x, -, hx⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 Real.pi_pos.le) (H.continuous.add H.cont).continuousOn
  refine ⟨_, H.curv x, fun y => ?_⟩
  obtain ⟨z, hz, e⟩ := hp.exists_mem_Ico₀ Real.pi_pos y
  rw [show h y + h2 y = _ from e]; exact hx (Ico_subset_Icc_self hz)

lemma IsSmoothSupp.gap_nonneg (H : IsSmoothSupp h h1 h2) (φ t : ℝ) : 0 ≤ gap h h1 φ t := by
  simpa using gap_ge H.d1 H.d2 H.per_two (m := 0) (fun x => (H.curv x).le) φ t

lemma IsSmoothSupp.gap_pos (H : IsSmoothSupp h h1 h2) (φ : ℝ) {t : ℝ} (ht : Real.cos t ≠ 1) : 0 < gap h h1 φ t := by
  obtain ⟨m, hm, hm'⟩ := H.exists_min
  have := gap_ge H.d1 H.d2 H.per_two hm' φ t
  have h3 : 0 < 1 - Real.cos t := sub_pos.2 (lt_of_le_of_ne (Real.cos_le_one t) ht)
  exact (mul_pos hm h3).trans_le this

lemma inner_bdPt (h h1 : ℝ → ℝ) (ψ φ : ℝ) : inner ℝ (unitVec ψ) (bdPt h h1 φ) = h ψ - gap h h1 φ (ψ - φ) := by
  rw [bdPt, inner_unitVec_linePt, gap]; ring_nf

lemma inner_bdPt_offs (h h1 : ℝ → ℝ) (θ φ : ℝ) : inner ℝ (unitVec θ) (bdPt h h1 φ) = offs h h1 θ φ := by
  rw [bdPt, inner_unitVec_linePt, offs, ← neg_sub φ θ, Real.cos_neg, Real.sin_neg]; ring

lemma IsSmoothSupp.neg_inner (H : IsSmoothSupp h h1 h2) (ψ φ : ℝ) :
    -inner ℝ (unitVec ψ) (bdPt h h1 φ) = h ψ - gap h h1 φ (ψ + Real.pi - φ) := by
  rw [← H.per ψ, ← inner_bdPt, unitVec_add_pi, inner_neg_left]

lemma exists_bdPt_eq (h h1 : ℝ → ℝ) (θ φ : ℝ) : ∃ τ, bdPt h h1 φ = linePt θ (offs h h1 θ φ) τ := by
  obtain ⟨s, τ, e⟩ := exists_linePt θ (bdPt h h1 φ)
  have := inner_bdPt_offs h h1 θ φ
  rw [e, inner_unitVec_linePt] at this
  simp only [sub_self, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero] at this
  exact ⟨τ, by rw [← this]; exact e⟩

section Body

variable (H : IsSmoothSupp h h1 h2) (hK : IsBody K) (hs : ∀ φ : ℝ, supp K (φ : Dir) = h φ) {θ φ : ℝ}
include H hK hs

lemma IsSmoothSupp.bdPt_mem (φ : ℝ) : bdPt h h1 φ ∈ K := by
  refine hK.mem_of_forall fun ψ => ?_
  induction ψ using QuotientAddGroup.induction_on with
  | H ψ =>
    refine (proj_coe_eq _ _).trans_le ?_
    refine (abs_le'.2 ⟨?_, ?_⟩).trans_eq (hs ψ).symm
    · rw [inner_bdPt]; linarith [H.gap_nonneg φ (ψ - φ)]
    · rw [H.neg_inner]; linarith [H.gap_nonneg φ (ψ + Real.pi - φ)]

omit hK in
lemma IsSmoothSupp.offs_mem (hφ : φ ∈ Ioo θ (θ + Real.pi)) : (θ, offs h h1 θ φ) ∈ cross K := by
  have hπ := Real.pi_pos
  have c1 : Real.cos (θ - φ) ≠ 1 := fun e => by
    have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [hφ.2]) (by linarith [hφ.1])).1 e
    linarith [hφ.1]
  have c2 : Real.cos (θ + Real.pi - φ) ≠ 1 := fun e => by
    have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [hφ.2]) (by linarith [hφ.1])).1 e
    linarith [hφ.2]
  change |offs h h1 θ φ| < supp K (θ : Dir)
  rw [hs, ← inner_bdPt_offs, abs_lt]
  constructor
  · have := H.neg_inner θ φ
    linarith [H.gap_pos φ c2]
  · rw [inner_bdPt]; linarith [H.gap_pos φ c1]

/-- The boundary point with normal `φ` is the upper end point of the chord. -/
lemma IsSmoothSupp.top_eq (hφ : φ ∈ Ioo θ (θ + Real.pi)) :
    linePt θ (offs h h1 θ φ) (top K θ (offs h h1 θ φ)) = bdPt h h1 φ := by
  obtain ⟨τ, hτ⟩ := exists_bdPt_eq h h1 θ φ
  have hm := H.bdPt_mem hK hs φ
  rw [hτ] at hm
  have h1' := hK.le_top hm
  have h2' := hK.top_mem ⟨τ, hm⟩
  set T := top K θ (offs h h1 θ φ) with hT
  have h3 := (le_abs_self _).trans ((proj_coe_eq φ _).symm.trans_le (hK.proj_le_supp h2' (φ : Dir)))
  rw [hs] at h3
  have h4 := inner_bdPt h h1 φ φ
  rw [sub_self, hτ] at h4
  have h5 : gap h h1 φ 0 = 0 := by simp [gap]
  have e : linePt θ (offs h h1 θ φ) T = linePt θ (offs h h1 θ φ) τ + (T - τ) • along θ := by rw [← linePt_add]; congr 1; ring
  rw [e, inner_add_right, h4, h5, inner_smul_right, inner_unitVec_along] at h3
  have h6 : 0 < Real.sin (φ - θ) := Real.sin_pos_of_pos_of_lt_pi (by linarith [hφ.1]) (by linarith [hφ.2])
  have h7 : T = τ := le_antisymm (by nlinarith) h1'
  rw [h7, hτ]

lemma IsSmoothSupp.normal_eq (hφ : φ ∈ Ioo θ (θ + Real.pi)) : normal K (θ, offs h h1 θ φ) = (φ : Dir) := by
  have hn := hK.isNormal_normal (H.offs_mem hs hφ)
  unfold IsNormal at hn
  simp only [H.top_eq hK hs hφ] at hn
  generalize normal K (θ, offs h h1 θ φ) = ψ at hn
  induction ψ using QuotientAddGroup.induction_on with
  | H ψ =>
    have hn' : |inner ℝ (unitVec ψ) (bdPt h h1 φ)| = h ψ := by rw [← hs, ← proj_coe_eq]; exact hn
    have hψ := H.pos ψ
    have hc : ∀ {a : ℝ}, gap h h1 φ a = 0 → ∃ n : ℤ, (n : ℝ) * (2 * Real.pi) = a := fun {a} ha => by
      by_contra hcon
      exact (H.gap_pos φ fun e => hcon ((Real.cos_eq_one_iff a).1 e)).ne' ha
    refine (QuotientAddGroup.eq_iff_sub_mem).2 (AddSubgroup.mem_zmultiples_iff.2 ?_)
    rcases abs_choice (inner ℝ (unitVec ψ) (bdPt h h1 φ)) with e | e
    · rw [e, inner_bdPt] at hn'
      obtain ⟨n, hn⟩ := hc (a := ψ - φ) (by linarith)
      exact ⟨n * 2, by simp; linarith⟩
    · rw [e, H.neg_inner] at hn'
      obtain ⟨n, hn⟩ := hc (a := ψ + Real.pi - φ) (by linarith)
      exact ⟨n * 2 - 1, by simp; linarith⟩

lemma IsSmoothSupp.speed_eq (hφ : φ ∈ Ioo θ (θ + Real.pi)) : speed K (θ, offs h h1 θ φ) = h φ / Real.sin (φ - θ) := by
  have h6 : 0 < Real.sin (φ - θ) := Real.sin_pos_of_pos_of_lt_pi (by linarith [hφ.1]) (by linarith [hφ.2])
  rw [speed, H.normal_eq hK hs hφ, hs, proj_along, abs_of_pos h6]

/-- The supporting line at the angle `φ + t` bounds the chord. -/
lemma IsSmoothSupp.chord_le {t : ℝ} (ht : t ∈ Ioo 0 (2 * Real.pi)) (e : θ = φ + t / 2 - Real.pi) :
    chord K θ (offs h h1 θ φ) ≤ gap h h1 φ t / Real.sin (t / 2) := by
  have hφ : φ ∈ Ioo θ (θ + Real.pi) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h6 : 0 < Real.sin (t / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])
  set T := top K θ (offs h h1 θ φ) with hT
  have hsub : {τ | linePt θ (offs h h1 θ φ) τ ∈ K} ⊆ Icc (T - gap h h1 φ t / Real.sin (t / 2)) T := by
    intro τ hτ
    refine ⟨?_, hK.le_top hτ⟩
    have h3 := (le_abs_self _).trans ((proj_coe_eq (φ + t) _).symm.trans_le (hK.proj_le_supp hτ ((φ + t : ℝ) : Dir)))
    rw [hs] at h3
    have e2 : linePt θ (offs h h1 θ φ) τ = bdPt h h1 φ + (τ - T) • along θ := by
      rw [← H.top_eq hK hs hφ, ← linePt_add]; congr 1; ring
    rw [e2, inner_add_right, inner_bdPt, inner_smul_right, inner_unitVec_along, add_sub_cancel_left,
      show φ + t - θ = t / 2 + Real.pi by rw [e]; ring, Real.sin_add_pi] at h3
    have : T - τ ≤ gap h h1 φ t / Real.sin (t / 2) := by rw [le_div_iff₀ h6]; linarith
    linarith
  have hg : 0 ≤ gap h h1 φ t / Real.sin (t / 2) := div_nonneg (H.gap_nonneg _ _) h6.le
  refine ENNReal.toReal_le_of_le_ofReal hg ((measure_mono hsub).trans_eq ?_)
  rw [Real.volume_Icc]; congr 1; ring

/-! ### The change of variables -/

omit hK hs in
lemma IsSmoothSupp.hasDerivAt_offs (θ φ : ℝ) :
    HasDerivAt (offs h h1 θ) (-((h φ + h2 φ) * Real.sin (φ - θ))) φ := by
  have a : HasDerivAt (fun x : ℝ => x - θ) 1 φ := (hasDerivAt_id' φ).sub_const θ
  exact (((H.d1 φ).mul a.cos).sub ((H.d2 φ).mul a.sin)).congr_deriv (by ring)

omit hK in
lemma IsSmoothSupp.image_offs (θ : ℝ) : offs h h1 θ '' Ioo θ (θ + Real.pi) = {s | |s| < supp K (θ : Dir)} := by
  refine Subset.antisymm ?_ fun s hs' => ?_
  · rintro _ ⟨φ, hφ, rfl⟩
    exact H.offs_mem hs hφ
  · have hc : ContinuousOn (offs h h1 θ) (Icc θ (θ + Real.pi)) := fun x _ => (H.hasDerivAt_offs θ x).continuousAt.continuousWithinAt
    refine intermediate_value_Ioo' (by linarith [Real.pi_pos]) hc ?_
    have := abs_lt.1 (show |s| < supp K (θ : Dir) from hs')
    rw [hs] at this
    simpa [offs, H.per] using this

omit hK hs in
lemma IsSmoothSupp.injOn_offs (θ : ℝ) : InjOn (offs h h1 θ) (Ioo θ (θ + Real.pi)) := by
  have hc : ContinuousOn (offs h h1 θ) (Icc θ (θ + Real.pi)) := fun x _ => (H.hasDerivAt_offs θ x).continuousAt.continuousWithinAt
  refine (strictAntiOn_of_deriv_neg (convex_Icc _ _) hc fun x hx => ?_).injOn.mono Ioo_subset_Icc_self
  rw [interior_Icc] at hx
  rw [(H.hasDerivAt_offs θ x).deriv]
  exact neg_neg_of_pos (mul_pos (H.curv x) (Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])))

omit hK in
lemma IsSmoothSupp.lintegral_offs (θ : ℝ) (G : ℝ → ℝ≥0∞) : ∫⁻ s in {s | |s| < supp K (θ : Dir)}, G s =
    ∫⁻ φ in Ioo θ (θ + Real.pi), ENNReal.ofReal ((h φ + h2 φ) * Real.sin (φ - θ)) * G (offs h h1 θ φ) := by
  rw [← H.image_offs hs θ, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun x _ => (H.hasDerivAt_offs θ x).hasDerivWithinAt) (H.injOn_offs θ)]
  refine setLIntegral_congr_fun measurableSet_Ioo fun φ hφ => ?_
  have h6 : 0 < Real.sin (φ - θ) := Real.sin_pos_of_pos_of_lt_pi (by linarith [hφ.1]) (by linarith [hφ.2])
  simp only [abs_neg, abs_of_pos (mul_pos (H.curv φ) h6)]

end Body

end InverseConstants
