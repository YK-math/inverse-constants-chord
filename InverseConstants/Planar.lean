module

public import InverseConstants.TwoNormals
public import InverseConstants.Defs

@[expose] public section

/-!
# Origin-symmetric planar bodies and logarithmic support constraints

An undirected normal direction is an element of `ℝ / πℤ`. For a direction `θ` and a point `x` the number `proj θ x` is
`|x · (cos θ, sin θ)|`. A family of directions `u i` and real numbers `c i` defines the set `wulff u c` of all `x` with
`proj (u i) x ≤ exp (c i)` for every `i`. With all directions this is the Wulff body `[exp f]`; with a finite family it is
an origin-symmetric polygon.
-/

open Set Filter Topology
open scoped Pointwise

namespace InverseConstants

lemma norm_unitVec (t : ℝ) : ‖unitVec t‖ = 1 := by
  simp [unitVec, EuclideanSpace.norm_eq, Fin.sum_univ_two]

lemma proj_coe (t : ℝ) (x : Plane) : proj (t : Dir) x = |x 0 * Real.cos t + x 1 * Real.sin t| := rfl

lemma exists_proj_eq (θ : Dir) : ∃ e : Plane, ‖e‖ = 1 ∧ ∀ x, proj θ x = |inner ℝ e x| := by
  induction θ using QuotientAddGroup.induction_on with
  | H t =>
    refine ⟨unitVec t, norm_unitVec t, fun x => ?_⟩
    change |_| = _
    congr 1
    simp [unitVec, PiLp.inner_apply, Fin.sum_univ_two]

lemma proj_nonneg (θ : Dir) (x : Plane) : 0 ≤ proj θ x := by
  obtain ⟨e, -, h⟩ := exists_proj_eq θ; rw [h]; exact abs_nonneg _

lemma proj_add_le (θ : Dir) (x y : Plane) : proj θ (x + y) ≤ proj θ x + proj θ y := by
  obtain ⟨e, -, h⟩ := exists_proj_eq θ
  simp only [h, inner_add_right]; exact abs_add_le _ _

lemma proj_smul (θ : Dir) (r : ℝ) (x : Plane) : proj θ (r • x) = |r| * proj θ x := by
  obtain ⟨e, -, h⟩ := exists_proj_eq θ
  simp only [h, inner_smul_right, abs_mul]

lemma proj_neg (θ : Dir) (x : Plane) : proj θ (-x) = proj θ x := by
  simpa using proj_smul θ (-1) x

lemma proj_zero (θ : Dir) : proj θ 0 = 0 := by simpa using proj_smul θ 0 0

lemma proj_le_norm (θ : Dir) (x : Plane) : proj θ x ≤ ‖x‖ := by
  obtain ⟨e, he, h⟩ := exists_proj_eq θ
  rw [h]; simpa [he] using abs_real_inner_le_norm e x

/-- Moving a point by `r` along the normal changes the projection by exactly `r`. -/
lemma exists_proj_add (θ : Dir) (x : Plane) {r : ℝ} (hr : 0 ≤ r) :
    ∃ y, ‖y‖ = r ∧ proj θ (x + y) = proj θ x + r := by
  obtain ⟨e, he, h⟩ := exists_proj_eq θ
  have hee : inner ℝ e e = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  rcases le_total 0 (inner ℝ e x) with h0 | h0
  · refine ⟨r • e, by simp [norm_smul, he, abs_of_nonneg hr], ?_⟩
    rw [h, h, inner_add_right, inner_smul_right, hee, abs_of_nonneg h0, abs_of_nonneg (by linarith)]
    ring
  · refine ⟨-(r • e), by simp [norm_smul, he, abs_of_nonneg hr], ?_⟩
    rw [h, h, inner_add_right, inner_neg_right, inner_smul_right, hee, abs_of_nonpos h0, abs_of_nonpos (by linarith)]
    ring

lemma continuous_proj : Continuous fun p : Dir × Plane => proj p.1 p.2 := by
  have hq : IsOpenQuotientMap (Prod.map (QuotientAddGroup.mk : ℝ → Dir) (id : Plane → Plane)) :=
    IsOpenQuotientMap.prodMap QuotientAddGroup.isOpenQuotientMap_mk IsOpenQuotientMap.id
  rw [← hq.isQuotientMap.continuous_iff.symm]
  change Continuous fun p : ℝ × Plane => |p.2 0 * Real.cos p.1 + p.2 1 * Real.sin p.1|
  fun_prop

lemma continuous_proj_left (x : Plane) : Continuous fun θ => proj θ x :=
  continuous_proj.comp (by fun_prop : Continuous fun θ : Dir => (θ, x))

lemma continuous_proj_right (θ : Dir) : Continuous (proj θ) :=
  continuous_proj.comp (by fun_prop : Continuous fun x : Plane => (θ, x))

/-- Every vector has its norm as projection in its own direction. -/
lemma exists_proj_eq_norm (x : Plane) : ∃ θ, proj θ x = ‖x‖ := by
  set z : ℂ := ⟨x 0, x 1⟩ with hz
  have hn : ‖x‖ = ‖z‖ := by
    rw [EuclideanSpace.norm_eq, Complex.norm_def, Complex.normSq_mk]
    simp [Fin.sum_univ_two, sq]
  refine ⟨(z.arg : ℝ), ?_⟩
  have h0 : x 0 = ‖z‖ * Real.cos z.arg := by rw [Complex.norm_mul_cos_arg]
  have h1 : x 1 = ‖z‖ * Real.sin z.arg := by rw [Complex.norm_mul_sin_arg]
  rw [proj_coe, hn]
  have : x 0 * Real.cos z.arg + x 1 * Real.sin z.arg = ‖z‖ := by
    conv_lhs => rw [h0, h1]
    linear_combination ‖z‖ * Real.cos_sq_add_sin_sq z.arg
  rw [this, abs_of_nonneg (norm_nonneg _)]

/-! ### Bodies -/

section Wulff

variable {ι : Type*} {u : ι → Dir} {c c' : ι → ℝ}

lemma mem_wulff {x : Plane} : x ∈ wulff u c ↔ ∀ i, proj (u i) x ≤ Real.exp (c i) := Iff.rfl

lemma wulff_mono (h : ∀ i, c i ≤ c' i) : wulff u c ⊆ wulff u c' :=
  fun _ hx i => (hx i).trans (Real.exp_le_exp.2 (h i))

lemma zero_mem_wulff : (0 : Plane) ∈ wulff u c := fun i => by rw [proj_zero]; exact (Real.exp_pos _).le

lemma convex_wulff : Convex ℝ (wulff u c) := by
  intro x hx y hy a b ha hb hab i
  calc proj (u i) (a • x + b • y) ≤ a * proj (u i) x + b * proj (u i) y := by
        refine (proj_add_le _ _ _).trans ?_
        rw [proj_smul, proj_smul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * Real.exp (c i) + b * Real.exp (c i) := by gcongr; exacts [hx i, hy i]
    _ = Real.exp (c i) := by rw [← add_mul, hab, one_mul]

lemma isClosed_wulff : IsClosed (wulff u c) := by
  have : wulff u c = ⋂ i, {x | proj (u i) x ≤ Real.exp (c i)} := by ext; simp [mem_wulff]
  rw [this]
  exact isClosed_iInter fun i => isClosed_le (continuous_proj_right _) continuous_const

lemma neg_mem_wulff {x : Plane} (h : x ∈ wulff u c) : -x ∈ wulff u c := fun i => by
  rw [proj_neg]; exact h i

lemma smul_wulff (s : ℝ) : Real.exp s • wulff u c = wulff u fun i => c i + s := by
  ext x
  rw [mem_smul_set_iff_inv_smul_mem₀ (Real.exp_pos s).ne']
  simp only [mem_wulff, proj_smul, abs_of_pos (inv_pos.2 (Real.exp_pos s)), Real.exp_add]
  refine forall_congr' fun i => ?_
  rw [inv_mul_le_iff₀ (Real.exp_pos s), mul_comm]

lemma closedBall_subset_wulff {r : ℝ} (h : ∀ i, r ≤ Real.exp (c i)) :
    Metric.closedBall 0 r ⊆ wulff u c := fun x hx i =>
  (proj_le_norm _ _).trans ((by simpa using hx : ‖x‖ ≤ r).trans (h i))

/-- A bounded set with a uniform lower bound on the constraints is a body. -/
lemma isBody_wulff {a : ℝ} (ha : ∀ i, a ≤ c i) (hb : Bornology.IsBounded (wulff u c)) : IsBody (wulff u c) where
  convex := convex_wulff
  compact := Metric.isCompact_of_isClosed_isBounded isClosed_wulff hb
  symm _ := neg_mem_wulff
  interior_nonempty := by
    have h := closedBall_subset_wulff (u := u) (c := c) (r := Real.exp a) fun i => Real.exp_le_exp.2 (ha i)
    refine ⟨0, interior_mono h ?_⟩
    rw [interior_closedBall _ (Real.exp_pos a).ne']
    exact Metric.mem_ball_self (Real.exp_pos a)

end Wulff

/-! ### Support functions -/

section Support

variable {K L : Set Plane}

lemma IsBody.zero_mem_interior (hK : IsBody K) : (0 : Plane) ∈ interior K := by
  obtain ⟨x, hx⟩ := hK.interior_nonempty
  have hneg : -x ∈ interior K := by
    obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1 isOpen_interior x hx
    refine mem_interior.2 ⟨Metric.ball (-x) r, fun y hy => ?_, Metric.isOpen_ball, Metric.mem_ball_self hr⟩
    have : -y ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
      rw [← norm_neg]; convert hy using 2; abel
    simpa using hK.symm _ (interior_subset (h this))
  have := hK.convex.interior hx hneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simpa using this

lemma IsBody.nonempty (hK : IsBody K) : K.Nonempty := ⟨0, interior_subset hK.zero_mem_interior⟩

lemma IsBody.bddAbove (hK : IsBody K) (θ : Dir) : BddAbove (proj θ '' K) :=
  (hK.compact.image (continuous_proj_right θ)).bddAbove

lemma IsBody.proj_le_supp (hK : IsBody K) {x : Plane} (hx : x ∈ K) (θ : Dir) : proj θ x ≤ supp K θ :=
  le_csSup (hK.bddAbove θ) (mem_image_of_mem _ hx)

lemma IsBody.exists_supp_eq (hK : IsBody K) (θ : Dir) : ∃ x ∈ K, proj θ x = supp K θ :=
  (hK.compact.image (continuous_proj_right θ)).sSup_mem (hK.nonempty.image _)

lemma IsBody.supp_le (hK : IsBody K) {θ : Dir} {a : ℝ} (h : ∀ x ∈ K, proj θ x ≤ a) : supp K θ ≤ a := by
  obtain ⟨x, hx, h'⟩ := hK.exists_supp_eq θ; rw [← h']; exact h x hx

lemma IsBody.exists_ball (hK : IsBody K) : ∃ r > 0, Metric.closedBall 0 r ⊆ K := by
  obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1 isOpen_interior 0 hK.zero_mem_interior
  exact ⟨r / 2, by positivity,
    (Metric.closedBall_subset_ball (by linarith)).trans (h.trans interior_subset)⟩

lemma IsBody.le_supp (hK : IsBody K) {r : ℝ} (hr : 0 ≤ r) (h : Metric.closedBall 0 r ⊆ K) (θ : Dir) :
    r ≤ supp K θ := by
  obtain ⟨y, hy, h'⟩ := exists_proj_add θ 0 hr
  rw [zero_add, proj_zero, zero_add] at h'
  rw [← h']; exact hK.proj_le_supp (h (by simp [hy])) θ

lemma IsBody.supp_pos (hK : IsBody K) (θ : Dir) : 0 < supp K θ := by
  obtain ⟨r, hr, h⟩ := hK.exists_ball
  exact hr.trans_le (hK.le_supp hr.le h θ)

lemma IsBody.exp_logSupp (hK : IsBody K) (θ : Dir) : Real.exp (logSupp K θ) = supp K θ :=
  Real.exp_log (hK.supp_pos θ)

lemma supp_mono (hK : IsBody K) (hL : IsBody L) (h : K ⊆ L) (θ : Dir) : supp K θ ≤ supp L θ :=
  hK.supp_le fun _ hx => hL.proj_le_supp (h hx) θ

lemma IsBody.subset_wulff (hK : IsBody K) : K ⊆ wulff id (logSupp K) := fun x hx θ => by
  rw [hK.exp_logSupp]; exact hK.proj_le_supp hx θ

/-- A body is the Wulff body of its support function. -/
lemma IsBody.wulff_logSupp (hK : IsBody K) : wulff id (logSupp K) = K := by
  refine (Set.Subset.antisymm hK.subset_wulff fun x hx => ?_).symm
  by_contra hxK
  obtain ⟨f, a, hf, ha⟩ := geometric_hahn_banach_closed_point hK.convex hK.compact.isClosed hxK
  obtain ⟨w, hw⟩ : ∃ w : Plane, ∀ y, f y = inner ℝ w y :=
    ⟨(InnerProductSpace.toDual ℝ Plane).symm f, fun y => by simp⟩
  have hw0 : w ≠ 0 := by
    rintro rfl
    obtain ⟨y, hy⟩ := hK.nonempty
    have := hf y hy; simp only [hw, inner_zero_left] at this ha; linarith
  obtain ⟨θ, hθ⟩ := exists_proj_eq_norm w
  obtain ⟨e, he, hp⟩ := exists_proj_eq θ
  -- the direction of `w`
  have habs : |inner ℝ e w| = ‖e‖ * ‖w‖ := by rw [← hp, hθ, he, one_mul]
  have hew : ∃ s : ℝ, w = s • e := by
    have := (abs_real_inner_div_norm_mul_norm_eq_one_iff e w).1 (by
      rw [abs_div, habs, abs_of_nonneg (by positivity)]
      exact div_self (by rw [he, one_mul]; exact norm_ne_zero_iff.2 hw0))
    obtain ⟨-, r, -, h⟩ := this
    exact ⟨r, h⟩
  obtain ⟨s, hs⟩ := hew
  have hfa : ∀ y, |f y| = |s| * proj θ y := fun y => by
    rw [hw, hs, real_inner_smul_left, abs_mul, hp]
  obtain ⟨y, hy, hyθ⟩ := hK.exists_supp_eq θ
  have h1 : |f y| < a := by
    rw [abs_lt]
    have h1 := hf y hy
    have h2 := hf _ (hK.symm y hy)
    rw [map_neg] at h2
    exact ⟨by linarith, h1⟩
  have h2 : proj θ x ≤ proj θ y := by
    have := hx θ; rw [hK.exp_logSupp] at this; rw [hyθ]; exact this
  have h3 : |f x| ≤ |f y| := by rw [hfa, hfa]; gcongr
  have := le_abs_self (f x)
  linarith

/-- Continuity of the support function. -/
lemma IsBody.continuous_supp (hK : IsBody K) : Continuous (supp K) := by
  have h := hK.compact.continuous_sSup (f := fun θ x => proj θ x) (by exact continuous_proj)
  exact h

lemma IsBody.continuous_logSupp (hK : IsBody K) : Continuous (logSupp K) :=
  hK.continuous_supp.log fun θ => (hK.supp_pos θ).ne'

end Support

end InverseConstants
