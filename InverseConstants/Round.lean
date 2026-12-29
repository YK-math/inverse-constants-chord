module

public import InverseConstants.Functional
public import InverseConstants.Defs

@[expose] public section

/-!
# Bodies with bounded ratio of support numbers

`Round κ K` says that the smallest support number of `K` is at least `κ` times the largest one. We show that fine finite
nets of constraints change a body only slightly, uniformly along a logarithmic segment.
-/

open Set Filter Topology
open scoped Pointwise

namespace InverseConstants

variable {K L : Set Plane} {κ κ' : ℝ}

lemma Round.mono (hK : IsBody K) (h : Round κ' K) (hκ : κ ≤ κ') : Round κ K := fun θ φ =>
  (mul_le_mul_of_nonneg_right hκ (hK.supp_pos θ).le).trans (h θ φ)

lemma StrictRound.exists_lt (hK : IsBody K) (h : StrictRound κ K) : ∃ κ' > κ, Round κ' K := by
  obtain ⟨i, j, hi, hj, -⟩ := exists_extreme hK.continuous_supp
  refine ⟨supp K j / supp K i, (lt_div_iff₀ (hK.supp_pos i)).2 (h i j), fun θ φ => ?_⟩
  refine le_trans ?_ (hj φ)
  rw [div_mul_eq_mul_div, div_le_iff₀ (hK.supp_pos i)]
  exact mul_le_mul_of_nonneg_left (hi θ) (hK.supp_pos j).le

/-- The ratio bound is preserved by logarithmic interpolation of the constraints. -/
lemma Round.interp_le (hκ : 0 < κ) (hK : IsBody K) (hL : IsBody L) (rK : Round κ K) (rL : Round κ L) {t : ℝ}
    (h0 : 0 ≤ t) (h1 : t ≤ 1) (θ φ : Dir) :
    κ * Real.exp (interp (logSupp K) (logSupp L) t θ) ≤ Real.exp (interp (logSupp K) (logSupp L) t φ) := by
  have key : ∀ {M : Set Plane}, IsBody M → Round κ M → Real.log κ + logSupp M θ ≤ logSupp M φ := fun {M} hM rM => by
    rw [logSupp, ← Real.log_mul hκ.ne' (hM.supp_pos θ).ne']
    exact Real.log_le_log (mul_pos hκ (hM.supp_pos θ)) (rM θ φ)
  nth_rewrite 1 [← Real.exp_log hκ]
  rw [← Real.exp_add, Real.exp_le_exp]
  have a := mul_le_mul_of_nonneg_left (key hK rK) (sub_nonneg.2 h1)
  have b := mul_le_mul_of_nonneg_left (key hL rL) h0
  unfold interp; linarith

/-- Finitely many constraints determine all bodies of a logarithmic segment up to a factor `exp e`. -/
lemma exists_net_subset {f g : Dir → ℝ} (hf : Continuous f) (hg : Continuous g) {e : ℝ} (he : 0 < e) (S₁ : Finset Dir) :
    ∃ S, S₁ ⊆ S ∧ ∀ t ∈ Icc (0 : ℝ) 1, net S (interp f g t) ⊆ Real.exp e • wulff id (interp f g t) := by
  classical
  obtain ⟨M, hM0, hfM, hgM⟩ : ∃ M, 0 ≤ M ∧ (∀ θ, |f θ| ≤ M) ∧ ∀ θ, |g θ| ≤ M := by
    obtain ⟨a, ha⟩ := (isCompact_range hf.abs).bddAbove
    obtain ⟨b, hb⟩ := (isCompact_range hg.abs).bddAbove
    exact ⟨max a b, ((abs_nonneg _).trans (ha (mem_range_self 0))).trans (le_max_left _ _),
      fun θ => (ha (mem_range_self θ)).trans (le_max_left _ _), fun θ => (hb (mem_range_self θ)).trans (le_max_right _ _)⟩
  set R := Real.exp M with hR
  have hR0 : 0 < R := Real.exp_pos _
  obtain ⟨ε, hε, hε2, hεe⟩ : ∃ ε > 0, ε ≤ 1 / 2 ∧ Real.exp ε + 2 * ε * R ^ 2 ≤ Real.exp e := by
    have h1 : Tendsto (fun ε => Real.exp ε + 2 * ε * R ^ 2) (𝓝[>] 0) (𝓝 1) := by
      have h : Continuous fun ε => Real.exp ε + 2 * ε * R ^ 2 := by fun_prop
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    have h2 := h1.eventually (eventually_le_nhds (Real.one_lt_exp_iff.2 he))
    obtain ⟨ε, h3, h4⟩ := (h2.and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))).exists
    exact ⟨ε, h4.1, h4.2.le, h3⟩
  obtain ⟨S, hS⟩ := exists_net hf hg hε
  refine ⟨S₁ ∪ S, Finset.subset_union_left, fun t ⟨h0, h1⟩ x hx => ?_⟩
  rw [mem_net] at hx
  have hup : ∀ θ, interp f g t θ ≤ M := fun θ => by
    have a := mul_le_mul_of_nonneg_left (abs_le.1 (hfM θ)).2 (sub_nonneg.2 h1)
    have b := mul_le_mul_of_nonneg_left (abs_le.1 (hgM θ)).2 h0
    unfold interp; linarith
  have hlo : ∀ θ, -M ≤ interp f g t θ := fun θ => by
    have a := mul_le_mul_of_nonneg_left (abs_le.1 (hfM θ)).1 (sub_nonneg.2 h1)
    have b := mul_le_mul_of_nonneg_left (abs_le.1 (hgM θ)).1 h0
    unfold interp; linarith
  have hn : ‖x‖ ≤ 2 * R := by
    obtain ⟨θ, hθ⟩ := exists_proj_eq_norm x
    obtain ⟨i, hi, hi1, -⟩ := hS θ
    have a := (abs_le.1 (hi1 x)).2
    have b := (hx i (Finset.mem_union_right _ hi)).trans (Real.exp_le_exp.2 (hup i))
    have c := mul_le_mul_of_nonneg_right hε2 (norm_nonneg x)
    linarith
  rw [smul_wulff]
  intro θ
  obtain ⟨i, hi, hi1, hi2, hi3⟩ := hS θ
  have a := (abs_le.1 (hi1 x)).2
  have b := hx i (Finset.mem_union_right _ hi)
  have c : interp f g t i ≤ interp f g t θ + ε := by
    have a := mul_le_mul_of_nonneg_left (abs_le.1 hi2).1 (sub_nonneg.2 h1)
    have b := mul_le_mul_of_nonneg_left (abs_le.1 hi3).1 h0
    unfold interp; linarith
  have d : ε * ‖x‖ ≤ 2 * ε * R := by nlinarith
  have hone : 1 ≤ R * Real.exp (interp f g t θ) := by
    rw [hR, ← Real.exp_add]; exact Real.one_le_exp (by linarith [hlo θ])
  have d' : 2 * ε * R * 1 ≤ 2 * ε * R * (R * Real.exp (interp f g t θ)) := by gcongr
  calc proj θ x ≤ Real.exp (interp f g t θ + ε) + 2 * ε * R := by linarith [Real.exp_le_exp.2 c]
    _ ≤ Real.exp (interp f g t θ) * (Real.exp ε + 2 * ε * R ^ 2) := by rw [Real.exp_add]; nlinarith
    _ ≤ Real.exp (interp f g t θ) * Real.exp e := by gcongr
    _ = _ := (Real.exp_add _ _).symm

/-- A fine net of constraints keeps the ratio of the support numbers under control. -/
lemma strictRound_net {S : Finset Dir} {F : Dir → ℝ} (hF : Continuous F) {e : ℝ} (hκ : 0 ≤ κ) (hκ' : 0 < κ')
    (hr : ∀ θ φ, κ' * Real.exp (F θ) ≤ Real.exp (F φ)) (hS : net S F ⊆ Real.exp e • wulff id F)
    (he : κ * Real.exp e < κ') : IsBody (net S F) ∧ StrictRound κ (net S F) := by
  have hB : IsBody (net S F) :=
    isBody_of_finite (((isBody_wulff_id hF).exp_smul e).compact.isBounded.subset hS)
  refine ⟨hB, fun θ φ => ?_⟩
  have h1 : supp (net S F) θ ≤ Real.exp e * Real.exp (F θ) := by
    refine hB.supp_le fun x hx => ?_
    have := hS hx
    rw [smul_wulff] at this
    rw [← Real.exp_add, add_comm]; exact this θ
  have h2 : κ' * Real.exp (F θ) ≤ supp (net S F) φ :=
    hB.le_supp (by positivity) (closedBall_subset_wulff fun i => hr θ i) φ
  have h3 := mul_le_mul_of_nonneg_left h1 hκ
  have h4 := mul_lt_mul_of_pos_right he (Real.exp_pos (F θ))
  linarith

/-- There are polygons as round as desired. -/
lemma exists_polygon (hκ : 0 ≤ κ) (hκ1 : κ < 1) : ∃ S : Finset Dir,
    IsPolygon (fun i : S => (i : Dir)) (fun _ => 0) ∧ StrictRound κ (wulff (fun i : S => (i : Dir)) fun _ => 0) := by
  obtain ⟨e, h1, h2⟩ : ∃ e, κ * Real.exp e < 1 ∧ 0 < e := by
    have h : Continuous fun e => κ * Real.exp e := by fun_prop
    have h' := ((h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))).eventually
      (eventually_lt_nhds (b := 1) (by simpa using hκ1))
    exact (h'.and self_mem_nhdsWithin).exists
  have hc : Continuous fun _ : Dir => (0 : ℝ) := continuous_const
  obtain ⟨S, -, hS⟩ := exists_net_subset hc hc h2 ∅
  have hS := hS 0 (by simp)
  have e0 : interp (fun _ => 0) (fun _ => 0) 0 = fun _ : Dir => (0 : ℝ) := by funext; simp [interp]
  rw [e0] at hS
  obtain ⟨hB, hr⟩ := strictRound_net hc hκ one_pos (by simp) hS h1
  obtain ⟨S₀, -, h3, h4⟩ := exists_reduced S _ hB.compact.isBounded
  refine ⟨S₀, h4, ?_⟩
  rw [← h3] at hr; exact hr

/-! ### Adding a small disc -/

/-- The sum of a body and a disc of radius `a`. -/
noncomputable def thick (K : Set Plane) (a : ℝ) : Set Plane := K + Metric.closedBall 0 a

lemma IsBody.thick (hK : IsBody K) {a : ℝ} (ha : 0 ≤ a) : IsBody (thick K a) where
  convex := hK.convex.add (convex_closedBall _ _)
  compact := hK.compact.add (isCompact_closedBall _ _)
  symm := by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact ⟨-x, hK.symm x hx, -y, by simpa using hy, by simp [add_comm]⟩
  interior_nonempty := hK.interior_nonempty.mono (interior_mono fun x hx =>
    ⟨x, hx, 0, by simpa using ha, by simp⟩)

lemma supp_thick (hK : IsBody K) {a : ℝ} (ha : 0 ≤ a) (θ : Dir) : supp (thick K a) θ = supp K θ + a := by
  refine le_antisymm ((hK.thick ha).supp_le ?_) ?_
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    refine (proj_add_le θ x y).trans (add_le_add (hK.proj_le_supp hx θ) ((proj_le_norm θ y).trans ?_))
    simpa using hy
  · obtain ⟨x, hx, h⟩ := hK.exists_supp_eq θ
    obtain ⟨y, hy, h'⟩ := exists_proj_add θ x ha
    rw [← h, ← h']
    exact (hK.thick ha).proj_le_supp ⟨x, hx, y, by simp [hy], rfl⟩ θ

lemma strictRound_thick (hK : IsBody K) (h : Round κ K) (hκ1 : κ < 1) {a : ℝ} (ha : 0 < a) :
    StrictRound κ (thick K a) := fun θ φ => by
  rw [supp_thick hK ha.le, supp_thick hK ha.le]
  nlinarith [h θ φ]

/-- The logarithmic support function of `K` with a small disc added is close to that of `K`. -/
lemma exists_logSupp_thick (hK : IsBody K) : ∃ C, 0 < C ∧ ∀ a, 0 ≤ a → ∀ θ,
    logSupp K θ ≤ logSupp (thick K a) θ ∧ logSupp (thick K a) θ ≤ logSupp K θ + C * a := by
  obtain ⟨r, hr, h⟩ := hK.exists_ball
  refine ⟨1 / r, by positivity, fun a ha θ => ?_⟩
  have h0 := hK.supp_pos θ
  have h1 := hK.le_supp hr.le h θ
  rw [logSupp, logSupp, supp_thick hK ha]
  refine ⟨Real.log_le_log h0 (by linarith), ?_⟩
  rw [Real.log_le_iff_le_exp (by linarith), Real.exp_add, Real.exp_log h0]
  have h2 := Real.add_one_le_exp (1 / r * a)
  have h3 : a ≤ supp K θ * (1 / r * a) := by
    rw [show supp K θ * (1 / r * a) = supp K θ / r * a by ring]
    exact le_mul_of_one_le_left ha ((one_le_div hr).2 h1)
  nlinarith

end InverseConstants
