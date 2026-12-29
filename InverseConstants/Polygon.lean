module

public import InverseConstants.Planar
public import InverseConstants.Defs

@[expose] public section

/-!
# Polygons, finite nets and contact

A polygon is given by finitely many constraints, none of which can be omitted; for undirected normals in the plane this
says that every normal carries an edge of positive length. We also show that on the logarithmic segment between two
bodies the normals where the speed is extreme always keep a representative among the edges with the same speed.
-/

open Set Filter Topology
open scoped Pointwise

namespace InverseConstants

section Basic

variable {ι : Type*} {u : ι → Dir} {c : ι → ℝ}

lemma isBounded_wulff_of_le {c' : ι → ℝ} {s : ℝ} (hb : Bornology.IsBounded (wulff u c)) (h : ∀ i, c' i ≤ c i + s) :
    Bornology.IsBounded (wulff u c') := by
  refine Bornology.IsBounded.subset ?_ (wulff_mono h)
  rw [← smul_wulff]
  exact hb.smul₀ _

lemma isBody_of_finite [Finite ι] (hb : Bornology.IsBounded (wulff u c)) : IsBody (wulff u c) := by
  cases isEmpty_or_nonempty ι
  · exact isBody_wulff (a := 0) (fun i => isEmptyElim i) hb
  · obtain ⟨i, hi⟩ := Finite.exists_min c
    exact isBody_wulff hi hb

lemma isBounded_wulff_id {f : Dir → ℝ} {M : ℝ} (h : ∀ θ, f θ ≤ M) : Bornology.IsBounded (wulff id f) := by
  refine (Metric.isBounded_closedBall (x := (0 : Plane)) (r := Real.exp M)).subset fun x hx => ?_
  obtain ⟨θ, hθ⟩ := exists_proj_eq_norm x
  simpa [← hθ] using (hx θ).trans (Real.exp_le_exp.2 (h θ))

lemma isBody_wulff_id {f : Dir → ℝ} (hf : Continuous f) : IsBody (wulff id f) := by
  obtain ⟨a, ha⟩ := (isCompact_range hf).bddBelow
  obtain ⟨b, hb⟩ := (isCompact_range hf).bddAbove
  exact isBody_wulff (fun θ => ha (mem_range_self θ)) (isBounded_wulff_id fun θ => hb (mem_range_self θ))

lemma IsPolygon.isBody [Finite ι] (h : IsPolygon u c) : IsBody (wulff u c) := isBody_of_finite h.bounded

lemma supp_wulff_le (hb : IsBody (wulff u c)) (i : ι) : supp (wulff u c) (u i) ≤ Real.exp (c i) :=
  hb.supp_le fun _ hx => hx i

lemma logSupp_wulff_le (hb : IsBody (wulff u c)) (i : ι) : logSupp (wulff u c) (u i) ≤ c i :=
  (Real.log_le_iff_le_exp (hb.supp_pos _)).2 (supp_wulff_le hb i)

/-- Every constraint of a polygon is attained. -/
lemma IsPolygon.logSupp_eq [Finite ι] (h : IsPolygon u c) (i : ι) : logSupp (wulff u c) (u i) = c i := by
  refine le_antisymm (logSupp_wulff_le h.isBody i) ?_
  obtain ⟨x, hx, hi⟩ := h.edge i
  have hp : 0 < proj (u i) x := (Real.exp_pos _).trans hi
  set r := Real.exp (c i) / proj (u i) x with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := (div_le_one hp).2 hi.le
  have hri : proj (u i) (r • x) = Real.exp (c i) := by
    rw [proj_smul, abs_of_pos hr0, hr]; field_simp
  have hmem : r • x ∈ wulff u c := fun j => by
    by_cases hj : j = i
    · subst hj; exact hri.le
    · rw [proj_smul, abs_of_pos hr0]
      exact (mul_le_of_le_one_left (proj_nonneg _ _) hr1).trans (hx j hj)
  rw [logSupp, Real.le_log_iff_exp_le (h.isBody.supp_pos _), ← hri]
  exact h.isBody.proj_le_supp hmem _

/-- Polygons with given normals form an open set of constraints. -/
lemma IsPolygon.eventually [Finite ι] (h : IsPolygon u c) : ∀ᶠ c' in 𝓝 c, IsPolygon u c' := by
  have h1 : ∀ᶠ c' in 𝓝 c, ∀ i, c' i ≤ c i + 1 := by
    refine eventually_all.2 fun i => ?_
    have : ContinuousAt (fun c' : ι → ℝ => c' i) c := (continuous_apply i).continuousAt
    exact this.eventually (eventually_le_nhds (by linarith))
  have h2 : ∀ᶠ c' in 𝓝 c, ∀ i, ∃ x, (∀ j, j ≠ i → proj (u j) x ≤ Real.exp (c' j)) ∧
      Real.exp (c' i) < proj (u i) x := by
    refine eventually_all.2 fun i => ?_
    obtain ⟨x, hx, hi⟩ := h.edge i
    have hp : 0 < proj (u i) x := (Real.exp_pos _).trans hi
    obtain ⟨r, hr1, hr2⟩ := exists_between ((div_lt_one hp).2 hi)
    have hr0 : 0 < r := (by positivity : 0 < Real.exp (c i) / proj (u i) x).trans hr1
    have e1 : ∀ᶠ c' in 𝓝 c, Real.exp (c' i) < proj (u i) (r • x) := by
      have : ContinuousAt (fun c' : ι → ℝ => Real.exp (c' i)) c :=
        (Real.continuous_exp.comp (continuous_apply i)).continuousAt
      refine this.eventually (eventually_lt_nhds ?_)
      rw [proj_smul, abs_of_pos hr0]; exact (div_lt_iff₀ hp).1 hr1
    have e2 : ∀ᶠ c' in 𝓝 c, ∀ j, j ≠ i → proj (u j) (r • x) ≤ Real.exp (c' j) := by
      refine eventually_all.2 fun j => ?_
      by_cases hj : j = i
      · simp [hj]
      have : ContinuousAt (fun c' : ι → ℝ => Real.exp (c' j)) c :=
        (Real.continuous_exp.comp (continuous_apply j)).continuousAt
      refine (this.eventually (eventually_ge_nhds (b := proj (u j) (r • x)) ?_)).mono fun _ h _ => h
      rw [proj_smul, abs_of_pos hr0]
      nlinarith [hx j hj, Real.exp_pos (c j), proj_nonneg (u j) x]
    filter_upwards [e1, e2] with c' h1 h2 using ⟨r • x, h2, h1⟩
  filter_upwards [h1, h2] with c' h1 h2 using ⟨isBounded_wulff_of_le h.bounded h1, h2⟩

end Basic

/-! ### Finite sets of directions -/

/-- The constraints of `f` on the finite set `S`. -/
abbrev net (S : Finset Dir) (f : Dir → ℝ) : Set Plane := wulff (fun i : S => (i : Dir)) (fun i : S => f i)

lemma mem_net {S : Finset Dir} {f : Dir → ℝ} {x : Plane} : x ∈ net S f ↔ ∀ i ∈ S, proj i x ≤ Real.exp (f i) := by
  simp [mem_wulff]

lemma wulff_subset_net (S : Finset Dir) (f : Dir → ℝ) : wulff id f ⊆ net S f := fun _ hx i => hx i

/-- Redundant constraints can be omitted. -/
lemma exists_reduced (S : Finset Dir) (f : Dir → ℝ) (hb : Bornology.IsBounded (net S f)) :
    ∃ S₀ ⊆ S, net S₀ f = net S f ∧ IsPolygon (fun i : S₀ => (i : Dir)) (fun i : S₀ => f i) := by
  classical
  obtain ⟨S₀, hS₀, hmin⟩ := (S.powerset.filter fun T => net T f = net S f).exists_min_image Finset.card
    ⟨S, by simp⟩
  simp only [Finset.mem_filter, Finset.mem_powerset] at hS₀ hmin
  refine ⟨S₀, hS₀.1, hS₀.2, by have h := hb; rw [← hS₀.2] at h; exact h, fun ⟨i, hi⟩ => ?_⟩
  by_contra hcon
  push Not at hcon
  have : net (S₀.erase i) f = net S f := by
    rw [← hS₀.2]
    refine Subset.antisymm (fun x hx => ?_) fun x hx => ?_
    · rw [mem_net] at hx ⊢
      intro j hj
      by_cases hji : j = i
      · subst hji
        exact hcon x fun k hk => hx k (Finset.mem_erase.2 ⟨fun h => hk (Subtype.ext h), k.2⟩)
      · exact hx j (Finset.mem_erase.2 ⟨hji, hj⟩)
    · rw [mem_net] at hx ⊢
      exact fun j hj => hx j (Finset.mem_of_mem_erase hj)
  have h1 := hmin _ ⟨(Finset.erase_subset _ _).trans hS₀.1, this⟩
  have h2 := Finset.card_erase_lt_of_mem hi
  omega

/-- A finite set of directions that approximates all directions, together with finitely many continuous functions. -/
lemma exists_net {f g : Dir → ℝ} (hf : Continuous f) (hg : Continuous g) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset Dir, ∀ θ, ∃ i ∈ S, (∀ x, |proj θ x - proj i x| ≤ ε * ‖x‖) ∧ |f θ - f i| ≤ ε ∧ |g θ - g i| ≤ ε := by
  let B := Metric.closedBall (0 : Plane) 1
  have : CompactSpace B := isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  let P : C(Dir × B, ℝ) := ⟨fun p => proj p.1 p.2, 
    continuous_proj.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))⟩
  let G : Dir → C(B, ℝ) × ℝ × ℝ := fun θ => (P.curry θ, f θ, g θ)
  have hG : Continuous G := by fun_prop
  obtain ⟨S, hS⟩ := CompactSpace.elim_nhds_subcover (fun θ => {φ | dist (G φ) (G θ) < ε}) fun θ =>
    (isOpen_lt (hG.dist continuous_const) continuous_const).mem_nhds (by simpa using hε)
  refine ⟨S, fun θ => ?_⟩
  have : θ ∈ ⋃ x ∈ S, {φ | dist (G φ) (G x) < ε} := by rw [hS]; trivial
  simp only [mem_iUnion, mem_ofPred_eq] at this
  obtain ⟨i, hi, hd⟩ := this
  simp only [G, Prod.dist_eq, max_lt_iff, Real.dist_eq] at hd
  refine ⟨i, hi, fun x => ?_, hd.2.1.le, hd.2.2.le⟩
  by_cases hx : x = 0
  · subst hx; simp [proj_zero]
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hmem : ‖x‖⁻¹ • x ∈ B := by simp [B, norm_smul, hn.ne']
  have h1 := (ContinuousMap.dist_apply_le_dist (f := P.curry θ) (g := P.curry i) ⟨_, hmem⟩).trans hd.1.le
  have h2 : |proj θ (‖x‖⁻¹ • x) - proj i (‖x‖⁻¹ • x)| ≤ ε := by simpa [Real.dist_eq, P] using h1
  rw [proj_smul, proj_smul, ← mul_sub, abs_mul, abs_abs, abs_of_pos (inv_pos.2 hn), inv_mul_le_iff₀ hn] at h2
  linarith

/-! ### The logarithmic segment between two bodies -/

lemma interp_add (f g : Dir → ℝ) (t s : ℝ) (θ : Dir) : interp f g (t + s) θ = interp f g t θ + s * (g θ - f θ) := by
  unfold interp; ring

section Contact

variable {K L : Set Plane} {t : ℝ}

/-- The constraint where `log h_L - log h_K` is largest is attained at every time. -/
lemma contact_max (hL : IsBody L) (ht : t ≤ 1) {θ : Dir}
    (hθ : ∀ φ, logSupp L φ - logSupp K φ ≤ logSupp L θ - logSupp K θ) :
    ∃ x ∈ wulff id (interp (logSupp K) (logSupp L) t),
      proj θ x = Real.exp (interp (logSupp K) (logSupp L) t θ) := by
  obtain ⟨y, hy, hyθ⟩ := hL.exists_supp_eq θ
  set s := -((1 - t) * (logSupp L θ - logSupp K θ)) with hs
  have hval : ∀ φ, proj φ (Real.exp s • y) = Real.exp s * proj φ y := fun φ => by
    rw [proj_smul, abs_of_pos (Real.exp_pos _)]
  refine ⟨Real.exp s • y, fun φ => ?_, ?_⟩
  · have h1 : proj φ y ≤ Real.exp (logSupp L φ) := by rw [hL.exp_logSupp]; exact hL.proj_le_supp hy φ
    calc proj φ (Real.exp s • y) ≤ Real.exp s * Real.exp (logSupp L φ) := by rw [hval]; gcongr
      _ = Real.exp (s + logSupp L φ) := (Real.exp_add _ _).symm
      _ ≤ _ := by
        refine Real.exp_le_exp.2 ?_
        have := mul_le_mul_of_nonneg_left (hθ φ) (sub_nonneg.2 ht)
        simp only [hs, interp]; nlinarith
  · rw [hval, hyθ, ← hL.exp_logSupp, ← Real.exp_add]
    congr 1; simp only [hs, interp]; ring

/-- The constraint where `log h_L - log h_K` is smallest is attained at every time. -/
lemma contact_min (hK : IsBody K) (ht : 0 ≤ t) {θ : Dir}
    (hθ : ∀ φ, logSupp L θ - logSupp K θ ≤ logSupp L φ - logSupp K φ) :
    ∃ x ∈ wulff id (interp (logSupp K) (logSupp L) t),
      proj θ x = Real.exp (interp (logSupp K) (logSupp L) t θ) := by
  have h := contact_max (K := L) (t := 1 - t) hK (by linarith) (θ := θ) fun φ => by linarith [hθ φ]
  have e : interp (logSupp L) (logSupp K) (1 - t) = interp (logSupp K) (logSupp L) t := by
    funext φ; unfold interp; ring
  rwa [e] at h

/-- After redundant constraints are omitted, some remaining normal has the largest speed. -/
lemma exists_max_mem (hL : IsBody L) (ht0 : t < 1) {θ : Dir}
    (hθ : ∀ φ, logSupp L φ - logSupp K φ ≤ logSupp L θ - logSupp K θ) {S S₀ : Finset Dir} (hθS : θ ∈ S)
    (hne : S₀.Nonempty)
    (hS : net S₀ (interp (logSupp K) (logSupp L) t) = net S (interp (logSupp K) (logSupp L) t)) :
    ∃ j ∈ S₀, logSupp L j - logSupp K j = logSupp L θ - logSupp K θ := by
  obtain ⟨j, hj, hjm⟩ := S₀.exists_max_image (fun φ => logSupp L φ - logSupp K φ) hne
  refine ⟨j, hj, le_antisymm (hθ j) ?_⟩
  by_contra hlt
  push Not at hlt
  set w := fun φ => logSupp L φ - logSupp K φ with hw
  set s := 1 - t with hs
  have hs0 : 0 < s := by linarith
  obtain ⟨x, hx, hxθ⟩ := contact_max (t := 1) hL le_rfl hθ
  have e1 : ∀ φ, interp (logSupp K) (logSupp L) 1 φ = interp (logSupp K) (logSupp L) t φ + s * w φ := fun φ => by
    rw [← interp_add]; congr 1; linarith
  have hmem : Real.exp (-(s * w j)) • x ∈ net S₀ (interp (logSupp K) (logSupp L) t) := by
    rw [mem_net]; intro i hi
    have h1 := hx i
    rw [id, e1] at h1
    rw [proj_smul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-(s * w j)) * proj i x
        ≤ Real.exp (-(s * w j)) * Real.exp (interp (logSupp K) (logSupp L) t i + s * w i) := by gcongr
      _ = Real.exp (interp (logSupp K) (logSupp L) t i + s * (w i - w j)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := by
        refine Real.exp_le_exp.2 ?_
        have := mul_nonneg hs0.le (sub_nonneg.2 (hjm i hi)); nlinarith
  rw [hS, mem_net] at hmem
  have h2 := hmem θ hθS
  rw [proj_smul, abs_of_pos (Real.exp_pos _), hxθ, e1, ← Real.exp_add, Real.exp_le_exp] at h2
  have : 0 < s * (w θ - w j) := mul_pos hs0 (sub_pos.2 hlt)
  nlinarith

/-- After redundant constraints are omitted, some remaining normal has the smallest speed. -/
lemma exists_min_mem (hK : IsBody K) (ht0 : 0 < t) {θ : Dir}
    (hθ : ∀ φ, logSupp L θ - logSupp K θ ≤ logSupp L φ - logSupp K φ) {S S₀ : Finset Dir} (hθS : θ ∈ S)
    (hne : S₀.Nonempty)
    (hS : net S₀ (interp (logSupp K) (logSupp L) t) = net S (interp (logSupp K) (logSupp L) t)) :
    ∃ j ∈ S₀, logSupp L j - logSupp K j = logSupp L θ - logSupp K θ := by
  have e : interp (logSupp L) (logSupp K) (1 - t) = interp (logSupp K) (logSupp L) t := by
    funext φ; unfold interp; ring
  obtain ⟨j, hj, h⟩ := exists_max_mem (K := L) (t := 1 - t) hK (by linarith) (θ := θ) (fun φ => by linarith [hθ φ]) hθS hne
    (by rw [e]; exact hS)
  exact ⟨j, hj, by linarith⟩

end Contact

end InverseConstants
