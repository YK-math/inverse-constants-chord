module

public import InverseConstants.DiskLower

@[expose] public section

/-!
# Piecewise linear interpolation on the circle of directions

A finite set of directions with values `z` is extended to a continuous function `interpC` whose derivative is constant
between neighbouring directions.
-/

open Set Filter Topology MeasureTheory

namespace InverseConstants

lemma coe_eq_iff_dir {x y : ℝ} : (x : Dir) = (y : Dir) ↔ ∃ k : ℤ, x = y + k * Real.pi := by
  rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨k, hk⟩; exact ⟨k, by simp at hk; linarith⟩
  · rintro ⟨k, hk⟩; exact ⟨k, by simp [hk]⟩

variable {ι : Type} [Fintype ι] {u : ι → Dir}

/-- The angles of the given directions. -/
def angles (u : ι → Dir) : Set ℝ := {x | (x : Dir) ∈ range u}

omit [Fintype ι] in
lemma angles_add {x : ℝ} (k : ℤ) : x + k * Real.pi ∈ angles u ↔ x ∈ angles u := by
  have : ((x + k * Real.pi : ℝ) : Dir) = (x : Dir) := coe_eq_iff_dir.2 ⟨k, rfl⟩
  simp only [angles, mem_ofPred_eq, this]

lemma finite_angles (a b : ℝ) : (angles u ∩ Icc a b).Finite := by
  have : angles u ∩ Icc a b ⊆ ⋃ i, {x | (x : Dir) = u i ∧ x ∈ Icc a b} := by
    rintro x ⟨⟨i, hi⟩, hx⟩; exact mem_iUnion.2 ⟨i, hi.symm, hx⟩
  refine (finite_iUnion fun i => ?_).subset this
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (u i)
  have hy : (y : Dir) = u i := hy
  refine ((finite_Icc ⌊(a - y) / Real.pi⌋ ⌈(b - y) / Real.pi⌉).image fun k : ℤ => y + k * Real.pi).subset ?_
  rintro x ⟨hx, h1, h2⟩
  rw [← hy] at hx
  obtain ⟨k, rfl⟩ := coe_eq_iff_dir.1 hx
  refine ⟨k, ⟨?_, ?_⟩, rfl⟩
  · have : (a - y) / Real.pi ≤ k := by rw [div_le_iff₀ Real.pi_pos]; linarith
    exact_mod_cast (Int.floor_le _).trans this
  · have : (k : ℝ) ≤ (b - y) / Real.pi := by rw [le_div_iff₀ Real.pi_pos]; linarith
    exact_mod_cast this.trans (Int.le_ceil _)

omit [Fintype ι] in
lemma exists_angle_mem [Nonempty ι] (x : ℝ) : ∃ y ∈ angles u, x < y ∧ y ≤ x + Real.pi := by
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (u (Classical.arbitrary ι))
  obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ioc Real.pi_pos y x
  rw [zsmul_eq_mul] at hk
  exact ⟨y + k * Real.pi, (angles_add k).2 ⟨_, hy.symm⟩, hk⟩

lemma exists_next [Nonempty ι] (x : ℝ) : ∃ y ∈ angles u, x < y ∧ y ≤ x + Real.pi ∧ ∀ t ∈ angles u, x < t → y ≤ t := by
  obtain ⟨y₀, h0, h1, h2⟩ := exists_angle_mem (u := u) x
  have hf : (angles u ∩ Ioc x (x + Real.pi)).Finite := (finite_angles x (x + Real.pi)).subset
    (inter_subset_inter_right _ Ioc_subset_Icc_self)
  obtain ⟨y, hy, hm⟩ := exists_min_image _ id hf ⟨y₀, h0, h1, h2⟩
  refine ⟨y, hy.1, hy.2.1, hy.2.2, fun t ht hxt => ?_⟩
  by_cases h : t ≤ x + Real.pi
  · exact hm t ⟨ht, hxt, h⟩
  · exact hy.2.2.trans (not_le.1 h).le

lemma exists_prev [Nonempty ι] (x : ℝ) : ∃ y ∈ angles u, y ≤ x ∧ ∀ t ∈ angles u, t ≤ x → t ≤ y := by
  obtain ⟨y₀, h0, h1, h2⟩ := exists_angle_mem (u := u) (x - Real.pi)
  rw [sub_add_cancel] at h2
  obtain ⟨y, hy, hm⟩ := exists_max_image _ id (finite_angles (x - Real.pi) x) ⟨y₀, h0, h1.le, h2⟩
  refine ⟨y, hy.1, hy.2.2, fun t ht htx => ?_⟩
  by_cases h : x - Real.pi ≤ t
  · exact hm t ⟨ht, h, htx⟩
  · exact (not_le.1 h).le.trans hy.2.1

lemma exists_prev_lt [Nonempty ι] (x : ℝ) : ∃ y ∈ angles u, y < x ∧ ∀ t ∈ angles u, t < x → t ≤ y := by
  obtain ⟨y₀, h0, h1, h2⟩ := exists_angle_mem (u := u) (x - 2 * Real.pi)
  have hp := Real.pi_pos
  have hf : (angles u ∩ Ico (x - 2 * Real.pi) x).Finite := (finite_angles (x - 2 * Real.pi) x).subset
    (inter_subset_inter_right _ Ico_subset_Icc_self)
  obtain ⟨y, hy, hm⟩ := exists_max_image _ id hf ⟨y₀, h0, h1.le, by linarith⟩
  refine ⟨y, hy.1, hy.2.2, fun t ht htx => ?_⟩
  by_cases h : x - 2 * Real.pi ≤ t
  · exact hm t ⟨ht, h, htx⟩
  · exact (not_le.1 h).le.trans hy.2.1

section Defs

variable [Nonempty ι]

/-- The next angle. -/
noncomputable def nxt (u : ι → Dir) (x : ℝ) : ℝ := (exists_next (u := u) x).choose

/-- The last angle up to `x`. -/
noncomputable def prv (u : ι → Dir) (x : ℝ) : ℝ := (exists_prev (u := u) x).choose

lemma nxt_mem (x : ℝ) : nxt u x ∈ angles u := (exists_next (u := u) x).choose_spec.1
lemma lt_nxt (x : ℝ) : x < nxt u x := (exists_next (u := u) x).choose_spec.2.1
lemma nxt_le (x : ℝ) : nxt u x ≤ x + Real.pi := (exists_next (u := u) x).choose_spec.2.2.1
lemma nxt_min {x t : ℝ} (ht : t ∈ angles u) (h : x < t) : nxt u x ≤ t := (exists_next (u := u) x).choose_spec.2.2.2 t ht h
lemma prv_mem (x : ℝ) : prv u x ∈ angles u := (exists_prev (u := u) x).choose_spec.1
lemma prv_le (x : ℝ) : prv u x ≤ x := (exists_prev (u := u) x).choose_spec.2.1
lemma prv_max {x t : ℝ} (ht : t ∈ angles u) (h : t ≤ x) : t ≤ prv u x := (exists_prev (u := u) x).choose_spec.2.2 t ht h

lemma prv_eq {a x : ℝ} (ha : a ∈ angles u) (h1 : a ≤ x) (h2 : x < nxt u a) : prv u x = a := by
  refine le_antisymm ?_ (prv_max ha h1)
  by_contra! h
  exact absurd ((nxt_min (prv_mem x) h).trans (prv_le x)) (not_le.2 h2)

lemma nxt_eq {a x : ℝ} (h1 : a ≤ x) (h2 : x < nxt u a) : nxt u x = nxt u a :=
  le_antisymm (nxt_min (nxt_mem a) h2) (nxt_min (nxt_mem x) (h1.trans_lt (lt_nxt x)))

lemma lt_nxt_prv (x : ℝ) : x < nxt u (prv u x) := by
  by_contra! h
  exact absurd (prv_max (nxt_mem _) h) (not_le.2 (lt_nxt _))

lemma nxt_add (x : ℝ) (k : ℤ) : nxt u (x + k * Real.pi) = nxt u x + k * Real.pi := by
  refine le_antisymm (nxt_min ((angles_add k).2 (nxt_mem x)) (by linarith [lt_nxt (u := u) x])) ?_
  have h : nxt u (x + k * Real.pi) + ((-k : ℤ) : ℝ) * Real.pi ∈ angles u := (angles_add _).2 (nxt_mem _)
  have := nxt_min (x := x) h (by push_cast; linarith [lt_nxt (u := u) (x + k * Real.pi)])
  push_cast at this; linarith

lemma prv_add (x : ℝ) (k : ℤ) : prv u (x + k * Real.pi) = prv u x + k * Real.pi :=
  prv_eq ((angles_add k).2 (prv_mem x)) (by linarith [prv_le (u := u) x]) (by rw [nxt_add]; linarith [lt_nxt_prv (u := u) x])

/-- The index of an angle. -/
noncomputable def lbl (u : ι → Dir) (x : Dir) : ι := by
  classical exact if h : x ∈ range u then h.choose else Classical.arbitrary ι

lemma lbl_spec {x : ℝ} (hx : x ∈ angles u) : u (lbl u x) = x := by
  have h : (x : Dir) ∈ range u := hx
  rw [lbl, dite_eq_left h]; exact h.choose_spec

lemma lbl_apply (hu : Function.Injective u) (i : ι) : lbl u (u i) = i := by
  have h : u i ∈ range u := ⟨i, rfl⟩
  rw [lbl, dite_eq_left h]; exact hu h.choose_spec

lemma lbl_add (x : ℝ) (k : ℤ) : lbl u ((x + k * Real.pi : ℝ) : Dir) = lbl u (x : Dir) := by
  rw [coe_eq_iff_dir.2 ⟨k, rfl⟩]

/-- The slope of the interpolation. -/
noncomputable def slopeR (u : ι → Dir) (z : ι → ℝ) (x : ℝ) : ℝ :=
  (z (lbl u (nxt u (prv u x) : ℝ)) - z (lbl u (prv u x : ℝ))) / (nxt u (prv u x) - prv u x)

/-- The interpolation. -/
noncomputable def interpR (u : ι → Dir) (z : ι → ℝ) (x : ℝ) : ℝ :=
  z (lbl u (prv u x : ℝ)) + (x - prv u x) * slopeR u z x

variable {z : ι → ℝ}

lemma slopeR_eq {a x : ℝ} (ha : a ∈ angles u) (h1 : a ≤ x) (h2 : x < nxt u a) : slopeR u z x = slopeR u z a := by
  rw [slopeR, slopeR, prv_eq ha h1 h2, prv_eq ha le_rfl (lt_nxt a)]

lemma interpR_eq {a x : ℝ} (ha : a ∈ angles u) (h1 : a ≤ x) (h2 : x ≤ nxt u a) :
    interpR u z x = z (lbl u (a : ℝ)) + (x - a) * slopeR u z a := by
  rcases h2.lt_or_eq with h | h
  · rw [interpR, slopeR_eq ha h1 h, prv_eq ha h1 h]
  · have h3 : prv u x = x := prv_eq (h ▸ nxt_mem a) le_rfl (lt_nxt x)
    have h4 : nxt u a - a ≠ 0 := (sub_pos.2 (lt_nxt a)).ne'
    rw [interpR, h3, sub_self, zero_mul, add_zero, slopeR, prv_eq ha le_rfl (lt_nxt a), h]
    field_simp; ring

lemma interpR_angle {a : ℝ} (ha : a ∈ angles u) : interpR u z a = z (lbl u (a : ℝ)) := by
  rw [interpR_eq ha le_rfl (lt_nxt a).le, sub_self, zero_mul, add_zero]

lemma slopeR_periodic : Function.Periodic (slopeR u z) Real.pi := fun x => by
  have h := prv_add (u := u) x 1
  have h2 := nxt_add (u := u) (prv u x) 1
  have h3 := lbl_add (u := u) (prv u x) 1
  have h4 := lbl_add (u := u) (nxt u (prv u x)) 1
  simp only [Int.cast_one, one_mul] at h h2 h3 h4
  simp only [slopeR, h, h2, h3, h4]
  congr 1; ring

lemma interpR_periodic : Function.Periodic (interpR u z) Real.pi := fun x => by
  have h := prv_add (u := u) x 1
  have h3 := lbl_add (u := u) (prv u x) 1
  simp only [Int.cast_one, one_mul] at h h3
  simp only [interpR, h, h3, slopeR_periodic (u := u) (z := z) x]
  congr 2; ring

lemma continuous_interpR : Continuous (interpR u z) := by
  have loc : ∀ a ∈ angles u, ContinuousOn (interpR u z) (Icc a (nxt u a)) := fun a ha =>
    ContinuousOn.congr (f := fun x => z (lbl u (a : ℝ)) + (x - a) * slopeR u z a) (by fun_prop)
      fun x hx => interpR_eq ha hx.1 hx.2
  refine continuous_iff_continuousAt.2 fun x => continuousAt_iff_continuous_left_right.2 ⟨?_, ?_⟩
  · obtain ⟨a, ha, hax, hm⟩ := exists_prev_lt (u := u) x
    have h : x ≤ nxt u a := by
      by_contra! h
      exact absurd (hm _ (nxt_mem a) h) (not_le.2 (lt_nxt a))
    exact (loc a ha x ⟨hax.le, h⟩).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsLE hax) (Icc_subset_Icc_right h))
  · exact (loc _ (prv_mem x) x ⟨prv_le x, (lt_nxt_prv x).le⟩).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE (lt_nxt_prv x)) (Icc_subset_Icc_left (prv_le x)))

lemma hasDerivWithinAt_interpR (x : ℝ) : HasDerivWithinAt (interpR u z) (slopeR u z x) (Ioi x) x := by
  have h1 := prv_mem (u := u) x
  have h2 := prv_le (u := u) x
  have h3 := lt_nxt_prv (u := u) x
  rw [slopeR_eq h1 h2 h3]
  have hd : HasDerivAt (fun y => z (lbl u (prv u x : ℝ)) + (y - prv u x) * slopeR u z (prv u x)) (slopeR u z (prv u x)) x := by
    simpa using (((hasDerivAt_id' x).sub_const (prv u x)).mul_const (slopeR u z (prv u x))).const_add (z (lbl u (prv u x : ℝ)))
  refine hd.hasDerivWithinAt.congr_of_eventuallyEq ?_ (interpR_eq h1 h2 h3.le)
  filter_upwards [Ioo_mem_nhdsGT h3] with y hy
  exact interpR_eq h1 (h2.trans hy.1.le) hy.2.le

/-- The interpolation as a function on the directions. -/
noncomputable def interpC (u : ι → Dir) (z : ι → ℝ) : C(Dir, ℝ) :=
  ⟨interpR_periodic.lift (f := interpR u z), continuous_coinduced_dom.2 continuous_interpR⟩

lemma interpC_coe (x : ℝ) : interpC u z (x : Dir) = interpR u z x := rfl

lemma interpC_apply (hu : Function.Injective u) (i : ι) : interpC u z (u i) = z i := by
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (u i)
  have hy : (y : Dir) = u i := hy
  rw [← hy, interpC_coe, interpR_angle ⟨i, hy.symm⟩, hy, lbl_apply hu]

end Defs

end InverseConstants
