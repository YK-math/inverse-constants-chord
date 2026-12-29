/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.SliceCompare
public import InverseConstants.AreaDegree

/-!
# The cells of a polygon

The polygon `wulff u c` is the disjoint union of the cells on which a given constraint is the most restrictive one. The area of the
cell of the normal `u i` is the weight of `u i` times the area of the polygon.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal Pointwise

namespace InverseConstants

variable {ι : Type} [Fintype ι] {u : ι → Dir} {c : ι → ℝ}

/-- The size of the constraint `i`, relative to its bound. -/
noncomputable def relProj (u : ι → Dir) (c : ι → ℝ) (i : ι) (x : Plane) : ℝ := Real.exp (-c i) * proj (u i) x

/-- The points of `wulff u c` for which `i` is the first constraint with the largest relative size. -/
noncomputable def cell (u : ι → Dir) (c : ι → ℝ) (i : ι) : Set Plane :=
  wulff u c ∩ {x | ∀ j, relProj u c j x ≤ relProj u c i x ∧
    (relProj u c j x = relProj u c i x → Fintype.equivFin ι i ≤ Fintype.equivFin ι j)}

omit [Fintype ι] in
lemma relProj_smul (i : ι) {l : ℝ} (hl : 0 ≤ l) (x : Plane) : relProj u c i (l • x) = l * relProj u c i x := by
  rw [relProj, relProj, proj_smul, abs_of_nonneg hl]; ring

omit [Fintype ι] in
lemma measurable_relProj (i : ι) : Measurable (relProj u c i) := (continuous_proj_right (u i)).measurable.const_mul _

omit [Fintype ι] in
lemma relProj_le_iff (i : ι) (x : Plane) (s : ℝ) : relProj u c i x ≤ s ↔ proj (u i) x ≤ s * Real.exp (c i) := by
  rw [relProj, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_comm]

omit [Fintype ι] in
lemma mem_wulff_iff_relProj (x : Plane) : x ∈ wulff u c ↔ ∀ i, relProj u c i x ≤ 1 := by
  simp only [relProj_le_iff, one_mul]; rfl

lemma measurableSet_wulff : MeasurableSet (wulff u c) := by
  have : wulff u c = ⋂ i, {x | relProj u c i x ≤ 1} := by
    ext x; rw [mem_wulff_iff_relProj, mem_iInter]; rfl
  rw [this]
  exact .iInter fun i => measurableSet_le (measurable_relProj i) measurable_const

lemma measurableSet_cell (i : ι) : MeasurableSet (cell u c i) := by
  refine measurableSet_wulff.inter ?_
  have : {x | ∀ j, relProj u c j x ≤ relProj u c i x ∧
      (relProj u c j x = relProj u c i x → Fintype.equivFin ι i ≤ Fintype.equivFin ι j)} =
      ⋂ j, ({x | relProj u c j x ≤ relProj u c i x} ∩
        ({x | relProj u c j x = relProj u c i x}ᶜ ∪ {_x | Fintype.equivFin ι i ≤ Fintype.equivFin ι j})) := by
    ext x; simp only [mem_iInter, mem_inter_iff, mem_union, mem_compl_iff, mem_ofPred_eq, imp_iff_not_or]
  rw [this]
  exact .iInter fun j => (measurableSet_le (measurable_relProj j) (measurable_relProj i)).inter
    ((measurableSet_eq_fun (measurable_relProj j) (measurable_relProj i)).compl.union (.const _))

lemma pairwise_disjoint_cell : Pairwise (Function.onFun Disjoint (cell u c)) := fun i j hij => by
  refine disjoint_left.2 fun x hi hj => hij ?_
  have h1 := hi.2 j
  have h2 := hj.2 i
  have e := le_antisymm h1.1 h2.1
  exact (Fintype.equivFin ι).injective (le_antisymm (h1.2 e) (h2.2 e.symm))

lemma iUnion_cell [Nonempty ι] : ⋃ i, cell u c i = wulff u c := by
  refine subset_antisymm (iUnion_subset fun i => inter_subset_left) fun x hx => mem_iUnion.2 ?_
  obtain ⟨i, hi⟩ := Finite.exists_max fun j => relProj u c j x
  have hne : ({j | relProj u c j x = relProj u c i x} : Set ι).Nonempty := ⟨i, rfl⟩
  obtain ⟨k, hk, hk'⟩ := Set.exists_min_image _ (Fintype.equivFin ι) (Set.toFinite _) hne
  refine ⟨k, hx, fun j => ⟨by rw [show relProj u c k x = _ from hk]; exact hi j, fun h => hk' j ?_⟩⟩
  exact h.trans hk

lemma sum_volume_cell [Nonempty ι] (hP : IsBody (wulff u c)) :
    ∑ i, (volume (cell u c i)).toReal = (volume (wulff u c)).toReal := by
  rw [← iUnion_cell, measure_iUnion pairwise_disjoint_cell measurableSet_cell, tsum_fintype, ENNReal.toReal_sum]
  exact fun i _ => ((measure_mono inter_subset_left).trans_lt hP.volume_ne_top.lt_top).ne

/-- The part of a cell near the edge. -/
noncomputable def cellEnd (u : ι → Dir) (c : ι → ℝ) (i : ι) (s : ℝ) : Set Plane := cell u c i ∩ {x | s < relProj u c i x}

lemma measurableSet_cellEnd (i : ι) (s : ℝ) : MeasurableSet (cellEnd u c i s) :=
  (measurableSet_cell i).inter (measurableSet_lt measurable_const (measurable_relProj i))

lemma volume_cell_ne_top (hP : IsBody (wulff u c)) (i : ι) : volume (cell u c i) ≠ ∞ :=
  ((measure_mono inter_subset_left).trans_lt hP.volume_ne_top.lt_top).ne

lemma le_volume_cellEnd (hP : IsBody (wulff u c)) (i : ι) {s : ℝ} (hs : 0 ≤ s) :
    (1 - s ^ 2) * (volume (cell u c i)).toReal ≤ (volume (cellEnd u c i s)).toReal := by
  have h1 : cell u c i ⊆ cellEnd u c i s ∪ s • cell u c i := fun x hx => by
    by_cases h : s < relProj u c i x
    · exact .inl ⟨hx, h⟩
    · refine .inr ?_
      push Not at h
      rcases hs.eq_or_lt with rfl | h0
      · have h2 : ‖x‖ = 0 := by
          by_contra hne
          have hn : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
          have hall : ∀ j, relProj u c j x ≤ 0 := fun j => (hx.2 j).1.trans h
          obtain ⟨R, hR⟩ := hP.compact.isBounded.exists_norm_le
          have := hR (((|R| + 1) / ‖x‖) • x) (by
            rw [mem_wulff_iff_relProj]
            intro j
            rw [relProj_smul j (by positivity)]
            exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (hall j)).trans zero_le_one)
          rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hne] at this
          linarith [le_abs_self R]
        rw [norm_eq_zero.1 h2]
        refine ⟨0, ?_, by simp⟩
        rw [← norm_eq_zero.1 h2]; exact hx
      · rw [mem_smul_set_iff_inv_smul_mem₀ h0.ne']
        have hs' : 0 ≤ s⁻¹ := by positivity
        refine ⟨?_, fun j => ?_⟩
        · rw [mem_wulff_iff_relProj]
          intro j
          rw [relProj_smul j hs', inv_mul_le_iff₀ h0, mul_one]
          exact (hx.2 j).1.trans h
        · rw [relProj_smul j hs', relProj_smul i hs']
          exact ⟨mul_le_mul_of_nonneg_left (hx.2 j).1 hs', fun e => (hx.2 j).2 (mul_left_cancel₀ (inv_pos.2 h0).ne' e)⟩
  have f1 := volume_cell_ne_top hP i
  have f2 : volume (s • cell u c i) ≠ ∞ := by
    rw [Measure.addHaar_smul]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top f1
  have f3 : volume (cellEnd u c i s) ≠ ∞ := ((measure_mono inter_subset_left).trans_lt f1.lt_top).ne
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨f3, f2⟩) ((measure_mono h1).trans (measure_union_le _ _))
  rw [ENNReal.toReal_add f3 f2, toReal_volume_smul] at h2
  linarith

end InverseConstants
