module

public import InverseConstants.Lower
public import InverseConstants.Defs
public import InverseConstants.Upper

@[expose] public section

/-!
# The three infima

For a functional with the properties collected in `LogFunctional` the best constant in the total variation inverse estimate,
the best constant in the midpoint estimate and the smallest second variation on polygons agree.
-/

open Set MeasureTheory

namespace InverseConstants

/-- The quotients `‖η_K - η_L‖_TV / δ`. -/
def tvValues (η : Set Plane → Measure Dir) [∀ K, IsFiniteMeasure (η K)] (κ : ℝ) : Set ℝ :=
  {r | ∃ K L, Admissible κ K L ∧ r = tvDist (η K) (η L) / logDist K L}

variable {Φ : Set Plane → ℝ} {η : Set Plane → Measure Dir} {κ : ℝ}

lemma nonempty_polygonValues (hκ : 0 ≤ κ) (hκ1 : κ < 1) : (polygonValues Φ κ).Nonempty := by
  classical
  obtain ⟨S, hP, hr⟩ := exists_polygon hκ hκ1
  -- a bounded polygon has two different normals
  have hnt : Nontrivial S := by
    by_contra hn
    rw [not_nontrivial_iff_subsingleton] at hn
    have hex : ∃ x : Plane, x ≠ 0 ∧ ∀ i : S, proj (i : Dir) x = 0 := by
      cases isEmpty_or_nonempty S with
      | inl h => exact ⟨unitVec 0, fun h => by simpa [h] using norm_unitVec 0, fun i => h.elim i⟩
      | inr h =>
        obtain ⟨i⟩ := h
        obtain ⟨t, ht⟩ : ∃ t : ℝ, (t : Dir) = i := QuotientAddGroup.mk_surjective _
        refine ⟨unitVec (t + Real.pi / 2), fun h => by simpa [h] using norm_unitVec (t + Real.pi / 2), fun k => ?_⟩
        rw [Subsingleton.elim k i, ← ht, proj_coe]
        simp [unitVec, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, mul_comm]
    obtain ⟨x, hx, hx0⟩ := hex
    obtain ⟨R, hR⟩ := hP.bounded.exists_norm_le
    have h := hR (((|R| + 1) / ‖x‖) • x) fun i => by rw [proj_smul, hx0, mul_zero]; exact (Real.exp_pos _).le
    have hn := norm_pos_iff.2 hx
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hn.ne'] at h
    linarith [le_abs_self R]
  obtain ⟨i, j, hij⟩ := exists_pair_ne S
  refine ⟨_, S, inferInstance, fun i => (i : Dir), fun _ => 0, fun k => if k = i then 2 else 0, hP, hr, ?_, rfl⟩
  rw [halfOsc_eq_of (i := i) (j := j)]
  · simp [hij.symm]
  · intro k; split_ifs <;> simp_all
  · intro k; split_ifs <;> simp_all

lemma polygonBound_sInf (H : LogFunctional Φ η) (κ : ℝ) : PolygonBound Φ κ (sInf (polygonValues Φ κ)) := by
  intro ι _ u c hP hr z hz
  refine csInf_le ⟨0, ?_⟩ ⟨ι, inferInstance, u, c, z, hP, hr, hz, rfl⟩
  rintro _ ⟨ι, _, u, c, z, hP, -, -, rfl⟩
  exact H.curv_nonneg hP z

variable [∀ K, IsFiniteMeasure (η K)]

omit [∀ K, IsFiniteMeasure (η K)] in
/-- The pairing of the logarithmic velocity with the difference of the observations is at least the best constant times
the square of the half oscillation. -/
theorem pairing_ge (H : LogFunctional Φ η) (hκ : 0 ≤ κ) (hκ1 : κ < 1) {K L : Set Plane} (hK : IsBody K) (hL : IsBody L)
    (rK : Round κ K) (rL : Round κ L) :
    sInf (polygonValues Φ κ) * logDist K L ^ 2 ≤
      ∫ θ, (logSupp L θ - logSupp K θ) ∂η K - ∫ θ, (logSupp L θ - logSupp K θ) ∂η L :=
  H.le_pairing hκ hκ1 (polygonBound_sInf H κ) hK hL rK rL

/-- The three best constants agree. -/
theorem tripleInfimum (H : LogFunctional Φ η) (hκ : 0 ≤ κ) (hκ1 : κ < 1) :
    sInf (tvValues η κ) = sInf (polygonValues Φ κ) ∧ sInf (deficitValues Φ κ) = sInf (polygonValues Φ κ) := by
  have hb : PolygonBound Φ κ (sInf (polygonValues Φ κ)) := polygonBound_sInf H κ
  have ne := nonempty_polygonValues (Φ := Φ) hκ hκ1
  have low1 : ∀ r ∈ tvValues η κ, sInf (polygonValues Φ κ) ≤ r := by
    rintro _ ⟨K, L, ⟨hK, hL, rK, rL, hδ⟩, rfl⟩
    have h1 := H.le_pairing hκ hκ1 hb hK hL rK rL
    have h2 := H.pairing_le hK hL
    rw [le_div_iff₀ hδ]
    refine le_of_mul_le_mul_left ?_ hδ
    have h3 : sInf (polygonValues Φ κ) * logDist K L ^ 2 ≤ logDist K L * tvDist (η K) (η L) := h1.trans h2
    linarith [sq (logDist K L), mul_comm (logDist K L) (sInf (polygonValues Φ κ) * logDist K L),
      mul_assoc (sInf (polygonValues Φ κ)) (logDist K L) (logDist K L), congrArg (sInf (polygonValues Φ κ) * ·) (sq (logDist K L))]
  have low2 : ∀ r ∈ deficitValues Φ κ, sInf (polygonValues Φ κ) ≤ r := by
    rintro _ ⟨K, L, ⟨hK, hL, rK, rL, hδ⟩, rfl⟩
    rw [le_div_iff₀ (by positivity)]
    exact H.le_midpoint hκ hκ1 hb hK hL rK rL
  have up : ∀ r, sInf (polygonValues Φ κ) < r → (∃ x ∈ tvValues η κ, x < r) ∧ ∃ x ∈ deficitValues Φ κ, x < r := by
    intro r hr
    obtain ⟨_, ⟨ι, _, u, c, z, hP, hrd, hz, rfl⟩, h⟩ := exists_lt_of_csInf_lt ne hr
    obtain ⟨L, hL, rL, hδ, h1, h2⟩ := H.exists_pair hκ hP hrd hz h
    have ad : Admissible κ (wulff u c) L := ⟨hP.isBody, hL, fun θ φ => (hrd θ φ).le, rL, hδ⟩
    exact ⟨⟨_, ⟨_, _, ad, rfl⟩, h1⟩, _, ⟨_, _, ad, rfl⟩, h2⟩
  obtain ⟨⟨x1, hx1, -⟩, x2, hx2, -⟩ := up _ (lt_add_one _)
  refine ⟨le_antisymm (le_of_forall_gt fun r hr => ?_) (le_csInf ⟨x1, hx1⟩ low1),
    le_antisymm (le_of_forall_gt fun r hr => ?_) (le_csInf ⟨x2, hx2⟩ low2)⟩
  · obtain ⟨x, hx, h⟩ := (up r hr).1
    exact (csInf_le ⟨_, low1⟩ hx).trans_lt h
  · obtain ⟨x, hx, h⟩ := (up r hr).2
    exact (csInf_le ⟨_, low2⟩ hx).trans_lt h

end InverseConstants
