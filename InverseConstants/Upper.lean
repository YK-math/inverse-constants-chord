module

public import InverseConstants.Round

@[expose] public section

/-!
# From two bodies back to polygons

For a polygon the minimal velocity concentrates the derivative of the first variation at two normals. The pairs formed by
the polygon and its small deformations then realize the second variation in the total variation quotient and in the
midpoint quotient.
-/

open Set Filter Topology MeasureTheory Matrix
open scoped Pointwise

namespace InverseConstants

variable {Φ : Set Plane → ℝ} {η : Set Plane → Measure Dir} {κ κ' : ℝ} {ι : Type} [Fintype ι] {u : ι → Dir} {c : ι → ℝ}

lemma le_halfOsc_dir {w : Dir → ℝ} (hw : Continuous w) (i j : Dir) : (w i - w j) / 2 ≤ halfOsc w := by
  obtain ⟨a, b, ha, hb, e⟩ := exists_extreme hw
  rw [e]; linarith [ha i, hb j]

/-- Small deformations of a polygon stay in the class. -/
lemma eventually_round (hP : IsPolygon u c) (hκ : 0 ≤ κ) (hr : StrictRound κ (wulff u c)) (z : ι → ℝ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), IsPolygon u (fun i => c i + t * z i) ∧ Round κ (wulff u fun i => c i + t * z i) := by
  obtain ⟨κ', h1, h2⟩ := hr.exists_lt hP.isBody
  obtain ⟨Z, hZ⟩ := (Set.finite_range fun i => |z i|).bddAbove
  have hc : Continuous fun t : ℝ => κ * Real.exp (t * Z) * Real.exp (t * Z) := by fun_prop
  have e1 := ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))).eventually
    (eventually_lt_nhds (b := κ') (by simpa using h1))
  have e2 := (eventually_line hP.eventually z).filter_mono (nhdsWithin_le_nhds (s := Ioi 0))
  filter_upwards [e1, e2, self_mem_nhdsWithin] with t e1 e2 ht
  have ht : 0 < t := ht
  refine ⟨e2, fun θ φ => ?_⟩
  have hz : ∀ i, |t * z i| ≤ t * Z := fun i => by
    rw [abs_mul, abs_of_pos ht]; exact mul_le_mul_of_nonneg_left (hZ (mem_range_self i)) ht.le
  have s1 := supp_le_of_subset e2.isBody hP.isBody (s := t * Z)
    (by rw [smul_wulff]; exact wulff_mono fun i => by linarith [(abs_le.1 (hz i)).2]) θ
  have s2 := supp_le_of_subset hP.isBody e2.isBody (s := t * Z)
    (by rw [smul_wulff]; exact wulff_mono fun i => by linarith [(abs_le.1 (hz i)).1]) φ
  have p := Real.exp_pos (t * Z)
  have pθ := hP.isBody.supp_pos θ
  refine le_of_mul_le_mul_left ?_ p
  calc Real.exp (t * Z) * (κ * supp (wulff u fun i => c i + t * z i) θ)
      ≤ Real.exp (t * Z) * (κ * (Real.exp (t * Z) * supp (wulff u c) θ)) := by gcongr
    _ = κ * Real.exp (t * Z) * Real.exp (t * Z) * supp (wulff u c) θ := by ring
    _ ≤ κ' * supp (wulff u c) θ := by gcongr
    _ ≤ supp (wulff u c) φ := h2 θ φ
    _ ≤ _ := s2

/-- The deformation with velocity `z` has half oscillation at least `t`. -/
lemma le_halfOsc_deform (hP : IsPolygon u c) {z : ι → ℝ} {t : ℝ} (hP' : IsPolygon u fun i => c i + t * z i)
    {i j : ι} (hij : z i - z j = 2) :
    t ≤ halfOsc fun θ => logSupp (wulff u fun i => c i + t * z i) θ - logSupp (wulff u c) θ := by
  have h := le_halfOsc_dir (hP'.isBody.continuous_logSupp.sub hP.isBody.continuous_logSupp) (u i) (u j)
  simp only [Pi.sub_apply, hP.logSupp_eq, hP'.logSupp_eq] at h
  refine le_trans (le_of_eq ?_) h
  linear_combination (-t / 2) * hij

variable [∀ K, IsFiniteMeasure (η K)]

/-- Both quotients of small deformations are eventually below any number larger than the second variation. -/
theorem LogFunctional.exists_pair (H : LogFunctional Φ η) (hκ : 0 ≤ κ) (hP : IsPolygon u c)
    (hr : StrictRound κ (wulff u c)) {z₀ : ι → ℝ} (hz₀ : halfOsc z₀ = 1) {r : ℝ} (hr' : curv Φ u c z₀ < r) :
    ∃ L, IsBody L ∧ Round κ L ∧ 0 < halfOsc (fun θ => logSupp L θ - logSupp (wulff u c) θ) ∧
      tvDist (η (wulff u c)) (η L) / halfOsc (fun θ => logSupp L θ - logSupp (wulff u c) θ) < r ∧
      8 * (Φ (wulff id (interp (logSupp (wulff u c)) (logSupp L) (1 / 2))) - (Φ (wulff u c) + Φ L) / 2) /
        halfOsc (fun θ => logSupp L θ - logSupp (wulff u c) θ) ^ 2 < r := by
  classical
  have : Nontrivial ι := by
    by_contra hn
    rw [not_nontrivial_iff_subsingleton] at hn
    cases isEmpty_or_nonempty ι
    · simp [halfOsc] at hz₀
    · obtain ⟨i, j, -, -, e⟩ := exists_halfOsc_eq z₀
      rw [Subsingleton.elim i j] at e
      simp [hz₀] at e
  obtain ⟨z, hz, hmin⟩ := exists_minimizer (H.hess_symm hP) (H.hess_one hP)
  obtain ⟨i, j, -, hij, -, hsum⟩ := twoNormals (H.hess_posSemidef hP) hz hmin
  rw [← H.curv_eq hP] at hsum
  have hlt : curv Φ u c z < r := lt_of_le_of_lt (by rw [H.curv_eq hP, H.curv_eq hP]; exact hmin z₀ hz₀) hr'
  -- the quotient of the total variation
  have t1 : Tendsto (fun t : ℝ => ∑ k, |t⁻¹ * (weight Φ u (fun k => c k + t * z k) k - weight Φ u c k)|) (𝓝[>] 0)
      (𝓝 (curv Φ u c z)) := by
    rw [← hsum]
    refine tendsto_finsetSum _ fun k _ => ?_
    have h := (H.hasDerivAt_weight hP z k).tendsto_slope_zero_right
    have := h.abs
    simpa [abs_neg] using this
  have t2 := (H.tendsto_curv hP z).mono_left (nhdsWithin_mono (0 : ℝ) fun x (hx : x ∈ Ioi 0) => ne_of_gt hx)
  have h2 : Tendsto (fun t : ℝ => t / 2) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous fun t : ℝ => t / 2 := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨t, ⟨⟨⟨⟨hP', rP'⟩, e1⟩, e2⟩, hPh⟩, ht⟩ := (((((eventually_round hP hκ hr z).and
    (t1.eventually (eventually_lt_nhds hlt))).and (t2.eventually (eventually_lt_nhds hlt))).and
    (h2.eventually (eventually_line hP.eventually z))).and self_mem_nhdsWithin).exists
  have ht : 0 < t := ht
  have hδ := le_halfOsc_deform hP hP' hij
  set δ := halfOsc fun θ => logSupp (wulff u fun i => c i + t * z i) θ - logSupp (wulff u c) θ with hδdef
  have hδ0 : 0 < δ := ht.trans_le hδ
  refine ⟨wulff u fun i => c i + t * z i, hP'.isBody, rP', hδ0, ?_, ?_⟩
  · refine lt_of_le_of_lt ?_ e1
    have b := tvDist_sum_dirac_le (H.weight_nonneg hP) (H.weight_nonneg hP') (H.measure_eq hP) (H.measure_eq hP')
    calc tvDist (η (wulff u c)) (η (wulff u fun i => c i + t * z i)) / δ
        ≤ tvDist (η (wulff u c)) (η (wulff u fun i => c i + t * z i)) / t :=
          div_le_div_of_nonneg_left (tvDist_nonneg _ _) ht hδ
      _ ≤ (∑ k, |weight Φ u c k - weight Φ u (fun k => c k + t * z k) k|) / t := by gcongr
      _ = _ := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [abs_mul, abs_of_pos (inv_pos.2 ht), abs_sub_comm, div_eq_inv_mul]
  · refine lt_of_le_of_lt ?_ e2
    have hc := H.concave hP.isBody hP'.isBody (t := 1 / 2) (by norm_num) (by norm_num)
    have hs := wulff_interp_subset hP.isBody hP'.isBody (t := 1 / 2) (by norm_num) (by norm_num)
    have hm := H.mono (isBody_wulff_id (continuous_interp hP.isBody.continuous_logSupp
      hP'.isBody.continuous_logSupp _)) hPh.isBody (hs.trans (wulff_mono fun i => le_of_eq (by ring)))
    set J := Φ (wulff id (interp (logSupp (wulff u c)) (logSupp (wulff u fun i => c i + t * z i)) (1 / 2))) -
      (Φ (wulff u c) + Φ (wulff u fun i => c i + t * z i)) / 2 with hJ
    have hJ0 : 0 ≤ J := by rw [hJ]; linarith
    calc 8 * J / δ ^ 2 ≤ 8 * J / t ^ 2 := by gcongr
      _ ≤ _ := by
        have : J ≤ Φ (wulff u fun i => c i + t / 2 * z i) - (Φ (wulff u c) + Φ (wulff u fun i => c i + t * z i)) / 2 := by
          rw [hJ]; linarith
        gcongr

end InverseConstants
