module

public import InverseConstants.EdgeLower

@[expose] public section

/-!
# The sum of the derivatives of the weights of a polygon close to a disk
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace InverseConstants

lemma exists_smul_unitVec (x : Plane) : ∃ s b : ℝ, x = s • unitVec b := by
  obtain ⟨β, hβ⟩ := exists_proj_eq_norm x
  induction β using QuotientAddGroup.induction_on with
  | H b =>
    obtain ⟨s, τ, rfl⟩ := exists_linePt b x
    have h1 := norm_sq_linePt b s τ
    change proj (b : Dir) _ = _ at hβ
    rw [proj_coe_eq, inner_unitVec_linePt] at hβ
    refine ⟨s, b, ?_⟩
    have h2 : |s| = ‖linePt b s τ‖ := by rw [← hβ]; simp
    rw [← h2, sq_abs] at h1
    have h3 : τ = 0 := by nlinarith
    rw [h3, linePt, zero_smul, add_zero]

variable {ι : Type} [Fintype ι] {u : ι → Dir} {α : ι → ℝ} {c z v : ι → ℝ} {κ η q : ℝ}

/-- The average of the powers of the chords through a point of a slightly larger body. -/
lemma eventually_chord_avg (hq : 1 ≤ q) (hq3 : q ≤ 3) (hη : 0 < η) (hη2 : η ≤ 1 / 3) (hκ0 : 0 ≤ κ)
    (hκ : 1 - κ ^ 2 < η ^ 12) (hlow : Metric.closedBall 0 κ ⊆ wulff u c) (hup : wulff u c ⊆ Metric.closedBall 0 1) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ wulff u (fun k => c k + t * v k),
      ENNReal.ofReal ((1 - 2 * η ^ 10 - 2 * η) * circInt q 1) ≤
        ∫⁻ θ in Ioc 0 Real.pi, ENNReal.ofReal (chord (wulff u c) θ (inner ℝ (unitVec θ) x) ^ (q - 1)) := by
  obtain ⟨M, hM⟩ := (Set.finite_range v).bddAbove
  have hM : ∀ k, v k ≤ M := fun k => hM (mem_range_self k)
  have lim : Tendsto (fun t : ℝ => Real.exp (t * M) ^ 2) (𝓝[>] 0) (𝓝 1) := by
    have h : Continuous fun t : ℝ => Real.exp (t * M) ^ 2 := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [lim.eventually_lt_const (by linarith : (1 : ℝ) < κ ^ 2 + η ^ 12), self_mem_nhdsWithin] with t ht ht0 x hx
  have ht0 : 0 < t := ht0
  have hm : Real.exp (-(t * M)) • x ∈ wulff u c := fun k => by
    rw [proj_smul, abs_of_pos (Real.exp_pos _)]
    refine (mul_le_mul_of_nonneg_left (hx k) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith [hM k])
  have hn := mem_closedBall_zero_iff.1 (hup hm)
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one] at hn
  obtain ⟨s, b, rfl⟩ := exists_smul_unitVec x
  rw [norm_smul, norm_unitVec, mul_one, Real.norm_eq_abs] at hn
  have hs : s ^ 2 ≤ Real.exp (t * M) ^ 2 := by rw [← sq_abs s]; exact pow_le_pow_left₀ (abs_nonneg _) hn 2
  have he2 : η ^ 12 < η ^ 2 := pow_lt_pow_right_of_lt_one₀ hη (by linarith) (by norm_num)
  have ed : η ^ 12 / η ^ 2 = η ^ 10 := by field_simp
  have := le_lintegral_chord (K := wulff u c) (e := η ^ 12) (η := η) (r := κ) (R := 1) (ρ := s) (φ := b) hq hq3 hη hη2 (by positivity)
    he2 hκ0 (fun x hx => mem_closedBall_zero_iff.1 (hup hx)) hlow (by linarith)
    ((le_total 1 (s ^ 2)).imp id fun h => ⟨h, hκ.le⟩)
  rwa [ed] at this

variable [Nonempty ι]

omit [Fintype ι] [Nonempty ι] in
lemma measurable_edgeAngle (i : ι) : Measurable (edgeAngle α i c) := by unfold edgeAngle; fun_prop

/-- The lower bound for one edge. -/
theorem edge_growth (hP : IsPolygon u c) (hα : ∀ k, (α k : Dir) = u k) (hq : 1 ≤ q) (hq3 : q ≤ 3) (hη : 0 < η) (hη2 : η ≤ 1 / 3)
    (hκ2 : 1 / 2 ≤ κ) (hκ1 : κ ≤ 1) (hκ : 1 - κ ^ 2 < η ^ 12) (hlow : Metric.closedBall 0 κ ⊆ wulff u c)
    (hup : wulff u c ⊆ Metric.closedBall 0 1) {i jp jm : ι} (hjp : jp ≠ i) (hjm : jm ≠ i)
    (hp : ∀ k, k ≠ i → k ≠ jp → bnd (kap α i) (muu α i) i jp c < bnd (kap α i) (muu α i) i k c)
    (hm : ∀ k, k ≠ i → k ≠ jm →
      bnd (kap α i) (fun k => -muu α i k) i jm c < bnd (kap α i) (fun k => -muu α i k) i k c)
    {b : ι → Dir → ℝ} (hb : ∀ i, Continuous (b i)) (hb1 : ∀ i, b i (u i) = 1) (hb0 : ∀ i j, j ≠ i → b i (u j) = 0) {W' : ℝ}
    (hW : HasDerivAt (fun t : ℝ => rateSum q u b i fun k => c k + t * sqDiff z i k) W' 0) :
    ENNReal.ofReal (2 * q * Real.exp (c i)) *
      ((ENNReal.ofReal (2 * (q - 1) * (1 - η)) * ∫⁻ X in edgeSet α u c i, ∫⁻ θ in Ioc 0 Real.pi,
          nearKer q η (sqErr η (slopeR u z)) (interpC u z) (edgeAngle α i c X) θ) +
        ENNReal.ofReal ((1 - 2 * η ^ 10 - 2 * η) * circInt q 1) *
          ENNReal.ofReal (κ * (sqDiff z i jp / |muu α i jp| + sqDiff z i jm / |muu α i jm|))) ≤
      ENNReal.ofReal W' ∧ 0 ≤ W' := by
  have hu := hP.injective
  have C := config_of_polygon hP hu hα i
  have weak : ∀ {f : ι → ℝ} {j}, (∀ k, k ≠ i → k ≠ j → f j < f k) → ∀ k, k ≠ i → f j ≤ f k := fun {f j} h k hk => by
    by_cases e : k = j
    · rw [e]
    · exact (h k hk e).le
  have hE : ∀ X, pt α i c X ∈ wulff u c ↔ X ∈ Icc (-bnd (kap α i) (fun k => -muu α i k) i jm c) (bnd (kap α i) (muu α i) i jp c) :=
    fun X => pt_mem_iff hα (fun j hj => C.μ0 j hj) hjp hjm (weak (f := fun k => bnd (kap α i) (muu α i) i k c) hp)
      (weak (f := fun k => bnd (kap α i) (fun k => -muu α i k) i k c) hm)
  set β₁ := -bnd (kap α i) (fun k => -muu α i k) i jm c with hβ₁
  set β₂ := bnd (kap α i) (muu α i) i jp c with hβ₂
  set N : ℝ → ℝ → ℝ≥0∞ := nearKer q η (sqErr η (slopeR u z)) (interpC u z) with hN
  have mN : Measurable fun p : ℝ × ℝ => N p.1 p.2 := measurable_nearKer
  set A := ENNReal.ofReal (2 * (q - 1) * (1 - η)) with hA
  have hG : ∀ᵐ p ∂(volume.restrict (Ioo β₁ β₂ ×ˢ Ioc 0 Real.pi)), A * N (edgeAngle α i c p.1) p.2 = 0 ∨
      ∃ g, 0 ≤ g ∧ 0 < chord (wulff u c) p.2 (inner ℝ (unitVec p.2) (pt α i c p.1)) ∧
        (∀ k, |inner ℝ (unitVec (α k)) (farEnd α i (wulff u c) (pt α i c p.1) p.2)| = Real.exp (c k) →
          g ≤ Real.exp (c k) * sqDiff z i k / |Real.sin (α k - p.2)|) ∧
        A * N (edgeAngle α i c p.1) p.2 ≤
          ENNReal.ofReal ((q - 1) * chord (wulff u c) p.2 (inner ℝ (unitVec p.2) (pt α i c p.1)) ^ (q - 1 - 1) * g) := by
    have gen : ∀ᵐ p : ℝ × ℝ, ∀ k, Real.sin (α k - p.2) ≠ 0 := by
      have h : ∀ᵐ θ : ℝ, ∀ k, Real.sin (α k - θ) ≠ 0 := ae_all_iff.2 fun k => ae_sin_ne (α k)
      exact Measure.quasiMeasurePreserving_snd.ae h
    filter_upwards [ae_restrict_of_ae gen, ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioc)] with p h1 h2
    by_cases hS : p.2 ∈ (nearDir η (edgeAngle α i c p.1))ᶜ
    · right
      have hS' : η ≤ |Real.sin (p.2 - edgeAngle α i c p.1)| := not_lt.1 hS
      obtain ⟨g, g0, gl, g1, g2⟩ := far_growth (z := z) hu hα hq hq3 hη hη2 hκ2 hκ1 hκ.le hlow hup
        ((hE _).2 (Ioo_subset_Icc_self h2.1)) h1 hS'
      refine ⟨g, g0, gl, g1, ?_⟩
      have : 0 ≤ 2 * (q - 1) * (1 - η) := mul_nonneg (by linarith) (by linarith)
      rw [hN, nearKer, indicator_of_mem hS, hA, ← ENNReal.ofReal_mul this]
      exact ENNReal.ofReal_le_ofReal g2
    · left; rw [hN, nearKer, indicator_of_notMem hS, mul_zero]
  have key := weight_growth (v := sqDiff z i) (b := b i) hP hα hjp hjm hp hm (hb i) (hb1 i) (hb0 i) hq (fun k => sq_nonneg _)
    (by simp [sqDiff]) hW (eventually_chord_avg hq hq3 hη hη2 (by linarith) hκ hlow hup) hG
  refine ⟨le_trans ?_ key.1, key.2⟩
  gcongr ?_ * (?_ + ?_ * ?_)
  · rfl
  · refine le_of_eq ?_
    have m1 : Measurable fun p : ℝ × ℝ => A * N (edgeAngle α i c p.1) p.2 :=
      (mN.comp (((measurable_edgeAngle i).comp measurable_fst).prodMk measurable_snd)).const_mul A
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ m1.aemeasurable,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have es : edgeSet α u c i = Icc β₁ β₂ := Set.ext hE
    rw [es, setLIntegral_congr Ioo_ae_eq_Icc.symm]
    exact lintegral_congr fun X => (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
  · rfl
  · refine ENNReal.ofReal_le_ofReal ?_
    have h1 := le_exp_of_ball hα (by linarith) hlow jp
    have h2 := le_exp_of_ball hα (by linarith) hlow jm
    have h3 : 0 ≤ sqDiff z i jp := sq_nonneg _
    have h4 : 0 ≤ sqDiff z i jm := sq_nonneg _
    rw [mul_add, mul_div_assoc', mul_div_assoc']
    gcongr

end InverseConstants
