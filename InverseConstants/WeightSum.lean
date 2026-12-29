module

public import InverseConstants.EdgeLowerSum

@[expose] public section

/-!
# Sums over the edges of a polygon close to a disk
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace InverseConstants

variable {ι : Type} [Fintype ι] [Nonempty ι] {u : ι → Dir} {α : ι → ℝ} {c z : ι → ℝ} {κ η q : ℝ}

lemma measurable_lintegral_nearKer {μ : ℝ} {Z : C(Dir, ℝ)} :
    Measurable fun φ => ∫⁻ θ in Ioc 0 Real.pi, nearKer q η μ Z φ θ :=
  Measurable.lintegral_prod_right' (f := fun p : ℝ × ℝ => nearKer q η μ Z p.1 p.2) measurable_nearKer

/-- The lower bound for the sum of the derivatives of the weights. -/
theorem le_sum_growth (hP : IsPolygon u c) (hα : ∀ k, (α k : Dir) = u k) (hq : 1 ≤ q) (hq3 : q ≤ 3) (hη : 0 < η) (hη2 : η ≤ 1 / 3)
    (hκ2 : 1 / 2 ≤ κ) (hκ1 : κ ≤ 1) (hκ : 1 - κ ^ 2 < η ^ 12) (hlow : Metric.closedBall 0 κ ⊆ wulff u c)
    (hup : wulff u c ⊆ Metric.closedBall 0 1)
    {b : ι → Dir → ℝ} (hb : ∀ i, Continuous (b i)) (hb1 : ∀ i, b i (u i) = 1) (hb0 : ∀ i j, j ≠ i → b i (u j) = 0) {W' : ι → ℝ}
    (hW : ∀ i, HasDerivAt (fun t : ℝ => rateSum q u b i fun k => c k + t * sqDiff z i k) (W' i) 0) :
    2 * q * κ ^ 2 * (2 * (q - 1) * (1 - η) * (Real.pi *
        ((∫ t in (0 : ℝ)..(2 * Real.pi), circDist t ^ (q - 3) * diffSq (interpC u z) t) / 2 -
          Real.pi * η * energy (slopeR u z) - Real.pi * (sqErr η (slopeR u z) / (4 * η ^ 2)))) +
      (1 - 2 * η ^ 10 - 2 * η) * circInt q 1 * (2 * (Real.pi * energy (slopeR u z)))) ≤ ∑ i, W' i := by
  have hu := hP.injective
  have hκ0 : 0 < κ := by linarith
  have C := fun i => config_of_polygon hP hu hα i
  choose jp hjp hp using fun i => (C i).exists_first
  choose jm hjm hm using fun i => (C i).neg.exists_first
  have key := fun i => edge_growth (z := z) hP hα hq hq3 hη hη2 hκ2 hκ1 hκ hlow hup (hjp i) (hjm i) (hp i) (hm i) hb hb1 hb0 (hW i)
  have hen := two_energy_le (z := z) hP hα hjp hjm hp hm
  have pol := (sum_edges_polar hκ0 hα hu hlow hup (measurable_lintegral_nearKer (q := q) (η := η)
    (μ := sqErr η (slopeR u z)) (Z := interpC u z)) fun φ => by simp only [nearKer_add_pi_left]).1
  have ker := (hasRate_interp (u := u) (z := z)).le_lintegral_nearKer hq hq3 hη (by linarith) (sqErr_nonneg hη.le (slopeR u z))
  set H : ℝ → ℝ≥0∞ := fun φ => ∫⁻ θ in Ioc 0 Real.pi, nearKer q η (sqErr η (slopeR u z)) (interpC u z) φ θ with hH
  set J := Real.pi * ((∫ t in (0 : ℝ)..(2 * Real.pi), circDist t ^ (q - 3) * diffSq (interpC u z) t) / 2 -
          Real.pi * η * energy (slopeR u z) - Real.pi * (sqErr η (slopeR u z) / (4 * η ^ 2))) with hJ
  set m := (1 - 2 * η ^ 10 - 2 * η) * circInt q 1 with hm'
  set T : ι → ℝ := fun i => sqDiff z i (jp i) / |muu α i (jp i)| + sqDiff z i (jm i) / |muu α i (jm i)| with hT
  have hT0 : ∀ i, 0 ≤ T i := fun i =>
    add_nonneg (div_nonneg (sq_nonneg _) (abs_nonneg _)) (div_nonneg (sq_nonneg _) (abs_nonneg _))
  have hI := two_le_circInt hq
  have hm0 : 0 ≤ m := by
    have h10 : η ^ 10 ≤ 1 / 9 := by
      have h8 : η ^ 8 ≤ 1 := pow_le_one₀ hη.le (by linarith)
      have : η ^ 10 = η ^ 8 * (η * η) := by ring
      nlinarith [mul_pos hη hη]
    refine mul_nonneg (by linarith) (by linarith)
  have hA0 : 0 ≤ 2 * (q - 1) * (1 - η) := mul_nonneg (by linarith) (by linarith)
  have hen0 := energy_nonneg (slopeR u z)
  have hp0 := Real.pi_pos
  have hq0 : 0 ≤ 2 * q := by linarith
  -- the sum of the contributions
  have s1 : ENNReal.ofReal (κ ^ 2) * ENNReal.ofReal J ≤
      ∑ i, ENNReal.ofReal (Real.exp (c i)) * ∫⁻ X in edgeSet α u c i, H (edgeAngle α i c X) :=
    (mul_le_mul_right ker _).trans pol
  have s2 : ENNReal.ofReal (κ ^ 2 * (2 * (Real.pi * energy (slopeR u z)))) ≤
      ∑ i, ENNReal.ofReal (Real.exp (c i)) * ENNReal.ofReal (κ * T i) := by
    rw [Finset.sum_congr rfl fun i _ => (ENNReal.ofReal_mul (Real.exp_pos (c i)).le).symm,
      ← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (Real.exp_pos _).le (mul_nonneg hκ0.le (hT0 i))]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hen (sq_nonneg κ)).trans ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [sq, mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_exp_of_ball hα hκ0.le hlow i) (mul_nonneg hκ0.le (hT0 i))
  have s3 : ENNReal.ofReal (2 * q * κ ^ 2 * (2 * (q - 1) * (1 - η) * J + m * (2 * (Real.pi * energy (slopeR u z))))) ≤
      ∑ i, ENNReal.ofReal (2 * q * Real.exp (c i)) * (ENNReal.ofReal (2 * (q - 1) * (1 - η)) *
        (∫⁻ X in edgeSet α u c i, H (edgeAngle α i c X)) + ENNReal.ofReal m * ENNReal.ofReal (κ * T i)) := by
    have e1 : ∀ i, ENNReal.ofReal (2 * q * Real.exp (c i)) * (ENNReal.ofReal (2 * (q - 1) * (1 - η)) *
        (∫⁻ X in edgeSet α u c i, H (edgeAngle α i c X)) + ENNReal.ofReal m * ENNReal.ofReal (κ * T i)) =
        ENNReal.ofReal (2 * q) * (ENNReal.ofReal (2 * (q - 1) * (1 - η)) * (ENNReal.ofReal (Real.exp (c i)) *
          ∫⁻ X in edgeSet α u c i, H (edgeAngle α i c X)) + ENNReal.ofReal m * (ENNReal.ofReal (Real.exp (c i)) *
            ENNReal.ofReal (κ * T i))) := fun i => by
      rw [ENNReal.ofReal_mul hq0]; ring
    rw [Finset.sum_congr rfl fun i _ => e1 i, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    refine le_trans ?_ (mul_le_mul_right (add_le_add (mul_le_mul_right s1 _) (mul_le_mul_right s2 _)) _)
    rw [← ENNReal.ofReal_mul (sq_nonneg κ), ← ENNReal.ofReal_mul hA0, ← ENNReal.ofReal_mul hm0, mul_assoc, ENNReal.ofReal_mul hq0]
    refine mul_le_mul_right (le_trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) ENNReal.ofReal_add_le) _
    ring
  have s4 := s3.trans (Finset.sum_le_sum fun i _ => (key i).1)
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => (key i).2] at s4
  exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun i _ => (key i).2)).1 s4

/-- The weights of the edges against a function of the direction. -/
theorem sum_weight_le (hP : IsPolygon u c) (hα : ∀ k, (α k : Dir) = u k) (hq : 1 ≤ q) (hq3 : q ≤ 3) (hη : 0 < η) (hη2 : η ≤ 1 / 3)
    (hκ2 : 1 / 2 ≤ κ) (hκ : 1 - κ ^ 2 < η ^ 12) (hlow : Metric.closedBall 0 κ ⊆ wulff u c)
    (hup : wulff u c ⊆ Metric.closedBall 0 1)
    {b : ι → Dir → ℝ} (hb : ∀ i, Continuous (b i)) (hb1 : ∀ i, b i (u i) = 1) (hb0 : ∀ i j, j ≠ i → b i (u j) = 0)
    {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) {F : ℝ → ℝ} (hF : Continuous F) (hper : Function.Periodic F Real.pi)
    (hfF : ∀ i φ, |Real.sin (α i - φ)| ≤ 4 * η ^ 6 → f i ≤ F φ) (hF0 : ∀ φ, 0 ≤ F φ) :
    ∑ i, rateSum q u b i c * f i ≤ 2 * q * ((1 + 3 * η ^ 10 + 2 * η) * circInt q 1) * ∫ φ in Ioc 0 Real.pi, F φ := by
  have hu := hP.injective
  have hκ0 : 0 < κ := by linarith
  have hI := two_le_circInt hq
  have hq0 : 0 ≤ 2 * q := by linarith
  set U := (1 + 3 * η ^ 10 + 2 * η) * circInt q 1 with hU
  have hU0 : 0 ≤ U := by positivity
  have he2 : η ^ 12 < η ^ 2 := pow_lt_pow_right_of_lt_one₀ hη (by linarith) (by norm_num)
  have ed : η ^ 12 / η ^ 2 = η ^ 10 := by field_simp
  have one : ∀ i, 0 ≤ rateSum q u b i c ∧ ENNReal.ofReal (rateSum q u b i c * f i) ≤
      ENNReal.ofReal (2 * q) * (ENNReal.ofReal U * (ENNReal.ofReal (Real.exp (c i)) *
        ∫⁻ X in edgeSet α u c i, ENNReal.ofReal (F (edgeAngle α i c X)))) := fun i => by
    have C := config_of_polygon hP hu hα i
    obtain ⟨jp, hjp, hp⟩ := C.exists_first
    obtain ⟨jm, hjm, hm⟩ := C.neg.exists_first
    obtain ⟨τ, hτ⟩ := C.exists_between
    have weak : ∀ {f : ι → ℝ} {j}, (∀ k, k ≠ i → k ≠ j → f j < f k) → ∀ k, k ≠ i → f j ≤ f k := fun {f j} h k hk => by
      by_cases e : k = j
      · rw [e]
      · exact (h k hk e).le
    have hE : ∀ X, pt α i c X ∈ wulff u c ↔ X ∈ Icc (-bnd (kap α i) (fun k => -muu α i k) i jm c) (bnd (kap α i) (muu α i) i jp c) :=
      fun X => pt_mem_iff hα (fun j hj => C.μ0 j hj) hjp hjm (weak (f := fun k => bnd (kap α i) (muu α i) i k c) hp)
        (weak (f := fun k => bnd (kap α i) (fun k => -muu α i k) i k c) hm)
    have lt0 : -bnd (kap α i) (fun k => -muu α i k) i jm c < bnd (kap α i) (muu α i) i jp c := by
      have h1 := (hτ jp hjp).1; have h2 := (hτ jm hjm).2; linarith
    set β₁ := -bnd (kap α i) (fun k => -muu α i k) i jm c
    set β₂ := bnd (kap α i) (muu α i) i jp c
    have w0 := weight_edge_nonneg hP hα lt0 hE (hb i) (hb1 i) (hb0 i) hq
    have w1 := ofReal_weight_edge hP hα lt0 hE (hb i) (hb1 i) (hb0 i) hq
    refine ⟨w0, ?_⟩
    have hB := hP.isBody
    have m1 : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (chord (wulff u c) p.2 (inner ℝ (unitVec p.2) (pt α i c p.1)) ^ (q - 1)) :=
      (measurable_chord_pt hB i c _).ennreal_ofReal
    have es : edgeSet α u c i = Icc β₁ β₂ := Set.ext hE
    rw [rateSum, ENNReal.ofReal_mul w0, w1, Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ m1.aemeasurable, es, setLIntegral_congr Ioo_ae_eq_Icc.symm, ENNReal.ofReal_mul hq0, mul_assoc, mul_assoc,
      mul_left_comm (ENNReal.ofReal U)]
    refine mul_le_mul_right (mul_le_mul_right ?_ _) _
    rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ fun X hX => ?_)
    have hX' := (hE X).2 (Ioo_subset_Icc_self hX)
    obtain ⟨ρ, hρ, hpt⟩ := pt_eq_smul (α := α) (c := c) i X
    have hi : inner ℝ (unitVec (α i)) (pt α i c X) = Real.exp (c i) := by simp [inner_pt, kap, muu]
    rw [hpt] at hX' hi
    obtain ⟨r1, r2, r3⟩ := edge_point hα hκ2 hκ.le hlow hup hρ hX' hi
    have a1 := lintegral_chord_le (K := wulff u c) (e := η ^ 12) (η := η) (r := κ) (ρ := ρ) (φ := edgeAngle α i c X) hq hq3 hη hη2
      (by positivity) he2 hκ0.le hup hlow hκ.le (by nlinarith) (by nlinarith)
    rw [ed, ← hpt] at a1
    exact mul_le_mul' a1 (ENNReal.ofReal_le_ofReal (hfF i _ (r3.trans (normal_bound hη hη2).1)))
  have pol := (sum_edges_polar hκ0 hα hu hlow hup hF.measurable.ennreal_ofReal fun φ => by simp only [hper φ]).2
  have iF : IntegrableOn F (Ioc 0 Real.pi) := (hF.continuousOn.integrableOn_Icc (a := 0) (b := Real.pi)).mono_set Ioc_subset_Icc_self
  have iF0 : 0 ≤ ∫ φ in Ioc 0 Real.pi, F φ := integral_nonneg hF0
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (one i).1 (hf i)]
  refine (Finset.sum_le_sum fun i _ => (one i).2).trans ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, mul_assoc, ENNReal.ofReal_mul hq0, ENNReal.ofReal_mul hU0,
    ofReal_integral_eq_lintegral_ofReal iF (ae_of_all _ hF0)]
  exact mul_le_mul_right (mul_le_mul_right pol _) _

end InverseConstants
