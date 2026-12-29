module

public import InverseConstants.ChordGrowth

@[expose] public section

/-!
# The derivative of the weight of an edge
-/

open Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal

namespace InverseConstants

lemma lintegral_Ioo_affine (F : ℝ → ℝ≥0∞) {a b : ℝ} (h : a < b) :
    ∫⁻ X in Ioo a b, F X = ENNReal.ofReal (b - a) * ∫⁻ σ in Ioo (0 : ℝ) 1, F (a + σ * (b - a)) := by
  have hl : 0 < b - a := sub_pos.2 h
  have im : (fun σ => a + σ * (b - a)) '' Ioo (0 : ℝ) 1 = Ioo a b := by
    have := image_affine_Ioo (a := b - a) (b := a) hl 0 1
    rw [show (fun σ => a + σ * (b - a)) = fun x => (b - a) * x + a by funext σ; ring, this]; simp
  have key := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioo (0 : ℝ) 1) measurableSet_Ioo
    (f := fun σ => a + σ * (b - a)) (f' := fun _ => b - a)
    (fun σ _ => by simpa using (((hasDerivAt_id' σ).mul_const (b - a)).const_add a).hasDerivWithinAt)
    (fun x _ y _ e => mul_right_cancel₀ hl.ne' (add_left_cancel e)) F
  rw [im] at key
  rw [key, abs_of_pos hl, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

variable {ι : Type} [Fintype ι] {u : ι → Dir} {α : ι → ℝ} {c v : ι → ℝ}

omit [Fintype ι] in
lemma measurable_pt (i : ι) (a : ι → ℝ) : Measurable (pt α i a) := by
  have h : Continuous (pt α i a) := by unfold pt linePt; fun_prop
  exact h.measurable

omit [Fintype ι] in
lemma measurable_chord_pt {K : Set Plane} (hK : IsBody K) (i : ι) (a : ι → ℝ) (r : ℝ) :
    Measurable fun p : ℝ × ℝ => chord K p.2 (inner ℝ (unitVec p.2) (pt α i a p.1)) ^ r := by
  have h1 : Continuous fun p : ℝ × ℝ => (p.2, inner ℝ (unitVec p.2) (pt α i a p.1)) := by
    have h : Continuous (pt α i a) := by unfold pt linePt; fun_prop
    exact continuous_snd.prodMk ((continuous_unitVec.comp continuous_snd).inner (h.comp continuous_fst))
  exact ((measurable_chord hK.compact.measurableSet).comp h1.measurable).pow_const r

lemma weight_edge_nonneg (hP : IsPolygon u c) (hα : ∀ k, (α k : Dir) = u k) {i : ι} {β₁ β₂ : ℝ} (hβ : β₁ < β₂)
    (hE : ∀ X, pt α i c X ∈ wulff u c ↔ X ∈ Icc β₁ β₂) {b : Dir → ℝ} (hb : Continuous b) (hb1 : b (u i) = 1)
    (hb0 : ∀ j, j ≠ i → b (u j) = 0) {q : ℝ} (hq : 1 ≤ q) :
    0 ≤ ∫ p in lines (wulff u c), rate q (wulff u c) b p := by
  rw [integral_rate_edge hP hα hβ hE hb hb1 hb0 hq]
  have := sub_nonneg.2 hβ.le
  have h2 : 0 ≤ ∫ θ in Ioc 0 Real.pi, ∫ σ in Ioo (0 : ℝ) 1, chord (wulff u c) θ
      (inner ℝ (unitVec θ) (pt α i c (β₁ + σ * (β₂ - β₁)))) ^ (q - 1) :=
    integral_nonneg fun θ => integral_nonneg fun σ => Real.rpow_nonneg (chord_nonneg _ _ _) _
  positivity

/-- The weight of an edge as an integral over the edge and over all directions. -/
lemma ofReal_weight_edge (hP : IsPolygon u c) (hα : ∀ k, (α k : Dir) = u k) {i : ι} {β₁ β₂ : ℝ} (hβ : β₁ < β₂)
    (hE : ∀ X, pt α i c X ∈ wulff u c ↔ X ∈ Icc β₁ β₂) {b : Dir → ℝ} (hb : Continuous b) (hb1 : b (u i) = 1)
    (hb0 : ∀ j, j ≠ i → b (u j) = 0) {q : ℝ} (hq : 1 ≤ q) :
    ENNReal.ofReal (∫ p in lines (wulff u c), rate q (wulff u c) b p) = ENNReal.ofReal (2 * q * Real.exp (c i)) *
      ∫⁻ p in Ioo β₁ β₂ ×ˢ Ioc 0 Real.pi,
        ENNReal.ofReal (chord (wulff u c) p.2 (inner ℝ (unitVec p.2) (pt α i c p.1)) ^ (q - 1)) := by
  have hB := hP.isBody
  have hl : 0 < β₂ - β₁ := sub_pos.2 hβ
  set F : ℝ × ℝ → ℝ := fun p => chord (wulff u c) p.2 (inner ℝ (unitVec p.2) (pt α i c p.1)) ^ (q - 1) with hF
  have mF : Measurable F := measurable_chord_pt hB i c _
  have F0 : ∀ p, 0 ≤ F p := fun p => Real.rpow_nonneg (chord_nonneg _ _ _) _
  obtain ⟨R, hR⟩ := hB.compact.isBounded.exists_norm_le
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0 zero_mem_wulff)
  have Fb : ∀ p, F p ≤ (2 * R) ^ (q - 1) := fun p =>
    Real.rpow_le_rpow (chord_nonneg _ _ _) (chord_le hR0 hR _ _) (by linarith)
  set G : ℝ × ℝ → ℝ := fun p => F (β₁ + p.2 * (β₂ - β₁), p.1) with hG
  have mG : Measurable G := mF.comp (by fun_prop)
  have iG : Integrable G ((volume.restrict (Ioc 0 Real.pi)).prod (volume.restrict (Ioo (0 : ℝ) 1))) :=
    Integrable.of_bound mG.aestronglyMeasurable ((2 * R) ^ (q - 1)) (ae_of_all _ fun p => by
      rw [Real.norm_of_nonneg (F0 _)]; exact Fb _)
  rw [integral_rate_edge hP hα hβ hE hb hb1 hb0 hq, ← integral_prod G iG, mul_assoc, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul hl.le, ofReal_integral_eq_lintegral_ofReal iG (ae_of_all _ fun p => F0 _)]
  congr 1
  have mF' : Measurable fun p => ENNReal.ofReal (F p) := mF.ennreal_ofReal
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ mF'.aemeasurable, lintegral_Ioo_affine _ hβ,
    lintegral_prod_symm _ mG.ennreal_ofReal.aemeasurable]

/-- One step of the difference quotient. -/
lemma ofReal_quot_ge {W₀ W₁ t : ℝ} {Z : ℝ≥0∞} (ht : 0 < t) (h0 : 0 ≤ W₀)
    (h : ENNReal.ofReal W₀ + ENNReal.ofReal t * Z ≤ ENNReal.ofReal W₁) : Z ≤ ENNReal.ofReal ((W₁ - W₀) / t) := by
  have ht0 : ENNReal.ofReal t ≠ 0 := by simpa using ht
  rw [ENNReal.ofReal_div_of_pos ht, ENNReal.ofReal_sub _ h0, ENNReal.le_div_iff_mul_le (Or.inl ht0)
    (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact ENNReal.le_sub_of_add_le_left ENNReal.ofReal_ne_top h

omit [Fintype ι] in
/-- The increase of the bound for an end point. -/
lemma bnd_grow {κ μ : ι → ℝ} {i k : ι} (hvi : v i = 0) (t : ℝ) :
    bnd κ μ i k c + t * (Real.exp (c k) * v k / |μ k|) ≤ bnd κ μ i k fun j => c j + t * v j := by
  rw [bnd, bnd, hvi, mul_zero, add_zero, mul_div_assoc', ← add_div]
  gcongr
  linarith [exp_grow (c := c) (v := v) t k]

/-- The lower bound for the derivative of the weight of an edge, when the edge stays on its line and all other constraints
move outwards. The first part comes from the growth of the chords, the second part from the growth of the edge. -/
theorem weight_growth (hP : IsPolygon u c) (hα : ∀ k, (α k : Dir) = u k) {i jp jm : ι} (hjp : jp ≠ i) (hjm : jm ≠ i)
    (hp : ∀ k, k ≠ i → k ≠ jp → bnd (kap α i) (muu α i) i jp c < bnd (kap α i) (muu α i) i k c)
    (hm : ∀ k, k ≠ i → k ≠ jm →
      bnd (kap α i) (fun k => -muu α i k) i jm c < bnd (kap α i) (fun k => -muu α i k) i k c)
    {b : Dir → ℝ} (hb : Continuous b) (hb1 : b (u i) = 1) (hb0 : ∀ j, j ≠ i → b (u j) = 0) {q : ℝ} (hq : 1 ≤ q)
    (hv : ∀ k, 0 ≤ v k) (hvi : v i = 0) {W' : ℝ}
    (hW : HasDerivAt (fun t : ℝ => ∫ p in lines (wulff u fun k => c k + t * v k), rate q (wulff u fun k => c k + t * v k) b p)
      W' 0) {m : ℝ≥0∞}
    (hΨ : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ wulff u (fun k => c k + t * v k),
      m ≤ ∫⁻ θ in Ioc 0 Real.pi, ENNReal.ofReal (chord (wulff u c) θ (inner ℝ (unitVec θ) x) ^ (q - 1)))
    {G : ℝ × ℝ → ℝ≥0∞}
    (hG : ∀ᵐ p ∂(volume.restrict (Ioo (-bnd (kap α i) (fun k => -muu α i k) i jm c) (bnd (kap α i) (muu α i) i jp c) ×ˢ
      Ioc 0 Real.pi)), G p = 0 ∨ ∃ g, 0 ≤ g ∧ 0 < chord (wulff u c) p.2 (inner ℝ (unitVec p.2) (pt α i c p.1)) ∧
        (∀ k, |inner ℝ (unitVec (α k)) (farEnd α i (wulff u c) (pt α i c p.1) p.2)| = Real.exp (c k) →
          g ≤ Real.exp (c k) * v k / |Real.sin (α k - p.2)|) ∧
        G p ≤ ENNReal.ofReal ((q - 1) * chord (wulff u c) p.2 (inner ℝ (unitVec p.2) (pt α i c p.1)) ^ (q - 1 - 1) * g)) :
    ENNReal.ofReal (2 * q * Real.exp (c i)) *
      ((∫⁻ p in Ioo (-bnd (kap α i) (fun k => -muu α i k) i jm c) (bnd (kap α i) (muu α i) i jp c) ×ˢ Ioc 0 Real.pi, G p) +
        m * ENNReal.ofReal (Real.exp (c jp) * v jp / |muu α i jp| + Real.exp (c jm) * v jm / |muu α i jm|)) ≤
      ENNReal.ofReal W' ∧ 0 ≤ W' := by
  have hinj := hP.injective
  have C := config_of_polygon hP hinj hα i
  set I := Ioc 0 Real.pi
  set ct : ℝ → ι → ℝ := fun t k => c k + t * v k with hct
  have ct0 : ct 0 = c := by funext k; simp [hct]
  have cont : Tendsto ct (𝓝[>] 0) (𝓝 c) := by
    have : Continuous ct := by fun_prop
    exact (ct0 ▸ this.tendsto 0).mono_left nhdsWithin_le_nhds
  set β₂ : ℝ → ℝ := fun t => bnd (kap α i) (muu α i) i jp (ct t) with hβ₂
  set β₁ : ℝ → ℝ := fun t => -bnd (kap α i) (fun k => -muu α i k) i jm (ct t) with hβ₁
  have e2 : bnd (kap α i) (muu α i) i jp c = β₂ 0 := by rw [hβ₂]; simp only [ct0]
  have e1 : -bnd (kap α i) (fun k => -muu α i k) i jm c = β₁ 0 := by rw [hβ₁]; simp only [ct0]
  rw [e1, e2] at hG ⊢
  set A := Real.exp (c jp) * v jp / |muu α i jp| + Real.exp (c jm) * v jm / |muu α i jm| with hA
  have hA0 : 0 ≤ A := by have := hv jp; have := hv jm; positivity
  set W : ℝ → ℝ := fun t => ∫ p in lines (wulff u (ct t)), rate q (wulff u (ct t)) b p with hWdef
  set f : ℝ → ℝ × ℝ → ℝ := fun t p => chord (wulff u (ct t)) p.2 (inner ℝ (unitVec p.2) (pt α i c p.1)) ^ (q - 1) with hf
  have hpt : ∀ t, pt α i (ct t) = pt α i c := fun t => by funext X; simp only [pt, hct, hvi, mul_zero, add_zero]
  have lt0 : β₁ 0 < β₂ 0 := by
    obtain ⟨τ, hτ⟩ := C.exists_between
    have h1 := (hτ jp hjp).1; have h2 := (hτ jm hjm).2
    rw [← e1, ← e2]; linarith
  have grow2 : ∀ t, β₂ 0 + t * (Real.exp (c jp) * v jp / |muu α i jp|) ≤ β₂ t := fun t => by
    rw [← e2]; exact bnd_grow hvi t
  have grow1 : ∀ t, β₁ t ≤ β₁ 0 - t * (Real.exp (c jm) * v jm / |muu α i jm|) := fun t => by
    have := bnd_grow (κ := kap α i) (μ := fun k => -muu α i k) (k := jm) (c := c) hvi t
    rw [abs_neg] at this
    rw [← e1]; simp only [hβ₁, hct]; linarith
  have hbd : ∀ t, IsBody (wulff u (ct t)) := fun t => isBody_all hP.bounded _
  have rep : ∀ᶠ t in 𝓝[≥] (0 : ℝ), (∀ X, pt α i c X ∈ wulff u (ct t) ↔ X ∈ Icc (β₁ t) (β₂ t)) ∧ (β₁ t < β₂ t → 0 ≤ W t) ∧ (β₁ t < β₂ t → ENNReal.ofReal (W t) = ENNReal.ofReal (2 * q * Real.exp (c i)) *
      ∫⁻ p in Ioo (β₁ t) (β₂ t) ×ˢ I, ENNReal.ofReal (f t p)) := by
    have cont' : Tendsto ct (𝓝[≥] 0) (𝓝 c) := by
      have : Continuous ct := by fun_prop
      exact (ct0 ▸ this.tendsto 0).mono_left nhdsWithin_le_nhds
    filter_upwards [cont'.eventually hP.eventually, cont'.eventually (eventually_first hp),
      cont'.eventually (eventually_first hm)] with t h1 h2 h3
    have hE : ∀ X, pt α i (ct t) X ∈ wulff u (ct t) ↔ X ∈ Icc (β₁ t) (β₂ t) := fun X =>
      pt_mem_iff hα (fun j hj => C.μ0 j hj) hjp hjm h2 h3
    refine ⟨fun X => by rw [← hpt t]; exact hE X, fun h4 => weight_edge_nonneg h1 hα h4 hE hb hb1 hb0 hq, fun h4 => ?_⟩
    have := ofReal_weight_edge h1 hα h4 hE hb hb1 hb0 hq
    rw [hpt] at this
    have e : ct t i = c i := by simp [hct, hvi]
    rw [e] at this
    exact this
  have hE0 := (mem_of_mem_nhdsWithin (mem_Ici.2 le_rfl) rep).1
  have rep0 := (mem_of_mem_nhdsWithin (mem_Ici.2 le_rfl) rep).2.2 lt0
  rw [ct0] at hE0
  have f0 : ∀ t p, 0 ≤ f t p := fun t p => Real.rpow_nonneg (chord_nonneg _ _ _) _
  have mf : ∀ t, Measurable (f t) := fun t => measurable_chord_pt (hbd t) i c _
  have fmono : ∀ t, 0 < t → ∀ p, f 0 p ≤ f t p := fun t ht p => by
    obtain ⟨R, hR⟩ := (hbd t).compact.isBounded.exists_norm_le
    refine Real.rpow_le_rpow (chord_nonneg _ _ _) (chord_mono ?_ hR _ _) (by linarith)
    rw [ct0]; exact wulff_grow hv ht.le
  have W0 : 0 ≤ W 0 := by
    simp only [hWdef, ct0]
    exact weight_edge_nonneg hP hα lt0 hE0 hb hb1 hb0 hq
  set D : ℝ → ℝ × ℝ → ℝ≥0∞ := fun t p => ENNReal.ofReal ((f t p - f 0 p) / t) with hD
  have step : ∀ᶠ t in 𝓝[>] (0 : ℝ), ENNReal.ofReal (2 * q * Real.exp (c i)) *
      ((∫⁻ p in Ioo (β₁ 0) (β₂ 0) ×ˢ I, D t p) + m * ENNReal.ofReal A) ≤ ENNReal.ofReal ((W t - W 0) / t) := by
    filter_upwards [rep.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self), hΨ, self_mem_nhdsWithin] with t ⟨h0, _, h1⟩ h2 ht
    have ht : 0 < t := ht
    have g2 := grow2 t
    have g1 := grow1 t
    have p2 : 0 ≤ t * (Real.exp (c jp) * v jp / |muu α i jp|) := by have := hv jp; positivity
    have p1 : 0 ≤ t * (Real.exp (c jm) * v jm / |muu α i jm|) := by have := hv jm; positivity
    refine ofReal_quot_ge ht W0 ?_
    rw [h1 (by linarith), rep0, mul_left_comm, ← mul_add]
    gcongr
    have sub : Ioo (β₁ 0) (β₂ 0) ⊆ Ioo (β₁ t) (β₂ t) := Ioo_subset_Ioo (by linarith) (by linarith)
    have dec : Ioo (β₁ t) (β₂ t) ×ˢ I = (Ioo (β₁ 0) (β₂ 0) ×ˢ I) ∪ ((Ioo (β₁ t) (β₂ t) \ Ioo (β₁ 0) (β₂ 0)) ×ˢ I) := by
      rw [← union_prod, union_sdiff_cancel sub]
    have dj : Disjoint (Ioo (β₁ 0) (β₂ 0) ×ˢ I) ((Ioo (β₁ t) (β₂ t) \ Ioo (β₁ 0) (β₂ 0)) ×ˢ I) :=
      Disjoint.set_prod_left disjoint_sdiff_right _ _
    have ms : MeasurableSet (Ioo (β₁ t) (β₂ t) \ Ioo (β₁ 0) (β₂ 0)) := measurableSet_Ioo.diff measurableSet_Ioo
    rw [dec, lintegral_union (ms.prod measurableSet_Ioc) dj, mul_add, ← add_assoc]
    refine add_le_add ?_ ?_
    · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left (mf 0).ennreal_ofReal]
      refine lintegral_mono fun p => ?_
      have h3 := fmono t ht p
      rw [hD, ← ENNReal.ofReal_mul ht.le, ← ENNReal.ofReal_add (f0 0 p) (by have := sub_nonneg.2 h3; positivity)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      field_simp; ring
    · rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ (mf t).ennreal_ofReal.aemeasurable]
      have h4 : ENNReal.ofReal (t * A) ≤ volume (Ioo (β₁ t) (β₂ t) \ Ioo (β₁ 0) (β₂ 0)) := by
        refine le_trans ?_ le_measure_sdiff
        rw [Real.volume_Ioo, Real.volume_Ioo, ← ENNReal.ofReal_sub _ (by linarith)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hA, mul_add]; linarith
      calc ENNReal.ofReal t * (m * ENNReal.ofReal A) = m * ENNReal.ofReal (t * A) := by
            rw [ENNReal.ofReal_mul ht.le]; ring
        _ ≤ m * volume (Ioo (β₁ t) (β₂ t) \ Ioo (β₁ 0) (β₂ 0)) := by gcongr
        _ = ∫⁻ _ in Ioo (β₁ t) (β₂ t) \ Ioo (β₁ 0) (β₂ 0), m := by rw [setLIntegral_const]
        _ ≤ _ := by
            refine setLIntegral_mono' ms fun X hX => ?_
            have hx : pt α i c X ∈ wulff u (ct t) := (h0 X).2 (Ioo_subset_Icc_self hX.1)
            refine (h2 _ hx).trans (lintegral_mono fun θ => ENNReal.ofReal_le_ofReal ?_)
            have := fmono t ht (X, θ)
            simp only [hf, ct0] at this
            exact this
  set s : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hs
  have hst : Tendsto s atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun n => by simp only [hs, mem_Ioi]; positivity⟩
  have lim : Tendsto (fun n => ENNReal.ofReal ((W (s n) - W 0) / s n)) atTop (𝓝 (ENNReal.ofReal W')) := by
    refine (ENNReal.continuous_ofReal.tendsto _).comp ((hW.tendsto_slope_zero_right.comp hst).congr fun n => ?_)
    simp [div_eq_inv_mul, hWdef, hct]
  have fat : ∫⁻ p in Ioo (β₁ 0) (β₂ 0) ×ˢ I, G p ≤ liminf (fun n => ∫⁻ p in Ioo (β₁ 0) (β₂ 0) ×ˢ I, D (s n) p) atTop := by
    refine le_trans (lintegral_mono_ae ?_) (lintegral_liminf_le fun n => (((mf _).sub (mf 0)).div_const _).ennreal_ofReal)
    have gen : ∀ᵐ p : ℝ × ℝ, ∀ k, Real.sin (α k - p.2) ≠ 0 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_all_iff.2 fun k => ae_sin_ne (α k))
    filter_upwards [hG, ae_restrict_of_ae gen, ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioc)] with p h1 h2 h3
    rcases h1 with h1 | ⟨g, g0, hℓ, hk, hle⟩
    · rw [h1]; exact zero_le
    · refine hle.trans ?_
      have hx : pt α i c p.1 ∈ wulff u c := (hE0 _).2 (Ioo_subset_Icc_self h3.1)
      have hi : inner ℝ (unitVec (α i)) (pt α i c p.1) = Real.exp (c i) := by rw [inner_pt]; simp [kap, muu]
      have := le_liminf_rpow hℓ g0 (by linarith : 0 ≤ q - 1) (chord_growth hα hv hvi hx hi h2 hk) hst
      simpa only [hD, hf, ct0] using this
  have nn : 0 ≤ W' := by
    refine ge_of_tendsto (hW.tendsto_slope_zero_right) ?_
    filter_upwards [rep.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self), self_mem_nhdsWithin] with t ⟨_, h1, h2⟩ ht
    have ht : 0 < t := ht
    have g2 := grow2 t
    have g1 := grow1 t
    have p2 : 0 ≤ t * (Real.exp (c jp) * v jp / |muu α i jp|) := by have := hv jp; positivity
    have p1 : 0 ≤ t * (Real.exp (c jm) * v jm / |muu α i jm|) := by have := hv jm; positivity
    have h3 : ENNReal.ofReal (W 0) ≤ ENNReal.ofReal (W t) := by
      rw [h2 (by linarith), rep0]
      refine mul_le_mul' le_rfl ?_
      refine lintegral_mono' (Measure.restrict_mono (prod_mono_left (Ioo_subset_Ioo (by linarith) (by linarith))) le_rfl)
        fun p => ENNReal.ofReal_le_ofReal (fmono t ht p)
    have h4 := (ENNReal.ofReal_le_ofReal_iff (h1 (by linarith))).1 h3
    simp only [zero_add, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 ht.le) (sub_nonneg.2 h4)
  refine ⟨?_, nn⟩
  have mono : Monotone fun y : ℝ≥0∞ => ENNReal.ofReal (2 * q * Real.exp (c i)) * (y + m * ENNReal.ofReal A) :=
    fun x y h => by dsimp only; gcongr
  have hc : Continuous fun y : ℝ≥0∞ => ENNReal.ofReal (2 * q * Real.exp (c i)) * (y + m * ENNReal.ofReal A) :=
    (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp (continuous_id.add continuous_const)
  refine (mono fat).trans ?_
  refine (mono.map_liminf_of_continuousAt (fun n => ∫⁻ p in Ioo (β₁ 0) (β₂ 0) ×ˢ I, D (s n) p)
    hc.continuousAt).le.trans ?_
  rw [← lim.liminf_eq]
  exact liminf_le_liminf (hst.eventually step)

end InverseConstants
