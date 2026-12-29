module

public import InverseConstants.Chord
public import InverseConstants.Polygon
public import InverseConstants.Mixture

@[expose] public section

/-!
# End points of chords and their variation

`top K θ s` is the upper end point of the chord of `K` on the line `{x | x · (cos θ, sin θ) = s}`. If the outer normal at
that end point is unique, we compute the right derivative of the end point for the bodies `wulff u (c + t * V ∘ u)`.
-/

open Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal

namespace InverseConstants

lemma inner_unitVec (a b : ℝ) : inner ℝ (unitVec a) (unitVec b) = Real.cos (a - b) := by
  simp [unitVec, PiLp.inner_apply, Fin.sum_univ_two, Real.cos_sub]; ring

lemma continuous_unitVec : Continuous unitVec := by
  unfold unitVec
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

/-- The unit vector along the lines with normal `θ`. -/
noncomputable def along (θ : ℝ) : Plane := unitVec (θ + Real.pi / 2)

lemma norm_along (θ : ℝ) : ‖along θ‖ = 1 := norm_unitVec _

lemma linePt_add (θ s τ δ : ℝ) : linePt θ s (τ + δ) = linePt θ s τ + δ • along θ := by
  simp [linePt, along, add_smul, add_assoc]

lemma neg_linePt (θ s τ : ℝ) : -linePt θ s τ = linePt θ (-s) (-τ) := by simp [linePt]; abel

lemma proj_linePt_self (θ s τ : ℝ) : proj (θ : Dir) (linePt θ s τ) = |s| := by
  rw [proj_coe, linePt_zero, linePt_one]
  congr 1
  linear_combination s * Real.sin_sq_add_cos_sq θ

lemma exists_linePt (θ : ℝ) (x : Plane) : ∃ s τ, x = linePt θ s τ := by
  refine ⟨x 0 * Real.cos θ + x 1 * Real.sin θ, x 1 * Real.cos θ - x 0 * Real.sin θ, ?_⟩
  ext i; fin_cases i
  · simp only [Fin.zero_eta, linePt_zero]; linear_combination (-(x 0)) * Real.sin_sq_add_cos_sq θ
  · simp only [Fin.mk_one, linePt_one]; linear_combination (-(x 1)) * Real.sin_sq_add_cos_sq θ

/-- Along a line, an increasing projection grows with constant speed. -/
lemma proj_growth {φ : Dir} {x d : Plane} {δ₀ : ℝ} (h0 : 0 < δ₀) (h : proj φ (x - δ₀ • d) < proj φ x) :
    0 < proj φ d ∧ ∀ δ, 0 ≤ δ → proj φ (x + δ • d) = proj φ x + δ * proj φ d := by
  obtain ⟨e, -, he⟩ := exists_proj_eq φ
  simp only [he, inner_sub_right, inner_add_right, inner_smul_right] at h ⊢
  set A := inner ℝ e x
  set B := inner ℝ e d
  rcases lt_trichotomy (A * B) 0 with hAB | hAB | hAB
  · exfalso
    have h2 := sq_lt_sq.2 h
    nlinarith [sq_nonneg (δ₀ * B), mul_pos h0 (neg_pos.2 hAB)]
  · exfalso
    have h2 := sq_lt_sq.2 h
    nlinarith [sq_nonneg (δ₀ * B)]
  · refine ⟨abs_pos.2 fun h => by simp [h] at hAB, fun δ hδ => ?_⟩
    rcases mul_pos_iff.1 hAB with ⟨a, b⟩ | ⟨a, b⟩
    · rw [abs_of_pos a, abs_of_pos b, abs_of_nonneg (by positivity)]
    · rw [abs_of_neg a, abs_of_neg b, abs_of_nonpos (by nlinarith [mul_nonneg hδ (neg_pos.2 b).le])]; ring

/-! ### Upper end points -/

/-- The parameter of the upper end point of a chord. -/
noncomputable def top (K : Set Plane) (θ s : ℝ) : ℝ := sSup {τ | linePt θ s τ ∈ K}

variable {K L : Set Plane} {θ s : ℝ}

lemma isClosed_chord_set (hK : IsClosed K) (θ s : ℝ) : IsClosed {τ | linePt θ s τ ∈ K} :=
  hK.preimage (continuous_linePt.comp (by fun_prop : Continuous fun τ : ℝ => ((θ, s), τ)))

lemma IsBody.isCompact_chord_set (hK : IsBody K) (θ s : ℝ) : IsCompact {τ | linePt θ s τ ∈ K} := by
  obtain ⟨R, hR⟩ := hK.compact.isBounded.exists_norm_le
  exact isCompact_Icc.of_isClosed_subset (isClosed_chord_set hK.compact.isClosed θ s) (chord_set_subset hR θ s)

lemma IsBody.top_mem (hK : IsBody K) (h : ∃ τ, linePt θ s τ ∈ K) : linePt θ s (top K θ s) ∈ K :=
  (hK.isCompact_chord_set θ s).sSup_mem h

lemma IsBody.le_top (hK : IsBody K) {τ : ℝ} (h : linePt θ s τ ∈ K) : τ ≤ top K θ s :=
  le_csSup (hK.isCompact_chord_set θ s).bddAbove h

lemma IsBody.top_mono (hK : IsBody K) (hL : IsBody L) (hKL : K ⊆ L) (h : ∃ τ, linePt θ s τ ∈ K) :
    top K θ s ≤ top L θ s := hL.le_top (hKL (hK.top_mem h))

/-- The chord is an interval. -/
lemma IsBody.chord_set_eq (hK : IsBody K) (h : ∃ τ, linePt θ s τ ∈ K) :
    {τ | linePt θ s τ ∈ K} = Icc (-top K θ (-s)) (top K θ s) := by
  have hs : ∀ {s τ}, linePt θ s τ ∈ K → linePt θ (-s) (-τ) ∈ K := fun h => by
    rw [← neg_linePt]; exact hK.symm _ h
  have h' : ∃ τ, linePt θ (-s) τ ∈ K := by obtain ⟨τ, hτ⟩ := h; exact ⟨-τ, hs hτ⟩
  have h1 := hK.top_mem h
  have h2 : linePt θ s (-top K θ (-s)) ∈ K := by have := hs (hK.top_mem h'); rwa [neg_neg] at this
  refine Subset.antisymm (fun τ hτ => ⟨neg_le.1 (hK.le_top (hs hτ)), hK.le_top hτ⟩) fun τ hτ => ?_
  have hc : Convex ℝ {τ | linePt θ s τ ∈ K} := by
    intro a ha b hb x y hx hy hxy
    have : linePt θ s (x • a + y • b) = x • linePt θ s a + y • linePt θ s b := by
      ext i; fin_cases i
      · simp only [Fin.zero_eta, linePt_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        linear_combination (-(s * Real.cos θ)) * hxy
      · simp only [Fin.mk_one, linePt_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        linear_combination (-(s * Real.sin θ)) * hxy
    show linePt θ s _ ∈ K
    rw [this]; exact hK.convex ha hb hx hy hxy
  exact hc.ordConnected.out h2 h1 hτ

lemma IsBody.chord_eq (hK : IsBody K) (h : ∃ τ, linePt θ s τ ∈ K) : chord K θ s = top K θ s + top K θ (-s) := by
  have hle : -top K θ (-s) ≤ top K θ s := by
    have := hK.chord_set_eq h
    obtain ⟨τ, hτ⟩ := h
    have hτ' : τ ∈ Icc (-top K θ (-s)) (top K θ s) := this ▸ hτ
    exact hτ'.1.trans hτ'.2
  rw [chord, hK.chord_set_eq h, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring

lemma IsBody.abs_top_le (hK : IsBody K) {R : ℝ} (hR : ∀ x ∈ K, ‖x‖ ≤ R) (h : ∃ τ, linePt θ s τ ∈ K) :
    |top K θ s| ≤ R := (abs_le_norm_linePt _ _ _).2.trans (hR _ (hK.top_mem h))

/-- A line that meets the interior contains a point with slack in all constraints. -/
lemma IsBody.exists_inside (hK : IsBody K) (hs : |s| < supp K (θ : Dir)) :
    ∃ τ, ∀ φ, proj φ (linePt θ s τ) < supp K φ := by
  obtain ⟨y, hy, hy'⟩ := hK.exists_supp_eq (θ : Dir)
  obtain ⟨s', τ', rfl⟩ := exists_linePt θ y
  rw [proj_linePt_self] at hy'
  have hp := hK.supp_pos (θ : Dir)
  have hs' : s' ≠ 0 := by rintro rfl; simp at hy'; linarith
  refine ⟨s / s' * τ', fun φ => ?_⟩
  have : linePt θ s (s / s' * τ') = (s / s') • linePt θ s' τ' := by
    rw [smul_linePt, div_mul_cancel₀ _ hs']
  rw [this, proj_smul, abs_div]
  have h1 : |s| / |s'| < 1 := by rw [hy']; exact (div_lt_one hp).2 hs
  calc _ ≤ |s| / |s'| * supp K φ := mul_le_mul_of_nonneg_left (hK.proj_le_supp hy φ) (by positivity)
    _ < 1 * supp K φ := mul_lt_mul_of_pos_right h1 (hK.supp_pos φ)
    _ = _ := one_mul _

lemma IsBody.mem_of_forall (hK : IsBody K) {x : Plane} (h : ∀ φ, proj φ x ≤ supp K φ) : x ∈ K := by
  rw [← hK.wulff_logSupp]; intro φ; rw [hK.exp_logSupp]; exact h φ

lemma IsBody.exists_mem (hK : IsBody K) (hs : |s| < supp K (θ : Dir)) : ∃ τ, linePt θ s τ ∈ K := by
  obtain ⟨τ, h⟩ := hK.exists_inside hs
  exact ⟨τ, hK.mem_of_forall fun φ => (h φ).le⟩

section Active

variable {ι : Type*} [TopologicalSpace ι] [CompactSpace ι] {u : ι → Dir} {c : ι → ℝ}

/-- Some constraint is active at the upper end point. -/
lemma exists_active (hu : Continuous u) (hc : Continuous c) (hK : IsBody (wulff u c))
    (h : ∃ τ, linePt θ s τ ∈ wulff u c) :
    ∃ i, proj (u i) (linePt θ s (top (wulff u c) θ s)) = Real.exp (c i) := by
  set x := linePt θ s (top (wulff u c) θ s) with hx
  have hxK : x ∈ wulff u c := hK.top_mem h
  by_contra! hne
  have hlt : ∀ i, 0 < Real.exp (c i) - proj (u i) x := fun i => sub_pos.2 (lt_of_le_of_ne (hxK i) (hne i))
  have hcont : Continuous fun i => Real.exp (c i) - proj (u i) x :=
    (Real.continuous_exp.comp hc).sub ((continuous_proj_left x).comp hu)
  have : ∃ m > 0, ∀ i, m ≤ Real.exp (c i) - proj (u i) x := by
    cases isEmpty_or_nonempty ι
    · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
    · obtain ⟨i, -, hi⟩ := isCompact_univ.exists_isMinOn univ_nonempty hcont.continuousOn
      exact ⟨_, hlt i, fun j => hi (mem_univ j)⟩
  obtain ⟨m, hm, hmi⟩ := this
  have : linePt θ s (top (wulff u c) θ s + m) ∈ wulff u c := fun i => by
    rw [linePt_add]
    refine (proj_add_le _ _ _).trans ?_
    rw [proj_smul, abs_of_pos hm]
    have := proj_le_norm (u i) (along θ)
    rw [norm_along] at this
    nlinarith [hmi i]
  linarith [hK.le_top this]

end Active

/-- An outer normal at the upper end point. -/
def IsNormal (K : Set Plane) (θ s : ℝ) (φ : Dir) : Prop := proj φ (linePt θ s (top K θ s)) = supp K φ

lemma IsBody.exists_isNormal (hK : IsBody K) (h : ∃ τ, linePt θ s τ ∈ K) : ∃ φ, IsNormal K θ s φ := by
  have h1 := exists_active (u := id) (c := logSupp K) (θ := θ) (s := s) continuous_id hK.continuous_logSupp
    (by rwa [hK.wulff_logSupp]) (by rwa [hK.wulff_logSupp])
  rw [hK.wulff_logSupp] at h1
  obtain ⟨φ, hφ⟩ := h1
  exact ⟨φ, by rw [hK.exp_logSupp] at hφ; exact hφ⟩

/-- The end point moves with speed at most `1 / proj φ (along θ)` when the constraint of a normal moves. -/
lemma IsNormal.growth (hK : IsBody K) (hs : |s| < supp K (θ : Dir)) {φ : Dir} (h : IsNormal K θ s φ) :
    0 < proj φ (along θ) ∧ ∀ δ, 0 ≤ δ →
      proj φ (linePt θ s (top K θ s + δ)) = supp K φ + δ * proj φ (along θ) := by
  obtain ⟨τ, hτ⟩ := hK.exists_inside hs
  have hle : τ ≤ top K θ s := hK.le_top (hK.mem_of_forall fun φ => (hτ φ).le)
  have hlt : τ < top K θ s := lt_of_le_of_ne hle fun e => by
    have := hτ φ; rw [e, h] at this; exact lt_irrefl _ this
  have h1 := proj_growth (φ := φ) (x := linePt θ s (top K θ s)) (d := along θ) (sub_pos.2 hlt) (by
    have : linePt θ s (top K θ s) - (top K θ s - τ) • along θ = linePt θ s τ := by
      rw [sub_eq_iff_eq_add, ← linePt_add]; ring_nf
    rw [this, h]; exact hτ φ)
  refine ⟨h1.1, fun δ hδ => ?_⟩
  rw [linePt_add, h1.2 δ hδ, h]

/-- Upper bound for the end point of a larger body. -/
lemma IsNormal.top_sub_le (hK : IsBody K) (hL : IsBody L) (hKL : K ⊆ L) (hs : |s| < supp K (θ : Dir)) {φ : Dir}
    (h : IsNormal K θ s φ) {b : ℝ} (hb : ∀ x ∈ L, proj φ x ≤ b) :
    top L θ s - top K θ s ≤ (b - supp K φ) / proj φ (along θ) := by
  obtain ⟨h1, h2⟩ := h.growth hK hs
  have hm := hK.exists_mem hs
  have h3 := hK.top_mono hL hKL hm
  have h4 := h2 _ (sub_nonneg.2 h3)
  have h5 := hb _ (hL.top_mem (by obtain ⟨τ, hτ⟩ := hm; exact ⟨τ, hKL hτ⟩))
  rw [add_sub_cancel] at h4
  rw [le_div_iff₀ h1]
  linarith

section Variation

variable {ι : Type*} [TopologicalSpace ι] [CompactSpace ι] {u : ι → Dir} {c : ι → ℝ} {V : Dir → ℝ}

/-- The right derivative of the end point at a line with a unique normal. -/
theorem tendsto_top (hu : Continuous u) (hc : Continuous c) (hV : Continuous V) (hV0 : ∀ φ, 0 ≤ V φ)
    (hb : ∀ t : ℝ, IsBody (wulff u fun i => c i + t * V (u i))) (hK : K = wulff u c) (hs : |s| < supp K (θ : Dir))
    {φ : Dir} (hφ : IsNormal K θ s φ) (huniq : ∀ ψ, IsNormal K θ s ψ → ψ = φ) :
    Tendsto (fun t : ℝ => (top (wulff u fun i => c i + t * V (u i)) θ s - top K θ s) / t) (𝓝[>] 0)
      (𝓝 (supp K φ * V φ / proj φ (along θ))) := by
  have hKb : IsBody K := by have := hb 0; simp only [zero_mul, add_zero] at this; rwa [hK]
  have hm := hKb.exists_mem hs
  obtain ⟨hκ, -⟩ := hφ.growth hKb hs
  set x := linePt θ s (top K θ s) with hx
  have hxK : x ∈ K := hKb.top_mem hm
  have hsub : ∀ {t : ℝ}, 0 < t → K ⊆ wulff u fun i => c i + t * V (u i) := fun {t} ht => by
    rw [hK]; exact wulff_mono fun i => by have := mul_nonneg ht.le (hV0 (u i)); linarith
  have hsupp : ∀ i, supp K (u i) ≤ Real.exp (c i) := fun i => by
    have := supp_wulff_le (u := u) (c := c) (hK ▸ hKb) i; rwa [hK]
  -- the normal is the direction of some index
  have hidx : ∀ i, proj (u i) x = Real.exp (c i) → u i = φ := fun i hi =>
    huniq _ (le_antisymm (hKb.proj_le_supp hxK _) (by rw [← hx, hi]; exact hsupp i))
  obtain ⟨i₀, hi₀⟩ := exists_active (θ := θ) (s := s) hu hc (hK ▸ hKb) (hK ▸ hm)
  rw [← hK] at hi₀
  have hi₀φ := hidx i₀ hi₀
  have hHφ : supp K φ = Real.exp (c i₀) := by rw [← hφ, ← hi₀φ]; exact hi₀
  -- upper bound
  have hup : ∀ {t : ℝ}, 0 < t → top (wulff u fun i => c i + t * V (u i)) θ s - top K θ s ≤
      supp K φ * (Real.exp (t * V φ) - 1) / proj φ (along θ) := fun {t} ht => by
    have := hφ.top_sub_le hKb (hb t) (hsub ht) hs (b := Real.exp (c i₀ + t * V (u i₀))) fun y hy => by
      rw [← hi₀φ]; exact hy i₀
    rw [hi₀φ, Real.exp_add, ← hHφ] at this
    convert this using 2; ring
  have hlow0 : ∀ {t : ℝ}, 0 < t → 0 ≤ top (wulff u fun i => c i + t * V (u i)) θ s - top K θ s := fun {t} ht =>
    sub_nonneg.2 (hKb.top_mono (hb t) (hsub ht) hm)
  have hlim1 : Tendsto (fun t : ℝ => supp K φ * (Real.exp (t * V φ) - 1) / proj φ (along θ)) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun t : ℝ => supp K φ * (Real.exp (t * V φ) - 1) / proj φ (along θ) := by fun_prop
    have h := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using h
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hlim2 : Tendsto (fun t : ℝ => top (wulff u fun i => c i + t * V (u i)) θ s - top K θ s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim1 (hpos.mono fun t ht => hlow0 ht)
      (hpos.mono fun t ht => hup ht)
  -- active indices of the varied bodies
  have hact : ∀ t : ℝ, ∃ i, 0 < t → proj (u i) (linePt θ s (top (wulff u fun i => c i + t * V (u i)) θ s)) =
      Real.exp (c i + t * V (u i)) := fun t => by
    by_cases ht : 0 < t
    · obtain ⟨i, hi⟩ := exists_active (θ := θ) (s := s) hu (by fun_prop : Continuous fun i => c i + t * V (u i)) (hb t)
        (by obtain ⟨τ, hτ⟩ := hm; exact ⟨τ, hsub ht hτ⟩)
      exact ⟨i, fun _ => hi⟩
    · exact ⟨i₀, fun h => absurd h ht⟩
  choose a ha using hact
  have hinc : ∀ {t : ℝ}, 0 < t → Real.exp (c (a t) + t * V (u (a t))) ≤ proj (u (a t)) x +
      (top (wulff u fun i => c i + t * V (u i)) θ s - top K θ s) * proj (u (a t)) (along θ) := fun {t} ht => by
    have e : linePt θ s (top (wulff u fun i => c i + t * V (u i)) θ s) =
        x + (top (wulff u fun i => c i + t * V (u i)) θ s - top K θ s) • along θ := by
      rw [hx, ← linePt_add, add_sub_cancel]
    rw [← ha t ht, e]
    refine (proj_add_le _ _ _).trans ?_
    rw [proj_smul, abs_of_nonneg (hlow0 ht)]
  have hconv : Tendsto (fun t => u (a t)) (𝓝[>] 0) (𝓝 φ) := by
    rw [tendsto_nhds]
    intro N hN hφN
    have hcl : IsCompact (u ⁻¹' N)ᶜ := (hN.preimage hu).isClosed_compl.isCompact
    have hcont : Continuous fun i => Real.exp (c i) - proj (u i) x :=
      (Real.continuous_exp.comp hc).sub ((continuous_proj_left x).comp hu)
    have : ∃ m > 0, ∀ i ∈ (u ⁻¹' N)ᶜ, m ≤ Real.exp (c i) - proj (u i) x := by
      rcases (u ⁻¹' N)ᶜ.eq_empty_or_nonempty with h | h
      · exact ⟨1, one_pos, fun i hi => by rw [h] at hi; exact absurd hi (notMem_empty i)⟩
      · obtain ⟨i, hi, hmin⟩ := hcl.exists_isMinOn h hcont.continuousOn
        refine ⟨_, sub_pos.2 (lt_of_le_of_ne ((hK ▸ hxK : x ∈ wulff u c) i) fun e => hi ?_), fun j hj => hmin hj⟩
        show u i ∈ N
        rw [hidx i e]; exact hφN
    obtain ⟨m, hm0, hmi⟩ := this
    filter_upwards [hpos, hlim2.eventually (gt_mem_nhds hm0)] with t ht htm
    by_contra hcon
    have h1 := hmi (a t) hcon
    have h2 := hinc ht
    have h3 := proj_le_norm (u (a t)) (along θ)
    rw [norm_along] at h3
    have h4 : Real.exp (c (a t)) ≤ Real.exp (c (a t) + t * V (u (a t))) :=
      Real.exp_le_exp.2 (by have := mul_nonneg ht.le (hV0 (u (a t))); linarith)
    nlinarith [hlow0 ht, proj_nonneg (u (a t)) (along θ)]
  -- lower bound
  have hcκ : Continuous fun ψ : Dir => proj ψ (along θ) := continuous_proj_left _
  have hlow : ∀ᶠ t : ℝ in 𝓝[>] 0, supp K (u (a t)) * V (u (a t)) / proj (u (a t)) (along θ) ≤
      (top (wulff u fun i => c i + t * V (u i)) θ s - top K θ s) / t := by
    filter_upwards [hpos, (hcκ.continuousAt.tendsto.comp hconv).eventually (lt_mem_nhds hκ)] with t ht hκt
    simp only [Function.comp_apply] at hκt
    rw [div_le_div_iff₀ hκt ht]
    have h2 := hinc ht
    have h3 : proj (u (a t)) x ≤ supp K (u (a t)) := hKb.proj_le_supp hxK _
    have h5 := hsupp (a t)
    have h6 := hKb.supp_pos (u (a t))
    rw [Real.exp_add] at h2
    have h7 := Real.add_one_le_exp (t * V (u (a t)))
    have h8 := mul_nonneg ht.le (hV0 (u (a t)))
    nlinarith [mul_le_mul h5 h7 (by positivity) (Real.exp_pos _).le]
  have hL : Tendsto (fun t => supp K (u (a t)) * V (u (a t)) / proj (u (a t)) (along θ)) (𝓝[>] 0)
      (𝓝 (supp K φ * V φ / proj φ (along θ))) := by
    have : ContinuousAt (fun ψ : Dir => supp K ψ * V ψ / proj ψ (along θ)) φ :=
      ((hKb.continuous_supp.mul hV).continuousAt).div hcκ.continuousAt hκ.ne'
    exact this.tendsto.comp hconv
  have hU : Tendsto (fun t : ℝ => supp K φ * (Real.exp (t * V φ) - 1) / proj φ (along θ) / t) (𝓝[>] 0)
      (𝓝 (supp K φ * V φ / proj φ (along θ))) := by
    have h1 : HasDerivAt (fun t : ℝ => supp K φ * (Real.exp (t * V φ) - 1) / proj φ (along θ))
        (supp K φ * V φ / proj φ (along θ)) 0 := by
      have := ((((hasDerivAt_id (0 : ℝ)).mul_const (V φ)).exp.sub_const 1).const_mul (supp K φ)).div_const
        (proj φ (along θ))
      simpa using this
    have h2 := h1.tendsto_slope_zero_right
    refine h2.congr fun t => ?_
    simp [div_eq_inv_mul]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU hlow
    (hpos.mono fun t ht => div_le_div_of_nonneg_right (hup ht) ht.le)

end Variation

end InverseConstants
