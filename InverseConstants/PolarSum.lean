module

public import InverseConstants.FarEnd

@[expose] public section

/-!
# The boundary of a polygon in polar coordinates

For a polygon between two concentric disks the integrals over the edges are compared with an integral over the directions.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace InverseConstants

/-- The angle of the point with coordinate `X` on the line of the edge `i`. -/
noncomputable def edgeAngle {ι : Type} (α : ι → ℝ) (i : ι) (c : ι → ℝ) (X : ℝ) : ℝ := α i + Real.arctan (X / Real.exp (c i))

/-- An integral over a line in polar coordinates, for a function of the coordinate on the line. -/
lemma lintegral_line_polar (α : ℝ) {h : ℝ} (hh : 0 < h) (G : ℝ → ℝ≥0∞) :
    ∫⁻ X, ENNReal.ofReal h * G X =
      ∫⁻ φ in Ioc 0 Real.pi, ENNReal.ofReal ((h / Real.cos (φ - α)) ^ 2) * G (h * Real.tan (φ - α)) := by
  set g : ℝ → ℝ≥0∞ := fun φ => ENNReal.ofReal ((h / Real.cos (φ - α)) ^ 2) * G (h * Real.tan (φ - α)) with hg
  have hper : Function.Periodic g Real.pi := fun φ => by
    simp only [hg]
    rw [show φ + Real.pi - α = φ - α + Real.pi by ring, Real.cos_add_pi, div_neg, neg_sq, Real.tan_add_pi]
  have im : (fun ψ => h * Real.tan ψ) '' Ioo (-(Real.pi / 2)) (Real.pi / 2) = univ := by
    rw [show (fun ψ => h * Real.tan ψ) = (fun y => h * y) ∘ Real.tan from rfl, image_comp, Real.image_tan_Ioo, image_univ]
    exact (mul_left_surjective₀ hh.ne').range_eq
  have cs : ∀ ψ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), 0 < Real.cos ψ := fun ψ hψ => Real.cos_pos_of_mem_Ioo hψ
  have key := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioo (-(Real.pi / 2)) (Real.pi / 2)) measurableSet_Ioo
    (f := fun ψ => h * Real.tan ψ) (f' := fun ψ => h * (1 / Real.cos ψ ^ 2))
    (fun ψ hψ => ((Real.hasDerivAt_tan (cs ψ hψ).ne').const_mul h).hasDerivWithinAt)
    (fun x hx y hy e => Real.injOn_tan hx hy (mul_left_cancel₀ hh.ne' e))
    (fun X => ENNReal.ofReal h * G X)
  rw [im, setLIntegral_univ] at key
  rw [key]
  have e1 : ∫⁻ ψ in Ioo (-(Real.pi / 2)) (Real.pi / 2), ENNReal.ofReal |h * (1 / Real.cos ψ ^ 2)| *
      (ENNReal.ofReal h * G (h * Real.tan ψ)) = ∫⁻ ψ in Ioc (-(Real.pi / 2)) (Real.pi / 2), g (ψ + α) := by
    rw [← setLIntegral_congr Ioo_ae_eq_Ioc]
    refine setLIntegral_congr_fun measurableSet_Ioo fun ψ hψ => ?_
    have hc := cs ψ hψ
    simp only [hg, add_sub_cancel_right]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), abs_of_pos (by positivity)]
    congr 2; ring
  rw [e1, lintegral_shift, show Real.pi / 2 + α = -(Real.pi / 2) + α + Real.pi by ring, lintegral_periodic Real.pi_pos hper _ 0,
    zero_add]

variable {ι : Type} [Fintype ι] {u : ι → Dir} {α : ι → ℝ} {c : ι → ℝ} {κ : ℝ}

omit [Fintype ι] in
/-- The point on the edge in polar coordinates. -/
lemma pt_eq_smul (i : ι) (X : ℝ) : ∃ ρ : ℝ, 0 < ρ ∧ pt α i c X = ρ • unitVec (edgeAngle α i c X) := by
  have hh := Real.exp_pos (c i)
  have hc := Real.cos_arctan_pos (X / Real.exp (c i))
  refine ⟨Real.exp (c i) / Real.cos (Real.arctan (X / Real.exp (c i))), by positivity, ?_⟩
  rw [edgeAngle, ← linePt_tan _ _ hc.ne', Real.tan_arctan, mul_div_cancel₀ _ hh.ne', pt]

/-- The set of the angles for which the ray meets the edge. -/
def edgeSet (α : ι → ℝ) (u : ι → Dir) (c : ι → ℝ) (i : ι) : Set ℝ := {X | pt α i c X ∈ wulff u c}

omit [Fintype ι] in
lemma ray_eq_pt (i : ι) {φ : ℝ} (h : Real.cos (φ - α i) ≠ 0) :
    pt α i c (Real.exp (c i) * Real.tan (φ - α i)) = ray (α i) (Real.exp (c i)) φ := by
  rw [pt, linePt_tan _ _ h, ray, add_sub_cancel]

omit [Fintype ι] in
lemma measurableSet_edgeSet (i : ι) : MeasurableSet (edgeSet α u c i) := by
  have : Continuous (pt α i c) := by unfold pt linePt; fun_prop
  exact (isClosed_wulff.preimage this).measurableSet

lemma sum_edges_polar (hκ : 0 < κ) (hα : ∀ k, (α k : Dir) = u k) [Nonempty ι] (hu : Function.Injective u)
    (hlow : Metric.closedBall 0 κ ⊆ wulff u c) (hup : wulff u c ⊆ Metric.closedBall 0 1)
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) (hper : Function.Periodic F Real.pi) :
    ENNReal.ofReal (κ ^ 2) * ∫⁻ φ in Ioc 0 Real.pi, F φ ≤
        ∑ i, ENNReal.ofReal (Real.exp (c i)) * ∫⁻ X in edgeSet α u c i, F (edgeAngle α i c X) ∧
      ∑ i, ENNReal.ofReal (Real.exp (c i)) * ∫⁻ X in edgeSet α u c i, F (edgeAngle α i c X) ≤
        ∫⁻ φ in Ioc 0 Real.pi, F φ := by
  classical
  set h : ι → ℝ := fun i => Real.exp (c i) with hh
  have hpos : ∀ i, 0 < h i := fun i => Real.exp_pos _
  set w : ι → ℝ → ℝ≥0∞ := fun i φ => {φ | ray (α i) (h i) φ ∈ wulff u c}.indicator
    (fun φ => ENNReal.ofReal ((h i / Real.cos (φ - α i)) ^ 2)) φ with hw
  have gen : ∀ᵐ φ : ℝ, ∀ i, Real.cos (φ - α i) ≠ 0 := ae_all_iff.2 fun i => by
    filter_upwards [ae_sin_ne (α i + Real.pi / 2)] with φ h1 h2
    apply h1; rw [show α i + Real.pi / 2 - φ = Real.pi / 2 - (φ - α i) by ring, Real.sin_pi_div_two_sub]; exact h2
  have gen2 : ∀ᵐ φ : ℝ, ∀ i j, i ≠ j → h j * Real.cos (φ - α i) ≠ h i * Real.cos (φ - α j) ∧
      h j * Real.cos (φ - α i) ≠ -(h i * Real.cos (φ - α j)) := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    by_cases hij : i = j
    · exact ae_of_all _ fun φ h => absurd hij h
    have aux : ∀ s : ℝ, s ≠ 0 → ∀ᵐ φ : ℝ, h j * Real.cos (φ - α i) ≠ s * Real.cos (φ - α j) := fun s hs => by
      have hv : h j • unitVec (α i) - s • unitVec (α j) ≠ 0 := fun h0 => by
        have h1 : inner ℝ (h j • unitVec (α i) - s • unitVec (α j)) (along (α j)) = 0 := by rw [h0, inner_zero_left]
        rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, inner_unitVec_along, inner_unitVec_along, sub_self,
          Real.sin_zero, mul_zero, sub_zero] at h1
        have h2 := (mul_eq_zero.1 h1).resolve_left (hpos j).ne'
        exact hij (hu (by rw [← hα, ← hα]; exact dir_eq_of_sin h2))
      have h3 : ∀ᵐ φ : ℝ, inner ℝ (h j • unitVec (α i) - s • unitVec (α j)) (along (φ - Real.pi / 2)) ≠ 0 :=
        (measurePreserving_sub_right (volume : Measure ℝ) (Real.pi / 2)).quasiMeasurePreserving.ae (ae_inner_along hv)
      filter_upwards [h3] with φ h4 h5
      apply h4
      rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, inner_unitVec_along, inner_unitVec_along]
      have e : ∀ a, Real.sin (a - (φ - Real.pi / 2)) = Real.cos (φ - a) := fun a => by
        rw [show a - (φ - Real.pi / 2) = Real.pi / 2 - (φ - a) by ring, Real.sin_pi_div_two_sub]
      rw [e, e, h5, sub_self]
    filter_upwards [aux (h i) (hpos i).ne', aux (-h i) (neg_ne_zero.2 (hpos i).ne')] with φ h1 h2 _
    exact ⟨h1, by rwa [neg_mul] at h2⟩
  have conv : ∀ i, ENNReal.ofReal (h i) * ∫⁻ X in edgeSet α u c i, F (edgeAngle α i c X) =
      ∫⁻ φ in Ioc 0 Real.pi, w i φ * F φ := fun i => by
    rw [← lintegral_indicator (measurableSet_edgeSet i), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_line_polar (α i) (hpos i)]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [gen] with φ hφ
    have hc := hφ i
    have e : F (edgeAngle α i c (h i * Real.tan (φ - α i))) = F φ := by
      obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ioc Real.pi_pos (φ - α i) (-(Real.pi / 2))
      rw [zsmul_eq_mul] at hn
      have hn2 : φ - α i + n * Real.pi < Real.pi / 2 := by
        refine lt_of_le_of_ne (by linarith [hn.2]) fun h0 => hc ?_
        have := Real.cos_add_int_mul_pi (φ - α i) n
        rw [h0, Real.cos_pi_div_two] at this
        exact (mul_eq_zero.1 this.symm).resolve_left (zpow_ne_zero _ (by norm_num))
      rw [edgeAngle, mul_div_cancel_left₀ _ (hpos i).ne', ← Real.tan_add_int_mul_pi _ n, Real.arctan_tan hn.1 hn2]
      have := hper.int_mul n φ
      rw [← this]; congr 1; ring
    have m : h i * Real.tan (φ - α i) ∈ edgeSet α u c i ↔ ray (α i) (h i) φ ∈ wulff u c := by
      rw [edgeSet, mem_ofPred_eq, ray_eq_pt i hc]
    simp only [hw]
    by_cases hm : ray (α i) (h i) φ ∈ wulff u c
    · rw [indicator_of_mem (m.2 hm), indicator_of_mem (by exact hm), e]
    · rw [indicator_of_notMem (mt m.1 hm), indicator_of_notMem (by exact hm), mul_zero, zero_mul]
  have mw : ∀ i, Measurable (w i) := fun i => by
    have : Measurable (ray (α i) (h i)) := by
      have h1 : Continuous unitVec := by unfold unitVec; fun_prop
      have h2 : Measurable fun φ => h i / Real.cos (φ - α i) := by fun_prop
      exact h2.smul h1.measurable
    exact Measurable.indicator (f := fun φ => ENNReal.ofReal ((h i / Real.cos (φ - α i)) ^ 2)) (by fun_prop)
      (this isClosed_wulff.measurableSet)
  have nray : ∀ i φ, ‖ray (α i) (h i) φ‖ = |h i / Real.cos (φ - α i)| := fun i φ => by
    rw [ray, norm_smul, norm_unitVec, mul_one, Real.norm_eq_abs]
  have pray : ∀ i k φ, proj (u k) (ray (α i) (h i) φ) = |h i / Real.cos (φ - α i)| * |Real.cos (φ - α k)| := fun i k φ => by
    rw [← hα, proj_coe_eq, ray, inner_smul_right, abs_mul, inner_unitVec, ← neg_sub φ (α k), Real.cos_neg]
  have one : ∀ᵐ φ : ℝ, ENNReal.ofReal (κ ^ 2) ≤ ∑ i, w i φ ∧ ∑ i, w i φ ≤ 1 := by
    filter_upwards [gen, gen2] with φ hφ hφ2
    obtain ⟨i, -, hi⟩ := Finset.univ.exists_min_image (fun i => h i / |Real.cos (φ - α i)|) Finset.univ_nonempty
    have hmem : ray (α i) (h i) φ ∈ wulff u c := fun k => by
      rw [pray, abs_div, abs_of_pos (hpos i)]
      have := hi k (Finset.mem_univ k)
      rwa [le_div_iff₀ (abs_pos.2 (hφ k))] at this
    have huniq : ∀ j ≠ i, w j φ = 0 := fun j hj => by
      simp only [hw]
      refine indicator_of_notMem (fun hm => ?_) _
      have hm : ray (α j) (h j) φ ∈ wulff u c := hm
      have h1 := hm i
      have h2 := hmem j
      have pi := abs_pos.2 (hφ i)
      have pj := abs_pos.2 (hφ j)
      rw [pray, abs_div, abs_of_pos (hpos j), div_mul_eq_mul_div, div_le_iff₀ pj] at h1
      rw [pray, abs_div, abs_of_pos (hpos i), div_mul_eq_mul_div, div_le_iff₀ pi] at h2
      have h3 : |h j * Real.cos (φ - α i)| = |h i * Real.cos (φ - α j)| := by
        rw [abs_mul, abs_mul, abs_of_pos (hpos i), abs_of_pos (hpos j)]; exact le_antisymm h1 h2
      rcases abs_eq_abs.1 h3 with h4 | h4
      · exact (hφ2 i j hj.symm).1 h4
      · exact (hφ2 i j hj.symm).2 h4
    rw [Finset.sum_eq_single i (fun j _ hj => huniq j hj) (fun h => absurd (Finset.mem_univ i) h)]
    simp only [hw]
    rw [indicator_of_mem (by exact hmem), ← sq_abs (h i / _)]
    constructor
    · refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hκ.le ?_ 2)
      rw [abs_div, abs_of_pos (hpos i), le_div_iff₀ (abs_pos.2 (hφ i))]
      nlinarith [le_exp_of_ball hα hκ.le hlow i, Real.abs_cos_le_one (φ - α i), abs_pos.2 (hφ i)]
    · rw [ENNReal.ofReal_le_one]
      have := hup hmem
      rw [mem_closedBall_zero_iff, nray] at this
      exact pow_le_one₀ (abs_nonneg _) this
  have total : ∑ i, ENNReal.ofReal (Real.exp (c i)) * ∫⁻ X in edgeSet α u c i, F (edgeAngle α i c X) =
      ∫⁻ φ in Ioc 0 Real.pi, (∑ i, w i φ) * F φ := by
    rw [Finset.sum_congr rfl fun i _ => conv i,
      ← lintegral_finsetSum (f := fun i φ => w i φ * F φ) _ fun i _ => (mw i).mul hF]
    exact lintegral_congr fun φ => (Finset.sum_mul _ _ _).symm
  rw [total]
  constructor
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae (ae_restrict_of_ae ?_)
    filter_upwards [one] with φ h1
    gcongr; exact h1.1
  · refine lintegral_mono_ae (ae_restrict_of_ae ?_)
    filter_upwards [one] with φ h1
    calc _ ≤ 1 * F φ := by gcongr; exact h1.2
      _ = F φ := one_mul _

end InverseConstants
