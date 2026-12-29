module

public import InverseConstants.KernelInt
public import InverseConstants.PolarSum

@[expose] public section

/-!
# The derivative of the weight of an edge of a polygon close to a disk
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace InverseConstants

/-- The error in the comparison of the squared differences. -/
noncomputable def sqErr (η : ℝ) (w : ℝ → ℝ) : ℝ := 4 * Real.pi ^ 2 * energy w * η ^ 3

lemma sqErr_nonneg {η : ℝ} (hη : 0 ≤ η) (w : ℝ → ℝ) : 0 ≤ sqErr η w := by
  have := energy_nonneg w
  unfold sqErr; positivity

/-- Squares of differences under small perturbations. -/
lemma sq_diff_ge {d D a b r s : ℝ} (hr : 0 ≤ r) (h : d = D + a + b) (hD : |D| ≤ r) (ha : |a| ≤ s * r) (hb : |b| ≤ s * r) :
    D ^ 2 - 4 * s * r ^ 2 ≤ d ^ 2 := by
  have h1 : |D * (a + b)| ≤ r * (2 * (s * r)) := by
    rw [abs_mul]
    exact mul_le_mul hD ((abs_add_le a b).trans (by linarith)) (abs_nonneg _) hr
  have h2 := (abs_le.1 h1).1
  rw [h]; nlinarith [sq_nonneg (a + b)]

/-- The comparison of the kernel with the growth of a chord. -/
lemma kernel_growth {q η κ S ℓ P : ℝ} (hq : 1 ≤ q) (hq3 : q ≤ 3) (hη : 0 < η) (hη2 : η ≤ 1 / 3) (hκ1 : κ ≤ 1) (hκ0 : 0 ≤ κ)
    (hκ : 1 - κ ^ 2 ≤ η ^ 12) (hS : η ≤ S) (h1 : 1 - η ^ 10 ≤ ℓ / (2 * S)) (h2 : ℓ / (2 * S) ≤ 1 + η ^ 10) (hP : 0 ≤ P) :
    2 * (q - 1) * (1 - η) * ((2 * S) ^ (q - 3) * P) ≤ (q - 1) * ℓ ^ (q - 1 - 1) * (κ * P / (S + 4 * η ^ 6)) := by
  have hS0 : 0 < S := hη.trans_le hS
  have p2 : η ^ 2 ≤ 1 / 9 := by nlinarith
  have p4 : η ^ 4 ≤ 1 / 81 := by nlinarith [sq_nonneg (η ^ 2)]
  have p10 : η ^ 10 ≤ η ^ 5 := by
    have : η ^ 5 ≤ 1 := pow_le_one₀ hη.le (by linarith)
    have h5 : 0 ≤ η ^ 5 := by positivity
    nlinarith
  have p12 : η ^ 12 ≤ η ^ 5 := by
    have : η ^ 7 ≤ 1 := pow_le_one₀ hη.le (by linarith)
    have h5 : 0 ≤ η ^ 5 := by positivity
    nlinarith
  have p5 : η ^ 5 ≤ η / 81 := by nlinarith
  have x0 : 0 ≤ η ^ 10 := by positivity
  have y0 : 0 ≤ η ^ 12 := by positivity
  have hκ' : 1 - η ^ 12 ≤ κ := by nlinarith
  have hl0 : 0 < ℓ / (2 * S) := by linarith
  have hl : 0 < ℓ := by
    by_contra! h
    exact absurd (div_nonpos_of_nonpos_of_nonneg h (by positivity : 0 ≤ 2 * S)) hl0.not_ge
  have h3 := rpow_ge_of_near (p := q - 1 - 1) ⟨by linarith, by linarith⟩ x0 (by linarith) h1 h2
  rw [Real.div_rpow hl.le (by positivity), le_div_iff₀ (by positivity)] at h3
  have e : (2 * S) ^ (q - 1 - 1) = (2 * S) ^ (q - 3) * (2 * S) := by
    rw [← Real.rpow_add_one (by positivity)]; congr 1; ring
  rw [e] at h3
  have h4 : (1 - η) * (S + 4 * η ^ 6) ≤ (1 - η ^ 10) * S * κ := by
    have a1 : 4 * η ^ 6 ≤ 4 * η ^ 5 * S := by
      have : η ^ 6 = η ^ 5 * η := by ring
      rw [this]; nlinarith [pow_pos hη 5]
    have a2 : (1 - η) * (1 + 4 * η ^ 5) ≤ (1 - η ^ 10) * κ := by
      have b1 : (1 - η ^ 10) * (1 - η ^ 12) ≤ (1 - η ^ 10) * κ := mul_le_mul_of_nonneg_left hκ' (by linarith)
      have b2 : 0 ≤ η ^ 10 * η ^ 12 := by positivity
      nlinarith [pow_pos hη 5]
    calc (1 - η) * (S + 4 * η ^ 6) ≤ (1 - η) * (S + 4 * η ^ 5 * S) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ = ((1 - η) * (1 + 4 * η ^ 5)) * S := by ring
      _ ≤ ((1 - η ^ 10) * κ) * S := mul_le_mul_of_nonneg_right a2 hS0.le
      _ = _ := by ring
  have hd : 0 < S + 4 * η ^ 6 := by positivity
  rw [mul_div_assoc', le_div_iff₀ hd]
  have hx : 0 ≤ (2 * S) ^ (q - 3) := by positivity
  generalize (2 * S) ^ (q - 3) = x at *
  generalize ℓ ^ (q - 1 - 1) = y at *
  have hq0 : 0 ≤ q - 1 := by linarith
  have c1 : (1 - η) * (S + 4 * η ^ 6) * (2 * x) ≤ (1 - η ^ 10) * S * κ * (2 * x) := mul_le_mul_of_nonneg_right h4 (by positivity)
  have c2 : (1 - η ^ 10) * (x * (2 * S)) * κ ≤ y * κ := mul_le_mul_of_nonneg_right h3 hκ0
  have c3 : (1 - η) * (S + 4 * η ^ 6) * (2 * x) ≤ y * κ := by linarith
  have c4 := mul_le_mul_of_nonneg_left c3 (mul_nonneg hq0 hP)
  linarith

variable {ι : Type} [Fintype ι] [Nonempty ι] {u : ι → Dir} {α : ι → ℝ} {c z : ι → ℝ} {κ η q : ℝ}

/-- The squared difference of the values at the normals of the two end points of a chord. -/
lemma sqDiff_ge (hu : Function.Injective u) (hα : ∀ k, (α k : Dir) = u k) (hη : 0 ≤ η) {i k : ι} {φ θ : ℝ}
    (h1 : |Real.sin (α i - φ)| ≤ 4 * η ^ 6) (h2 : |Real.sin (α k - (2 * θ - φ))| ≤ 4 * η ^ 6) :
    (interpC u z (φ : Dir) - interpC u z ((2 * θ - φ : ℝ) : Dir)) ^ 2 - sqErr η (slopeR u z) ≤ sqDiff z i k := by
  set E := Real.pi ^ 2 / 2 * energy (slopeR u z) with hE
  have hE0 : 0 ≤ E := by have := energy_nonneg (slopeR u z); positivity
  have e : (2 * η ^ 3 * √E) ^ 2 = E * (4 * η ^ 6) := by
    rw [mul_pow, Real.sq_sqrt hE0]; ring
  have r0 : 0 ≤ 2 * η ^ 3 * √E := by positivity
  have key := sq_diff_ge (d := z i - z k) (D := interpC u z (φ : Dir) - interpC u z ((2 * θ - φ : ℝ) : Dir))
    (a := interpC u z (α i : Dir) - interpC u z (φ : Dir)) (b := interpC u z ((2 * θ - φ : ℝ) : Dir) - interpC u z (α k : Dir))
    (r := √E) (s := 2 * η ^ 3) (Real.sqrt_nonneg _)
    (by rw [hα, hα, interpC_apply hu, interpC_apply hu]; ring)
    (Real.abs_le_sqrt ((sq_interpC_sub_le _ _).trans (mul_le_of_le_one_right hE0 (Real.abs_sin_le_one _))))
    (abs_le_of_sq_le_sq ((sq_interpC_sub_le _ _).trans (by rw [e]; exact mul_le_mul_of_nonneg_left h1 hE0)) r0)
    (abs_le_of_sq_le_sq ((sq_interpC_sub_le _ _).trans (by
      rw [e, ← neg_sub, Real.sin_neg, abs_neg]; exact mul_le_mul_of_nonneg_left h2 hE0)) r0)
  rw [Real.sq_sqrt hE0] at key
  refine le_trans (le_of_eq ?_) key
  rw [sqErr, hE]; ring

lemma normal_bound (hη : 0 < η) (hη2 : η ≤ 1 / 3) : 2 * √(η ^ 12) ≤ 4 * η ^ 6 ∧ 2 * (√(η ^ 12) + η ^ 12 / η) ≤ 4 * η ^ 6 := by
  have e1 : √(η ^ 12) = η ^ 6 := by rw [show η ^ 12 = (η ^ 6) ^ 2 by ring]; exact Real.sqrt_sq (by positivity)
  have e2 : η ^ 12 / η = η ^ 6 * η ^ 5 := by field_simp
  have h5 : η ^ 5 ≤ 1 := pow_le_one₀ hη.le (by linarith)
  have h6 : 0 < η ^ 6 := by positivity
  rw [e1, e2]
  constructor <;> nlinarith

/-- The growth of a chord through a point of an edge dominates the kernel. -/
lemma far_growth (hu : Function.Injective u) (hα : ∀ k, (α k : Dir) = u k) (hq : 1 ≤ q) (hq3 : q ≤ 3) (hη : 0 < η) (hη2 : η ≤ 1 / 3)
    (hκ2 : 1 / 2 ≤ κ) (hκ1 : κ ≤ 1) (hκ : 1 - κ ^ 2 ≤ η ^ 12) (hlow : Metric.closedBall 0 κ ⊆ wulff u c)
    (hup : wulff u c ⊆ Metric.closedBall 0 1) {i : ι} {X θ : ℝ} (hX : pt α i c X ∈ wulff u c)
    (hθ : ∀ k, Real.sin (α k - θ) ≠ 0) (hS : η ≤ |Real.sin (θ - edgeAngle α i c X)|) :
    ∃ g, 0 ≤ g ∧ 0 < chord (wulff u c) θ (inner ℝ (unitVec θ) (pt α i c X)) ∧
      (∀ k, |inner ℝ (unitVec (α k)) (farEnd α i (wulff u c) (pt α i c X) θ)| = Real.exp (c k) →
        g ≤ Real.exp (c k) * sqDiff z i k / |Real.sin (α k - θ)|) ∧
      2 * (q - 1) * (1 - η) * ((2 * |Real.sin (θ - edgeAngle α i c X)|) ^ (q - 3) *
        ((interpC u z (edgeAngle α i c X : Dir) - interpC u z ((2 * θ - edgeAngle α i c X : ℝ) : Dir)) ^ 2 -
          sqErr η (slopeR u z))) ≤
        (q - 1) * chord (wulff u c) θ (inner ℝ (unitVec θ) (pt α i c X)) ^ (q - 1 - 1) * g := by
  obtain ⟨ρ, hρ, hpt⟩ := pt_eq_smul (α := α) (c := c) i X
  have hi : inner ℝ (unitVec (α i)) (pt α i c X) = Real.exp (c i) := by simp [inner_pt, kap, muu]
  set φ := edgeAngle α i c X with hφ
  rw [hpt] at hX hi ⊢
  set S := |Real.sin (θ - φ)| with hSdef
  obtain ⟨hn1, hn2⟩ := normal_bound hη hη2
  obtain ⟨r1, r2, r3⟩ := edge_point hα hκ2 hκ hlow hup hρ hX hi
  have e4 : 4 * η ^ 12 ≤ η ^ 2 := by
    have : η ^ 10 ≤ (1 / 3) ^ 10 := pow_le_pow_left₀ hη.le hη2 10
    have h2 : 0 < η ^ 2 := by positivity
    have : η ^ 12 = η ^ 2 * η ^ 10 := by ring
    nlinarith
  have far := fun k => sin_normals_le (e := η ^ 12) hα hκ2 hκ1 hκ hη e4 hlow hup hρ hX hi hθ hS (k := k)
  have ed : η ^ 12 / η ^ 2 = η ^ 10 := by field_simp
  have c1 := le_chord_sq (e := η ^ 12) (ρ := ρ) (φ := φ) (θ := θ) (by linarith : 0 ≤ κ)
    (fun x hx => mem_closedBall_zero_iff.1 (hup hx)) hlow (by nlinarith) (Or.inr ⟨by nlinarith, hκ⟩)
  have c2 := chord_sq_le (e := η ^ 12) (ρ := ρ) (φ := φ) (θ := θ) hup (by nlinarith) (by nlinarith)
  rw [← sq_abs (Real.sin _), ← hSdef] at c1 c2
  have c3 := chord_ratio hη hS (chord_nonneg _ _ _) (by positivity) c1
  rw [ed] at c3
  set ℓ := chord (wulff u c) θ (inner ℝ (unitVec θ) (ρ • unitVec φ)) with hℓ
  have hS0 : 0 < S := hη.trans_le hS
  have p10 : η ^ 10 < 1 := pow_lt_one₀ hη.le (by linarith) (by norm_num)
  have l0 : 0 < ℓ := by
    have h : 0 < ℓ / (2 * S) := by linarith [c3.1]
    by_contra! h'
    exact absurd (div_nonpos_of_nonpos_of_nonneg h' (by positivity : 0 ≤ 2 * S)) h.not_ge
  set D := (interpC u z (φ : Dir) - interpC u z ((2 * θ - φ : ℝ) : Dir)) ^ 2 - sqErr η (slopeR u z) with hD
  have hd : 0 < S + 4 * η ^ 6 := by positivity
  refine ⟨κ * max D 0 / (S + 4 * η ^ 6), by positivity, l0, fun k hk => ?_, ?_⟩
  · have f1 := (far k hk).trans hn2
    have f2 : max D 0 ≤ sqDiff z i k := max_le (sqDiff_ge hu hα hη.le (r3.trans hn1) f1) (sq_nonneg _)
    have f3 : |Real.sin (α k - θ)| ≤ S + 4 * η ^ 6 := by
      rw [show α k - θ = (α k - (2 * θ - φ)) + (θ - φ) by ring, Real.sin_add]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, ← hSdef]
      nlinarith [Real.abs_cos_le_one (θ - φ), Real.abs_cos_le_one (α k - (2 * θ - φ)), abs_nonneg (Real.sin (α k - (2 * θ - φ))),
        abs_nonneg (Real.cos (θ - φ)), abs_nonneg (Real.cos (α k - (2 * θ - φ)))]
    have f4 := le_exp_of_ball hα (by linarith) hlow k
    have f5 : 0 ≤ sqDiff z i k := sq_nonneg _
    exact div_le_div₀ (mul_nonneg (Real.exp_pos _).le f5)
      (mul_le_mul f4 f2 (le_max_right _ _) (Real.exp_pos _).le) (abs_pos.2 (hθ k)) f3
  · refine le_trans ?_ (kernel_growth hq hq3 hη hη2 hκ1 (by linarith) hκ hS c3.1 (c3.2 c2) (le_max_right D 0))
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)) ?_
    have : 0 ≤ q - 1 := by linarith
    have : 0 ≤ 1 - η := by linarith
    positivity

end InverseConstants
