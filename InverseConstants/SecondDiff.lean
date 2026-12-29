/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import InverseConstants.Functional

/-!
# Symmetric second differences

The second variation of a functional on polygons is bounded from below by a bound of the symmetric second differences.
-/

@[expose] public section

open Set Filter Topology MeasureTheory

namespace InverseConstants

lemma tendsto_symm_diff {h : ℝ → ℝ} (hh : TwiceDiffAt h 0) :
    Tendsto (fun t => (2 * h 0 - h (-t) - h t) / t ^ 2) (𝓝[≠] 0) (𝓝 (-iteratedDeriv 2 h 0)) := by
  have h1 := tendsto_taylor_two hh
  have hneg : Tendsto (fun t : ℝ => -t) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : ContinuousAt (fun t : ℝ => -t) 0 := by fun_prop
      simpa using this.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa using ht
  have h2 := ((h1.comp hneg).add h1).neg
  have : -(iteratedDeriv 2 h 0 / 2 + iteratedDeriv 2 h 0 / 2) = -iteratedDeriv 2 h 0 := by ring
  rw [this] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht : t ≠ 0 := ht
  simp only [Function.comp]
  field_simp
  ring

lemma LogFunctional.le_curv {Φ : Set Plane → ℝ} {η : Set Plane → Measure Dir} (H : LogFunctional Φ η) {ι : Type} [Fintype ι]
    {u : ι → Dir} {c : ι → ℝ} (hP : IsPolygon u c) (z : ι → ℝ) {m : ℝ}
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), m * ε ^ 2 ≤
      2 * Φ (wulff u c) - Φ (wulff u fun i => c i - ε * z i) - Φ (wulff u fun i => c i + ε * z i)) :
    m ≤ curv Φ u c z := by
  have ht : TwiceDiffAt (fun t : ℝ => Φ (wulff u fun i => c i + t * z i)) 0 := by
    convert twiceDiffAt_line (H.smooth hP) z 0 using 1
    funext t; congr 2; funext i; simp
  have h1 := (tendsto_symm_diff ht).mono_left (nhdsWithin_mono (0 : ℝ) fun x (hx : x ∈ Ioi 0) => ne_of_gt hx)
  refine ge_of_tendsto h1 ?_
  filter_upwards [h, self_mem_nhdsWithin] with t ht (h0 : 0 < t)
  rw [le_div_iff₀ (by positivity)]
  simpa only [zero_mul, add_zero, neg_mul, ← sub_eq_add_neg] using ht

/-- A nonnegative function with the doubling inequality of a logarithmically concave function. -/
lemma le_of_doubling {G : ℝ → ℝ} {M : ℝ} (h0 : ∀ t, 0 ≤ G t) (hd : ∀ t, G (2 * t) * G 0 ≤ G t ^ 2) (hM : 0 < M)
    (hM0 : M ≤ G 0) (h : ∀ t, 1 / 2 ≤ |t| → |t| ≤ 1 → G t ≤ M) {t : ℝ} (ht : 1 / 2 ≤ |t|) : G t ≤ M := by
  have key : ∀ n : ℕ, ∀ t, 1 / 2 ≤ |t| → |t| ≤ 2 ^ n → G t ≤ M := by
    intro n
    induction n with
    | zero => intro t h1 h2; exact h t h1 (by simpa using h2)
    | succ n ih =>
      intro t h1 h2
      by_cases h3 : |t| ≤ 1
      · exact h t h1 h3
      · push Not at h3
        have e : |t / 2| = |t| / 2 := by rw [abs_div]; norm_num
        have h4 := ih (t / 2) (by rw [e]; linarith) (by rw [e]; rw [pow_succ] at h2; linarith)
        have h5 := hd (t / 2)
        rw [mul_div_cancel₀ t (two_ne_zero)] at h5
        have h6 : G t * M ≤ M * M := by
          calc G t * M ≤ G t * G 0 := mul_le_mul_of_nonneg_left hM0 (h0 t)
            _ ≤ G (t / 2) ^ 2 := h5
            _ ≤ M ^ 2 := pow_le_pow_left₀ (h0 _) h4 2
            _ = _ := sq M
        exact le_of_mul_le_mul_right h6 hM
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt |t| (one_lt_two (α := ℝ))
  exact key n t ht hn.le

end InverseConstants
