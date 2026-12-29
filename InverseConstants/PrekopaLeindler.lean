/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.MeanInequalities

/-!
# The Prékopa–Leindler inequality on the line, for midpoints

We prove `(∫ f) (∫ g) ≤ (∫ h) ^ 2` for bounded nonnegative measurable functions on the line with
`f x * g y ≤ h ((x + y) / 2) ^ 2`. The proof compares the superlevel sets by the one-dimensional Brunn–Minkowski inequality.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace InverseConstants

/-- The one-dimensional Brunn–Minkowski inequality for compact sets. -/
lemma volume_add_le_of_isCompact {A B S : Set ℝ} (hA : IsCompact A) (hB : IsCompact B) (nA : A.Nonempty) (nB : B.Nonempty)
    (h : ∀ x ∈ A, ∀ y ∈ B, x + y ∈ S) : volume A + volume B ≤ volume S := by
  obtain ⟨a, ha, ha'⟩ := hA.exists_isGreatest nA
  obtain ⟨b, hb, hb'⟩ := hB.exists_isLeast nB
  have e1 : volume ((fun x => x + b) '' A) = volume A := by simp
  have e2 : volume ((fun y => a + y) '' B) = volume B := by simp
  have hd : AEDisjoint volume ((fun x => x + b) '' A) ((fun y => a + y) '' B) := by
    refine measure_mono_null (t := {a + b}) ?_ (by simp)
    rintro _ ⟨⟨x, hx, rfl⟩, ⟨y, hy, hxy⟩⟩
    have h1 := ha' hx
    have h2 := hb' hy
    simp only at hxy
    simp only [mem_singleton_iff]
    linarith
  rw [← e1, ← e2, ← measure_union₀ ((hB.image (by fun_prop)).measurableSet.nullMeasurableSet) hd]
  refine measure_mono (union_subset ?_ ?_)
  · rintro _ ⟨x, hx, rfl⟩; exact h x hx b hb
  · rintro _ ⟨y, hy, rfl⟩; exact h a ha y hy

/-- The one-dimensional Brunn–Minkowski inequality for midpoints. -/
lemma volume_midpoint_le {A B S : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) (nA : A.Nonempty) (nB : B.Nonempty)
    (h : ∀ x ∈ A, ∀ y ∈ B, (x + y) / 2 ∈ S) : volume A + volume B ≤ 2 * volume S := by
  have e : volume ((2 : ℝ) • S) = 2 * volume S := by
    rw [Measure.addHaar_smul]; simp
  rw [← e]
  have key : ∀ A' ⊆ A, IsCompact A' → ∀ B' ⊆ B, IsCompact B' → volume A' + volume B' ≤ volume ((2 : ℝ) • S) := by
    intro A' hA' cA' B' hB' cB'
    obtain ⟨a, ha⟩ := nA
    obtain ⟨b, hb⟩ := nB
    have h1 := volume_add_le_of_isCompact (S := (2 : ℝ) • S) (cA'.insert a) (cB'.insert b) (insert_nonempty _ _)
      (insert_nonempty _ _) fun x hx y hy => ⟨(x + y) / 2, h x ((insert_subset ha hA') hx) y ((insert_subset hb hB') hy), by
        simp only [smul_eq_mul]; ring⟩
    exact (add_le_add (measure_mono (subset_insert _ _)) (measure_mono (subset_insert _ _))).trans h1
  rw [hA.measure_eq_iSup_isCompact, hB.measure_eq_iSup_isCompact]
  simp only [iSup_and']
  exact ENNReal.biSup_add_biSup_le' ⟨∅, empty_subset _, isCompact_empty⟩ ⟨∅, empty_subset _, isCompact_empty⟩
    fun A' hA' B' hB' => key A' hA'.1 hA'.2 B' hB'.1 hB'.2

/-- The inequality of the arithmetic means for functions with supremum one. -/
lemma lintegral_add_le_of_sup_one {f g h : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (f0 : ∀ x, 0 ≤ f x) (g0 : ∀ x, 0 ≤ g x) (h0 : ∀ x, 0 ≤ h x) (f1 : ∀ x, f x ≤ 1) (g1 : ∀ x, g x ≤ 1)
    (f2 : ∀ t < 1, ∃ x, t < f x) (g2 : ∀ t < 1, ∃ x, t < g x) (H : ∀ x y, f x * g y ≤ h ((x + y) / 2) ^ 2) :
    (∫⁻ x, ENNReal.ofReal (f x)) + ∫⁻ x, ENNReal.ofReal (g x) ≤ 2 * ∫⁻ x, ENNReal.ofReal (h x) := by
  rw [lintegral_eq_lintegral_meas_lt volume (ae_of_all _ f0) hf.aemeasurable,
    lintegral_eq_lintegral_meas_lt volume (ae_of_all _ g0) hg.aemeasurable,
    lintegral_eq_lintegral_meas_lt volume (ae_of_all _ h0) hh.aemeasurable]
  have mf : Measurable fun t => volume {a | t < f a} :=
    Antitone.measurable fun s t hst => measure_mono fun a (ha : t < f a) => hst.trans_lt ha
  rw [← lintegral_add_left mf, ← lintegral_const_mul' _ _ (by simp)]
  refine setLIntegral_mono' measurableSet_Ioi fun t (ht : 0 < t) => ?_
  rcases lt_or_ge t 1 with ht1 | ht1
  · refine volume_midpoint_le (measurableSet_lt measurable_const hf) (measurableSet_lt measurable_const hg) (f2 t ht1) (g2 t ht1)
      fun x (hx : t < f x) y (hy : t < g y) => ?_
    have h1 : t ^ 2 < h ((x + y) / 2) ^ 2 := lt_of_lt_of_le (by nlinarith) (H x y)
    exact lt_of_pow_lt_pow_left₀ 2 (h0 _) h1
  · have e1 : {a | t < f a} = ∅ := eq_empty_of_forall_notMem fun a (ha : t < f a) => by linarith [f1 a]
    have e2 : {a | t < g a} = ∅ := eq_empty_of_forall_notMem fun a (ha : t < g a) => by linarith [g1 a]
    simp [e1, e2]

lemma mul_le_sq_of_add_le {a b c : ℝ≥0∞} (key : a + b ≤ 2 * c) : a * b ≤ c ^ 2 := by
  rcases eq_or_ne c ⊤ with hc | hc
  · simp [hc]
  have hT : a + b ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) hc) key
  obtain ⟨ha, hb⟩ := ENNReal.add_ne_top.1 hT
  lift a to NNReal using ha
  lift b to NNReal using hb
  lift c to NNReal using hc
  norm_cast at key ⊢
  have key' : (a : ℝ) + b ≤ 2 * c := by exact_mod_cast key
  have : (a : ℝ) * b ≤ c ^ 2 := by
    have h0 : (0 : ℝ) ≤ a + b := by positivity
    nlinarith [sq_nonneg ((a : ℝ) - b), pow_le_pow_left₀ h0 key' 2]
  exact_mod_cast this

/-- The Prékopa–Leindler inequality for midpoints. -/
theorem prekopaLeindler {f g h : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (f0 : ∀ x, 0 ≤ f x) (g0 : ∀ x, 0 ≤ g x) (h0 : ∀ x, 0 ≤ h x) (bf : BddAbove (range f)) (bg : BddAbove (range g))
    (H : ∀ x y, f x * g y ≤ h ((x + y) / 2) ^ 2) :
    (∫⁻ x, ENNReal.ofReal (f x)) * ∫⁻ x, ENNReal.ofReal (g x) ≤ (∫⁻ x, ENNReal.ofReal (h x)) ^ 2 := by
  set F := ⨆ x, f x with hF
  set G := ⨆ x, g x with hG
  have lF : ∀ x, f x ≤ F := le_ciSup bf
  have lG : ∀ x, g x ≤ G := le_ciSup bg
  rcases ((f0 0).trans (lF 0)).eq_or_lt with e | F0
  · have : ∀ x, f x = 0 := fun x => le_antisymm (e ▸ lF x) (f0 x)
    simp [this]
  rcases ((g0 0).trans (lG 0)).eq_or_lt with e | G0
  · have : ∀ x, g x = 0 := fun x => le_antisymm (e ▸ lG x) (g0 x)
    simp [this]
  have hs : 0 < √(F * G) := Real.sqrt_pos.2 (mul_pos F0 G0)
  have key := lintegral_add_le_of_sup_one (f := fun x => f x / F) (g := fun x => g x / G) (h := fun x => h x / √(F * G))
    (hf.div_const _) (hg.div_const _) (hh.div_const _) (fun x => div_nonneg (f0 x) F0.le) (fun x => div_nonneg (g0 x) G0.le)
    (fun x => div_nonneg (h0 x) hs.le) (fun x => (div_le_one F0).2 (lF x)) (fun x => (div_le_one G0).2 (lG x))
    (fun t ht => by
      obtain ⟨x, hx⟩ := exists_lt_of_lt_ciSup (show t * F < ⨆ x, f x by rw [← hF]; nlinarith)
      exact ⟨x, (lt_div_iff₀ F0).2 hx⟩)
    (fun t ht => by
      obtain ⟨x, hx⟩ := exists_lt_of_lt_ciSup (show t * G < ⨆ x, g x by rw [← hG]; nlinarith)
      exact ⟨x, (lt_div_iff₀ G0).2 hx⟩)
    (fun x y => by
      rw [div_pow, Real.sq_sqrt (mul_pos F0 G0).le, div_mul_div_comm]
      exact div_le_div_of_nonneg_right (H x y) (mul_pos F0 G0).le)
  have sc : ∀ (u : ℝ → ℝ) (c : ℝ), 0 < c → ∫⁻ x, ENNReal.ofReal (u x) = ENNReal.ofReal c * ∫⁻ x, ENNReal.ofReal (u x / c) :=
    fun u c hc => by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun x => ?_
      rw [← ENNReal.ofReal_mul hc.le]; congr 1; field_simp
  rw [sc f F F0, sc g G G0, sc h _ hs, mul_pow, ← ENNReal.ofReal_pow hs.le, Real.sq_sqrt (mul_pos F0 G0).le,
    ENNReal.ofReal_mul F0.le]
  set a := ∫⁻ x, ENNReal.ofReal (f x / F)
  set b := ∫⁻ x, ENNReal.ofReal (g x / G)
  set c := ∫⁻ x, ENNReal.ofReal (h x / √(F * G))
  have hab : a * b ≤ c ^ 2 := mul_le_sq_of_add_le key
  calc ENNReal.ofReal F * a * (ENNReal.ofReal G * b) = ENNReal.ofReal F * ENNReal.ofReal G * (a * b) := by ring
    _ ≤ _ := by gcongr

end InverseConstants
