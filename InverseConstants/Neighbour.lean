module

public import InverseConstants.Interp
public import InverseConstants.CurvForm

@[expose] public section

/-!
# Neighbouring normals of a polygon

The first constraints on the line of an edge belong to the neighbouring normals. The sum of the squared increments over the
neighbours dominates the integral of the square of the slope of the interpolation.
-/

open Set Filter Topology MeasureTheory ENNReal

namespace InverseConstants

variable {ι : Type} {i : ι} {κ μ : ι → ℝ} {c : ι → ℝ}

lemma Config.first_min (C : Config i κ μ c) {j l : ι} (hj : j ≠ i) (hl : l ≠ i) (hlj : l ≠ j)
    (h : bnd κ μ i j c < bnd κ μ i l c) : sg (μ l) * κ l * |μ j| ≤ sg (μ j) * κ j * |μ l| := by
  by_contra! hD
  have pj : 0 < |μ j| := abs_pos.2 (C.μ0 j hj)
  have pl : 0 < |μ l| := abs_pos.2 (C.μ0 l hl)
  obtain ⟨s, τ, h1, h2⟩ := C.edge l
  have hi := h1 i hl.symm
  rw [C.κi, C.μi, mul_one, mul_zero, add_zero] at hi
  have hj' := h1 j hlj.symm
  rw [bnd, bnd, div_lt_div_iff₀ pj pl] at h
  have el : |s * κ l + τ * μ l| = |s * (sg (μ l) * κ l) + τ * (|μ l|)| := by
    rw [← sg_mul_self (μ l)]
    rcases sg_eq (μ l) with e | e <;> rw [e]
    · simp
    · rw [← abs_neg]; congr 1; ring
  have ej : |s * κ j + τ * μ j| = |s * (sg (μ j) * κ j) + τ * (|μ j|)| := by
    rw [← sg_mul_self (μ j)]
    rcases sg_eq (μ j) with e | e <;> rw [e]
    · simp
    · rw [← abs_neg]; congr 1; ring
  rw [el] at h2; rw [ej] at hj'
  generalize sg (μ l) * κ l = kl at *
  generalize sg (μ j) * κ j = kj at *
  generalize |μ l| = ml at *
  generalize |μ j| = mj at *
  have e : mj * (s * kl + τ * ml) = (kl * mj - kj * ml) * s + ml * (s * kj + τ * mj) := by ring
  have : mj * |s * kl + τ * ml| ≤ (kl * mj - kj * ml) * Real.exp (c i) + ml * Real.exp (c j) := by
    rw [← abs_of_pos pj, ← abs_mul, abs_of_pos pj, e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos (sub_pos.2 hD)]; exact mul_le_mul_of_nonneg_left hi (sub_pos.2 hD).le
    · rw [abs_mul, abs_of_pos pl]; exact mul_le_mul_of_nonneg_left hj' pl.le
  nlinarith [mul_lt_mul_of_pos_left h2 pj]

/-- The angle of `u k` in the half turn after `α i`. -/
lemma exists_rep {u : ι → Dir} {α : ι → ℝ} (hu : Function.Injective u) (hα : ∀ k, (α k : Dir) = u k) {k : ι} (hk : k ≠ i) :
    ∃ a : ℝ, (a : Dir) = u k ∧ α i < a ∧ a < α i + Real.pi ∧ |muu α i k| = Real.sin (a - α i) ∧
      sg (muu α i k) * kap α i k = Real.cos (a - α i) := by
  obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ioc Real.pi_pos (α k) (α i)
  rw [zsmul_eq_mul] at hn
  have ha : ((α k + n * Real.pi : ℝ) : Dir) = u k := by rw [← hα]; exact coe_eq_iff_dir.2 ⟨n, rfl⟩
  have hlt : α k + n * Real.pi < α i + Real.pi := by
    refine lt_of_le_of_ne hn.2 fun h => hk (hu ?_)
    rw [← ha, h, ← hα]; exact coe_eq_iff_dir.2 ⟨1, by simp⟩
  have hs : 0 < Real.sin (α k + n * Real.pi - α i) := Real.sin_pos_of_pos_of_lt_pi (by linarith [hn.1]) (by linarith)
  refine ⟨_, ha, hn.1, hlt, ?_⟩
  have e : α k + n * Real.pi - α i = (α k - α i) + n * Real.pi := by ring
  rw [e, Real.sin_add_int_mul_pi] at hs
  rw [e, Real.sin_add_int_mul_pi, Real.cos_add_int_mul_pi, muu, kap]
  rcases Int.even_or_odd n with h | h
  · rw [h.neg_one_zpow, one_mul] at hs ⊢
    exact ⟨abs_of_pos hs, by rw [one_mul, sg, ite_eq_left hs, one_mul]⟩
  · rw [h.neg_one_zpow] at hs ⊢
    have : Real.sin (α k - α i) < 0 := by linarith
    exact ⟨by rw [abs_of_neg this]; ring, by rw [sg, ite_eq_right this.not_gt]⟩

variable [Fintype ι] {u : ι → Dir} {α : ι → ℝ}

lemma first_next (hP : IsPolygon u c) (hα : ∀ k, (α k : Dir) = u k) [Nonempty ι] {jp : ι} (hjp : jp ≠ i)
    (hp : ∀ k, k ≠ i → k ≠ jp → bnd (kap α i) (muu α i) i jp c < bnd (kap α i) (muu α i) i k c) :
    ((nxt u (α i) : ℝ) : Dir) = u jp ∧ |muu α i jp| ≤ nxt u (α i) - α i ∧ 0 < |muu α i jp| := by
  have hu := hP.injective
  have C := config_of_polygon hP hu hα i
  obtain ⟨a, ha, h1, h2, h3, h4⟩ := exists_rep hu hα hjp
  have hle : nxt u (α i) ≤ a := nxt_min ⟨jp, ha.symm⟩ h1
  have hlt := lt_nxt (u := u) (α i)
  have key : nxt u (α i) = a := by
    by_contra hne
    have hlt' : nxt u (α i) < a := lt_of_le_of_ne hle hne
    obtain ⟨l, hl⟩ := nxt_mem (u := u) (α i)
    have hli : l ≠ i := by
      rintro rfl
      rw [← hα] at hl
      obtain ⟨n, hn⟩ := coe_eq_iff_dir.1 hl.symm
      have p := Real.pi_pos
      have n1 : (0 : ℝ) < n := by by_contra! h; nlinarith
      have n2 : (n : ℝ) < 1 := by by_contra! h; nlinarith
      have n1' : 0 < n := by exact_mod_cast n1
      have n2' : n < 1 := by exact_mod_cast n2
      omega
    have hlj : l ≠ jp := by
      rintro rfl
      rw [← ha] at hl
      obtain ⟨n, hn⟩ := coe_eq_iff_dir.1 hl
      have p := Real.pi_pos
      have n1 : (0 : ℝ) < n := by by_contra! h; nlinarith
      have n2 : (n : ℝ) < 1 := by by_contra! h; nlinarith
      have n1' : 0 < n := by exact_mod_cast n1
      have n2' : n < 1 := by exact_mod_cast n2
      omega
    obtain ⟨a', ha', h1', h2', h3', h4'⟩ := exists_rep hu hα hli
    have : a' = nxt u (α i) := by
      rw [← ha'] at hl
      obtain ⟨n, hn⟩ := coe_eq_iff_dir.1 hl
      have p := Real.pi_pos
      have n1 : (-1 : ℝ) < n := by by_contra! h; nlinarith
      have n2 : (n : ℝ) < 1 := by by_contra! h; nlinarith
      have n1' : -1 < n := by exact_mod_cast n1
      have n2' : n < 1 := by exact_mod_cast n2
      have : n = 0 := by omega
      subst this; simpa using hn
    have := C.first_min hjp hli hlj (hp l hli hlj)
    rw [h3, h4, h3', h4'] at this
    have hs : 0 < Real.sin ((a - α i) - (a' - α i)) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [Real.sin_sub] at hs; linarith
  rw [key]
  exact ⟨ha, h3 ▸ Real.sin_le (by linarith), abs_pos.2 (C.μ0 _ hjp)⟩

lemma first_prev (hP : IsPolygon u c) (hα : ∀ k, (α k : Dir) = u k) [Nonempty ι] {jm : ι} (hjm : jm ≠ i)
    (hm : ∀ k, k ≠ i → k ≠ jm → bnd (kap α i) (fun k => -muu α i k) i jm c < bnd (kap α i) (fun k => -muu α i k) i k c) :
    ((nxt u (α jm) : ℝ) : Dir) = u i ∧ |muu α i jm| ≤ nxt u (α jm) - α jm ∧ 0 < |muu α i jm| := by
  have hu := hP.injective
  have C := config_of_polygon hP hu hα i
  have p := Real.pi_pos
  obtain ⟨a, ha, h1, h2, h3, h4⟩ := exists_rep hu hα hjm
  have hsg : ∀ k, k ≠ i → sg (-muu α i k) = -sg (muu α i k) := fun k hk => by
    unfold sg
    rcases lt_or_gt_of_ne (C.μ0 k hk) with h | h
    · rw [ite_eq_left (by linarith), ite_eq_right h.not_gt]; ring
    · rw [ite_eq_right (by linarith), ite_eq_left h]
  obtain ⟨n, hn⟩ := coe_eq_iff_dir.1 (ha.trans (hα jm).symm)
  -- the angle before `α i`
  have key : nxt u (a - Real.pi) = α i := by
    refine le_antisymm (nxt_min ⟨i, (hα i).symm⟩ (by linarith)) ?_
    by_contra! hlt
    have hlt0 := lt_nxt (u := u) (a - Real.pi)
    obtain ⟨l, hl⟩ := nxt_mem (u := u) (a - Real.pi)
    have hl' : u l = ((nxt u (a - Real.pi) + Real.pi : ℝ) : Dir) := by
      rw [hl]; exact (coe_eq_iff_dir.2 ⟨1, by simp⟩).symm
    set b := nxt u (a - Real.pi) + Real.pi with hb
    have hli : l ≠ i := by
      rintro rfl
      rw [← hα] at hl'
      obtain ⟨n, hn⟩ := coe_eq_iff_dir.1 hl'.symm
      have n1 : (0 : ℝ) < n := by by_contra! h; nlinarith
      have n2 : (n : ℝ) < 1 := by by_contra! h; nlinarith
      have n1' : 0 < n := by exact_mod_cast n1
      have n2' : n < 1 := by exact_mod_cast n2
      omega
    have hlj : l ≠ jm := by
      rintro rfl
      rw [← ha] at hl'
      obtain ⟨n, hn⟩ := coe_eq_iff_dir.1 hl'.symm
      have n1 : (0 : ℝ) < n := by by_contra! h; nlinarith
      have n2 : (n : ℝ) < 1 := by by_contra! h; nlinarith
      have n1' : 0 < n := by exact_mod_cast n1
      have n2' : n < 1 := by exact_mod_cast n2
      omega
    obtain ⟨a', ha', h1', h2', h3', h4'⟩ := exists_rep hu hα hli
    have : a' = b := by
      rw [← ha'] at hl'
      obtain ⟨n, hn⟩ := coe_eq_iff_dir.1 hl'
      have n1 : (-1 : ℝ) < n := by by_contra! h; nlinarith
      have n2 : (n : ℝ) < 1 := by by_contra! h; nlinarith
      have n1' : -1 < n := by exact_mod_cast n1
      have n2' : n < 1 := by exact_mod_cast n2
      have : n = 0 := by omega
      subst this; simpa using hn
    have := C.neg.first_min hjm hli hlj (hm l hli hlj)
    simp only [hsg _ hli, hsg _ hjm, abs_neg, neg_mul] at this
    rw [h3, h4, h3', h4'] at this
    have hs : 0 < Real.sin ((a' - α i) - (a - α i)) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [Real.sin_sub] at hs; linarith
  have e : nxt u (α jm) = α i + ((-(n - 1) : ℤ) : ℝ) * Real.pi := by
    have := nxt_add (u := u) (a - Real.pi) (-(n - 1))
    rw [key] at this
    rw [← this]; congr 1; push_cast; linarith
  refine ⟨?_, ?_, abs_pos.2 (C.μ0 _ hjm)⟩
  · rw [← hα]; exact coe_eq_iff_dir.2 ⟨_, e⟩
  · rw [h3, ← Real.sin_pi_sub, e]
    refine (Real.sin_le (by linarith)).trans (le_of_eq ?_)
    push_cast; linarith

end InverseConstants
