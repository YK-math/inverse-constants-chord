/-
Copyright (c) 2026 YK-math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YK-math
-/
module


public import InverseConstants.CoverTwo
public import InverseConstants.RayBound

/-!
# The gain for polygons whose area functional has a second variation of order one
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal Pointwise

namespace InverseConstants

variable {ι : Type} {z : ι → ℝ} {k ε E₀ E₁ : ℝ}

/-- Some velocity is at distance one from every number, and the number may be moved into the range. -/
lemma exists_far [Finite ι] (hz : halfOsc z = 1) (ρ : ℝ) : ∃ ρ' : ℝ, (∀ i, |z i - ρ'| ≤ 2) ∧ (∀ i, (z i - ρ') ^ 2 ≤ (z i - ρ) ^ 2) ∧ ∃ i, 1 ≤ |z i - ρ'| := by
  have ne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [halfOsc, Real.iSup_of_isEmpty, Real.iInf_of_isEmpty] at hz; norm_num at hz
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := z)
  obtain ⟨j, hj⟩ := exists_eq_ciInf_of_finite (f := z)
  have ub : ∀ l, z l ≤ z i := fun l => by rw [hi]; exact le_ciSup (Set.finite_range z).bddAbove l
  have lb : ∀ l, z j ≤ z l := fun l => by rw [hj]; exact ciInf_le (Set.finite_range z).bddBelow l
  have d : z i - z j = 2 := by rw [halfOsc, ← hi, ← hj] at hz; linarith
  refine ⟨max (z j) (min (z i) ρ), fun l => ?_, fun l => ?_, ?_⟩
  · have h1 : z j ≤ max (z j) (min (z i) ρ) := le_max_left _ _
    have h2 : max (z j) (min (z i) ρ) ≤ z i := max_le (ub j) (min_le_left _ _)
    exact abs_le.2 ⟨by linarith [lb l], by linarith [ub l]⟩
  · rw [sq_le_sq]
    have a := ub l; have b := lb l
    rcases le_total ρ (z i) with h | h
    · rw [min_eq_right h]
      rcases le_total ρ (z j) with h' | h'
      · rw [max_eq_left h', abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · rw [max_eq_right h']
    · rw [min_eq_left h, max_eq_right (ub j), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  · set ρ' := max (z j) (min (z i) ρ)
    by_contra h; push Not at h
    have h1 := (abs_lt.1 (h i)).2
    have h2 := (abs_lt.1 (h j)).1
    linarith

lemma frac_mono {r r' y : ℝ} (hr : 0 < r) (h : r ≤ r') : r ^ 2 / (r ^ 2 + y ^ 2) ≤ r' ^ 2 / (r' ^ 2 + y ^ 2) := by
  have hr' := hr.trans_le h
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : r ^ 2 ≤ r' ^ 2 := by gcongr
  nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg y)]

lemma gainConst_pos (hk : 0 < k) {M : ℕ} (hM : 0 < M) : 0 < gainConst k M := by unfold gainConst; positivity

lemma lossConst_pos (hk : 0 < k) : 0 < lossConst k := by unfold lossConst netConst; positivity

/-- The gain when the vertical edges are long. -/
theorem exists_vertical_ge (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (hk : 0 < k) (hk1 : k ≤ 1) (hE₀ : 0 ≤ E₀) (hE₁ : 0 < E₁)
    {lam : ℝ} (lam0 : 0 < lam) (lam1 : lam ≤ 1) (hε : 0 < ε) :
    ∃ a > 0, ∃ r₁ > 0, r₁ ≤ 1 ∧ ∃ e₀ > 0, e₀ ≤ 1 / 2 ∧ ∀ (e : ℝ) (q : Icc (1 : ℝ) 3), (q : ℝ) = 1 + e → 0 < e → e ≤ e₀ →
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (α : ι → ℝ) (u v : ι → Dir) (c z ε' : ι → ℝ) (y : ℝ) (T : Plane ≃L[ℝ] Plane),
        RayData α u v c z ε' k y T → curv areaFun u c z ≤ E₀ → E₁ ≤ curv areaFun u c z →
          ∀ W : Finset ι, (∀ i ∈ W, |Real.sin (α i)| ≤ a) → lam ≤ ∑ i ∈ W, edgeLen α u c i →
          (2 / Real.pi * (1 - ε) * (r₁ ^ 2 / (r₁ ^ 2 + y ^ 2))) * (1 * y ^ (1 - e)) ≤
            curv (logChord (ExpLaw.single q).law) v (fun i => c i + ε' i) z := by
  have G0 : 0 < gainConst k 2 := gainConst_pos hk two_pos
  have L0 := lossConst_pos hk
  set G := gainConst k 2 with hG
  set δ := min (k / 4) (G * E₁ / 8) with hδ
  have δ0 : 0 < δ := by positivity
  have δk : δ ≤ k / 4 := min_le_left _ _
  have δE : 8 * δ ≤ G * E₁ := by have := min_le_right (k / 4) (G * E₁ / 8); linarith
  set s := min (δ * lam * k / 256) (G * k ^ 2 * E₁ / (4 * lossConst k)) with hs
  have s0 : 0 < s := by positivity
  have s1 : 256 * s ≤ δ * lam * k := by have := min_le_left (δ * lam * k / 256) (G * k ^ 2 * E₁ / (4 * lossConst k)); linarith
  have s2 : 4 * lossConst k * s ≤ G * k ^ 2 * E₁ := by
    have := min_le_right (δ * lam * k / 256) (G * k ^ 2 * E₁ / (4 * lossConst k))
    rwa [← hs, le_div_iff₀ (by positivity), mul_comm] at this
  have s3 : 256 * s ≤ k := by
    refine s1.trans ?_
    calc δ * lam * k ≤ 1 * 1 * k := by gcongr; linarith
      _ = k := by ring
  obtain ⟨e₀, he0, he1, H⟩ := exists_gain_ge hBM hk hk1 hE₀ (r₁ := δ) (R₁ := 2 * δ) (s := s) δ0 (by linarith) (by positivity) s0 (by linarith) hε
  refine ⟨δ * lam / 32, by positivity, δ, δ0, by linarith, e₀, he0, he1, fun e q hq he hee ι _ _ α u v c z ε' y T R hE hE' W hW hl => ?_⟩
  have D := R.data
  set I : Set ℝ := Inv.inv ⁻¹' Icc (1 / (2 * δ)) (1 / δ) with hI
  have mem : ∀ r ∈ I, δ ≤ r ∧ r ≤ 2 * δ := fun r hr => by
    have h1 : 0 < r⁻¹ := lt_of_lt_of_le (by positivity) hr.1
    have h2 : 0 < r := inv_pos.1 h1
    have a := hr.1; have b := hr.2
    rw [← one_div, div_le_div_iff₀ (by positivity) h2] at a
    rw [← one_div, div_le_div_iff₀ h2 δ0] at b
    exact ⟨by linarith, by linarith⟩
  have vol : ∫ r in I, (r ^ 2)⁻¹ = 1 / (2 * δ) := by
    have e1 : 1 / δ - 1 / (2 * δ) = 1 / (2 * δ) := by field_simp; norm_num
    rw [integral_inv_sq measurableSet_Icc (fun h => absurd h.1 (by push Not; positivity)), Real.volume_Icc, e1,
      ENNReal.toReal_ofReal (by positivity)]
  have V := D.sum_len_sq.2.2
  set A := (volume (wulff u c)).toReal with hA
  have A0 : 0 < A := lt_of_lt_of_le (by positivity) V
  refine H e q hq he hee ι α u v c z ε' y T R hE 0 (-1) (G * A * E₁) 1 I (fun i => by rw [sub_zero]; exact D.vel i) (measurable_inv measurableSet_Icc) (Or.inr rfl)
    (fun r hr => ?_) (fun r hr => ?_) (fun r hr x hx hxs η hη => ?_) (by linarith) ?_
  · rw [abs_of_pos (δ0.trans_le (mem r hr).1)]; exact mem r hr
  · have h1 := mem r hr
    have : ‖rayP r‖ ≤ 2 := norm_rayP_le_two (by rw [abs_of_pos (δ0.trans_le h1.1)]; linarith)
    calc 4 * s * ‖rayP r‖ ≤ 4 * s * 2 := by gcongr
      _ ≤ k := by linarith
  · have h1 := mem r hr
    have r0 := δ0.trans_le h1.1
    have t1 : δ * lam ≤ r * lam := by gcongr; exact h1.1
    have t2 : δ * lam * k ≤ r * lam * k := by gcongr
    have a1 : δ * lam ≤ 1 * 1 := by gcongr; linarith
    filter_upwards [D.eventually_gain_two hBM W (a := δ * lam / 32) (by positivity) (by linarith) hW hl lam0 r0 (by linarith) (by linarith) hx (by linarith) (by linarith) hη] with t ht
    simp only [sub_zero]
    refine le_trans (sub_le_sub_right ?_ _) ht
    have b1 : lossConst k * (2 * x) ≤ lossConst k * (2 * s) := by gcongr
    have b2 : G * k ^ 2 * E₁ ≤ G * A * E₁ := by gcongr
    have b3 : G * A * E₁ ≤ G * (A * curv areaFun u c z) := by rw [mul_assoc]; gcongr
    linarith
  · rw [vol, mul_one_div, le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left δE A0.le
    linarith

-- The proof is one long case distinction with many constants.
set_option maxHeartbeats 1600000 in
/-- **The gain for polygons of bounded second variation of the area functional.** -/
theorem exists_middle_ge (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (hk : 0 < k) (hk1 : k ≤ 1) (hE₀ : 0 ≤ E₀) (hE₁ : 0 < E₁)
    (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    ∃ n > 0, ∃ r₁ > 0, ∃ e₀ > 0, e₀ ≤ 1 / 2 ∧ ∀ (e : ℝ) (q : Icc (1 : ℝ) 3), (q : ℝ) = 1 + e → 0 < e → e ≤ e₀ →
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (α : ι → ℝ) (u v : ι → Dir) (c z ε' : ι → ℝ) (y : ℝ) (T : Plane ≃L[ℝ] Plane),
        RayData α u v c z ε' k y T → halfOsc z = 1 → curv areaFun u c z ≤ E₀ → E₁ ≤ curv areaFun u c z →
          ∀ ϱ, k ≤ ϱ → ϱ ≤ 1 → (∀ x ∈ wulff u c, (!₂[0, ϱ * x 0] : Plane) ∈ wulff u c) →
          n * e ≤ curv (logChord (ExpLaw.single q).law) v (fun i => c i + ε' i) z ∨
          (2 / Real.pi * (1 - ε) * (r₁ ^ 2 / (r₁ ^ 2 + y ^ 2))) * ((1 - ε) * ϱ * y ^ (1 - e)) ≤
            curv (logChord (ExpLaw.single q).law) v (fun i => c i + ε' i) z := by
  set ω := ε * k ^ 6 / 6400 with hω
  have k6 : k ^ 6 ≤ k ^ 4 := pow_le_pow_of_le_one hk.le hk1 (by norm_num)
  have k6' : k ^ 6 ≤ k ^ 2 := pow_le_pow_of_le_one hk.le hk1 (by norm_num)
  have k6'' : k ^ 6 ≤ 1 := pow_le_one₀ hk.le hk1
  have k60 : 0 < k ^ 6 := by positivity
  have ω0 : 0 < ω := by positivity
  have ω1 : ω ≤ 1 := by rw [hω]; nlinarith
  set η := ε * k / 4 with hη
  have η0 : 0 < η := by positivity
  have η2 : η ≤ 1 / 2 := by rw [hη]; nlinarith
  have hωη : 2 * ω ≤ η * k := by rw [hω, hη]; nlinarith
  have hωk : 120 * ω ≤ k ^ 4 := by rw [hω]; nlinarith
  obtain ⟨a, a0, r₂, r20, r21, e₂, e20, e21, HV⟩ := exists_vertical_ge (ε := ε) hBM hk hk1 hE₀ hE₁ (lam := ω / 2) (by positivity) (by linarith) hε
  obtain ⟨n, n0, e₃, e30, e31, HT⟩ := exists_spread_ge hBM hk hk1 (τ := a * ω ^ 3 / 2) (by positivity) hE₀
  have ηk : η ≤ k := by rw [hη]; nlinarith
  have hsk : 4 * (η * ω / 4) * (2 / η) ≤ k := by
    have : 4 * (η * ω / 4) * (2 / η) = 2 * ω := by field_simp
    rw [this]; nlinarith
  obtain ⟨e₄, e40, e41, HG⟩ := exists_gain_ge hBM hk hk1 hE₀ (r₁ := k / 8) (R₁ := 1 / η) (s := η * ω / 4) (by positivity) (by linarith) (by positivity)
    (by positivity) (by nlinarith) hε
  refine ⟨n, n0, min r₂ (k / 8), by positivity, min e₂ (min e₃ e₄), by positivity, (min_le_left _ _).trans e21,
    fun e q hq he hee ι _ _ α u v c z ε' y T R hz hE hE' ϱ hϱk hϱ1 hϱ => ?_⟩
  have D := R.data
  have y0 := R.y_pos
  have ϱ0 : 0 < ϱ := hk.trans_le hϱk
  have ep : 0 < 1 - ε := by linarith
  have pp := Real.pi_pos
  have l0 : ∀ i, 0 ≤ edgeLen α u c i := fun i => edgeLen_nonneg i
  -- comparison of the constants
  have cmp : ∀ r > 0, min r₂ (k / 8) ≤ r → ∀ ϱ' ≥ (1 - ε) * ϱ, (2 / Real.pi * (1 - ε) * (r ^ 2 / (r ^ 2 + y ^ 2))) * (ϱ' * y ^ (1 - e)) ≤
      curv (logChord (ExpLaw.single q).law) v (fun i => c i + ε' i) z →
      (2 / Real.pi * (1 - ε) * ((min r₂ (k / 8)) ^ 2 / ((min r₂ (k / 8)) ^ 2 + y ^ 2))) * ((1 - ε) * ϱ * y ^ (1 - e)) ≤
            curv (logChord (ExpLaw.single q).law) v (fun i => c i + ε' i) z := by
    intro r hr h1 ϱ' h2 h
    refine le_trans ?_ h
    have f := frac_mono (y := y) (show 0 < min r₂ (k / 8) by positivity) h1
    gcongr
  by_cases hT : ∀ ρ : ℝ, a * ω ^ 3 / 2 ≤ ∑ i, edgeLen α u c i * |Real.sin (α i)| * (z i - ρ) ^ 2
  · exact Or.inl (HT e q hq he (hee.trans ((min_le_right _ _).trans (min_le_left _ _))) ι α u v c z ε' y T R hE hT)
  right
  set W := Finset.univ.filter fun i => |Real.sin (α i)| ≤ a with hW
  by_cases hV : ω / 2 ≤ ∑ i ∈ W, edgeLen α u c i
  · exact cmp r₂ r20 (min_le_left _ _) 1 (by nlinarith) (HV e q hq he (hee.trans (min_le_left _ _)) ι α u v c z ε' y T R hE hE' W
      (fun i hi => (Finset.mem_filter.1 hi).2) hV)
  push Not at hT hV
  obtain ⟨ρ₀, hρ₀⟩ := hT
  obtain ⟨ρ, hρ2, hρle, i₀, hi₀⟩ := exists_far hz ρ₀
  have hρT : ∑ i, edgeLen α u c i * |Real.sin (α i)| * (z i - ρ) ^ 2 < a * ω ^ 3 / 2 :=
    lt_of_le_of_lt (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hρle i) (mul_nonneg (l0 i) (abs_nonneg _))) hρ₀
  set S := Finset.univ.filter fun i => ω < |z i - ρ| with hS
  have sS : ∑ i ∈ S, edgeLen α u c i ≤ ω := by
    have h1 : ∑ i ∈ S \ W, edgeLen α u c i ≤ ω / 2 := by
      have h2 : a * ω ^ 2 * ∑ i ∈ S \ W, edgeLen α u c i ≤ a * ω ^ 2 * (ω / 2) := by
        rw [Finset.mul_sum]
        refine le_trans (Finset.sum_le_sum (g := fun i => edgeLen α u c i * |Real.sin (α i)| * (z i - ρ) ^ 2) fun i hi => ?_)
          ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => mul_nonneg (mul_nonneg (l0 i) (abs_nonneg _)) (sq_nonneg _)).trans
            (hρT.le.trans (le_of_eq (by ring))))
        rw [Finset.mem_sdiff, hS, hW, Finset.mem_filter, Finset.mem_filter] at hi
        have b1 : a ≤ |Real.sin (α i)| := by
          by_contra hn; push Not at hn; exact hi.2 ⟨Finset.mem_univ _, hn.le⟩
        have b2 : ω ^ 2 ≤ (z i - ρ) ^ 2 := by rw [← sq_abs (z i - ρ)]; exact pow_le_pow_left₀ ω0.le hi.1.2.le 2
        calc _ = edgeLen α u c i * a * ω ^ 2 := by ring
          _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left b1 (l0 i)) b2 (by positivity) (mul_nonneg (l0 i) (abs_nonneg _))
      exact le_of_mul_le_mul_left h2 (by positivity)
    have h2 : ∑ i ∈ S, edgeLen α u c i ≤ ∑ i ∈ S \ W, edgeLen α u c i + ∑ i ∈ W, edgeLen α u c i := by
      rw [← Finset.sum_union Finset.sdiff_disjoint]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ => l0 i
      by_cases h : i ∈ W
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hi, h⟩)
    linarith
  obtain ⟨I, mI, rI, vI, gI⟩ := D.exists_gain_seen (w := fun i => z i - ρ) (s := S) (i := i₀) (s₀ := η * ω / 4) sS hρ2
    (fun j hj => by
      by_contra hn; push Not at hn; exact hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, hn⟩)) hi₀ ϱ0.le hϱ1 hϱ η0 η2 ω0 hωη hωk (by linarith)
  have V := D.sum_len_sq.2.2
  set A := (volume (wulff u c)).toReal with hA
  have A0 : 0 < A := lt_of_lt_of_le (by positivity) V
  have δA : 3200 * ω / k ^ 4 ≤ ε / 2 * A := by
    have : 3200 * ω / k ^ 4 = ε / 2 * k ^ 2 := by rw [hω]; field_simp; ring
    rw [this]; gcongr
  refine cmp (k / 8) (by positivity) (min_le_right _ _) ((1 - ε) * ϱ) le_rfl
    (HG e q hq he (hee.trans ((min_le_right _ _).trans (min_le_right _ _))) ι α u v c z ε' y T R hE ρ 1 (2 * (A - 3200 * ω / k ^ 4)) _ I hρ2 mI (Or.inl rfl) rI
      (fun r hr => ?_) (fun r hr x hx hxs η' hη' => ?_) (by nlinarith) ?_)
  · have h1 := (rI r hr).2
    have h2 : 1 ≤ 1 / η := by rw [le_div_iff₀ η0]; linarith
    have : ‖rayP r‖ ≤ 2 / η := (norm_rayP_le r).trans (by rw [show 2 / η = 1 / η + 1 / η by ring]; linarith)
    exact le_trans (by gcongr) hsk
  · filter_upwards [gI r hr x hx hxs] with t ht
    rw [one_mul]; linarith
  · have c1 : (1 - ε / 2) * A ≤ A - 3200 * ω / k ^ 4 := by linarith
    have c2 : 2 * ((1 - ε / 2) * ϱ) ≤ ∫ r in I, (r ^ 2)⁻¹ := by
      refine le_trans ?_ vI
      have : 4 * η ≤ ε * ϱ := by rw [hη]; nlinarith
      linarith
    have c3 : (1 - ε) ≤ (1 - ε / 2) * (1 - ε / 2) := by nlinarith
    have c4 : 0 < 1 - ε / 2 := by linarith
    calc 4 * ((1 - ε) * ϱ) * A = 4 * (ϱ * A) * (1 - ε) := by ring
      _ ≤ 4 * (ϱ * A) * ((1 - ε / 2) * (1 - ε / 2)) := by gcongr
      _ = 2 * ((1 - ε / 2) * A) * (2 * ((1 - ε / 2) * ϱ)) := by ring
      _ ≤ _ := mul_le_mul (by linarith) c2 (by positivity) (by nlinarith [mul_pos c4 A0])

end InverseConstants
