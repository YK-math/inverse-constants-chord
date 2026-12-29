module

public import Mathlib

@[expose] public section

/-!
# Three infima for mixtures of planar cone chord measures

For a planar origin-symmetric convex body `K` let `I_q(K)` be the integral of the `q`-th power of the chord length over all
lines. A probability law `ν` on the exponents `[1, 3]` gives the functional `∫ log I_q(K) / (q + 1) dν(q)`. Its first
variation in the logarithm of the support constraint is a probability measure on the undirected normal directions, the
normalized cone chord measure. We observe only this one measure and ask for the best constant in the estimate
`T · δ(K, L) ≤ ‖η_K - η_L‖_TV` over all bodies whose ratio of smallest and largest support number is at least `κ`; here
`δ(K, L)` is half the oscillation of `log h_L - log h_K` and the norm is the total mass of the absolute variation.

The main theorem `threeInfima` says that this constant is also the best constant in a midpoint estimate and the smallest
second variation over polygons, with one polygon and one velocity for all exponents. The logarithmic Brunn–Minkowski
inequality for the chord integrals of the single exponents, `LogBrunnMinkowski`, is a hypothesis. It is a theorem in the
literature but it is not proved here.
-/

open Set Filter Topology MeasureTheory

namespace InverseConstants

/-! ### Planar bodies -/

/-- The plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Undirected normal directions. -/
abbrev Dir := AddCircle Real.pi

instance : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩

/-- The unit vector `(cos t, sin t)`. -/
noncomputable def unitVec (t : ℝ) : Plane := !₂[Real.cos t, Real.sin t]

lemma projAux_periodic (x : Plane) :
    Function.Periodic (fun t => |x 0 * Real.cos t + x 1 * Real.sin t|) Real.pi := fun t => by
  simp only [Real.cos_add_pi, Real.sin_add_pi]
  rw [← abs_neg]; congr 1; ring

/-- The absolute value of the inner product of `x` with a unit vector of direction `θ`. -/
noncomputable def proj (θ : Dir) (x : Plane) : ℝ := (projAux_periodic x).lift θ

/-- An origin-symmetric convex body in the plane: compact, convex, symmetric, with interior points. -/
structure IsBody (K : Set Plane) : Prop where
  convex : Convex ℝ K
  compact : IsCompact K
  symm : ∀ x ∈ K, -x ∈ K
  interior_nonempty : (interior K).Nonempty

/-- The support function on undirected directions. -/
noncomputable def supp (K : Set Plane) (θ : Dir) : ℝ := sSup (proj θ '' K)

/-- The set cut out by the constraints `proj (u i) x ≤ exp (c i)`. -/
def wulff {ι : Type*} (u : ι → Dir) (c : ι → ℝ) : Set Plane := {x | ∀ i, proj (u i) x ≤ Real.exp (c i)}

/-- The logarithm of the support function. -/
noncomputable def logSupp (K : Set Plane) (θ : Dir) : ℝ := Real.log (supp K θ)

/-- The logarithmic interpolation of two constraint functions. -/
def interp (f g : Dir → ℝ) (t : ℝ) (θ : Dir) : ℝ := (1 - t) * f θ + t * g θ

/-- The constraints `u, c` describe a polygon and none of them is redundant. -/
structure IsPolygon {ι : Type*} (u : ι → Dir) (c : ι → ℝ) : Prop where
  bounded : Bornology.IsBounded (wulff u c)
  edge : ∀ i, ∃ x, (∀ j, j ≠ i → proj (u j) x ≤ Real.exp (c j)) ∧ Real.exp (c i) < proj (u i) x

/-- The ratio of the smallest and the largest support number is at least `κ`. -/
def Round (κ : ℝ) (K : Set Plane) : Prop := ∀ θ φ, κ * supp K θ ≤ supp K φ

/-- The ratio of the smallest and the largest support number is larger than `κ`. -/
def StrictRound (κ : ℝ) (K : Set Plane) : Prop := ∀ θ φ, κ * supp K θ < supp K φ

/-- Half of the oscillation of a real function. -/
noncomputable def halfOsc {ι : Type*} (z : ι → ℝ) : ℝ := ((⨆ i, z i) - ⨅ i, z i) / 2

/-- Half the oscillation of the difference of the logarithmic support functions. -/
noncomputable def logDist (K L : Set Plane) : ℝ := halfOsc fun θ => logSupp L θ - logSupp K θ

/-- Two bodies of the class with ratio at least `κ` that are not dilates of each other. -/
def Admissible (κ : ℝ) (K L : Set Plane) : Prop :=
  IsBody K ∧ IsBody L ∧ Round κ K ∧ Round κ L ∧ 0 < logDist K L

/-! ### Chord integrals -/

/-- The point with coordinates `s, τ` in the orthonormal frame of direction `θ`. -/
noncomputable def linePt (θ s τ : ℝ) : Plane := s • unitVec θ + τ • unitVec (θ + Real.pi / 2)

/-- The length of the chord of `K` on the line `{x | x · (cos θ, sin θ) = s}`. -/
noncomputable def chord (K : Set Plane) (θ s : ℝ) : ℝ := (volume {τ | linePt θ s τ ∈ K}).toReal

/-- The integral of the `q`-th power of the chord length over all undirected lines. -/
noncomputable def chordInt (q : ℝ) (K : Set Plane) : ℝ := ∫ p in Ioc 0 Real.pi ×ˢ univ, chord K p.1 p.2 ^ q

/-- The average of the normalized logarithmic chord integrals. -/
noncomputable def logChord (ν : Measure ℝ) (K : Set Plane) : ℝ := ∫ q, Real.log (chordInt q K) / (q + 1) ∂ν

/-- The logarithmic Brunn–Minkowski inequality for the chord integral of exponent `q`. -/
def LogBrunnMinkowski (q : ℝ) : Prop := ∀ K L, IsBody K → IsBody L → ∀ t ∈ Icc (0 : ℝ) 1,
  chordInt q K ^ (1 - t) * chordInt q L ^ t ≤ chordInt q (wulff id (interp (logSupp K) (logSupp L) t))

/-- `I_1(K) = π |K|`. -/
theorem IsBody.chordInt_one {K : Set Plane} (hK : IsBody K) : chordInt 1 K = Real.pi * (volume K).toReal := by
  sorry

/-- `I_3(K) = 3 |K|²`. -/
theorem IsBody.chordInt_three {K : Set Plane} (hK : IsBody K) : chordInt 3 K = 3 * (volume K).toReal ^ 2 := by
  sorry

/-- At the exponent `1` the hypothesis is the logarithmic Brunn–Minkowski inequality for the area. -/
theorem logBrunnMinkowski_one_iff : LogBrunnMinkowski 1 ↔ ∀ K L : Set Plane, IsBody K → IsBody L →
    ∀ t ∈ Icc (0 : ℝ) 1, (volume K).toReal ^ (1 - t) * (volume L).toReal ^ t ≤
      (volume (wulff id (interp (logSupp K) (logSupp L) t))).toReal := by
  sorry

/-- The hypotheses at the exponents `1` and `3` are equivalent. -/
theorem logBrunnMinkowski_three_iff : LogBrunnMinkowski 3 ↔ LogBrunnMinkowski 1 := by
  sorry

/-- A probability law on the exponents `[1, 3]`. -/
structure ExpLaw where
  law : Measure ℝ
  prob : IsProbabilityMeasure law
  mem : ∀ᵐ q ∂law, q ∈ Icc (1 : ℝ) 3

/-! ### The observation -/

/-- `η` represents the first variation of the averaged logarithmic chord integral at the body `K`, where the logarithm of
the support constraint is changed with the velocity `v`. -/
def IsFirstVariation (ν : Measure ℝ) (K : Set Plane) (η : Measure Dir) : Prop :=
  ∀ v : Dir → ℝ, Continuous v →
    HasDerivAt (fun t : ℝ => logChord ν (wulff id fun θ => logSupp K θ + t * v θ)) (∫ θ, v θ ∂η) 0

/-- Every planar body has exactly one normalized cone chord measure. -/
theorem existsUnique_firstVariation {K : Set Plane} (P : ExpLaw) (hK : IsBody K) :
    ∃! η : Measure Dir, IsProbabilityMeasure η ∧ IsFirstVariation P.law K η := by
  sorry

/-- The total mass of `|μ - ν|`. -/
noncomputable def tvDist {α : Type*} [MeasurableSpace α] (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] : ℝ :=
  ((μ.toSignedMeasure - ν.toSignedMeasure).totalVariation univ).toReal

/-! ### The three infima -/

/-- The quotients `‖η_K - η_L‖_TV / δ(K, L)`, where `η_K` and `η_L` are the observations of the two bodies. -/
def observedValues (ν : Measure ℝ) (κ : ℝ) : Set ℝ :=
  {r | ∃ (K L : Set Plane) (μ η : Measure Dir) (_ : IsProbabilityMeasure μ) (_ : IsProbabilityMeasure η),
    Admissible κ K L ∧ IsFirstVariation ν K μ ∧ IsFirstVariation ν L η ∧ r = tvDist μ η / logDist K L}

/-- The best constant of the inverse estimate in total variation for the averaged normalized cone chord measure. -/
noncomputable def bestConst (P : ExpLaw) (κ : ℝ) : ℝ := sInf (observedValues P.law κ)

/-- The midpoint deficit of `Φ`. -/
noncomputable def deficit (Φ : Set Plane → ℝ) (K L : Set Plane) : ℝ :=
  Φ (wulff id (interp (logSupp K) (logSupp L) (1 / 2))) - (Φ K + Φ L) / 2

/-- The quotients `8 J / δ²`. -/
def deficitValues (Φ : Set Plane → ℝ) (κ : ℝ) : Set ℝ :=
  {r | ∃ K L, Admissible κ K L ∧ r = 8 * deficit Φ K L / logDist K L ^ 2}

/-- `-∂²` at `0` of `Φ` on the polygons with logarithmic support numbers `c i + t * z i`. -/
noncomputable def curv (Φ : Set Plane → ℝ) {ι : Type} (u : ι → Dir) (c z : ι → ℝ) : ℝ :=
  -iteratedDeriv 2 (fun t : ℝ => Φ (wulff u fun i => c i + t * z i)) 0

/-- `G` is differentiable near `c` and its derivative is differentiable at `c`. -/
structure TwiceDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (G : E → ℝ) (c : E) : Prop where
  near : ∀ᶠ x in 𝓝 c, DifferentiableAt ℝ G x
  second : DifferentiableAt ℝ (fderiv ℝ G) c

/-- On polygons the averaged logarithmic chord integral is twice differentiable in the logarithmic support numbers. -/
theorem twiceDiffAt_polygon (P : ExpLaw) {ι : Type} [Fintype ι] {u : ι → Dir} {c : ι → ℝ} (hP : IsPolygon u c) :
    TwiceDiffAt (fun c' => logChord P.law (wulff u c')) c := by
  sorry

/-- The second variations on polygons with ratio larger than `κ` and velocities of half oscillation one. -/
def polygonValues (Φ : Set Plane → ℝ) (κ : ℝ) : Set ℝ :=
  {r | ∃ (ι : Type) (_ : Fintype ι) (u : ι → Dir) (c z : ι → ℝ),
    IsPolygon u c ∧ StrictRound κ (wulff u c) ∧ halfOsc z = 1 ∧ r = curv Φ u c z}

/-- **The three infima agree.** The best constant in the inverse estimate in total variation is the best constant in the
midpoint estimate and the smallest second variation over polygons. -/
theorem threeInfima {κ : ℝ} (P : ExpLaw) (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (hκ : 0 ≤ κ) (hκ1 : κ < 1) :
    (observedValues P.law κ).Nonempty ∧
      bestConst P κ = sInf (deficitValues (logChord P.law) κ) ∧
      bestConst P κ = sInf (polygonValues (logChord P.law) κ) := by
  sorry

/-- The pairing of the logarithmic velocity with the difference of the observations is at least `bestConst P κ * δ²`. -/
theorem bestConst_mul_le_pairing {K L : Set Plane} {κ : ℝ} (P : ExpLaw)
    (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (hκ : 0 ≤ κ)
    (hκ1 : κ < 1) (h : Admissible κ K L) {μ η : Measure Dir} [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    (hμ : IsFirstVariation P.law K μ) (hη : IsFirstVariation P.law L η) :
    bestConst P κ * logDist K L ^ 2 ≤
      ∫ θ, (logSupp L θ - logSupp K θ) ∂μ - ∫ θ, (logSupp L θ - logSupp K θ) ∂η := by
  sorry

/-! ### Dependence on the law -/

/-- The law concentrated at a single exponent. -/
noncomputable def ExpLaw.single (q : Icc (1 : ℝ) 3) : ExpLaw where
  law := Measure.dirac q
  prob := inferInstance
  mem := (ae_dirac_iff (p := fun x => x ∈ Icc (1 : ℝ) 3) measurableSet_Icc).2 q.2

instance (P : ExpLaw) : IsProbabilityMeasure P.law := P.prob

/-- The mixture `(1 - t) P + t Q` of two laws. -/
noncomputable def ExpLaw.mix (P Q : ExpLaw) (t : Icc (0 : ℝ) 1) : ExpLaw where
  law := ENNReal.ofReal (1 - t) • P.law + ENNReal.ofReal t • Q.law
  prob := ⟨by
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by linarith [t.2.2]) t.2.1]; simp⟩
  mem := ae_add_measure_iff.2 ⟨Measure.ae_smul_measure P.mem _, Measure.ae_smul_measure Q.mem _⟩

/-- The projection of the exponents onto `[1, 3]`. -/
noncomputable def expProj (q : ℝ) : Icc (1 : ℝ) 3 := projIcc 1 3 (by norm_num) q

/-- The best constant is a concave function of the law of the exponent. -/
theorem bestConst_concave {κ : ℝ} (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (P Q : ExpLaw) (t : Icc (0 : ℝ) 1)
    (hκ : 0 ≤ κ) (hκ1 : κ < 1) :
    (1 - t) * bestConst P κ + t * bestConst Q κ ≤ bestConst (P.mix Q t) κ := by
  sorry

/-- The best constants of the single exponents are integrable. -/
theorem integrable_bestConst {κ : ℝ} (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (P : ExpLaw)
    (hκ : 0 ≤ κ) (hκ1 : κ < 1) :
    Integrable (fun q => bestConst (ExpLaw.single (expProj q)) κ) P.law := by
  sorry

/-- The best constant of a law is at least the average of the best constants of the single exponents. -/
theorem integral_bestConst_le {κ : ℝ} (hBM : ∀ q ∈ Icc (1 : ℝ) 3, LogBrunnMinkowski q) (P : ExpLaw)
    (hκ : 0 ≤ κ) (hκ1 : κ < 1) :
    ∫ q, bestConst (ExpLaw.single (expProj q)) κ ∂P.law ≤ bestConst P κ := by
  sorry

/-- All laws carried by the exponents `1` and `3` have the same best constant. -/
theorem bestConst_endpoint {P Q : ExpLaw} (hP : ∀ᵐ q ∂P.law, q = 1 ∨ q = 3) (hQ : ∀ᵐ q ∂Q.law, q = 1 ∨ q = 3) (κ : ℝ) :
    bestConst P κ = bestConst Q κ := by
  sorry

end InverseConstants
