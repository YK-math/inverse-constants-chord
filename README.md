# Three infima for mixtures of planar cone chord measures: a partial formalization assuming the logarithmic Brunn–Minkowski inequality

A Lean 4 proof that the best constant of an inverse estimate in total variation for planar cone chord measures equals the best
constant of a midpoint estimate and the smallest second variation over polygons. **The logarithmic Brunn–Minkowski inequality
for chord integrals is a hypothesis of this theorem, not something proved here.** This is a partial formalization of a longer
manuscript; see "What is not proved".

## Result

For an origin-symmetric convex body `K` in the plane let `I_q(K)` be the integral of the `q`-th power of the chord length over
all lines. For a probability law `ν` on the exponents `[1, 3]` put `Φ_ν(K) = ∫ log I_q(K) / (q + 1) dν(q)`.

`InverseConstants.existsUnique_firstVariation` (no hypothesis). The first variation of `Φ_ν` at `K` in the logarithm of the
support constraint is represented by exactly one measure `η_K` on the undirected normal directions, and it is a probability
measure. It is the average over `ν` of the normalized cone chord measures.

Let `δ(K, L)` be half the oscillation of `log h_L - log h_K`, where `h` is the support function. For `0 ≤ κ < 1` consider all
pairs of bodies with `min h ≥ κ max h` that are not dilates of each other, and let `T_ν(κ)` be the infimum of
`‖η_K - η_L‖ / δ(K, L)`, where the norm is the total mass of `|η_K - η_L|`.

`InverseConstants.threeInfima`. Assume the logarithmic Brunn–Minkowski inequality for `I_q`, for every `q ∈ [1, 3]`. Then
`T_ν(κ)` is equal to

- the infimum of `8 J(K, L) / δ(K, L)²`, where `J` is the midpoint deficit of `Φ_ν` along the logarithmic interpolation, and
- the infimum of `-(d²/dt²) Φ_ν` at `t = 0` over polygons with `min h > κ max h` whose logarithmic support numbers move with a
  velocity of half oscillation one. The polygon and the velocity are the same for all exponents.

Further theorems, under the same hypothesis:

- `bestConst_mul_le_pairing`: `T_ν(κ) δ(K, L)²` is at most the pairing of `log h_L - log h_K` with `η_K - η_L`.
- `bestConst_concave`, `integral_bestConst_le`: `T_ν(κ)` is concave in `ν` and is at least the average of `T_q(κ)` over `ν`.

Further theorems without a hypothesis:

- `twiceDiffAt_polygon`: `Φ_ν` is twice differentiable in the logarithmic support numbers of a polygon.
- `IsBody.chordInt_one`, `IsBody.chordInt_three`: `I_1(K) = π |K|` and `I_3(K) = 3 |K|²`.
- `logBrunnMinkowski_one_iff`, `logBrunnMinkowski_three_iff`: at the exponents `1` and `3` the hypothesis is the logarithmic
  Brunn–Minkowski inequality for the area.
- `bestConst_endpoint`: all laws carried by the exponents `1` and `3` have the same `T_ν(κ)`.

## What is not proved

- **The hypothesis.** `LogBrunnMinkowski q` is assumed for all `q ∈ [1, 3]`. For `q = 1` and `q = 3` it is the planar theorem of
  Böröczky, Lutwak, Yang and Zhang. For `1 < q < 3` it is Theorem 1.2 of a preprint of Liu, Lu and Sun, which uses the
  logarithmic Brunn–Minkowski inequality for volumes from a preprint of OpenAI. Neither preprint has been checked here.
- **The value of the constant.** Nothing is proved about the size of `T_ν(κ)` except `T_ν(κ) ≥ 0`. In particular, positivity for
  `κ > 0`, the behaviour as `κ → 0` or `κ → 1`, and extremal polygons are not formalized.
- **Comparison of laws.** It is not proved here that `T_ν` is smallest for the laws carried by `{1, 3}`, or that other laws give a
  strictly larger constant. The theorem `bestConst_endpoint` only says that these laws agree with each other.
- Only the plane, only origin-symmetric bodies, only exponents in `[1, 3]`.
- The measures are normalized to mass one. Nothing is claimed for unnormalized chord measures or for unknown laws `ν`.

## Additional results that are not connected to the theorem

The files `Moments.lean`, `LawSeparation.lean`, `DiskValue.lean`, `DiskKernel.lean` and `DiskPotential.lean` treat the quadratic form
that is expected to describe the limit `κ → 1`. They prove, without the logarithmic Brunn–Minkowski hypothesis: the weight of this
form at the frequency `j` (`diskForm_cos`); that the averages of the weights at the frequencies `2, 6, 10, …` determine the law `ν`
between the end points (`lawSeparation`); and that the number `L(ν) = (2 ∑ 1 / C)⁻¹` formed from these averages is strictly concave
in `ν` and strictly larger than the average of its values at single exponents, unless `ν` is identified with one exponent
(`diskValue_strict`, `diskValue_gap`). **It is not proved here that `T_ν(κ)` tends to `L(ν)`**, nor that `L(ν)` is the infimum of the
form over all velocities. So nothing about `T_ν(κ)` follows from these files.

## Relation to earlier work

- E. Lutwak, D. Xi, D. Yang and G. Zhang, *Chord measures in integral geometry and their Minkowski problems*, Comm. Pure Appl.
  Math. 77 (2024), 3277–3330 ([doi:10.1002/cpa.22190](https://doi.org/10.1002/cpa.22190),
  [arXiv:2502.08082](https://arxiv.org/abs/2502.08082)), introduced chord measures and cone chord measures and computed the
  first variation of chord integrals. The planar case that is needed here is proved in this repository directly.
- K. J. Böröczky, E. Lutwak, D. Yang and G. Zhang, *The log-Brunn–Minkowski inequality*, Adv. Math. 231 (2012), 1974–1997
  ([doi:10.1016/j.aim.2012.07.015](https://doi.org/10.1016/j.aim.2012.07.015)): the hypothesis at `q = 1` and `q = 3`.
- Y. Liu, X. Lu and Q. Sun, *A unified approach to logarithmic Brunn–Minkowski inequalities and logarithmic Minkowski problems for
  geometric functionals* ([arXiv:2611.33043](https://arxiv.org/abs/2611.33043)), Theorem 1.2: the hypothesis for `1 < q < 3`.

## Method

- **Concentration on two normals.** On a polygon the second variation is a positive semidefinite form. At a minimizer among the
  velocities of half oscillation one, its gradient is carried by two normals, one where the velocity is largest and one where
  it is smallest. (`TwoNormals.lean`)
- **From polygons to all pairs.** Along the logarithmic interpolation of two bodies, a finite net of directions gives polygons,
  and the constraints that are not active only help. This gives the estimate for the pairing and for the midpoint. (`Lower.lean`)
- **From pairs to polygons.** A polygon and its small deformations with the minimal velocity realize the second variation in both
  other infima. (`Upper.lean`, `Infima.lean`)
- **The chord integrals.** The derivative of the chord length and the domination that allows differentiation under the integral
  give the cone chord measure; an explicit formula for the edges gives the second derivative on polygons.
  (`FirstVar.lean`, `ConeChord.lean`, `Edge.lean`, `PolygonGrad.lean`)
- **The endpoint exponents.** Polar coordinates around the points of `K`. (`Plane.lean`, `Area.lean`)

## How to check

`lake exe cache get`, then `lake build`. The only warnings are the intended `sorry`s in `Challenge.lean`.
`scripts/verify-comparator.sh` compares `Solution.lean` with `Challenge.lean` and replays the proof in three kernels (Linux with
`bwrap`). The versions of Lean and Mathlib are fixed in `lean-toolchain` and `lake-manifest.json`.

## Files

- `Challenge.lean`: the definitions and the statements, for reading.
- `Solution.lean`: the same statements, proved from the development.
- `InverseConstants/`: the development, using only Mathlib. `Defs.lean` contains the definitions of `Challenge.lean`.
- `InverseConstants/Comparison.lean`: an elementary inequality for the comparison of laws, which is not used in the theorems above.
- `docs/statement-map.md`: which parts of the mathematical argument correspond to which Lean statements.
- `comparator.json`, `formalization.yaml`: verification settings and metadata.

The proofs use only the axioms `propext`, `Quot.sound`, and `Classical.choice`; `native_decide` is not used.

## How this was produced

Author and maintainer: Yoshitsugu Kojima ([ORCID 0009-0001-7629-4055](https://orcid.org/0009-0001-7629-4055)).

The informal statements and proofs come from unpublished notes that were generated with AI systems at the request of the author.
Claude Opus 5.6 (Anthropic) wrote the Lean statements and proofs and prepared this repository. No human expert has reviewed the
work, and it has not been peer reviewed.

## Licence

Apache-2.0. See `LICENSE`.
