# Statement map

Notation: `ν` is a probability law on the exponents `[1, 3]`, `Φ_ν(K) = ∫ log I_q(K) / (q + 1) dν(q)`, `η_K` is the first variation
of `Φ_ν` at `K`, and `δ` is half the oscillation of `log h_L - log h_K`. "Proved (BM)" means proved under the hypothesis
`∀ q ∈ [1, 3], LogBrunnMinkowski q`. "Proved (BM, BM4)" means that `VolumeLogBrunnMinkowski 4`, the logarithmic Brunn–Minkowski
inequality for volumes in dimension four, is a second hypothesis. The rows from "Absorption" on are not compared by Comparator.

| Mathematical step | Lean | Status |
|---|---|---|
| Origin-symmetric convex body, support function, Wulff shape, chord integral | `IsBody`, `supp`, `wulff`, `chordInt` | definition |
| `I_1(K) = π \|K\|`, `I_3(K) = 3 \|K\|²` | `IsBody.chordInt_one`, `IsBody.chordInt_three` | proved |
| `Φ_ν` has a first variation; it is one probability measure on undirected normals | `existsUnique_firstVariation` | proved |
| `Φ_ν` is twice differentiable in the logarithmic support numbers of a polygon | `twiceDiffAt_polygon` | proved |
| Logarithmic Brunn–Minkowski inequality for `I_q` | `LogBrunnMinkowski` | hypothesis |
| At `q = 1` and `q = 3` this is the inequality for the area | `logBrunnMinkowski_one_iff`, `logBrunnMinkowski_three_iff` | proved |
| A minimizer of a semidefinite form over half oscillation one has its gradient on two indices | `twoNormals`, `exists_minimizer` | proved |
| Total variation, midpoint, and polygonal infimum agree | `threeInfima` | proved (BM) |
| Lower bound for the pairing of `log h_L - log h_K` with `η_K - η_L` | `bestConst_mul_le_pairing` | proved (BM) |
| The constant is concave in the law | `bestConst_concave` | proved (BM) |
| The constant is at least the average over the exponents | `integrable_bestConst`, `integral_bestConst_le` | proved (BM) |
| Laws carried by `{1, 3}` have the same constant | `bestConst_endpoint` | proved |
| Absorption of the negative error in the lower comparison of two laws (an inequality for real numbers) | `absorbLower` | proved, not used |
| Quadratic form of the area for a general body; lower bound for the second variation of the area; a polygon with a small one is close to a parallelogram | `IsBody.angForm_supp`, `curv_area_ge`, `exists_parallel_lin` | proved; proved (BM) for the last two |
| Comparison of the deficit for the exponent `q` with the deficit of the area | `exists_mul_deficit_le`, `exists_deficit_le`, `exists_compare`, `exists_compare_law` | proved (BM, BM4); the upper half `exists_deficit_le` proved (BM) |
| Degree of the constant for the area | `bestConst_area_degree` | proved (BM) |
| Degree of the constant for every law | `bestConst_degree` | proved (BM, BM4) |
| Disk form at the frequency `j`; its normalizing number is the potential of the disk | `diskForm_cos`, `disk_potential`, `ExpLaw.green_le` | proved |
| The averaged coefficients at the frequencies `2, 6, 10, …` determine the law between the end points | `lawSeparation` | proved |
| The series value is strictly concave in the law, and larger than the average over the exponents | `diskValue_strict`, `diskValue_gap` | proved |
| Limit of the constant for `κ → 1`, and the strict gap for a fixed law | `tendsto_bestConst`, `eventually_gap` | proved (BM) |
| Common rectangle for all laws, and at the critical ratio | `bestConst_le_boxAvg`, `bestConst_le_boxAvg_crit` | proved (BM) |
| Upper end `q → 3`: relative asymptotics uniformly in the ratio | `exists_high_uniform`, `exists_bestConst_high` | proved (BM, BM4) |
| Lower end `q → 1`: the sharp lower bound for thin bodies | `thinLowBound_two_div_pi`, `ThinLowBound.uniform` | proved (BM, BM4) |
| Laws near the two ends: two principal terms | `exists_bestConst_ends_le`, `exists_bestConst_ends_le_crit`, `exists_bestConst_ends_asymp` | upper bounds proved (BM); both sides proved (BM, BM4) |
| The mean of the constants of the exponents gives the relative asymptotics near the ends | `exists_bestConst_le_integral` | proved (BM, BM4) |
| The mean exponent does not determine the constant | `tendsto_pair_div_point_atTop`, `tendsto_lowPair_div_point_atTop`, `tendsto_endsLaw` | proved (BM, BM4) |
| Cubic lower bound for the area at the critical ratio | `logDist_cube_le`, `exists_shape_cube_le` | proved (BM) |
| Derivative distance against deficit, oscillation and dual norm | `exists_shape_compare`, `exists_dualNorm_le` | proved (BM) |
| The stability estimate and the inverse estimates | `exists_stability`, `exists_inverse_dualNorm`, `exists_smul_of_observation_eq` | proved (BM, BM4) |
| Failure of uniqueness below the critical ratio; the square root at the critical ratio is optimal | `exists_same_observation`, `exists_critical_pair` | proved |
| An unknown law cannot be recovered | `exists_unknown_law` | proved |
| The sharp shift below the critical ratio and its expansion | none | not formalized |
| Proof of `LogBrunnMinkowski q` for any `q`, and of `VolumeLogBrunnMinkowski 4` | none | not formalized |
