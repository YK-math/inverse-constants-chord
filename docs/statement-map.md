# Statement map

Notation: `ν` is a probability law on the exponents `[1, 3]`, `Φ_ν(K) = ∫ log I_q(K) / (q + 1) dν(q)`, `η_K` is the first variation
of `Φ_ν` at `K`, and `δ` is half the oscillation of `log h_L - log h_K`. "Proved (BM)" means proved under the hypothesis
`∀ q ∈ [1, 3], LogBrunnMinkowski q`.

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
| Comparison of the constants of different laws | none | not formalized |
| The disk form at the frequency `j` is `diskCoeff j q`; its normalizing number is the potential of the disk | `diskForm_cos`, `disk_potential` | proved, not connected to `bestConst` |
| The averaged coefficients at the frequencies `2, 6, 10, …` determine the law between the end points | `lawSeparation` | proved, not connected to `bestConst` |
| The harmonic value of the coefficients is strictly concave in the law, and larger than the average over the exponents unless the law is identified with one exponent | `diskValue_strict`, `diskValue_gap` | proved, not connected to `bestConst` |
| The limit of the constant for `κ → 1` is the harmonic value of the coefficients | none | not formalized |
| Positivity, asymptotics for thin or nearly round bodies, extremal polygons | none | not formalized |
| Proof of `LogBrunnMinkowski q` for any `q` | none | not formalized |
