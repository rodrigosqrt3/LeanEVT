# LeanEVT

Extreme value theory in Lean 4 / Mathlib: the Fisher–Tippett–Gnedenko and Pickands–Balkema–de Haan theorems, and a formalization of the theory behind a master's dissertation on
**non-stationary extreme value models with adaptive-LASSO covariate selection** and
**marginal (covariate-averaged) return levels**, implemented in the R package
margEVT.

58 modules, all compiling with **no errors and no `sorry`**.

## Headline results

| Theorem | Module | Statement |
|---|---|---|
| Fisher–Tippett–Gnedenko | `FTGClassification` | `fisher_tippett_gnedenko : IsMaxLimit G → ∃ μ σ ξ, 0 < σ ∧ ∀ x, G x = gevCDF μ σ ξ x` |
| Pickands–Balkema–de Haan (domain of attraction ⇒ GPD excesses) | `PBdH` | `pickands_balkema_de_haan`: with scale `s(u) = σ·a_⌊1/(1−F u)⌋`, `(1 − F(u + s(u)x)) / (1 − F u) → (1 + ξx)^(−1/ξ)` as `F u → 1`, with the same `ξ` as the GEV limit |
| Pickands–Balkema–de Haan, converse (GPD excesses ⇒ domain of attraction) | `PBdHConverse` | `domain_of_attraction_of_excess`: if `(1 − F(u + s(u)x)) / (1 − F u) → (1 + ξx)^(−1/ξ)` as `F u ↑ 1`, then `F(aₙx + bₙ)ⁿ → exp(−(1 + ξx)^(−1/ξ))` for some `aₙ > 0`, `bₙ` |
| Convergence of types (Khintchine) | `FTGTypes` | `convergence_of_types` |

`#print axioms` (end of `PBdH.lean`): both theorems depend only on `propext`,
`Classical.choice` and `Quot.sound`.

The FTG proof follows de Haan & Ferreira (2006), Thm 1.1.3, in six steps: affine type
uniqueness (`FTGAffine`), quantile convergence (`FTGQuantile`), convergence of types
(`FTGTypes`), max-stability for real `t > 0` with measurable norming (`FTGRealT`), the
Cauchy-type functional equations (`FTGFunctional`) and the classification (`FTGClassification`).
See `FTG_PLANO.md` (in Portuguese) for the roadmap.

`IsMaxLimit G` is the textbook hypothesis: `G` is a non-degenerate distribution function and
`F(aₙx + bₙ)ⁿ → G(x)` at every continuity point of `G`, for some distribution function `F`
and constants `aₙ > 0`, `bₙ`. `gevCDF` is the GEV distribution function with the usual
conventions outside the support (`GEVMaxStable`).

## Dissertation-specific results

Each module states the equation or proposition of the dissertation it verifies. Among them:

- point-process likelihood and its equivalence with the GEV/GPD parameterisations
  (`NHPPLikelihood`, `PPEquivalence`, `GEVtoGPD`, `ModifiedScale`);
- KKT conditions of the adaptive LASSO with smoothed penalty and the BIC (`LassoKKT`,
  `KKTFarkas`, `AdaptiveBIC`, `PenaltyTransfer`);
- marginal return levels: existence, uniqueness, Jensen gap (including the joint convexity of
  the intensity in `(μ, log σ)`, `JensenGapJoint`), Monte Carlo root and its CLT
  (`ReturnLevel`, `JensenGap`, `UniformMC`, `MCRootCLT`, `MCRootSE`, `RootFinding`,
  `ImplicitSensitivity`, `ConditionalRL`), including differentiation under the integral sign
  for the sensitivity of the marginal return level (`IntegralC1`, `ImplicitSensitivityDominated`);
- stability of the VAR covariate generator (`VARStable`, `VARCompanion`, `VARMAInfinity`,
  `VARPolyIdentity`), with L² convergence of the MA(∞) series for i.i.d. square-integrable
  innovations (`VARMAInfinityL2`); the stationary MA(∞) solution is a measurable factor of the
  i.i.d. shift, so its trajectory law is stationary and **ergodic** (`ShiftErgodic`:
  the Bernoulli shift on `ℤ → E` is ergodic, via cylinder mixing; `VARErgodic`:
  `var_ergodic`, 0–1 law for shift-invariant events), and it is the **unique** stationary
  solution: any a.s. solution of the recursion with identically distributed marginals equals it
  a.s. (`VARUnique`, `var_stationary_unique`); with i.i.d. Gaussian innovations it is Gaussian
  (`VARGaussian`, `ma_hasGaussianLaw`), via a general lemma: an a.s. and L¹ limit of real
  Gaussian variables is Gaussian (`hasGaussianLaw_of_tendsto`);
- the **Poisson picture** that unifies the extreme-value results (`PoissonUnification`): the
  number of exceedances of `aₙz + bₙ` by `n` i.i.d. variables is exactly binomial and converges
  to Poisson with mean `(1 + ξz)^(−1/ξ)`; the GEV law (no exceedance), the r-largest law (fewer
  than `r` exceedances) and the GPD law of excesses (ratio of intensities) all follow from it;
  counts in disjoint time blocks are independent and converge jointly to independent Poisson
  variables (`PoissonBlocks`, `two_blocks_poisson`, and `blocks_poisson` for any finite number of
  blocks — the independent-increments property of the limiting Poisson process); counts in
  disjoint level bands have a trinomial law and converge to independent Poisson variables with
  means `Λ(z₂)` and `Λ(z₁) − Λ(z₂)` (`PoissonLevels`, `joint_law`, `tri_tendsto`, `levels_poisson`); on a grid of rectangles (K time blocks × two level bands) the counts converge
  jointly to independent Poisson variables (`rectangles_poisson`), i.e. the finite-dimensional laws
  of the limiting Poisson process on the grid;
- the time-change construction of the NHPP gives Poisson counts: with i.i.d. `Exp(1)` gaps the
  arrival times have the Gamma (Erlang) distribution function, and
  `P(t_k ≤ t < t_{k+1}) = e^{−Λ(t)} Λ(t)^k / k!` (`PoissonCount`, `arrival_cdf`,
  `nhpp_count_poisson`);
- diagnostics and evaluation: residuals, PIT and binomial backtest, simulation metrics
  (`Residuals`, `ResidualsIndep`, `Backtest`, `SimMetrics`, `BootstrapVariance`);
- extremal index and extremal dependence (`ExtremalIndex`, `ExtremalDependence`), GPD quantiles
  and mean residual life (`GPDQuantile`, `MRL`), shape bounds (`ShapeBound`, `ShapeBoundGEV`).

## What is *not* formalized

Gaps are declared in each module's header. The main ones:

- convergence of the point process of exceedances as a random measure: only finite grids of
  rectangles of the time × level plane are done (Mathlib has no Poisson process yet);
- the residual time-rescaling result is proved for the time-change construction of the NHPP
  (`ResidualsIndep`), whose counts are shown to be Poisson(`Λ(t)`) (`PoissonCount`); independence
  of its counts over disjoint intervals, i.e. full equivalence with the textbook definition of
  an NHPP, is argued but not formalized.

Asymptotic theory of the MLE and oracle properties of the adaptive LASSO are not claimed by
the dissertation for this model and are not formalized.

## Related work

Fisher–Tippett–Gnedenko has been formalized independently elsewhere:
[lambdaclass/lean-extremevaluetheory](https://github.com/lambdaclass/lean-extremevaluetheory)
(Lean) and M. Hirata's *Extreme Value Theory* entry in the Isabelle AFP. The proof here was
written separately and shares no code with them.

## Building

Lean `v4.37.0-rc2`, Mathlib `v4.37.0-rc2` (see `lean-toolchain`, `lakefile.toml`).

```sh
lake exe cache get
lake build
```

On slow disks, `bash verificar.sh` compiles the modules one at a time and writes
`verificar.log` (`bash verificar.sh PBdH` for a single module).

## License

Apache 2.0, the same as Mathlib.
