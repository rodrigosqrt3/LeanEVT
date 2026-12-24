# LeanEVT

Extreme value theory in Lean 4 and Mathlib.

The repository contains proofs of the Fisher–Tippett–Gnedenko and Pickands–Balkema–de Haan
theorems, and a formalization of the mathematical results of a master's dissertation on
non-stationary extreme value models with adaptive-LASSO covariate selection and marginal
(covariate-averaged) return levels. The dissertation's methods are implemented in the R
package margEVT.

## Contents

Extreme value theory:

- `FTGClassification`: Fisher–Tippett–Gnedenko. A non-degenerate limit of normalized maxima
  is a GEV distribution. The proof follows de Haan and Ferreira (2006), Theorem 1.1.3, through
  `FTGAffine`, `FTGQuantile`, `FTGTypes` (convergence of types), `FTGRealT` and
  `FTGFunctional`.
- `PBdH`, `PBdHConverse`: Pickands–Balkema–de Haan, both directions, with pointwise
  convergence of the normalized excess distribution (not the uniform version).
- `GEVLimit`: every GEV is a limit of normalized maxima, which makes Fisher–Tippett–Gnedenko
  an equivalence.
- `GEVMaxStable`, `GEVtoGPD`, `GPDQuantile`, `MRL`, `ExtremalIndex`, `ExtremalDependence`.
- `PoissonUnification`, `PoissonBlocks`, `PoissonLevels`: exceedance counts are binomial and
  converge to Poisson; the GEV law, the law of the r-th largest and the GPD law follow from the
  counts. Counts on equal disjoint time blocks and two level sets converge jointly to
  independent Poisson variables.

Dissertation-specific results:

- point-process likelihood and its relation to the GEV and GPD parameterizations
  (`NHPPLikelihood`, `PPEquivalence`, `ModifiedScale`);
- KKT conditions and BIC for the adaptive LASSO (`LassoKKT`, `KKTFarkas`, `AdaptiveBIC`,
  `PenaltyTransfer`), and the support lemma for the asymptotics of the estimator
  (`OracleSupport`);
- marginal return levels: existence, uniqueness, Jensen gap, Monte Carlo root and its central
  limit theorem, sensitivity (`ReturnLevel`, `JensenGap`, `JensenGapJoint`, `UniformMC`,
  `UniformLLNDeriv`, `MCRootCLT`, `MCRootSE`, `RootFinding`, `ConditionalRL`,
  `ImplicitSensitivity`, `IntegralC1`, `ImplicitSensitivityDominated`), and bounds from the mean
  and variance of the annual tail measure (`MomentLevel`);
- the VAR covariate model: stability, the MA(∞) representation, and the stationary solution,
  which is ergodic, unique, and a Gaussian process for Gaussian innovations (`VARStable`, `VARCompanion`,
  `VARPolyIdentity`, `VARMAInfinity`, `VARMAInfinityL2`, `ShiftErgodic`, `VARErgodic`,
  `VARUnique`, `VARGaussian`);
- residual diagnostics and evaluation (`Residuals`, `ResidualsIndep`, `PoissonCount`,
  `PoissonIncrements`, `Backtest`, `SimMetrics`, `BootstrapVariance`, `BootstrapT`, `WaitingTime`, `FiniteHorizonVar`);
- shape-parameter bounds (`ShapeBound`, `ShapeBoundGEV`).

Each file's header says what it proves and what it leaves out.

## Not formalized

- Convergence of the exceedance point process as a random measure. Only equal time blocks
  and two level sets are treated; Mathlib does not yet have Poisson processes.
- Domains of attraction (von Mises conditions, regular variation).

## Related work

- [kkytola/ExtremeValueProject](https://github.com/kkytola/ExtremeValueProject) (Lean)
- [lambdaclass/lean-extremevaluetheory](https://github.com/lambdaclass/lean-extremevaluetheory) (Lean)
- M. Hirata, *Extreme Value Theory*, Isabelle Archive of Formal Proofs

## Building

Lean and Mathlib `v4.37.0-rc2`.

```sh
lake exe cache get
lake build
```

`build_sequential.sh` compiles one module at a time, which helps on slow disks.

## License

Apache 2.0.
