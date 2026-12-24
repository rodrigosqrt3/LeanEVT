#!/usr/bin/env bash
# Compile the modules one at a time by calling `lean` directly.
#
# `lake build` compiles several modules in parallel, each loading Mathlib; on a
# slow disk this can stall. Compiling sequentially avoids that.
#
# Usage: bash build_sequential.sh             # all modules
#        bash build_sequential.sh Backtest    # only the named modules
# Output: one line per module; full log in build_sequential.log.

set -u
cd "$(dirname "$0")"
LEAN="${LEAN:-lean}"
OUT=.lake/build/lib/lean/MargEVTFormal
mkdir -p "$OUT"

# LEAN_PATH: this project and all packages.
LP="$(cygpath -w "$(pwd)/.lake/build/lib/lean")"
for d in .lake/packages/*/.lake/build/lib/lean; do LP="$LP;$(cygpath -w "$(pwd)/$d")"; done
export LEAN_PATH="$LP"

# Same options as lakefile.toml.
OPTS=(-D relaxedAutoImplicit=false -D maxSynthPendingDepth=3 -D weak.linter.mathlibStandardSet=true)

# Topological order (dependencies first).
ORDER="Backtest BootstrapVariance GEVMaxStable ExtremalIndex FiniteHorizonVar GEVtoGPD
GPDQuantile ConditionalRL ExtremalDependence ReturnLevel ImplicitSensitivity IntegralC1 ImplicitSensitivityDominated JensenGap JensenGapJoint KKTFarkas LassoKKT AdaptiveBIC MCRootCLT UniformLLNDeriv
MCRootSE ModifiedScale PPEquivalence NHPPLikelihood PBdHExamples PenaltyTransfer Residuals
FTGAffine FTGFunctional FTGQuantile FTGTypes FTGRealT FTGClassification PBdHCore PBdH PBdHConverse GEVLimit PoissonUnification PoissonBlocks PoissonLevels ResidualsIndep PoissonCount PoissonIncrements ShapeBound ShapeBoundGEV UniformMC VARStable VARCompanion VARMAInfinity VARMAInfinityL2 ShiftErgodic VARErgodic VARUnique VARGaussian
VARPolyIdentity WaitingTime RootFinding MRL SimMetrics MomentLevel BootstrapT OracleSupport"
[ $# -gt 0 ] && ORDER="$*"

: > build_sequential.log
ok=0; fail=0
for m in $ORDER; do
  t0=$(date +%s)
  res=$("$LEAN" "${OPTS[@]}" "MargEVTFormal/$m.lean" -o "$OUT/$m.olean" -i "$OUT/$m.ilean" 2>&1)
  rc=$?
  dt=$(( $(date +%s) - t0 ))
  ne=$(printf '%s\n' "$res" | grep -c ': error')
  nw=$(printf '%s\n' "$res" | grep -c ': warning')
  ns=$(grep -cE '^\s*(sorry|admit)\b|\bsorry\b' "MargEVTFormal/$m.lean")
  printf '%-22s rc=%d %4ds  errors=%d warnings=%d sorry=%d\n' "$m" "$rc" "$dt" "$ne" "$nw" "$ns" | tee -a build_sequential.log
  { echo "===== $m"; printf '%s\n' "$res" | grep -v 'depends on axioms: \[propext, Classical.choice, Quot.sound\]'; } >> build_sequential.log
  if [ "$rc" -eq 0 ] && [ "$ne" -eq 0 ]; then ok=$((ok+1)); else fail=$((fail+1)); fi
done
echo "ok: $ok, failed: $fail" | tee -a build_sequential.log
