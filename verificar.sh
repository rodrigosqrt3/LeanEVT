#!/usr/bin/env bash
# Verifica todos os módulos, um de cada vez, chamando o `lean` diretamente.
#
# Por que não `lake build`: o projeto está num HD mecânico, e o `lake` compila
# vários módulos em paralelo; cada um carrega o Mathlib inteiro (~8.700
# arquivos .olean), e a disputa por disco e memória faz tudo travar. Em
# sequência, o primeiro módulo demora (cache frio) e os seguintes são rápidos.
#
# Uso (Git Bash):  bash verificar.sh            # todos os módulos
#                  bash verificar.sh Backtest   # só os módulos nomeados
# Saída: uma linha por módulo e o log completo em verificar.log.

set -u
cd "$(dirname "$0")"
LEAN="${LEAN:-/d/lean/elan/toolchains/leanprover--lean4---v4.37.0-rc2/bin/lean.exe}"
OUT=.lake/build/lib/lean/MargEVTFormal
mkdir -p "$OUT"

# LEAN_PATH: o próprio projeto e todos os pacotes.
LP="$(cygpath -w "$(pwd)/.lake/build/lib/lean")"
for d in .lake/packages/*/.lake/build/lib/lean; do LP="$LP;$(cygpath -w "$(pwd)/$d")"; done
export LEAN_PATH="$LP"

# Mesmas opções do lakefile.toml.
OPTS=(-D relaxedAutoImplicit=false -D maxSynthPendingDepth=3 -D weak.linter.mathlibStandardSet=true)

# Ordem topológica (dependências antes de quem as importa).
ORDER="Backtest Basic BootstrapVariance GEVMaxStable ExtremalIndex FiniteHorizonVar GEVtoGPD
GPDQuantile ConditionalRL ExtremalDependence ReturnLevel ImplicitSensitivity IntegralC1 ImplicitSensitivityDominated JensenGap JensenGapJoint KKTFarkas LassoKKT AdaptiveBIC MCRootCLT UniformLLNDeriv
MCRootSE ModifiedScale PPEquivalence NHPPLikelihood PBdHExamples PenaltyTransfer Residuals
FTGAffine FTGFunctional FTGQuantile FTGTypes FTGRealT FTGClassification PBdHCore PBdH PBdHConverse PoissonUnification PoissonBlocks PoissonLevels ResidualsIndep PoissonCount ShapeBound ShapeBoundGEV UniformMC VARStable VARCompanion VARMAInfinity VARMAInfinityL2 ShiftErgodic VARErgodic VARUnique VARGaussian
VARPolyIdentity WaitingTime RootFinding MRL SimMetrics"
[ $# -gt 0 ] && ORDER="$*"

: > verificar.log
ok=0; fail=0
for m in $ORDER; do
  t0=$(date +%s)
  res=$("$LEAN" "${OPTS[@]}" "MargEVTFormal/$m.lean" -o "$OUT/$m.olean" -i "$OUT/$m.ilean" 2>&1)
  rc=$?
  dt=$(( $(date +%s) - t0 ))
  ne=$(printf '%s\n' "$res" | grep -c ': error')
  nw=$(printf '%s\n' "$res" | grep -c ': warning')
  ns=$(grep -cE '^\s*(sorry|admit)\b|\bsorry\b' "MargEVTFormal/$m.lean")
  printf '%-22s rc=%d %4ds  erros=%d avisos=%d sorry=%d\n' "$m" "$rc" "$dt" "$ne" "$nw" "$ns" | tee -a verificar.log
  { echo "===== $m"; printf '%s\n' "$res" | grep -v 'depends on axioms: \[propext, Classical.choice, Quot.sound\]'; } >> verificar.log
  if [ "$rc" -eq 0 ] && [ "$ne" -eq 0 ]; then ok=$((ok+1)); else fail=$((fail+1)); fi
done
echo "módulos ok: $ok, com falha: $fail" | tee -a verificar.log
