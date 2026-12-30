#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
export LEAN_NUM_THREADS=1
lean --version
for file in Imports Transfer Estimates Slit Leakage Combined Width Gap Quant Spacing Rigidity Expansion Critical Flip Transition Edge Cells Inertia Narrow Ten OrderFive Cubic Caps Envelopes Factors Interpolate Threshold Bridge Pairs AllLoss Cheb Products Cardinal Mass Assembly RootData Balls Spherical Lommel CompactMode Jacobi Resolution Green Sections Legendre FourierStep Compression PolySpan Concrete Finish RootMass Geometry Jets Endpoint LegNorm LegBasis LegDensity Physical FourierConclusion Check6 BesselODE SturmComparison RootGaps RootOrder FirstRoots TrialVector RootBlocks ConcreteGeometry Growing CubicFlux CubicSquare CubicPower AnalyticRange EndpointShift MixedEndpoint SectionTheorem PhasePolynomial IndependentJets MixedGram Check7 FactorJets PurePhase BoundaryWave ClearedColumns RowTest HermiteMap PlaneWave BesselTransform PureEndpoint WaveSpace AllSplits HermiteData RolleStep CountZeros RolleFlag CriticalWindow Trigonometric IntegerShooting RootTable FiniteGeometry CountTable ClassicalCMP Check8 GapGrid IntervalTest LocalSpacing PoleFrame BoxBounds BoxCheb BoxCardinal BoxMass SeriesLoss Location BoxCompression TablePiece0 TablePiece1 TablePiece2 TablePiece3 TablePiece4 TablePiece5 TablePiece6 TablePiece7 TablePiece8 TablePiece9 TablePiece10 TablePiece11 TablePiece12 TablePiece13 TablePiece14 TablePiece15 TablePiece16 TablePiece17 TableDone FullCMP Intervals Unisolvence Statement Check; do
  echo "Checking $file.lean"
  lean -DwarningAsError=true -o "$file.olean" "$file.lean"
done
