# Additional checks for Section 9 and Appendices C and D
Section 9.7 completes the main proof. Section 9.8 gives additional quantitative bounds. Appendix C.4 counts the poles and Appendix D gives a separate two-step estimate. Keep this directory beside Proof/ to reproduce the comparisons. Use a fresh working copy for builds.

## Reproduce the independent check

Use Linux or a similar environment with Bash, GNU core utilities and Python 3.10 or newer, without Python optimization. Start in the directory containing this README.

~~~sh
sha256sum -c SHA256SUMS
python3 check_sources.py
python3 CMP-Uniform-Check.py
python3 probes.py
python3 independent.py
python3 independent.py --short
~~~

CMP-Uniform-Check.py checks the trial vector, its relative surplus used in Section 9.8, all 498 rational losses, the exponential estimates and the original finite comparisons. Its output is recorded in logs/uniform-log.txt. It uses only the Python standard library.

The separate program independent.py imports no code from the paper. It reads only the integer lists in Standalone/RootTable.lean and Standalone/GapGrid.lean. The short run reads just the first list. Both use directed rounding of signed Schur pivots on a dyadic grid at 112 bits, aborting on a possible zero pivot. This method shares the Jacobi identification of Section 4. It bypasses the shooting and Bessel series evaluations. Original pair screening uses exact fractions. The column computation combines integer numerator and denominator factors before a single rounding. The realizable scores use the separate Schur calculation. The diagnostic local counts are in ../Proof/CMP-Referee-9.4/evidence/blocks.csv.

The sign controls, the 152/153 transition and examples where the one-step variant fails are in probes.py. The constant-gap control in independent.py intentionally fails to close 69 original pairs. An inconclusive sufficient inequality is no counterexample.

## Kernel checks using Lean 4.19.0 with its standard library

Use a Lean 4.19.0 distribution including leanc and the C toolchain. The lean-toolchain file pins the version for elan. No Mathlib project is needed for these commands.

~~~sh
bash Standalone/run.sh
(
  cd Standalone
  export LEAN_PATH="$PWD"
  lean -DwarningAsError=true -o TightGrid.olean TightGrid.lean
  lean --run Runtime.lean
)
bash Standalone/short.sh
~~~

The first command checks the original integer predicates and table proofs. It uses three concurrent Lean processes by default. Set JOBS=1 for a lower memory footprint. In this run it took about 14 minutes. The extracted RootTable replaces analytic imports with the needed natural-number definitions. The Lean standard library supplies the rest. The audit rebuilds 23 source modules unchanged, including all 18 TablePiece modules. The script check_sources.py validates those files and three analytic imports byte for byte against the original archive. It also checks regeneration of the extracted RootTable and TwoStep modules in a temporary directory.

- FiniteAudit.coverage proves the finite predicate disjunction for every admissible noncubic pair. Its reported axioms are propext and Quot.sound. The reported dependencies of integer_tests and tail_rate contain no axioms. See logs/leancheck-log.txt.
- TightGrid.both checks the strengthened integer shooting tests. Runtime.lean independently tallies the original comparisons at execution time.
- TwoStep.gap_checks and TwoStep.peak_checks are kernel decisions for the 314 speed tests and two individual score values. The 58,691-block scan is compiled code. Its peak is for all blocks. Python establishes which blocks are realized. See logs/short-log.txt.

## Analytic checks using Mathlib v4.19.0

These steps are independent of Standalone/run.sh. With a configured Lean 4.19.0 and Mathlib v4.19.0 project and its imports built or cached, run the following from that project. Change the first line to the location of this extracted kit.

~~~sh
kit=/absolute/path/to/Addendum
lake env bash "$kit/Analytic/run.sh"
lake env bash "$kit/Analytic/shoot.sh"
~~~

The scripts convert relative LEAN_PATH entries before changing directories. In this review the scripts ran with the toolchain and Mathlib cache on explicit absolute paths. The second script regenerates RootData.lean and TightData.lean from the standalone files using Mathlib's Nat notation. Use a clean directory for each project, as the standalone names overlap with the original project.

- Imports, Inertia and Interpolate reproduce selected original analytic files.
- FiniteCS proves the sum-of-squares estimate, its countable version and the abstract implication to positivity with explicit operator and mass hypotheses.
- RatioChecks handles the integer-to-real rounding inequality, the strict screen, the scalar potential comparison and monotonicity of odd powers. Power proves the quantitative scalar version for arbitrary real inputs.
- Shooting adapts IntegerShooting to the explicit assumptions in FiniteShoot.Model. They are the positivity of the root, the initial zero, subsequent positivity, decay and recurrence from RootOrder and FirstRoots. Theorems improved and room use the stronger integer tests. This isolated build does not reconstruct the Bessel instance. The application of the scalar lower bound to the compressed operator is on paper.
- logs/analytic-log.txt and logs/shoot-log.txt give the axiom reports. The only reported axioms are drawn from propext, Quot.sound and Classical.choice. The high-level two-step theorem is not formalized end to end.

