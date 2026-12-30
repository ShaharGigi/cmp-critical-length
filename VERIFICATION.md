# Lean verification · 29 December 2026

**Passed** on Linux x86-64 with Lean 4.19.0 (6caaee842e94) and Mathlib v4.19.0. The source tree under `anc/` is unchanged. [Full build and replay transcript](verification/full.log).

## What ran

A clean extraction supplied the CMP sources. The run used the installed pinned Lean binary and an explicit LEAN_PATH to cached Mathlib dependencies, compiling 44 missing Mathlib modules from source. This substitutes for the network setup in the full wrapper. No prebuilt CMP objects were used. From `anc/Proof/` the build executed

```bash
bash CMP-Referee-9.4/audit/verify.sh
bash Scaled/lean/verify.sh "$PWD/CMP-Referee-9.4"
```

The original 138 modules compiled with warnings treated as errors. The scripts compared the new transcripts against the archived evidence, including the statement, Wronskian, endpoint and finite refinement checks. For a standard rebuild see [the verification instructions](anc/Proof/README.md).

| Same-kernel replay | Modules | Checked declarations | Unsafe or partial records skipped |
| --- | ---: | ---: | ---: |
| Core plus four audit modules | 142 | 2,291 | 836 |
| [Oscillatory Hankel](verification/osc-kernel-log.txt) | 17 | 389 | 1,392 |
| [Hermite–Lindemann](verification/hl-kernel-log.txt) | 6 | 30 | 0 |
| Scaling | 1 | 13 | 0 |

The core replay excluded 13 unsafe axiom records among the skipped records and rejected any new safe local axiom. The reported dependencies of `Referee.critical_length_thm`, `CMP9.critical_length`, `CMP9.cmp`, `CMP9.all_hermite` and `CMP9.interpolation_theorem` are exactly `propext`, `Quot.sound` and `Classical.choice`.

## Separate addendum checks

The [analytic and shooting scripts](verification/analytic.log) passed. During the [parallel standalone build](verification/stand.log), the system killed one process. A [serial retry](verification/retry.log) compiled TablePiece15, TableDone and FiniteAudit successfully. Together these runs cover all 18 table pieces. [TightGrid, Runtime and TwoStep](verification/extras.log) also passed. The compiled TwoStep and runtime outputs are computational checks. See [the addendum](anc/Addendum/README.md) for the scope of each test.

## Interpretation

Replay uses the same Lean kernel. Readers should compare the [definitions](anc/Proof/CMP-Referee-9.4/audit/Textbook.lean) and [correspondence](anc/Proof/CMP-Referee-9.4/audit/Correspondence.lean) with Theorem 1.1. The checks do not certify every prose argument, novelty or peer review. This report covers the original 29 December build. The 30 December manuscript revision is described in the [version history](README.md#version-history). See the [147-module replay](INDEPENDENT.md) for subsequent checks.
