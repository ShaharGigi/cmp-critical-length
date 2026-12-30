# Lean verification for the critical length manuscript

Start with the mathematical statement. The source file [Textbook.lean](CMP-Referee-9.4/audit/Textbook.lean) is short and imports only Mathlib. It defines the function space, finite witnesses for multiplicities, Hermite data, the supremum of good positive lengths and the Bessel series. The last definition, Textbook.claim, is the proposition to compare with Theorem 1.1. The theorem Referee.critical_length_thm in [Correspondence.lean](CMP-Referee-9.4/audit/Correspondence.lean) proves it for each natural number m. The extra mixed-endpoint assertion is a separate theorem.

## What to inspect

| Claim | File or declaration |
|---|---|
| Critical length and mixed endpoint exclusion up to equality | [FullCMP.lean](CMP-Referee-9.4/CMP-Verification-9/lean/FullCMP.lean), CMP9.critical_length and CMP9.all_hermite |
| Arbitrary intervals, zero counts and unique Hermite interpolation | [Unisolvence.lean](CMP-Referee-9.4/CMP-Verification-9/lean/Unisolvence.lean), CMP9.cmp, and [Statement.lean](CMP-Referee-9.4/CMP-Verification-9/lean/Statement.lean), CMP9.interpolation_theorem |
| Verification of the formal statements and their axiom sets | [surface-log.txt](CMP-Referee-9.4/evidence/surface-log.txt) |
| Converse of the Gram reduction and classification of endpoint kernels | [GramBridge.lean](CMP-Referee-9.4/audit/GramBridge.lean) and [Endpoints.lean](CMP-Referee-9.4/audit/Endpoints.lean) |
| Canonical Wronskians, realizable integer maximum and indexing | [Wronskian](CMP-Referee-9.4/audit/Wronskian.lean) and [Attainment](CMP-Referee-9.4/audit/sharp/Attainment.lean) |
| Hankel dictionary and noncoincidence at all positive zeros | [OscInspect.lean](CMP-Referee-9.4/audit/osc/OscInspect.lean) and [InspectHL.lean](CMP-Referee-9.4/audit/hl/InspectHL.lean) |
| Dilation, scaled criterion and odd moments | [Scaled.lean](Scaled/lean/Scaled.lean) and [recorded replay](Scaled/tests/kernel-log.txt) |

## How to check the archive

From the directory containing this README on Linux or WSL, use Bash 4 or later, Python 3.10 or later with assertions enabled and GNU coreutils. Prefer a path without spaces. The first two commands work offline and need no Lean installation.

~~~bash
bash verify.sh check
bash verify.sh quick
~~~

The first checks the manifests, recorded logs and replay order. The second adds the exact arithmetic diagnostics, grid and table regeneration, and finite tests of auxiliary identities. Neither command rebuilds the proof.

If you already have a pinned Lean 4.19.0 and Mathlib v4.19.0 project, run the following command from that configured Lake directory, replacing the path with the absolute location of this archive's wrapper. It compiles and displays the definitions alone.

~~~bash
lake env bash /absolute/path/to/Proof/verify.sh spec
~~~

For a clean proof build use a working elan installation, Git, network access to the required repositories and cache, and enough space in the temporary directory for Mathlib. The setup may download substantial dependencies. Use a fresh extraction. Run the following from the directory containing this README.

~~~bash
set -o pipefail
bash verify.sh full 2>&1 | tee ../CMP-full-log.txt
~~~

Full mode copies the project to a temporary directory, prepares the pinned dependencies, builds the original proof, runs the audit scripts and same-kernel replays, and checks Scaled. It removes the temporary build when finished. The wrapper converts relative Lake search paths to absolute paths before changing directories. A failed log comparison can reflect toolchain, platform or printing differences. Keep the full log and investigate any failure before claiming a successful reproduction.

## Interpretation

The archived evidence distinguishes 138 original modules from the 142-module replay that also includes Textbook, GramBridge, Correspondence and Endpoints. Separate checks cover the Wronskian and finite refinements, 17 oscillatory Hankel modules, six Hermite–Lindemann modules and the scaling extension. These counts describe different runs.

The main conclusions use only propext, Classical.choice and Quot.sound in the supplied reports. Replay uses the same Lean kernel and Mathlib dependencies. It checks safe declarations and distinguishes skipped unsafe or partial records. The external numerical programs are diagnostic. The independent mathematical question is whether the formal statement and its definitions match the intended conjecture.

## Distribution

The Lean sources are identical to the proof distribution used for the paper. Manuscript drafts and packaging utilities have been omitted. Transcript files use a -log.txt suffix, and the corresponding paths, inventory counts and manifests reflect this distribution. Replaying recorded checks is distinct from a fresh proof build. The optional diagnostic arithmetic run requires a C++17 compiler, OpenMP and GMP. From this directory, run bash CMP-Referee-9.4/audit/arithmetic.sh in a clean copy.
