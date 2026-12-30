The critical length of polynomial multiples of sine and cosine
Shahar Gigi

These ancillary files support the article. Retain the directory structure
when extracting the arXiv source. Start in the directory of this file.

1. Main proof and declarations
   Proof/README.md describes verification with Lean 4.19.0 and Mathlib
   v4.19.0. Inspect the statement in Proof/CMP-Referee-9.4/audit/Textbook.lean
   and its correspondence in the adjacent Correspondence.lean. Paths starting
   with audit/ or CMP-Verification-9/ in the article are relative to
   Proof/CMP-Referee-9.4/. The scaling extension is in Proof/Scaled/.

2. Reproduction
   Use a fresh copy on Linux with GNU coreutils, Bash and Python 3.10+.
   The first three commands check the manifests, recorded proof evidence
   and finite arithmetic without compiling Lean.

   sha256sum -c SHA256SUMS
   bash Proof/verify.sh quick
   (cd Addendum && python3 check_sources.py && python3 independent.py)

   For a new full proof build, install elan and Git and use

   bash Proof/verify.sh full

   This may require substantial downloads, disk space and time. The
   original recorded checks use the same Lean kernel for replay.

3. Additional estimates
   Addendum/README.md maps the files to Sections 9.8, C.4 and D.
   The main theorem uses the original finite proof. Some additional
   bounds have separate Lean lemmas. The full alternative scan is
   computational and the quantitative corollary is proved on paper.

No compiled objects, earlier manuscripts or private correspondence are
needed. The article describes how generative AI was used in the work.
