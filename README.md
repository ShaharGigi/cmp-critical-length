# The critical length of polynomial multiples of sine and cosine

**An interpolation proof of the Carnicer–Mainar–Peña conjecture**  
Shahar Gigi · v1.0.0 · Revised 30 December 2026 · Open for independent review

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25793183.svg)](https://doi.org/10.5281/zenodo.25793183)

![The CMP critical length equals the first positive zero of the spherical Bessel function of order m. The graph shows the first zeros for orders 0 through 3.](figures/CMP-GitHub-Preview.png)

[Theorem index](THEOREMS.md) · [Standalone challenge](Challenge.lean) · [Solution](Solution.lean) · [Lean4Lean replay](INDEPENDENT.md) · [Semantic audit](verification/semantic/README.md)

[Read the preprint (60 pages)](CMP-Critical-Length.pdf) · [LaTeX](main.tex) · [Lean verification guide](anc/Proof/README.md)

How long can an interval be before Hermite interpolation by polynomial multiples of sine and cosine can lose uniqueness? For real polynomials of degree at most $m$, the paper proposes the sharp threshold

$$
\ell_m = j_{m+1/2,1},
$$

the first positive zero of the Bessel function of order $m+1/2$. On a closed interval, uniqueness for every admissible set of $2m+2$ Hermite conditions holds strictly below this length. At equality, some choices of data lose uniqueness.

In the plots, $j_m(x)$ denotes the spherical Bessel function. For $x>0$,

$$
j_m(x)=\sqrt{\frac{\pi}{2x}}\,J_{m+1/2}(x).
$$

The factor is positive, so the two functions have the same positive zeros. The two-subscript notation $j_{\nu,1}$ denotes the first positive zero of $J_\nu$.

## Formal verification

Lean4Lean replayed **147 distinct modules**. The first run covered 144. The full replay adds three semantic audit modules.

| Component | Modules |
| --- | ---: |
| Original formalization | 138 |
| Core correspondence and endpoint audits | 4 |
| Challenge and solution | 2 |
| PublishedCMP, BasisAudit and CheckPublished | 3 |
| **Total** | **147** |

Both `CMPChallenge.solution` and `PublishedCMP.independentForm` depend only on `propext`, `Classical.choice` and `Quot.sound`. See the [147-module transcript](verification/independent/lean4lean-147.txt), [axioms and negative control](verification/independent/run-147.log) and [reproduction instructions](INDEPENDENT.md). The auxiliary checks have [separate coverage](VERIFICATION.md).

## Inspect the main claim

Start with Theorem 1.1 and Appendix B. Compare the [formal statement](anc/Proof/CMP-Referee-9.4/audit/Textbook.lean) with the [correspondence proof](anc/Proof/CMP-Referee-9.4/audit/Correspondence.lean). The new [solution](Solution.lean) combines this result with the extra mixed-endpoint assertion in one target. The [additional estimates](anc/Addendum/README.md) include computational checks and paper arguments beyond the main Lean theorem.

## Does the formal statement capture the conjecture?

The [semantic audit](verification/semantic/README.md) compares the published conjecture with the Lean definitions of the function space, zero multiplicity, Hermite data, interval length and first positive Bessel zero. It explains what happens at the critical length and distinguishes the additional mixed-endpoint claim from the original conjecture.

Start with [`PublishedCMP.independentForm`](verification/semantic/CheckPublished.lean). It derives the conjectured equality from the existing solution in a formulation that avoids the predicates in `Challenge.lean`. The audit also documents which identifications rely on mathematical interpretation. See the [recorded checks](verification/semantic/logs/) and [replay instructions](verification/semantic/README.md#formal-scope-and-replay).

## Reproduce the checks

From the repository root on Linux with Bash, GNU coreutils and Python 3.10 or later, run

```bash
sha256sum --quiet -c verification/independent/SHA256SUMS
cd anc
sha256sum -c SHA256SUMS
bash Proof/verify.sh quick
(cd Addendum && python3 -B check_sources.py && python3 -B independent.py)
```

These commands check the supplied evidence and arithmetic without rebuilding Lean. For a fresh Lean 4.19.0 and Mathlib v4.19.0 build, install elan and Git, then run `bash Proof/verify.sh full` from `anc/` in a fresh checkout. See [the reproduction notes](anc/README.txt) for prerequisites and scope.

To rebuild the paper, run `latexmk -pdf main.tex` from the repository root with a complete TeX installation. Keep the figure and ancillary paths intact.

## Acknowledgment

I thank Dr. Uri Itai for reviewing the mathematical argument and for his helpful comments. I revised the proof in response to his suggestions.

## AI assistance and feedback

The author used OpenAI ChatGPT and Codex extensively in proof development and revision, literature searches, counterexample testing, Lean and numerical code, figures and writing. See the disclosure in the manuscript.

Feedback is particularly welcome on the correspondence between Theorem 1.1 and its formal statement, the higher odd endpoint cases and certificate reproduction. Please include a page or declaration name and, for build issues, the command and tool versions.

## Announcement images

[GitHub social preview](figures/CMP-GitHub-Preview.png) · [LinkedIn announcement](figures/CMP-LinkedIn.png)

## Version history

- **30 December 2026 · v1.0.0** — Revised Figure 2 to round the certified upper bound upward, expanded the bibliography and Appendix B, and added the acknowledgment and semantic audit materials.
- **29 December 2026** — Original preprint.

## Licensing

The paper, LaTeX, original figures and explanatory documentation are licensed under [CC BY 4.0](LICENSES/CC-BY-4.0.txt). The Lean formalization, code, scripts and supporting certificates are licensed under [Apache-2.0](LICENSES/Apache-2.0.txt). See [LICENSE](LICENSE) for scope and attribution.

## Verification record

See the [original build report](VERIFICATION.md), [independent replay report](INDEPENDENT.md) and [semantic audit](verification/semantic/README.md) for the scope of each check.

## Citation

Gigi, S. (2026). *The critical length of polynomial multiples of sine and cosine: Lean verification materials* (v1.0.0). Zenodo.

- [Archived release v1.0.0](https://doi.org/10.5281/zenodo.25793184)
- [All versions](https://doi.org/10.5281/zenodo.25793183)
