# Does the Lean target imply the published CMP conjecture?

30 December 2026. The initial audit used an earlier development snapshot, CMP-GitHub-Independent.zip (SHA-256 6d7d92eebd2ef00dc2599a6344f13b6533ea511c780eb97cb42ea476616aa471). The snapshot is unnecessary for reproduction. The copies of `Challenge.lean` and `Solution.lean` here match the repository root byte for byte. The three new Lean files are under Apache-2.0 and this report is under CC BY 4.0, as detailed in the [repository license](../../LICENSE).

**Finding.** The original equality follows. The target includes additional claims. The most useful declaration for review is PublishedCMP.independentForm in CheckPublished.lean. Its conclusion uses the independently defined `PublishedCMP.violation` from [BasisAudit.lean](BasisAudit.lean) and no predicates from `Challenge.lean`. Its proof uses the original solution. This is a specification audit, not a second proof of the conjecture.

## Source comparison

Carnicer, Mainar and Peña, [Spherical Bessel functions and critical lengths](https://doi.org/10.1007/s13398-022-01365-8), sections 2–4, especially Definition 1 and the conjecture in section 4. Section 2 gives dimension 2m+2. Section 3 identifies the upper bound. Section 4 states the conjecture for m > 1 via the first Wronskian zero or equivalently the critical length. Neither uniqueness of the minimizing Wronskian nor a design-length assertion is required. Compare [DLMF 10.2.2](https://dlmf.nist.gov/10.2.E2) for the first-kind series.

| Lean construct | Assessment |
|---|---|
| space, line 15 | Two independent real polynomials of degree at most m give precisely the stated span. The zero polynomial is allowed for every m. BasisAudit proves equivalence to sums indexed from 0 through m. Linear independence also follows by evaluating a vanishing combination at integer multiples of π, then at π/2 plus integer multiples of π. A polynomial with infinitely many distinct roots vanishes. |
| zeroBound, line 21 | Global nonzero means nonzero somewhere. Every function here is real analytic. A witness of weight w requires derivatives 0 through w−1 to vanish. Exact multiplicity is unnecessary because every lower bound is tested. Any excess, including infinitely many zeros, has a finite witness. BasisAudit proves equivalence to a violation with a nonzero point and total multiplicity at least 2m+2. |
| interpolation, line 26 | Positive node weights total 2m+2. Dependent indices cover all derivative data at all nodes starting at order zero. Uniqueness is for global functions. On nondegenerate intervals analytic continuation makes restriction injective. The evaluation map has equal finite source and target dimensions, so trivial kernel gives existence and uniqueness. Conversely a violating witness can be trimmed to exactly 2m+2 conditions. |
| term and firstRoot, lines 34 and 43 | For positive x, the exponent is m+1/2+2k and the Gamma argument is m+3/2+k. This is the ordinary first-kind series. Summability is asserted, and HasSum at the least positive zero avoids any default value for a divergent sum. The spherical Bessel multiplier is positive there. |
| length and intervals, lines 38 and 49 | Definition 1 uses containment of a compact interval. The challenge asserts exactly that criterion for all order-connected real sets. The proof of geometry converts containment into existence of two points separated by at least L. For L positive the good positive closed lengths are exactly (0,L), a nonempty bounded set with supremum L. This rules out a degenerate supremum. The extracted result avoids the supremum entirely. |
| oddEndpoints, line 55 | A separate strengthening. The orders sum to 2m+2 and both are at least three. Reversing the endpoints preserves the space by reflection and translation. The assertion includes equality. It does not include an order-one endpoint or every possible Hermite problem at equality. |
| target, line 63 | All natural degrees, with no remaining hypotheses. Degrees zero and one were already known. The target neither assumes the conjecture nor restricts degree to a finite range. |

## Boundary cases

For a positive threshold L, all intervals shorter than L qualify. At exact length L only the closed interval fails. Every longer interval and every unbounded interval contains two points at least L apart. Empty and singleton sets satisfy the geometric test. For the empty set there are no full data sets. On a singleton the single jet has length 2m+2 and determines a global solution by uniqueness for the constant-coefficient ODE. The definition uses ambient derivatives including at endpoints. At m=0 the threshold is π and sin x vanishes at both endpoints of [0,π]. At m=1 the function sin x − x cos x has order three at zero and vanishes at the first positive root of that expression. Both examples exhibit the excluded order-one split. The first nonvacuous extra split is (3,3) at m=2.

## Formal scope and replay

PublishedCMP.lean proves the geometric equivalence, closed and half-open boundary rules, uniqueness of the threshold, and extraction from target. BasisAudit.lean verifies the two-way space and zero-witness translations. CheckPublished.lean applies these to the compiled solution and expands the first-root formula. The identification of the displayed series with the named classical function, interpretation of analytic multiplicity, and comparison to the paper are mathematical readings. No claim of independent human peer review is made.

Lean 4.19.0 and Lean4Lean f8cd3d35aef16051be87af9a13721ed1863ea1a0 checked these five modules using the earlier compiled CMP dependencies. See the [logs](logs/) and [axiom report](logs/axioms.txt).

Follow the [environment setup](../../INDEPENDENT.md) and set `CMP` to the absolute path of the extracted repository. From the Mathlib checkout, with `LEAN4LEAN` exported, run

```bash
lake env bash "$CMP/verification/semantic/replay.sh" "$CMP"
```

The script compares both local copies with the repository originals before rebuilding. The original five-module run reused compiled dependencies. Two modules overlap with the original 144, giving 147 distinct modules in the [full replay](../../INDEPENDENT.md). The wrapper rebuilds all 147 and checks both the solution and semantic axiom reports. The standalone specification, [PublishedCMP.lean](PublishedCMP.lean) and [BasisAudit.lean](BasisAudit.lean) can also be checked without the CMP proof dependencies.
