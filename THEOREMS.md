# CMP theorem index

[Paper](CMP-Critical-Length.pdf) · [Specification](Challenge.lean) · [Proof](Solution.lean) · [Verification](INDEPENDENT.md)

Begin with the target and compare its three clauses with Theorem 1.1. The specification uses the ordinary Bessel series, counts repeated zeros via consecutive vanishing derivatives, and tests containment of a **closed** interval. At the threshold this distinguishes a closed interval from an open interval of equal length.

The source links give exact hypotheses. Intermediate results can be conditional. The quantitative separation in Corollary 9.2 includes paper arguments beyond this target.

## Main theorem

- [`CMPChallenge.target`](Challenge.lean#L63) — All three clauses of Theorem 1.1, quantified over every natural degree.

- [`CMPChallenge.solution`](Solution.lean#L5) — Proof of the standalone target by specialization of the formal results.

- [`Referee.critical_length_thm`](anc/Proof/CMP-Referee-9.4/audit/Correspondence.lean#L111) — The Bessel threshold, zero count and Hermite interpolation in the original specification.

- [`CMP9.critical_length`](anc/Proof/CMP-Referee-9.4/CMP-Verification-9/lean/FullCMP.lean#L68) — Positive closed interval lengths are good exactly below the first root.

- [`CMP9.cmp`](anc/Proof/CMP-Referee-9.4/CMP-Verification-9/lean/Unisolvence.lean#L144) — The combined result for order-connected sets.

- [`CMP9.interpolation_theorem`](anc/Proof/CMP-Referee-9.4/CMP-Verification-9/lean/Statement.lean#L11) — Hermite statement expanded into Mathlib vocabulary.

- [`CMP9.all_hermite`](anc/Proof/CMP-Referee-9.4/CMP-Verification-9/lean/FullCMP.lean#L65) — The higher odd split has trivial kernel up to and including the threshold.

## Definitions and boundary cases


- [`Referee.space_iff`](anc/Proof/CMP-Referee-9.4/audit/Correspondence.lean#L16) — Equivalence of polynomial degree conventions.

- [`Referee.bound_iff`](anc/Proof/CMP-Referee-9.4/audit/Correspondence.lean#L65) — Finite weighted witnesses agree with the internal zero count.

- [`Referee.arbitrary_set`](anc/Proof/CMP-Referee-9.4/audit/Correspondence.lean#L80) — Hermite uniqueness and the zero bound agree on arbitrary sets.

- [`Referee.actual_sum`](anc/Proof/CMP-Referee-9.4/audit/Correspondence.lean#L106) — The ordinary Bessel series converges to the internal function at positive arguments.

- [`CMP8.first_J`](anc/Proof/CMP-Referee-9.4/CMP-Verification-9/lean/ClassicalCMP.lean#L50) — Identification of the least positive root.

- [`CMP8.pure_at_root`](anc/Proof/CMP-Referee-9.4/CMP-Verification-9/lean/PureEndpoint.lean#L53) — Endpoint obstruction at a spherical Bessel zero.

- [`CMP8.all_cuts`](anc/Proof/CMP-Referee-9.4/CMP-Verification-9/lean/AllSplits.lean#L75) — Endpoint splits strictly below the root under admissibility.

- [`CMP8.trig_cmp`](anc/Proof/CMP-Referee-9.4/CMP-Verification-9/lean/Trigonometric.lean#L69) — Admissibility identifies the supremum with the root.

- [`CMP9.interval_criterion`](anc/Proof/CMP-Referee-9.4/CMP-Verification-9/lean/Intervals.lean#L48) — The closed subinterval criterion, including equality for open intervals.

- [`Referee.endpoint_classification`](anc/Proof/CMP-Referee-9.4/audit/Endpoints.lean#L90) — At the threshold, a nontrivial kernel occurs for an endpoint order of one.

## Compression, spacing and positivity


- [`Referee.gram_iff_free`](anc/Proof/CMP-Referee-9.4/audit/GramBridge.lean#L93) — Gram nonsingularity and endpoint freedom in the square case.

- [`Referee.realization`](anc/Proof/CMP-Referee-9.4/audit/Endpoints.lean#L15) — Concrete Jacobi realization and nonzero tail vector.

- [`Referee.all_tail`](anc/Proof/CMP-Referee-9.4/audit/Endpoints.lean#L24) — Tail positivity for the admissible odd splits.

- [`CMP7.comparison`](anc/Proof/CMP-Referee-9.4/CMP-Verification-9/lean/SturmComparison.lean#L32) — ODE comparison used in the spacing argument.

- [`CMP7.gap`](anc/Proof/CMP-Referee-9.4/CMP-Verification-9/lean/RootGaps.lean#L7) — Separation of positive spherical Bessel zeros.

- [`Audit.cardinal`](anc/Proof/CMP-Referee-9.4/CMP-Verification-9/lean/Assembly.lean#L69) — Evaluation of cardinal polynomials.

- [`Audit.assembled`](anc/Proof/CMP-Referee-9.4/CMP-Verification-9/lean/Assembly.lean#L81) — Assembly of the spectral inequality under the stated bounds.

- [`CMP6.Fourier.fourier_positive`](anc/Proof/CMP-Referee-9.4/CMP-Verification-9/lean/FourierConclusion.lean#L38) — Transfer of the geometric bounds to Fourier positivity.

- [`CMP7.growing_power`](anc/Proof/CMP-Referee-9.4/CMP-Verification-9/lean/Growing.lean#L34) — Large-degree power estimate under explicit hypotheses.

- [`CMP7.mixed_fourier`](anc/Proof/CMP-Referee-9.4/CMP-Verification-9/lean/AnalyticRange.lean#L103) — Fourier test in the analytic range and the special case b = 1.

- [`CMP7.mixed_sections`](anc/Proof/CMP-Referee-9.4/CMP-Verification-9/lean/SectionTheorem.lean#L73) — Transfer to the section formulation.

## Finite certificates and closure


- [`CMP8.cmp_range`](anc/Proof/CMP-Referee-9.4/CMP-Verification-9/lean/ClassicalCMP.lean#L62) — The preliminary conclusion for degrees up to 3 and from 153 onward.

- [`CMP9.rows_done`](anc/Proof/CMP-Referee-9.4/CMP-Verification-9/lean/TableDone.lean#L22) — Kernel-checked row predicates for degrees 4 through 152.

- [`CMP9.checked_tail`](anc/Proof/CMP-Referee-9.4/CMP-Verification-9/lean/FullCMP.lean#L20) — Conversion of local integer checks to a tail estimate.

- [`CMP9.remaining`](anc/Proof/CMP-Referee-9.4/CMP-Verification-9/lean/FullCMP.lean#L54) — Discharges the residual obligation in the earlier reduction.

- [`CMP8.from_remaining`](anc/Proof/CMP-Referee-9.4/CMP-Verification-9/lean/FiniteGeometry.lean#L124) — Passage from that obligation to all degrees.

- [`CMP9.all_admissible`](anc/Proof/CMP-Referee-9.4/CMP-Verification-9/lean/FullCMP.lean#L61) — Unconditional admissibility for every degree.

## Additional results outside this new replay


- [`Referee.cmp_wronskians`](anc/Proof/CMP-Referee-9.4/audit/Wronskian.lean#L151) — Canonical trailing Wronskians at the critical endpoint.

- [`Sharp.maximum`](anc/Proof/CMP-Referee-9.4/audit/sharp/Attainment.lean#L66) — Greatest realizable rounded numerator in the finite diagnostic.

- [`Osc.odd_hankel`](anc/Proof/CMP-Referee-9.4/audit/osc/OscResults.lean#L15) — Odd Hankel determinant criterion.

- [`Osc.every_positive_zero`](anc/Proof/CMP-Referee-9.4/audit/hl/HLClosed.lean#L22) — Extension to positive Bessel zeros under the stated order restrictions.

- [`Scaled.criterion`](anc/Proof/Scaled/lean/Scaled.lean#L50) — Scaled interval criterion.
