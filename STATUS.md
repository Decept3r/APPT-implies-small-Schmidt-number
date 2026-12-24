# Absolutely PPT states have Schmidt number at most two

This is a **partial formalization** of Theorem 3 in the December 24, 2026
manuscript by Nathan Regular, Andrew Dutka and Nathaniel Johnston. It follows
the analytic argument in Section 4 and Appendix A. It does not reproduce the
earlier proof described in Appendix B. There is no declaration `SN2.main`
in this project.

## Reproduce

Use Lean 4.34.1 with the Mathlib commit pinned in `lakefile.toml`.
From this directory run

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The audit prints theorem types as well as axiom dependencies. A short axiom
list alone cannot distinguish an unconditional proof from a theorem that
takes unproved propositions as arguments.

## What is proved

[Statement](SN2/Statement.lean) defines the target `SN2.MainTheorem`.
The partial transpose exchanges the two Bob indices. The definition of
absolute PPT includes positivity of the original matrix. There is no trace
normalization in the target. The conclusion is a finite sum of projectors,
with each vector a sum of two product vectors, after every global unitary.

* `main_small` proves this statement whenever either dimension is at most
  two. [Swap](SN2/Swap.lean) handles exchange of the factors.
* [Rank](SN2/Rank.lean) characterizes the two-product condition by the
  vanishing of the three-row minors. [Duality](SN2/Duality.lean) uses
  compactness and strict separation to reduce the conclusion to trace-one
  two-block-positive witnesses.
* [LowOrders](SN2/LowOrders.lean) proves Theorem 6 through order two.
  [Boards](SN2/Boards.lean) proves nonnegativity of the determinant of
  every local image of a down-set of at most five cells.
* [Deletion](SN2/Deletion.lean) proves Newton's inequality and the deletion
  lemma for elementary symmetric functions on arbitrary real lists.
  [Symmetric](SN2/Symmetric.lean) proves the normalized order-five
  specialization of Corollary 8 needed by Lemma 15.
* [Trace](SN2/Trace.lean) and [Sign](SN2/Sign.lean) prove the trace-norm
  estimate used in Lemma 15 directly for a rank-one complement. The row
  test uses the map I − t P U and needs no inverse of that complement.
* [Opposite](SN2/Opposite.lean) proves the opposite-order trace bound.
  [Orientation](SN2/Orientation.lean) proves the APPT test against an
  arbitrary orthonormal basis.
* [Spectral](SN2/Spectral.lean) proves nonnegative pairing from explicit
  witness and state data. Its proof combines the cap in [Cap](SN2/Cap.lean),
  the nested intervals in [Intervals](SN2/Intervals.lean), inequalities
  (15) and (16) in [Scalar](SN2/Scalar.lean) and [Probe](SN2/Probe.lean),
  and the trace estimate in [Pairing](SN2/Pairing.lean).

## Additional checked components of the December 24 revision

* [Corollaries](SN2/Corollaries.lean) proves the deletion iteration and
  Frobenius/trace inequality of Corollary 7, the recurrence and **general
  homogeneous** inequality of Corollary 8 (all orders q ≥ 4, not only q = 4),
  and the clipped positive-spectrum inequality of Corollary 9 assuming its
  stated Gårding-cone premise. These results retain that mathematical premise,
  rather than claiming Theorem 6 for all k.
* [PTTests](SN2/PTTests.lean) explicitly constructs the orthonormal exchange
  basis for the partial transpose of a Schmidt-diagonal pure projector, proves
  the actual eigenvector equations and all padded prices, and derives the
  spectral inequality for **every** bijective assignment of those prices to
  the original spectral slots. This proves the physical basis-assignment
  ingredient of Appendix A, not the remaining finite-list construction of
  the entire StateData.
* [SlotCounts](SN2/SlotCounts.lean) proves the exact cardinalities, the
  disjoint assignment of the equal-Schmidt test to top and bottom indices,
  the strict positivity of the normalization pivot, and the uniform
  central-band bound in Appendix A.2.

## Open obligations

[Reduction](SN2/Reduction.lean) proves `theorem3_of_inputs` with three explicit
arguments. [Bridges](SN2/Bridges.lean) gives a second route to the same
conclusion. Either route needs proofs of all three inputs.

1. `QutritInput` is the cited three-by-n result used at the start of
   Section 4. [Compression](SN2/Compression.lean) proves that the first
   two rows inherit APPT. [Qutrit](SN2/Qutrit.lean) lifts the dual inequality
   for the compression by a Schur complement and removes the strict positivity
   condition by perturbation. This replaces the dimension-three input by
   `QubitSeparation`, the two-by-n APPT separability theorem in dual form.
   That theorem remains open in this package.
2. `OrderFiveInput` is nonnegativity of elementary symmetric functions of
   orders 3, 4 and 5 for the witness spectra. One sufficient target is
   `BoardFormula`, a finite positive averaging formula uniform in the
   Hermitian matrix. The determinant signs alone do not establish it.
3. `APPTTestsInput` requires constructing `StateData` from each nonzero
   APPT matrix. The sufficient target `SlotConstruction` starts from
   descending nonnegative lists satisfying the orthonormal-basis tests.
   The explicit pure PT basis test and arbitrary permutation are now proved in
   PTTests.lean. The equal-coefficient counting and normalization are also proved in
   SlotCounts.lean. The remaining steps are the nested-interval coverage
   with multiplicity and the product assignments to the small clique.

For a completed project, require a declaration of type
`SN2.main : SN2.MainTheorem` with no additional arguments, then check its
dependencies with `#print axioms SN2.main`. The current build verifies the
reductions and their proved ingredients only.

## Source history

The project is self-contained apart from Lean and Mathlib. Several modules
adapt proofs in `absolute-ppt-research` at commit
`4b4921b3a7b83a24706a98ec54fe6638e8c58f0f`. Foundation and Duality use
A3SpikeBandBase. Polar and Product use the A1-UA-Scalar replay. Opposite
uses the APPT-A2-pair-cap and APPT-verified-kernels replays. The original
reviewed files remain unchanged.
