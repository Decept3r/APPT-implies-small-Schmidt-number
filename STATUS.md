# Formal verification and coverage

This project is a regeneration of the analytic proof in the December 24,
2026 manuscript *Absolutely PPT states have Schmidt number at most two*.
It is not a copy of the earlier rational-subdivision proof mentioned in
the manuscript's Appendix B.

## Theorem 3

**Complete:** `SN2.main : SN2.MainTheorem` has no mathematical premises
beyond those in the printed main statement. Its only axiom dependencies
are `propext`, `Classical.choice`, and `Quot.sound`.

The proof modules are organized as follows.

| Manuscript component | Lean declarations and files |
| --- | --- |
| Actual APPT and finite Schmidt-two definitions | [Statement](SN2/Statement.lean) |
| Schmidt-two rank, compactness and witness duality | [Rank](SN2/Rank.lean), [Duality](SN2/Duality.lean), [Foundation](SN2/Foundation.lean) |
| Theorem 6, all orders needed for k=2 | [LowOrders](SN2/LowOrders.lean), [OrderFive](SN2/OrderFive.lean), `gamma_three_to_five`, `orderFive_verified` |
| Finite positive witness determinant averaging | [PrincipalMinors](SN2/PrincipalMinors.lean), [WickQuadrature](SN2/WickQuadrature.lean), [WickIndex](SN2/WickIndex.lean), [WickDeterminant](SN2/WickDeterminant.lean), [WickOrbit](SN2/WickOrbit.lean), [YoungCentral](SN2/YoungCentral.lean), [YoungConvolution](SN2/YoungConvolution.lean), [YoungSamples](SN2/YoungSamples.lean), [FiniteBoardFormula](SN2/FiniteBoardFormula.lean), `boardFormula_verified` |
| Lemma 5 and Corollaries 7–9 | [Deletion](SN2/Deletion.lean), [Corollaries](SN2/Corollaries.lean), [Symmetric](SN2/Symmetric.lean) |
| Lemma 15 cap and trace estimate | [Cap](SN2/Cap.lean), [Trace](SN2/Trace.lean), [Sign](SN2/Sign.lean), [Pairing](SN2/Pairing.lean) |
| Lemma 16 actual PT spectrum, equal-coefficient prices and normalizing pivot | [Orientation](SN2/Orientation.lean), [PTTests](SN2/PTTests.lean), [SlotCounts](SN2/SlotCounts.lean) |
| Lemma 16 nested slots and all clique/square price assignments | [ChainSlots](SN2/ChainSlots.lean), [CliqueAssignment](SN2/CliqueAssignment.lean), [ProbeAssignment](SN2/ProbeAssignment.lean), [CliqueTests](SN2/CliqueTests.lean), [SlotCompletion](SN2/SlotCompletion.lean), `apptTestsInput` |
| Lemma 16 and Section 4 final analytic inequalities | [Probe](SN2/Probe.lean), [Intervals](SN2/Intervals.lean), [Scalar](SN2/Scalar.lean), [Spectral](SN2/Spectral.lean) |
| Small local dimensions; actual arbitrary-width qubit theorem | [Qutrit](SN2/Qutrit.lean), [QubitComplete](SN2/QubitComplete.lean), [QubitAbsolute](SN2/QubitAbsolute.lean), `QA.qubitSeparation_proved`, `QA.qutritInput_proved` |
| Opposite-order trace and matrix-level assembly | [Opposite](SN2/Opposite.lean), [Reduction](SN2/Reduction.lean), [SN2.lean](SN2.lean), `SN2.main` |

All three arguments of the earlier conditional reduction are therefore
proved. The conditional declarations are retained as reusable lemmas,
not as assumptions to the exported main theorem.

## Supplementary statements

* Theorem 6: orders 1 and 2 for block-positive matrices, and orders 3–5
  for two-block-positive matrices, are proved. For general k, [PrincipalRankBounds](SN2/PrincipalRankBounds.lean) also proves every order j≤k; [SchurPropagation](SN2/SchurPropagation.lean) strengthens this to every j≤k+3 for k≥2. The arbitrary-k
  staircase support/rank argument is checked in
  [YoungStaircase](SN2/YoungStaircase.lean); the all-orders
  skew-Howe identity for arbitrary k is not asserted proved.
* Corollaries 7–9: the scalar Gårding-cone implications are fully
  checked at their actual orders; applying any arbitrary-order result
  to witnesses beyond the proved cone orders still requires Theorem 6.
  [SpectralConsequences](SN2/SpectralConsequences.lean) implements the
  clipped weighted comparison of Corollary 10. [Cor10Pencil](SN2/Cor10Pencil.lean) proves the one-negative spectral assertion, and [Cor10Application](SN2/Cor10Application.lean) proves the sufficient threshold conditional only on Theorem 6, with unconditional n=2 and n=3 instances. [Cor10Sharp](SN2/Cor10Sharp.lean) proves the sharpness assertion unconditionally for all n≥2, without the external counterexample citation.
* Corollary 11: [GeneralSpectralCone](SN2/GeneralSpectralCone.lean)
  proves the absolute Schmidt-number criterion for arbitrary k under
  the explicitly stated witness-spectrum premise, with actual
  arbitrary-k finite Schmidt-ensemble duality in
  [GeneralDuality](SN2/GeneralDuality.lean).
* Theorem 12: [GammaBallComplete](SN2/GammaBallComplete.lean) proves
  the general dual Gårding purity ball (JLRS Lemma 36), and
  [SharpPerturbation](SN2/SharpPerturbation.lean) proves the sharpness
  direction for every 1 ≤ k < min(m,n), with exact normalized
  positive operators and finite Schmidt decompositions. [PurityBound](SN2/PurityBound.lean) proves the sufficient bound in normalized and homogeneous form conditional only on the general witness-cone assertion; the k=1 and k=2 versions are unconditional. [SchurPurity](SN2/SchurPurity.lean) proves an additional weaker, unconditional arbitrary-k purity radius for k≥2.
* Theorem 13 and Equation (12): [WeightedTrace](SN2/WeightedTrace.lean)
  and [WeightedHomogeneous](SN2/WeightedHomogeneous.lean) prove the
  general weighted trace-norm result and its homogeneous consequence
  in actual matrices, including singular weights. [Example14](SN2/Example14.lean) checks both explicit independent qutrit examples, including their real trace-norm tests and actual block positivity.

## Proof method and provenance

The order-five proof replaces the representation-theoretic Haar
average in the manuscript by an exact finite positive local moment
law and verified Young permutation identities. The proof of
Lemma 16 uses the paper's analytic clipping and clique-price argument.
No rational subdivisions are used in the final scalar estimates.

The project reuses earlier formal lemmas from the APPT research
framework (the original partial project was based on revision
`4b4921b3a7b83a24706a98ec54fe6638e8c58f0f`). The regenerated modules
are self-contained apart from the pinned Lean/Mathlib version. The
original research project is unchanged.

## Local audit

Run the commands in [README.md](README.md). The exported theorem's
actual definition is in [Statement](SN2/Statement.lean), and the
audit prints both the theorem type and its axiom list. The verified
claim is APPT ⇒ absolute Schmidt number ≤ 2, not the stronger open
APPT ⇒ absolute separability conjecture.
