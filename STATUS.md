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
| Schmidt-two rank, compactness and witness duality | [Rank](SN2/Rank.lean), [Duality](SN2/Duality.lean), [Foundation](SN2/Foundation.lean), [NormalizedEnsemble](SN2/NormalizedEnsemble.lean) (literal convex pure-state ensembles at trace one) |
| Theorem 6, **all finite dimensions and all orders** | [GeneralSix](SN2/GeneralSix.lean), `theorem6`, `theorem6_gamma`; [LowOrders](SN2/LowOrders.lean) and [OrderFive](SN2/OrderFive.lean) are independently verified smaller-order proofs |
| General exterior orbit proof | [ExteriorMatrix](SN2/ExteriorMatrix.lean), [OrbitMean](SN2/OrbitMean.lean), [WordLie](SN2/WordLie.lean), [WeightHighest](SN2/WeightHighest.lean), [FerrersHighest](SN2/FerrersHighest.lean), [ExteriorBoardRay](SN2/ExteriorBoardRay.lean), [GeneralSixOrbit](SN2/GeneralSixOrbit.lean) |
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

## All substantive numbered statements

| Paper result | Verified Lean coverage |
| --- | --- |
| Lemma 4 (cited Gårding convexity) | [GammaConvexInduction](SN2/GammaConvexInduction.lean), `GammaCompression.lemma4`, proves all closed Gårding-cone convexity by exact flat hyperplane compression and Hermitian spectral convexity. The purity argument independently uses coordinatewise monotonicity. |
| Lemma 5 | [Deletion](SN2/Deletion.lean), `InGamma.erase`, including zero and repeated entries. |
| Theorem 6 | [GeneralSix](SN2/GeneralSix.lean), `theorem6`, `theorem6_gamma`, `Weighted.witnessCone_verified` for every finite complex cut and all required orders, unnormalized. [SharpEquivalences](SN2/SharpEquivalences.lean) also proves the triangular cutoff is sharp when k is below both local dimensions. |
| Corollaries 7–9 | [Corollaries](SN2/Corollaries.lean), [Cor9Original](SN2/Cor9Original.lean), [GeneralSixBounds](SN2/GeneralSixBounds.lean), [NativeCorollaries](SN2/NativeCorollaries.lean); no extra witness-spectrum premise. Equation (7) is the checked squared negative spectral sum. |
| Corollary 10 | [Cor10Pencil](SN2/Cor10Pencil.lean) proves the actual one-negative-eigenvalue assertion. [GeneralSixConsequences](SN2/GeneralSixConsequences.lean), `Weighted.cor10_verified` and [Cor10Sharp](SN2/Cor10Sharp.lean), `Weighted.cor10_sharp`, prove sufficiency and optimality in every n≥2. [ExactCor10](SN2/ExactCor10.lean) combines them as a sharp if-and-only-if over the permitted bottom-slot count. |
| Corollary 11 | [GeneralDuality](SN2/GeneralDuality.lean), [GeneralSixConsequences](SN2/GeneralSixConsequences.lean), `Weighted.cor11_verified` proves the all-k sufficient criterion unconditionally (given precisely the stated dual-cone membership). |
| Theorem 12 | [GammaBallComplete](SN2/GammaBallComplete.lean) proves the general JLRS purity ball; [GeneralSixConsequences](SN2/GeneralSixConsequences.lean), `Weighted.theorem12_verified` and `Weighted.theorem12_homogeneous_verified`, and [SharpPerturbation](SN2/SharpPerturbation.lean), `Weighted.theorem12_sharp`, prove both directions. [SharpEquivalences](SN2/SharpEquivalences.lean), `Weighted.exact_purity_radius`, combines them. |
| Theorem 13 and Equation (12) | [WeightedTrace](SN2/WeightedTrace.lean), `Weighted.theorem13`; [WeightedHomogeneous](SN2/WeightedHomogeneous.lean), `Weighted.eq12`. Actual arbitrary-k block positivity, finite Schmidt ensembles, trace norm and singular weights. |
| Example 14 | [Example14](SN2/Example14.lean), `Ex14.original_example` and `Ex14.neither_two`, verifies both actual 3×3 complex examples and their independence assertions. |
| Lemmas 15–16, Section 4 | Exact cap, trace-norm estimate, native nested interval/clique tests, and final analytic inequality assembled into `SN2.main` above. |

The older conditional declarations are retained as reusable intermediates.
Their formerly missing premises are now proved. The additional
`SN2.main_finite_order` route uses the order-five exact finite moment
proof; `SN2.main` uses the general exterior proof.

## Proof method and provenance

The all-orders proof replaces the abstract representation-theoretic
Haar average by the actual finite-dimensional closed convex local orbit
mean and an elementary highest-weight and Ferrers-board argument. The
independent order-five proof uses an exact finite positive local moment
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
