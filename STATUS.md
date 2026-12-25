# Formal verification and coverage

The numbering follows the revised manuscript *Absolutely PPT states have
Schmidt number at most two*. Section 3 gives the proof of Theorem 3.
Appendix A contains Lemmas 13–15, and Appendix B describes the formal
verification.

The Lean sources follow a slightly earlier draft. Some declaration names retain the
earlier numbering, and some intermediate proofs differ from those in the paper.
See the [verification record](VERIFICATION.md) for the original build results
and the [README](README.md) for instructions.

## Theorem 3

[Theorem 3](SN2.lean) is stated and proved as `SN2.main : SN2.MainTheorem`.
[Statement.lean](SN2/Statement.lean) defines the theorem in terms of finite
sums of outer products. [NormalizedEnsemble.lean](SN2/NormalizedEnsemble.lean)
proves the equivalent convex hull formulation for states of trace one.

The table links each part of the argument to the corresponding Lean modules.

| Manuscript component | Lean declarations and files |
| --- | --- |
| Definitions of absolutely PPT and Schmidt number at most two | [Statement](SN2/Statement.lean) |
| Schmidt rank at most two, compactness and witness duality | [Rank](SN2/Rank.lean), [Duality](SN2/Duality.lean), [Foundation](SN2/Foundation.lean), [NormalizedEnsemble](SN2/NormalizedEnsemble.lean) (convex combinations of pure states at trace one) |
| Theorem 6 for general $k$ | [GeneralSix](SN2/GeneralSix.lean), `theorem6`, `theorem6_gamma`. [LowOrders](SN2/LowOrders.lean) and [OrderFive](SN2/OrderFive.lean) are independently verified smaller-order proofs |
| General exterior orbit proof | [ExteriorMatrix](SN2/ExteriorMatrix.lean), [OrbitMean](SN2/OrbitMean.lean), [WordLie](SN2/WordLie.lean), [WeightHighest](SN2/WeightHighest.lean), [FerrersHighest](SN2/FerrersHighest.lean), [ExteriorBoardRay](SN2/ExteriorBoardRay.lean), [GeneralSixOrbit](SN2/GeneralSixOrbit.lean) |
| Finite positive witness determinant averaging | [PrincipalMinors](SN2/PrincipalMinors.lean), [WickQuadrature](SN2/WickQuadrature.lean), [WickIndex](SN2/WickIndex.lean), [WickDeterminant](SN2/WickDeterminant.lean), [WickOrbit](SN2/WickOrbit.lean), [YoungCentral](SN2/YoungCentral.lean), [YoungConvolution](SN2/YoungConvolution.lean), [YoungSamples](SN2/YoungSamples.lean), [FiniteBoardFormula](SN2/FiniteBoardFormula.lean), `boardFormula_verified` |
| Lemma 5 and Corollaries 7–9 | [Deletion](SN2/Deletion.lean), [Corollaries](SN2/Corollaries.lean), [Symmetric](SN2/Symmetric.lean) |
| Lemma 13. Trace norm bound after omitting the largest eigenvalue | [Trace](SN2/Trace.lean), [Sign](SN2/Sign.lean), `SN2.trace_tail` |
| Lemma 14. Decomposition $W=U+L$ and bounds on $\beta$, $f$, and $t$ | [Cap](SN2/Cap.lean), [Pairing](SN2/Pairing.lean), and the estimate in Lemma 13 |
| Lemma 15. Partial transpose spectrum and normalization | [Orientation](SN2/Orientation.lean), [PTTests](SN2/PTTests.lean), [SlotCounts](SN2/SlotCounts.lean), `SN2.flat_normalization` |
| Lemma 15. Assignments of eigenvalues to the partial transpose tests | [ChainSlots](SN2/ChainSlots.lean), [CliqueAssignment](SN2/CliqueAssignment.lean), [ProbeAssignment](SN2/ProbeAssignment.lean), [CliqueTests](SN2/CliqueTests.lean), [SlotCompletion](SN2/SlotCompletion.lean), `apptTestsInput` |
| Lemma 15 and Section 3. Final analytic inequalities | [Probe](SN2/Probe.lean), [Intervals](SN2/Intervals.lean), [Scalar](SN2/Scalar.lean), [Spectral](SN2/Spectral.lean) |
| Small local dimensions and the qubit–qudit case | [Qutrit](SN2/Qutrit.lean), [QubitComplete](SN2/QubitComplete.lean), [QubitAbsolute](SN2/QubitAbsolute.lean), `QA.qubitSeparation_proved`, `QA.qutritInput_proved` |
| Section 3. Trace inequality and proof of Theorem 3 | [Opposite](SN2/Opposite.lean), [Reduction](SN2/Reduction.lean), [SN2.lean](SN2.lean), `SN2.main` |

The declarations with names ending in `_of_inputs` or `_of_bridges` are
intermediate lemmas. In [SN2.lean](SN2.lean), `SN2.main` applies
`SN2.theorem3_of_inputs` to `SN2.QA.qutritInput_proved`,
`SN2.orderFive_from_general`, and `SN2.apptTestsInput`. The alternative
proof `SN2.main_finite_order` uses `SN2.orderFive_verified` to obtain the
inequalities through degree five.

## Results in Section 2

| Paper result | Verified Lean coverage |
| --- | --- |
| Lemma 4 (cited Gårding convexity) | [GammaConvexInduction](SN2/GammaConvexInduction.lean), `GammaCompression.lemma4`, proves convexity of the closed Gårding cones. The purity argument also uses coordinatewise monotonicity. |
| Lemma 5 | [Deletion](SN2/Deletion.lean), `InGamma.erase`, including zero and repeated entries. |
| Theorem 6 | [GeneralSix](SN2/GeneralSix.lean), `theorem6`, `theorem6_gamma`, `Weighted.witnessCone_verified` for all finite local dimensions without trace normalization. [SharpEquivalences](SN2/SharpEquivalences.lean) also proves that the bound on the degree is sharp when $k < \min\{m,n\}$. |
| Corollaries 7–9 | [Corollaries](SN2/Corollaries.lean), [Cor9Original](SN2/Cor9Original.lean), [GeneralSixBounds](SN2/GeneralSixBounds.lean), [NativeCorollaries](SN2/NativeCorollaries.lean). The last file includes Equation (7), the bound on the sum of squares of the negative eigenvalues. |
| Corollary 10 | [Cor10Pencil](SN2/Cor10Pencil.lean) proves that an $(n-1)$-block-positive matrix on $\mathbb{C}^n \otimes \mathbb{C}^n$ has at most one negative eigenvalue. [GeneralSixConsequences](SN2/GeneralSixConsequences.lean), `Weighted.cor10_verified` and [Cor10Sharp](SN2/Cor10Sharp.lean), `Weighted.cor10_sharp`, prove sufficiency and optimality for every $n \geq 2$. [ExactCor10](SN2/ExactCor10.lean) gives the largest possible number of smallest eigenvalues in the sum. |
| Corollary 11 | [GeneralDuality](SN2/GeneralDuality.lean), [GeneralSixConsequences](SN2/GeneralSixConsequences.lean), `Weighted.cor11_verified` proves the dual cone criterion for every $k \geq 1$. [MATLAB code](matlab/garding_dual.m) tests membership numerically. |
| Theorem 12 | [GammaBallComplete](SN2/GammaBallComplete.lean) proves the purity criterion for dual cone membership. [GeneralSixConsequences](SN2/GeneralSixConsequences.lean), `Weighted.theorem12_verified` and `Weighted.theorem12_homogeneous_verified`, and [SharpPerturbation](SN2/SharpPerturbation.lean), `Weighted.theorem12_sharp`, prove the purity bound and its optimality, respectively. [SharpEquivalences](SN2/SharpEquivalences.lean), `Weighted.exact_purity_radius`, combines them. |

## Proof method and provenance

The [general proof of Theorem 6](SN2/GeneralSix.lean) uses a
local-unitary orbit, an invariant mean on its closed convex hull, and
a highest-weight argument. [SN2.main](SN2.lean) uses this result for
$k=2$. The alternative proof `SN2.main_finite_order` obtains the
inequalities through degree five using exact Gaussian moments and finite
sums over permutations.

Both Lean proofs use the estimates in Appendix A. The manuscript gives a
direct proof of Lemma 13 for $2$-block-positive matrices. In Lemma 14,
this estimate bounds the sum of the positive eigenvalues of $L$. Section 3
combines Lemmas 14 and 15 to complete the proof of Theorem 3.
