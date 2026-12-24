# Reproduction record

The exact project was checked locally with Lean **4.34.1** and Mathlib
`d13f23b723b8a846827a245b89c10fc7d3f11612`.

The following commands completed successfully:

* `lake build` — all required modules built.
* `lake env lean Audit.lean` — declaration types and dependencies checked.
* An independent end-to-end Lean check of the exact main statement
  (finite sum of projectors onto a sum of two product vectors after
  every actual global unitary) also passed. A separate `leanchecker` replay
  completed successfully for all 68 selected core and qubit-primal module
  objects, including the top-level SN2 module.

The decisive audit output is:

```
SN2.main : SN2.MainTheorem
'SN2.main' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The MainTheorem definition is available in `SN2/Statement.lean`.
The three intermediate inputs `SN2.orderFive_verified`,
`SN2.apptTestsInput`, and `SN2.QA.qutritInput_proved` are all
proved declarations, not added axioms. The audit also checks
`SN2.boardFormula_verified`, `SN2.Weighted.theorem13`,
`SN2.Weighted.duality`, `SN2.gamma_ball`,
`SN2.Weighted.theorem12_sharp`, and the actual qubit criterion.

The accompanying STATUS.md distinguishes the complete main theorem
from supplementary general-order results which still retain an explicit
mathematical premise. Linter warnings in some files are nonfatal and
do not add axioms.
