# Absolutely PPT states have Schmidt number at most two

Lean 4 companion to the December 24, 2026 manuscript by Nathan Regular,
Andrew Dutka, and Nathaniel Johnston.

## Main theorem (fully verified)

[**`SN2.main : SN2.MainTheorem`**](SN2.lean) is an unconditional Lean proof
of Theorem 3 in the paper. Every absolutely PPT operator on a finite
complex bipartite space has Schmidt number at most two after every global
unitary conjugation.

The theorem is stated in [`SN2/Statement.lean`](SN2/Statement.lean). The
conclusion is a finite sum of projectors onto vectors that are sums of
two product vectors. No trace normalization is required. This is not
the open conjecture that APPT implies absolute separability.

The proof follows the **analytic** December 24 manuscript: all three
formerly outstanding proof inputs are discharged, including the order-five
witness cone, the physical APPT slot construction and the qubit–qudit
separability argument needed at small dimension. The all-orders witness theorem uses the genuine local-unitary exterior
representation, a finite-dimensional invariant orbital mean and an
elementary highest-weight/Ferrers-board argument. A second, independent
order-five proof uses exact positive finite Gaussian moment formulas.
The final clipping estimates are analytic in both routes.

## Reproduce

Use Lean 4.34.1 and Mathlib at the exact commit pinned in
`lakefile.toml`.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

`Audit.lean` checks the theorem statement and prints axiom dependencies.
`SN2.main` depends only on Lean's standard `propext`,
`Classical.choice`, and `Quot.sound` axioms. There are no `sorry`
declarations, additional axioms, or `native_decide` in the proof.

See [STATUS.md](STATUS.md) for the theorem-by-theorem map and the scope
of the supplementary results. The full arbitrary-order Theorem 6, Corollaries 7–11, both directions
of Theorem 12, Theorem 13, and Example 14 are now also formalized.
The background Gårding convexity and deletion lemmas are also checked,
without adding any assumptions.

The MATLAB implementation is separate.
