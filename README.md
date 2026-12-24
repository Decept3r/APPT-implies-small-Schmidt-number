# Absolutely PPT states have Schmidt number at most two

Lean 4 companion to the manuscript by Nathan Regular, Andrew Dutka, and
Nathaniel Johnston, dated December 24, 2026.

**Status: partial formalization of the revised analytic proof.**
The package checks the stated spectral and matrix lemmas and an explicit
reduction of Theorem 3. The unconditional theorem `SN2.main` is **not yet
proved in this package**. The older full formalization mentioned in the
manuscript's Appendix B has not been recovered here. See [STATUS.md](STATUS.md)
for the exact missing inputs and the correspondence with the paper.

## Build and audit

Requires Lean 4.34.1 and Mathlib at the commit pinned by `lakefile.toml`.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The audit prints the theorem types and their axiom dependencies. It is
important to inspect both: the conditional reduction of Theorem 3 is not
an unconditional theorem, even if its axiom dependencies are standard.
The files contain no `sorry`, extra axiom declarations, or `native_decide`.

Start with [SN2/Statement.lean](SN2/Statement.lean) for the precise statement,
[SN2.lean](SN2.lean) for the reduction, and [STATUS.md](STATUS.md) for the
coverage and remaining work. The MATLAB implementation is separate and
not included here.
