# Absolutely PPT states have Schmidt number at most two

Lean 4 proofs and MATLAB code accompanying the paper by Nathan Regular,
Andrew Dutka, and Nathaniel Johnston.

**Theorem 3.** Every absolutely PPT state has absolute Schmidt number at most two.

[Read the theorem in Lean](SN2/Statement.lean) · [Find a result from the paper](STATUS.md) · [Verify the proofs](#verifying-the-lean-proofs) · [Use the MATLAB code](#matlab-implementation)

## What Lean proves

A positive semidefinite matrix $\rho$ on $\mathbb{C}^m \otimes \mathbb{C}^n$
is absolutely PPT if $V\rho V^\ast$ has positive partial transpose for every
unitary matrix $V$. For every such $\rho$ and every unitary matrix $U$,
[`SN2.main`](SN2.lean) proves that there is a finite decomposition

$$
U\rho U^\ast = \sum_{i=1}^r x_i x_i^\ast, \qquad x_i = a_i \otimes b_i + c_i \otimes d_i.
$$

The vectors $x_i$ need not have norm one. When $\mathrm{Tr}(\rho)=1$,
normalizing the nonzero vectors gives a convex combination of pure states
of Schmidt rank at most two, with weights $\lVert x_i\rVert^2$. Lean also proves
[this equivalence](SN2/NormalizedEnsemble.lean).

## Where to find the proofs

Section 3 proves Theorem 3 using Lemmas 13–15 in Appendix A.
Appendix B describes the formal verification. The Lean sources
follow a slightly earlier draft, so some declaration names retain
the earlier numbering and some intermediate proofs differ.

| Result | Lean source |
| --- | --- |
| Theorem 3. Absolute PPT implies absolute Schmidt number at most two | [Statement](SN2/Statement.lean) and [proof](SN2.lean) |
| Theorem 6. Eigenvalues of $k$-block-positive matrices | [Gårding cone bound](SN2/GeneralSix.lean) and [optimality](SN2/SharpEquivalences.lean) |
| Corollary 11. A sufficient condition for absolute Schmidt number | [Dual cone criterion](SN2/GeneralSixConsequences.lean) |
| Theorem 12. Optimal purity bound | [Sufficiency](SN2/GeneralSixConsequences.lean) and [optimality](SN2/SharpPerturbation.lean) |
| Lemma 13. Trace norm bound after omitting the largest eigenvalue | [Trace](SN2/Trace.lean) and [Sign](SN2/Sign.lean) (`SN2.trace_tail`) |
| Lemma 14. Decomposition $W=U+L$ and bounds on $\beta$, $f$, and $t$ | [Cap](SN2/Cap.lean) and [Pairing](SN2/Pairing.lean) |
| Lemma 15. Nonnegativity of $\mathrm{Tr}(W\rho)$ for absolutely PPT matrices $\rho$ | [Partial transpose tests](SN2/PTTests.lean), [interval estimates](SN2/Intervals.lean), and [spectral bounds](SN2/Spectral.lean) |

The proof of Theorem 3 in `SN2.main` uses Theorem 6 with $k=2$.
A second proof, `SN2.main_finite_order`, obtains the required inequalities
through degree five by [a finite averaging argument](SN2/OrderFive.lean).
Both proofs use the estimates in Appendix A. See [STATUS.md](STATUS.md)
for a detailed guide to the proofs and the other results in the paper.

## Verifying the Lean proofs

With [Lean and Lake](https://lean-lang.org/install/) installed, run the
following commands from the directory containing `lakefile.toml`.
The project specifies [Lean 4.34.1](lean-toolchain) and a
[fixed Mathlib revision](lakefile.toml).

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

[Audit.lean](Audit.lean) checks the declarations and reports their axiom
dependencies. Look for these two lines in the output (they appear
among the checks of other results).

```text
'SN2.main_finite_order' depends on axioms: [propext, Classical.choice, Quot.sound]
'SN2.main' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The audit prints these lists for manual inspection. To replay the compiled
proofs after building the project, run

```sh
lake env leanchecker --verbose SN2
```

## MATLAB implementation

Open the [matlab](matlab) directory in MATLAB or add it to your path.
The general case requires [CVX](https://cvxr.com/cvx/) with a semidefinite
programming solver. The Lean proofs are independent of the MATLAB code.

By [Corollary 11](SN2/GeneralSixConsequences.lean), a state $\rho$ on
$\mathbb{C}^m \otimes \mathbb{C}^n$ has absolute Schmidt number at most
$k$ if its eigenvalue vector belongs to the dual Gårding cone
$(\Gamma_s^{mn})^\circ$, where $s=\binom{k+2}{2}-1$.
For a density matrix `rho` and a positive integer `k`, run

```matlab
s = nchoosek(k+2,2) - 1;
in = garding_dual(eig(rho),s);
```

For a vector of length $d$, the function uses closed-form expressions
when $s=1$, $s=2$, or $s \geq d$.

For example, the following state on $\mathbb{C}^3 \otimes \mathbb{C}^3$
passes the test for $k=2$.

```matlab
rho = diag([9 ones(1,8)])/17;
[in,margin] = garding_dual(eig(rho),5)  % in = 1, margin approximately 1/153
```

| `in` | Meaning |
| --- | --- |
| `1` | The vector passes the membership test to numerical tolerance. |
| `0` | The vector fails the test. The state may still have absolute Schmidt number at most $k$. |
| `-1` | The solver could not determine membership reliably. |

The function [garding_dual.m](matlab/garding_dual.m) accepts any real
vector and implements the semidefinite representations of
[Saunderson and Parrilo](https://arxiv.org/abs/1208.1443).
Run `help garding_dual` for the margin and tolerance conventions.
Run [`test_garding_dual`](matlab/test_garding_dual.m) to check both
semidefinite recursions against examples with known solutions.
