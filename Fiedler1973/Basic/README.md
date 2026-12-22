# General mathematics

Lemmas that say nothing about network science, filed by field as Mathlib files them and named as
Mathlib would name them, so that they can be contributed to Mathlib. They import only Mathlib.

| Module | Contents |
| --- | --- |
| [`Analysis/Matrix/CourantFischer.lean`](Analysis/Matrix/CourantFischer.lean) | The Courant–Fischer theorem for the eigenvalues of a real symmetric matrix, in the maximin form ([`Matrix.IsHermitian.isGreatest_eigenvalues₀`](Analysis/Matrix/CourantFischer.lean#L203)) and the minimax form ([`Matrix.IsHermitian.isLeast_eigenvalues₀`](Analysis/Matrix/CourantFischer.lean#L233)), with the coordinates in the orthonormal basis of eigenvectors on which its proof rests |
| [`Analysis/Matrix/EigenvaluesOneSub.lean`](Analysis/Matrix/EigenvaluesOneSub.lean) | The eigenvalues of `1 - t M` for `t ≥ 0`, in order ([`Matrix.IsHermitian.eigenvalues₀_one_sub_smul`](Analysis/Matrix/EigenvaluesOneSub.lean#L38)) |
| [`Analysis/DiscreteWirtinger.lean`](Analysis/DiscreteWirtinger.lean) | The discrete Wirtinger inequalities, on the cycle ([`Finset.wirtinger_cycle`](Analysis/DiscreteWirtinger.lean#L175)) and on the path ([`Finset.wirtinger_path`](Analysis/DiscreteWirtinger.lean#L185)), with the sharp constants |

Before adding one, search Mathlib and lean4-netsci (`NetworkScience/ForMathlib/`): a lemma that a
second repository of the collection needs moves up the tree, to the lowest hub above both
(lean4-netsci, docs/CONVENTIONS.md, Section 4).
