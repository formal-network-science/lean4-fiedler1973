# Courant's theorem

The paper calls it "the well known Courant's theorem" and gives no reference (p. 299). It is known as
the Courant–Fischer theorem, or the minimax principle.

| Lean | Statement | Use in Fiedler 1973 |
| --- | --- | --- |
| [`External.Courant.maximin`](MinMax.lean#L22), [`External.Courant.minimax`](MinMax.lean#L31) | the `k`-th eigenvalue, in decreasing order, of a real symmetric matrix `M` is the greatest minimum of `xᵀMx` over the unit vectors of a subspace of dimension `k`, and the least maximum over those of a subspace of codimension `k - 1` | p. 299: the second smallest eigenvalue of a positive semidefinite matrix `M` with `Me = 0` is the minimum of `xᵀMx` over the unit vectors orthogonal to `e`; used tacitly from there on |

Mathlib does not have the theorem for these eigenvalues. The proof is the usual one, by the
dimensions of the subspaces and the expansion in an orthonormal basis of eigenvectors, in
[`Fiedler1973/Basic/Analysis/Matrix/CourantFischer.lean`](../../Basic/Analysis/Matrix/CourantFischer.lean).
