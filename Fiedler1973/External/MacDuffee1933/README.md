# MacDuffee 1933: the eigenvalues of a Kronecker sum

C. C. MacDuffee, *The Theory of Matrices*, Springer, Berlin 1933, the paper's reference [1].

| Lean | Statement | Use in Fiedler 1973 |
| --- | --- | --- |
| [`External.MacDuffee1933.roots_charpoly_kroneckerSum`](KroneckerSum.lean#L23) | for real symmetric matrices `A` and `B`, the eigenvalues of `A × I + I × B`, with multiplicity, are the sums `μ + ν` of the eigenvalues of `A` and of `B` | 3.4, p. 300: `A(G₁ × G₂) = A(G₁) × I + I × A(G₂)` |

The paper cites the book for "a well known result from the matrix theory", with no page. The
statement here is for real symmetric matrices, the case that the paper needs. The proof
diagonalizes both matrices; it is not taken from the book, which was not consulted.
