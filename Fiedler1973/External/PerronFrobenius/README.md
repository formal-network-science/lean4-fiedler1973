# The Perron–Frobenius theorem

The paper names the theorem without a reference (p. 298).

| Lean | Statement | Use in Fiedler 1973 |
| --- | --- | --- |
| [`External.PerronFrobenius.eigenvector_unique`](Simple.lean#L21) | for an irreducible matrix with nonnegative entries, two eigenvectors for the eigenvalue of a positive eigenvector are proportional | p. 298: applied to `(n - 1) I - A(G)`, for which `e` is a positive eigenvector, it gives that `0` is a simple eigenvalue of `A(G)` when `G` is connected |

It is proved from the theorem of the package
[lean4-markov-chains](https://github.com/vltanh/lean4-markov-chains) (`MarkovChains`), whose
module on Perron–Frobenius theory this repository requires.
