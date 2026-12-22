# Fiedler 1972: bounds for the eigenvalues of doubly stochastic matrices

M. Fiedler, *Bounds for eigenvalues of doubly stochastic matrices*, Linear Algebra and Its
Applications 5 (1972), 299–310, the paper's reference [2].

`μ(S)`, the measure of irreducibility of a matrix `S` ([`External.Fiedler1972.measureOfIrreducibility`](Bounds.lean#L37)),
is the least sum of the entries `s_ik` with `i` in a set `M` of indices and `k` outside it, over the
sets `M` that are neither empty nor full. For a symmetric stochastic matrix with `n ≥ 2` rows and
eigenvalues `1 = σ₁ ≥ σ₂ ≥ …`:

| Lean | Statement | Use in Fiedler 1973 |
| --- | --- | --- |
| [`External.Fiedler1972.two_mul_one_sub_cos_mul_le`](Bounds.lean#L389) | `1 - σ₂ ≥ 2 (1 - cos (π / n)) μ` | 4.3, p. 304, the first bound |
| [`External.Fiedler1972.one_sub_two_mul_le`](Bounds.lean#L405) | `1 - σ₂ ≥ 1 - 2 (1 - μ) cos (π / n) - (2 μ - 1) cos (2π / n)` | 4.3, p. 304, the second bound |

The source could not be read. The statements are those that the paper quotes. The measure of
irreducibility and the first bound also agree with their quotation in M. Fiedler, *A minimaximin
formula and its application to doubly stochastic matrices*, Matematický časopis 25 (1975), 139–144,
<https://dml.cz/dmlcz/126949>. The second bound is checked against the 1973 paper only.

The proof is the formalization's own. It puts the coordinates of a vector in decreasing order, and
compares the form `xᵀx - xᵀSx` with the forms of the path and of a circuit through the ordered
indices, whose least values are given by the discrete Wirtinger inequalities
([`Fiedler1973/Basic/Analysis/DiscreteWirtinger.lean`](../../Basic/Analysis/DiscreteWirtinger.lean)). The docstring of the module has the details.
