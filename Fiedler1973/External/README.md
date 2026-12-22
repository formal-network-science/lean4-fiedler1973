# The results from prior work

The results of other works that the paper's proofs use. One directory per source,
`Fiedler1973/External/<Source>/`, with modules `Fiedler1973.External.<Source>.…`, declarations in
the namespace `External.<Source>`, and a README that gives the source, the statement, the
argument that proves it, and how the paper uses it. Each result is stated in its source's terms and
proved. These modules import Mathlib, [`Fiedler1973/Basic/`](../Basic) and the libraries this repository
requires, never the paper's library.

| Directory | Result | Where the paper uses it |
| --- | --- | --- |
| [`PerronFrobenius/`](PerronFrobenius) | the eigenvalue of a positive eigenvector of an irreducible nonnegative matrix is simple | Section 1, p. 298 |
| [`Courant/`](Courant) | the eigenvalues of a real symmetric matrix as minima and maxima of its form | Section 2, p. 299, and tacitly in Section 3 |
| [`MacDuffee1933/`](MacDuffee1933) | the eigenvalues of `A × I + I × B` are the sums of the eigenvalues | 3.4, p. 300 |
| [`Whitney1932/`](Whitney1932) | two vertices are joined by `v(G)` paths with no other common vertex | 4.2, p. 304 |
| [`Fiedler1972/`](Fiedler1972) | two lower bounds for `1 - σ₂` of a symmetric stochastic matrix | 4.3, p. 304 |

A source that another repository of the collection already formalizes (lean4-netsci, a hub's
library, or the repository of a paper) is not formalized again: its statement here is proved from
that repository's theorem (lean4-netsci, docs/CONVENTIONS.md, Sections 4 and 6).
