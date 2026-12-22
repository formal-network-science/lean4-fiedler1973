# Audit of the paper and the formalization

Paper: Miroslav Fiedler, *Algebraic connectivity of graphs*, Czechoslovak Mathematical Journal 23 (98)
(1973), 298–305, <https://doi.org/10.21136/CMJ.1973.101168>, received 14 April 1972. The audit was made
against the scan of the Czech Digital Mathematics Library, <https://dml.cz/dmlcz/101168>: the paper has
no TeX source. Page numbers are the journal's. The paper numbers its statements (3.1, 3.7, 4.3); every
other claim has a label of this formalization, such as `intro:zero` or `3.7:5`, which begins the
docstring of its Lean statement and its row in [`paper_routes.tsv`](paper_routes.tsv).

Status of the formalization:

- Every mathematical claim of the paper is stated and proved, the entries of the table 4.4 and the
  remarks included. The claims that are false as printed in a degenerate case, and the misprinted entry
  of the table, are proved in the closest correct form, and each printed form is refuted in Lean
  (Sections 3 and 4).
- Every result that the paper's proofs cite is proved, in [`Fiedler1973/External/`](../../Fiedler1973/External) (Section 2). The paper
  of Fiedler (1972) could not be read: its two bounds are stated as this paper quotes them, and proved
  by an argument of the formalization's own.
- There is no `sorry` outside the Challenge and no `axiom`. [`scripts/Audit.lean`](../../scripts/Audit.lean) checks that every
  declaration of the library, and of the modules it uses from the libraries it requires beyond Mathlib,
  depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).
- Comparator accepts the Solution against the Challenge, with Lean's kernel and with NanoDa.
- Every proof follows the paper's argument where the paper gives one. Section 7 lists the claims and steps
  that the paper leaves without an argument, for which the formalization supplies one.

## 1. Summary

| Kind | Findings |
| --- | --- |
| False as printed in a degenerate case | 3.9 for one vertex of a complete graph (E5); 3.11 for `K_{1,1}` (E6); the last assertion of 4.3 for `K₂` (E8); the star of the table 4.4 with two vertices (E9) |
| Misprint that changes a statement | the bound for the cube in the table 4.4 (E10) |
| Gap in a proof, the result stands | the graphs that are not connected in the theorem of Section 1 (E1); the choice of the eigenvector in 3.3 (E2); the components with one vertex and the converse of the equality case in 3.7 (E3, E4); the void graph in 4.3 (E7) |
| Missing hypotheses | Section 4 |
| Redundant hypotheses | Section 5 |
| Misprints | E11 |
| Use of cited results | all correct (Section 2) |

The results of the paper stand. The exceptions concern graphs with one or two vertices, or one vertex of a
complete graph, and one cause accounts for E5 and E6: `b(K_m) = m` fails for `m = 1`.

## 2. Results from prior work and how the paper uses them

### Proved in `External/`

| Result | Where the paper uses it | Source | Theorem in `External/` | Argument |
| --- | --- | --- | --- | --- |
| The eigenvalue of a positive eigenvector of an irreducible nonnegative matrix is simple | p. 298 | Perron–Frobenius, named without a reference | [`External.PerronFrobenius.eigenvector_unique`](../../Fiedler1973/External/PerronFrobenius/Simple.lean#L21) | from the uniqueness of the nonnegative eigenvector in the package lean4-markov-chains |
| The eigenvalues of a real symmetric matrix as greatest minima and least maxima of its form | p. 299, and tacitly in Section 3 | "the well known Courant's theorem", without a reference | [`External.Courant.maximin`](../../Fiedler1973/External/Courant/MinMax.lean#L22), [`External.Courant.minimax`](../../Fiedler1973/External/Courant/MinMax.lean#L31) | the usual one: dimensions of subspaces, and the expansion in an orthonormal basis of eigenvectors |
| The eigenvalues of `A × I + I × B` are the sums of an eigenvalue of `A` and one of `B` | p. 300, 3.4 | C. C. MacDuffee, *The Theory of Matrices* (1933), without a page | [`External.MacDuffee1933.roots_charpoly_kroneckerSum`](../../Fiedler1973/External/MacDuffee1933/KroneckerSum.lean#L23) | diagonalization of both matrices, for real symmetric matrices |
| Two vertices are joined by `v(G)` paths with no other common vertex | p. 304, 4.2 | H. Whitney, Amer. J. Math. 54 (1932) | [`External.Whitney1932.exists_disjoint_paths`](../../Fiedler1973/External/Whitney1932/DisjointPaths.lean#L22) | from the theorem of Menger type of CSLib Frontier, by maximal flows and minimal cuts |
| `1 - σ₂ ≥ 2 (1 - cos (π/n)) μ` for a symmetric stochastic matrix with measure of irreducibility `μ` | p. 304, 4.3 | M. Fiedler, Linear Algebra Appl. 5 (1972), 299–310 | [`External.Fiedler1972.two_mul_one_sub_cos_mul_le`](../../Fiedler1973/External/Fiedler1972/Bounds.lean#L389) | the formalization's own: comparison with the form of a path on the ordered coordinates |
| `1 - σ₂ ≥ 1 - 2 (1 - μ) cos (π/n) - (2μ - 1) cos (2π/n)` | p. 304, 4.3 | the same | [`External.Fiedler1972.one_sub_two_mul_le`](../../Fiedler1973/External/Fiedler1972/Bounds.lean#L405) | the formalization's own: comparison with a path and a circuit |

The paper uses only the statements of these results. The books and papers of MacDuffee, Whitney and
Fiedler (1972) were not read. The first bound and the measure of irreducibility agree with their
quotation in M. Fiedler, *A minimaximin formula and its application to doubly stochastic matrices*,
Matematický časopis 25 (1975), 139–144, <https://dml.cz/dmlcz/126949>. The second bound is stated as this
paper quotes it.

### Standard facts used without citation

| Fact | Where | In the formalization |
| --- | --- | --- |
| A matrix `UUᵀ` is positive semidefinite | p. 298 | Mathlib, `Matrix.posSemidef_self_mul_conjTranspose` |
| A positive semidefinite matrix `M` with `Me = 0` is the Gram matrix of vectors with sum zero | p. 301 | [`exists_gram`](../../Fiedler1973/Properties/Valency.lean#L117) |
| The modulus of an eigenvalue is at most any norm of the matrix | p. 302 | Mathlib, `spectrum.norm_le_norm_of_mem`, for the norm subordinate to the maximum norm ([`norm_lapMatrix`](../../Fiedler1973/Properties/Complement.lean#L360)) |

### Does the paper use each cited result correctly?

| Cited result | Where | Verdict |
| --- | --- | --- |
| Perron–Frobenius | p. 298 | correct for a connected graph, for which `(n - 1) I - A(G)` is irreducible; it does not apply directly to the others (E1) |
| Courant | p. 299 | correct |
| MacDuffee | p. 300 | correct |
| Whitney | p. 304 | correct |
| Fiedler 1972 | p. 304 | correct, when `G` has an edge (E7) |

The authors named on p. 298 (Hoffman, Doob, Ray-Chaudhuri, Seidel) and the remark on the report of
Anderson and Morley (p. 305) give context and are used in no proof.

## 3. Errors and gaps in the paper

### E1. The graphs that are not connected (p. 298)

"From the Perron-Frobenius theorem applied to the matrix `(n - 1) I - A(G)` it follows that `a(G)` is zero if
and only if the graph `G` is not connected." The theorem is about irreducible matrices. It gives one
direction: for a connected graph `0` is a simple eigenvalue of `A(G)`. For a graph that is not connected the
matrix is reducible, and another reason is needed, such as that the vectors `e` of the components are
independent eigenvectors for `0`. The formalization uses the vector `e` of one component, less its mean
([`algebraicConnectivity_eq_zero_iff`](../../Fiedler1973/Introduction/Connected.lean#L55)).
Gap; the claim holds.

### E2. The eigenvector in the proof of 3.3 (p. 299)

"Let `v` be an eigenvector of `A(G₁)` corresponding to the eigenvalue `a(G₁)`." The next display, by which
`(v, 0)` is an eigenvector of `A(G')`, needs `vᵀe = 0` in its last row. When `a(G₁) > 0` this holds for every
such `v`; when `G₁` is not connected, `v` must be chosen orthogonal to `e`, which is possible because the
eigenvalue `0` is then multiple ([`exists_eigenvector`](../../Fiedler1973/Preliminaries.lean#L210)). The number `a(G₁)` is also defined only when at
least two vertices remain; the convention of Section 6 covers the other cases.
Gap; the claim holds.

### E3. The components with one vertex in 3.7, 2° (p. 301)

`b(G) = max b(Gᵢ)` over the components needs a value of `b` for a graph with one vertex, and the paper
defines `a`, hence `b`, for `n ≥ 2`. The matrix of such a component is `0`, so the value that agrees with 1° is
`b(K₁) = 0`, that is, `a(K₁) = 1`. This is the value of 3.6 for `n = 1`. The formalization takes it as the
definition.

### E4. The equality case of (6) (pp. 301–302)

The paper proves that equality in `a(G) ≤ b(G)` forces a complete or a void graph. It does not mention the
converse, which its "if and only if" includes: `a(K_n) = n = b(K_n)`, and both numbers are `0` for the void
graph. Supplied in [`inequality6`](../../Fiedler1973/Properties/Complement.lean#L144).

### E5. 3.9 for one vertex of a complete graph (p. 303)

"Let `G` with `n` vertices contain an independent set of `m` vertices […]. Then `a(G) ≤ n - m`." For `m = 1` and
`G = K_n` this says `n ≤ n - 1`. The proof uses `b(K_m) = m`, which holds for `m ≥ 2` only: `b(K₁) = 0`. For `m = 1`
and a graph that is not complete the claim holds, by the case `m = 2`.
The case of one vertex of a complete graph is excluded in [`theorem3_9`](../../Fiedler1973/Properties/Consequences.lean#L58), and refuted in
[`theorem3_9_fails`](../../Fiedler1973/Properties/Consequences.lean#L79). The use of 3.9 in 3.10 is for two vertices that are not adjacent, and is not affected.

### E6. 3.11 for `p = q = 1` (p. 303)

`K_{1,1} = K₂` and `a(K₂) = 2`, by 3.6, while `min (p, q) = 1`. The proof uses 2° of 3.7 for the complement, whose
components are `K_p` and `K_q`, so again `b(K_m) = m`. When `max (p, q) ≥ 2` it is correct.
Excluded in [`theorem3_11`](../../Fiedler1973/Properties/Consequences.lean#L135), refuted in [`theorem3_11_fails`](../../Fiedler1973/Properties/Consequences.lean#L200).

### E7. The void graph in the proof of 4.3 (p. 304)

The matrix `S = I - q⁻¹(G) A(G)` is not defined when `G` has no edges, since `q(G) = 0`. Both bounds are then
`0 = a(G)`.
Gap; the claim holds.

### E8. The comparison of the bounds of 4.3 for `K₂` (p. 304)

The second bound is said to be better than the first "if and only if `2e(G) > q(G)`", which "is easy to
verify". The second bound minus the first is `2 cos (π/n) (1 - cos (π/n)) (2e(G) - q(G))`. For `n ≥ 3` the factor
before `2e(G) - q(G)` is positive, and the assertion holds. For `n = 2` it is `0`: the two bounds agree, while for
`K₂` one has `2e(G) = 2 > 1 = q(G)`.
`K₂` is excluded in [`theorem4_3_better`](../../Fiedler1973/Connectivity/LowerBound.lean#L147), and [`theorem4_3_better_fails`](../../Fiedler1973/Connectivity/LowerBound.lean#L195) refutes the assertion for it.

### E9. The star with two vertices (p. 304)

The row of the star in the table 4.4 gives `a(G) = 1`. The star on two vertices is `K₂`, with `a(K₂) = 2`
([`theorem4_4_star_fails`](../../Fiedler1973/Examples/Table.lean#L136)). The row holds for `n ≥ 3` ([`theorem4_4_star`](../../Fiedler1973/Examples/Table.lean#L99)).

### E10. The bound for the cube (p. 304)

The table gives `2m sin² (π/2m)` as the bound of 4.3 for the `m`-dimensional cube. The cube has `n = 2^m`
vertices, and `e(G) = q(G) = m`, so the bound is `2m sin² (π/2^m)`: the exponent was lost in print. The two values
agree for `m = 1` and `m = 2`, and differ from `m = 3` on, where the printed one is larger. The value with `2^m` is
proved in [`theorem4_4_cube`](../../Fiedler1973/Examples/Table.lean#L161), and [`theorem4_4_cube_fails`](../../Fiedler1973/Examples/Table.lean#L193) shows that the printed one is not the
bound for `m = 3`.

### E11. Misprints

- P. 301: "If we apply (4) to the matrix": no display has the number (4). It is the inequality of the
  Remark, `2 max mᵢᵢ^(1/2) ≤ Σ mᵢᵢ^(1/2)`.
- P. 302: "To prove 3° and 4°, we shall use (6)": it is (5).
- P. 305, references: "Mc Duffee" is MacDuffee, and "54 (1932,)" is "54 (1932),".

## 4. Missing hypotheses

| Where | Missing hypothesis | Counterexample without it | In the formalization |
| --- | --- | --- | --- |
| 3.9 | `m ≠ 1` or `G` not complete | one vertex of `K_n` (E5) | hypothesis `hm` of [`theorem3_9`](../../Fiedler1973/Properties/Consequences.lean#L58) |
| 3.11 | not `p = q = 1` | `K_{1,1}` (E6) | hypothesis `h` of [`theorem3_11`](../../Fiedler1973/Properties/Consequences.lean#L135) |
| 4.3, last assertion | `G ≠ K₂` | `K₂` (E8) | hypothesis `h` of [`theorem4_3_better`](../../Fiedler1973/Connectivity/LowerBound.lean#L147) |
| 4.4, star | `n ≥ 3` | the star with two vertices (E9) | hypothesis `hn` of [`theorem4_4_star`](../../Fiedler1973/Examples/Table.lean#L99) |

The paper assumes `n ≥ 2` when it defines `a(G)` (p. 298). With the convention of Section 6, the
formalization states 3.2, 3.3, 3.6, 3.9, 3.12, 4.2 and, in 3.7, the first assertion of 1°, 2° and 3° for one vertex
too. The other statements on graphs are for two vertices or more, by a hypothesis or because their own
hypotheses imply it (3.10, 3.11, 4.1). Under that convention the formula of Section 2, (5), (6), 3.1, 3.4, 3.5 and
4° of 3.7 fail for one vertex.

## 5. Redundant hypotheses

| Result | Hypothesis that is not needed | Lean |
| --- | --- | --- |
| 3.12 | that `V₁` and `V₂` are disjoint: `a(G) ≤ a(G₁) + \|V₂\|` holds whenever the two sets cover `V`, by 3.3 | kept in [`theorem3_12`](../../Fiedler1973/Properties/Removal.lean#L162), as printed |

## 6. How the formalization reads the paper

- *Graphs.* Mathlib's `SimpleGraph` on a finite type. The fixed ordering of the vertices is not needed: the
  matrices are indexed by the vertices.
- *The matrix `A(G)`.* Mathlib's `SimpleGraph.lapMatrix`, with real entries. [`lapMatrix_entries`](../../Fiedler1973/Introduction/Matrix.lean#L23) shows that its
  entries are the paper's.
- *Eigenvalues.* Mathlib lists the eigenvalues of a symmetric matrix in decreasing order, counted with
  multiplicity, from the index `0` (`Matrix.IsHermitian.eigenvalues₀`). The second smallest has the index `n - 2`
  ([`secondSmallestEigenvalue`](../../palomar/Fiedler1973/Challenge.lean#L37)).
- *`a(G)` for `n ≤ 1`.* The value is `n`. For `n = 1` this agrees with 3.6, and makes `b(K₁) = 0`, as 3.7 needs (E3).
- *Minima and maxima.* "`min xᵀMx` over `x ∈ W`" is stated as: the number is the least element of the set of the
  values, so that it is attained.
- *Connectivities.* `e(G)` is the least number of edges whose removal leaves a graph that is not connected,
  and `v(G)` the same for vertices, with `n - 1` for the complete graph, as the paper says. On one vertex,
  which no removal disconnects, `e(G) = 0`.
- *The product `G₁ × G₂`.* Mathlib's `SimpleGraph.boxProd`. The matrix `R × S` is the Kronecker product.
- *`G₁ ⊆ G₂` in 3.7, 3°.* `G₁` is a subgraph of `G₂` (`SimpleGraph.Subgraph`), on its own set of vertices.
- *The table 4.4.* "Bound of 4.3" is the better of the two bounds ([`lowerBound`](../../palomar/Fiedler1973/Challenge.lean#L76)). The path, the circuit and
  the star are Mathlib's graphs. The cube has the vectors of `m` bits as vertices, two of them adjacent
  when they differ in one place ([`cube`](../../palomar/Fiedler1973/Challenge.lean#L82)).

The corrections of printed statements are those of Section 4 and E10.

## 7. Departures from the paper's proofs

Every proof makes the paper's argument where the paper gives one. The formalization adds an argument to
the paper's at these steps:

| Result | The paper's argument | The formalization's addition | Why it is necessary | E-item |
| --- | --- | --- | --- | --- |
| `a(G) = 0` if `G` is not connected | Perron–Frobenius for both directions | a vector of `W` that is constant on each component | the theorem does not apply to a reducible matrix | E1 |
| 3.3 | an eigenvector `v` for `a(G₁)` | `v` is chosen orthogonal to `e`; the case of at most one vertex left | the next step fails for other `v` | E2 |
| 3.7, 1° | the maximum over `W` | it is the largest eigenvalue, since the remaining eigenvalue `0`, of `e`, is not larger | the step is left out | |
| 3.7, equality in (6) | only that equality forces a complete or a void graph | the values of `a` and `b` for these graphs | the converse is claimed | E4 |
| 3.7, 2° | `A(G)` is a direct sum | the components with one vertex | `b` is not defined for them | E3 |
| 3.9 | `b(K_m) = m` | the cases `m = 0` and `m = 1` | the equality fails for `m = 1`, and `K₀` is not a graph | E5 |
| 4.3 | the matrix `S` | the void graph | `S` is not defined | E7 |

For these claims the paper gives no argument, and the proof is the formalization's:

| Claim | The formalization's argument |
| --- | --- |
| 3.6 | the form of `A(K_n)` is `n` on `W` |
| 4.3, the comparison of the bounds | the difference of the two bounds (E8) |
| 4.4, `a` of the path and the circuit | the discrete Wirtinger inequalities, with a vector that attains them |
| 4.4, `a` of the star, the complete graph and the cube | 3.11 for the star, 3.6, and 3.4 by induction on the dimension |
| 4.4, `e` and `v` | with `k` the least valency: the graph stays connected when fewer than `k` vertices are removed (for the complete graph, `v(G) = n - 1` by definition), and `e(G) ≤ k`; then 4.2 |
| 4.4, the bound of 4.3 | the first bound when `2e(G) ≤ q(G)` (the star, and the path for `n ≥ 3`); the second, equal to `2k sin² (π/n)`, when `e(G) = q(G) = k` (the circuit, the complete graph, the cube, and the path for `n = 2`) |

In 3.3, that `a(G₁) + 1`, an eigenvalue of `A(G')` different from zero, is at least `a(G')` is read off the
minimum over `W`, since its eigenvector is orthogonal to `e`.

## 8. What each result depends on

| Label | Lean | Results from prior work used |
| --- | --- | --- |
| `intro:entries` | [`lapMatrix_entries`](../../Fiedler1973/Introduction/Matrix.lean#L23) | none |
| `intro:factor` | [`lapMatrix_eq_mul_transpose`](../../Fiedler1973/Introduction/Matrix.lean#L37) | none |
| `intro:matrix` | [`lapMatrix_properties`](../../Fiedler1973/Introduction/Matrix.lean#L76) | none |
| `intro:lambda1` | [`smallest_eigenvalue_eq_zero`](../../Fiedler1973/Introduction/Matrix.lean#L88) | none |
| `intro:zero` | [`algebraicConnectivity_eq_zero_iff`](../../Fiedler1973/Introduction/Connected.lean#L55) | Perron–Frobenius, Courant |
| `sec2:eigenvector` | [`hasEigenvector_one`](../../Fiedler1973/Preliminaries.lean#L22) | none |
| `sec2:courant` | [`secondSmallestEigenvalue_isLeast`](../../Fiedler1973/Preliminaries.lean#L42) | Courant |
| `sec2:min` | [`algebraicConnectivity_isLeast`](../../Fiedler1973/Preliminaries.lean#L189) | Courant |
| `3.1:matrix` | [`lapMatrix_sup_of_disjoint`](../../Fiedler1973/Properties/Monotone.lean#L34) | none |
| `3.1` | [`theorem3_1`](../../Fiedler1973/Properties/Monotone.lean#L46) | Courant |
| `3.2` | [`corollary3_2`](../../Fiedler1973/Properties/Monotone.lean#L61) | Courant |
| `3.3:matrix` | [`lapMatrix_blocks`](../../Fiedler1973/Properties/Removal.lean#L25) | none |
| `3.3:eigenvector` | [`lapMatrix_mulVec_extend`](../../Fiedler1973/Properties/Removal.lean#L64) | none |
| `3.3:one` | [`sub_one_le_algebraicConnectivity_induce`](../../Fiedler1973/Properties/Removal.lean#L88) | Courant |
| `3.3` | [`theorem3_3`](../../Fiedler1973/Properties/Removal.lean#L146) | Courant |
| `3.4:matrix` | [`lapMatrix_boxProd`](../../Fiedler1973/Properties/Product.lean#L17) | none |
| `3.4` | [`theorem3_4`](../../Fiedler1973/Properties/Product.lean#L75) | MacDuffee |
| `lemma3.5:tilde` | [`posSemidef_tilde`](../../Fiedler1973/Properties/Valency.lean#L47) | Courant |
| `lemma3.5` | [`lemma3_5`](../../Fiedler1973/Properties/Valency.lean#L79) | Courant |
| `3.5` | [`theorem3_5`](../../Fiedler1973/Properties/Valency.lean#L94) | Courant |
| `remark3.5:gram` | [`exists_gram`](../../Fiedler1973/Properties/Valency.lean#L117) | none |
| `remark3.5:4` | [`remark3_5`](../../Fiedler1973/Properties/Valency.lean#L143) | none |
| `remark3.5:tilde` | [`remark3_5_tilde`](../../Fiedler1973/Properties/Valency.lean#L161) | Courant |
| `remark3.5:graph` | [`remark3_5_graph`](../../Fiedler1973/Properties/Valency.lean#L172) | Courant |
| `3.6` | [`theorem3_6`](../../Fiedler1973/Properties/Complete.lean#L22) | Courant |
| `3.7:sum` | [`lapMatrix_add_lapMatrix_compl`](../../Fiedler1973/Properties/Complement.lean#L21) | none |
| `3.7:J` | [`dotProduct_sub_mulVec`](../../Fiedler1973/Properties/Complete.lean#L14) | none |
| `3.7:5` | [`equation5`](../../Fiedler1973/Properties/Complement.lean#L42) | Courant |
| `3.7.1` | [`theorem3_7_1`](../../Fiedler1973/Properties/Complement.lean#L97) | Courant |
| `3.7:6` | [`inequality6`](../../Fiedler1973/Properties/Complement.lean#L144) | Perron–Frobenius, Courant |
| `3.7.2:sum` | [`lapMatrix_directSum`](../../Fiedler1973/Properties/Complement.lean#L205) | none |
| `3.7.2` | [`theorem3_7_2`](../../Fiedler1973/Properties/Complement.lean#L273) | Courant |
| `3.7.3` | [`theorem3_7_3`](../../Fiedler1973/Properties/Complement.lean#L297) | Courant |
| `3.7:union` | [`lapMatrix_sup`](../../Fiedler1973/Properties/Monotone.lean#L17) | none |
| `3.7.4` | [`theorem3_7_4`](../../Fiedler1973/Properties/Complement.lean#L340) | Courant |
| `3.7.5:norm` | [`norm_lapMatrix`](../../Fiedler1973/Properties/Complement.lean#L360) | none |
| `3.7.5` | [`theorem3_7_5`](../../Fiedler1973/Properties/Complement.lean#L384) | Courant |
| `3.8` | [`theorem3_8`](../../Fiedler1973/Properties/Consequences.lean#L20) | Courant |
| `3.9:complete` | [`complementaryConnectivity_top`](../../Fiedler1973/Properties/Complement.lean#L137) | Perron–Frobenius, Courant |
| `3.9` | [`theorem3_9`](../../Fiedler1973/Properties/Consequences.lean#L58) | Perron–Frobenius, Courant |
| `3.9:fails` | [`theorem3_9_fails`](../../Fiedler1973/Properties/Consequences.lean#L79) | Courant |
| `3.10` | [`theorem3_10`](../../Fiedler1973/Properties/Consequences.lean#L89) | Perron–Frobenius, Courant |
| `3.11` | [`theorem3_11`](../../Fiedler1973/Properties/Consequences.lean#L135) | Perron–Frobenius, Courant |
| `3.11:fails` | [`theorem3_11_fails`](../../Fiedler1973/Properties/Consequences.lean#L200) | Courant |
| `3.12` | [`theorem3_12`](../../Fiedler1973/Properties/Removal.lean#L162) | Courant |
| `4.1` | [`theorem4_1`](../../Fiedler1973/Connectivity/Vertex.lean#L16) | Perron–Frobenius, Courant |
| `4.2:paths` | [`exists_vertexConnectivity_paths`](../../Fiedler1973/Connectivity/Edge.lean#L18) | Whitney |
| `4.2` | [`theorem4_2`](../../Fiedler1973/Connectivity/Edge.lean#L27) | Whitney |
| `4.3:matrix` | [`stochastic_matrix`](../../Fiedler1973/Connectivity/LowerBound.lean#L51) | none |
| `4.3:1` | [`theorem4_3_first`](../../Fiedler1973/Connectivity/LowerBound.lean#L113) | Courant, Fiedler 1972, first bound |
| `4.3:2` | [`theorem4_3_second`](../../Fiedler1973/Connectivity/LowerBound.lean#L127) | Courant, Fiedler 1972, second bound |
| `4.3:better` | [`theorem4_3_better`](../../Fiedler1973/Connectivity/LowerBound.lean#L147) | none |
| `4.3:better-fails` | [`theorem4_3_better_fails`](../../Fiedler1973/Connectivity/LowerBound.lean#L195) | Whitney |
| `4.4:path-a` | [`algebraicConnectivity_pathGraph`](../../Fiedler1973/Examples/PathCycle.lean#L122) | Courant |
| `4.4:path-ev` | [`connectivity_pathGraph`](../../Fiedler1973/Examples/Connectivity.lean#L27) | Whitney |
| `4.4:path` | [`theorem4_4_path`](../../Fiedler1973/Examples/Table.lean#L54) | Courant, Whitney |
| `4.4:circuit-a` | [`algebraicConnectivity_cycleGraph`](../../Fiedler1973/Examples/PathCycle.lean#L207) | Courant |
| `4.4:circuit-ev` | [`connectivity_cycleGraph`](../../Fiedler1973/Examples/Connectivity.lean#L62) | Whitney |
| `4.4:circuit` | [`theorem4_4_circuit`](../../Fiedler1973/Examples/Table.lean#L82) | Courant, Whitney |
| `4.4:star-ev` | [`connectivity_starGraph`](../../Fiedler1973/Examples/Connectivity.lean#L76) | Whitney |
| `4.4:star` | [`theorem4_4_star`](../../Fiedler1973/Examples/Table.lean#L99) | Perron–Frobenius, Courant, Whitney |
| `4.4:star-fails` | [`theorem4_4_star_fails`](../../Fiedler1973/Examples/Table.lean#L136) | Courant |
| `4.4:complete-ev` | [`connectivity_top`](../../Fiedler1973/Examples/Connectivity.lean#L86) | Whitney |
| `4.4:complete` | [`theorem4_4_complete`](../../Fiedler1973/Examples/Table.lean#L145) | Courant, Whitney |
| `4.4:cube-ev` | [`connectivity_cube`](../../Fiedler1973/Examples/Connectivity.lean#L210) | Whitney |
| `4.4:cube` | [`theorem4_4_cube`](../../Fiedler1973/Examples/Table.lean#L161) | Courant, MacDuffee, Whitney |
| `4.4:cube-fails` | [`theorem4_4_cube_fails`](../../Fiedler1973/Examples/Table.lean#L193) | Courant, MacDuffee, Whitney |

[`scripts/route_check.py`](../../scripts/route_check.py) compares the results that each formal proof uses with those that the paper's
proof cites ([`paper_routes.tsv`](paper_routes.tsv)). They agree, except for the differences in
[`route_differences.tsv`](route_differences.tsv), each with its reason: uses that the paper leaves
implicit, and the additions of Section 7.

## 9. Not formalized

These are not mathematical claims:

- that `A(G)` "is frequently used to enumerate the spanning trees" (p. 298);
- that many authors have characterized graphs by the spectra of their matrices (p. 298);
- the remark that W. N. Anderson Jr. and T. D. Morley had obtained some of the results (p. 305).

## 10. The paper in the literature

From the paper's own account and a search of 2026-12-21: arXiv, the web, GitHub, the Czech Digital
Mathematics Library, Mathlib, the Archive of Formal Proofs and the web archive of the Lean Zulip. zbMATH
answered only some of the queries. Works read only through another one are marked with it.

### Before the paper

- The matrix `A(G)` is that of the theorem on the number of spanning trees, usually attributed to
  G. Kirchhoff (1847), <https://doi.org/10.1002/andp.18471481202>.
- A. K. Kelmans, "The number of trees in a graph", I and II, Avtomat. i Telemeh. 26 (1965) and 27 (1966),
  related the eigenvalues of a graph and of its complement: `λᵢ(G) + λ_{n-i}(Ḡ) = n` for `1 ≤ i ≤ n - 1`, in
  decreasing order, which contains 1° of 3.7. In a paper of 1967 he proved that no eigenvalue exceeds `n` (both according to
  B. Mohar, "The Laplacian spectrum of graphs" (1991), <https://users.fmf.uni-lj.si/mohar/Papers/Spec.pdf>,
  and to A. Deng, A. Kelmans and J. Meng, <https://arxiv.org/abs/1705.05011>). The paper does not mention this work.
- K. M. Hall, "An r-dimensional quadratic placement algorithm", Management Science 17 (1970), 219–229,
  <https://doi.org/10.1287/mnsc.17.3.219>, used the second smallest eigenvalue of the same matrix, and its
  eigenvector, to place the vertices of a graph on a line, and proved that `0` is a simple eigenvalue for a
  connected graph, one direction of the theorem of Section 1. The paper does not mention it.
- M. Fiedler, "Bounds for eigenvalues of doubly stochastic matrices" (1972), is the source of the bounds of
  4.3 (Section 2).

The paper names `a(G)`, treats it as a measure of connectivity, and compares it with `v(G)` and `e(G)`.

### Concurrent work

W. N. Anderson Jr. and T. D. Morley, "Eigenvalues of the Laplacian of a graph", University of Maryland Technical
Report TR-71-45 (6 October 1971), <https://ntrs.nasa.gov/citations/19720008812>, published in Linear and
Multilinear Algebra 18 (1985), 141–145, <https://doi.org/10.1080/03081088508817681>. The paper's closing remark
says that they had obtained some of its results. The report proves that every eigenvalue is at most `n`, that
the multiplicity of `0` is the number of components of `G`, the relation with the complement behind 1° of 3.7,
the spectrum of `K_n` (3.6), and that the largest eigenvalue is at most the largest sum `vᵢ + vₖ` over the edges,
and so at most `2 max vᵢ`, the right side of 5° of 3.7. It lists without proof the spectra of the complete
bipartite graphs, the circuits and the paths, which contain 3.11 and values of the table 4.4. It does not single out the second eigenvalue, and has nothing on the connectivities. Fiedler
presented his paper at a meeting in May 1971 (its footnote, p. 298).

### Since the paper

On the results of the paper:

- Fiedler, "A property of eigenvectors of nonnegative symmetric matrices and its application to graph theory",
  Czechoslovak Math. J. 25 (1975), 619–633, <https://doi.org/10.21136/CMJ.1975.101357>, extended `a(G)` to
  graphs with positive weights on the edges and studied its eigenvectors.
- Fiedler, "A minimaximin formula and its application to doubly stochastic matrices", Matematický časopis 25
  (1975), 139–144, <https://dml.cz/dmlcz/126949>, gives another proof of the first bound for stochastic matrices.
- N. Alon and V. D. Milman, "λ₁, isoperimetric inequalities for graphs, and superconcentrators", J. Combin.
  Theory Ser. B 38 (1985), 73–88, <https://doi.org/10.1016/0095-8956(85)90092-9>, related `a(G)` to the expansion
  and the diameter of `G`, and proved again 3.4 for connected graphs and the first inequality of 3.5.
- S. Kirkland, J. Molitierno, M. Neumann and B. Shader, "On graphs with equal algebraic and vertex
  connectivity", Linear Algebra Appl. 341 (2002), 45–56, <https://doi.org/10.1016/S0024-3795(01)00312-3>,
  characterized the equality in 4.1 (read in the abstract and in the survey of de Abreu).
- R. Grone and R. Merris improved the left side of 5° of 3.7 to `max vᵢ + 1` for a graph with an edge (according
  to X.-D. Zhang, <https://arxiv.org/abs/1111.2897>).
- G. Berkolaiko, J. Kennedy, P. Kurasov and D. Mugnolo, <https://arxiv.org/abs/1702.05264> (2017), gave another
  proof of the first bound of 4.3, for graphs with multiple edges, with equality only for the paths in which
  every edge is repeated `e(G)` times.
- For simple graphs, X. Chen and Y. Hou, Czechoslovak Math. J. 65 (2015), 701–712,
  <https://dml.cz/dmlcz/144438>, gave a lower bound for `a(G)` that is quadratic in the vertex connectivity, and
  G. Yu and others, <https://arxiv.org/abs/1911.12542> (preprint, 2019), claim that the least `a(G)` of a
  2-connected graph is that of the circuit.
- For graphs with a given least valency, H. Zhu, <https://arxiv.org/abs/2609.06818>, and M. Abdi and
  E. Ghorbani, <https://arxiv.org/abs/2609.26699> (preprints of September 2026), claim the asymptotic value of the
  least `a(G)`. Zhu also claims a sharp asymptotic bound by the edge connectivity, for regular graphs whose
  valency grows.
- C. W. Wu, "Algebraic connectivity of directed graphs", Linear and Multilinear Algebra 53 (2005), 203–223,
  <https://doi.org/10.1080/03081080500054810>, extended the notion to directed graphs.

Surveys: Mohar (1991, above), and N. M. M. de Abreu, "Old and new results on algebraic connectivity of graphs",
Linear Algebra Appl. 423 (2007), 53–73, <https://doi.org/10.1016/j.laa.2006.08.017>.

The search found no published correction of E5, E6, E8 or E10. The survey of de Abreu restates 3.9 and 3.11
without the exceptions, and the value for the star with the condition that excludes `K₂` (E9).

### Formalizations

None is of the paper as a whole. Those found cover parts of it, and the search found them after the proofs
here were written: this work consulted none of them.

| Where | What it has |
| --- | --- |
| [Mathlib](https://github.com/leanprover-community/mathlib4) (Lean 4) | the Laplacian matrix, that it is positive semidefinite, and that the dimension of its kernel is the number of components; used here |
| [Tau Ceti](https://github.com/TauCetiProject/TauCeti) (Lean 4, `TauCeti/Combinatorics/SimpleGraph/LapMatrix`, from November 2026) | the algebraic connectivity, with 3.1, 3.2, the first inequality of 3.5, 4.1 and 4.2, `a(G) > 0` exactly for connected graphs, 1° of 3.7, 2° for the spectra, 3° for graphs on the same vertices, the right side of 5°, also in the sharper form of Anderson and Morley, the bound of Grone and Merris, which sharpens the left side, and the value for the path; the theorem of Courant and Fischer. The first bound of 4.3 is in an open pull request, [#61427](https://github.com/TauCetiProject/TauCeti/pull/61427), of 17 December 2026 |
| [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers) (Lean 4, `PaperLib/Combinatorics/SpectralGraph` and `PaperLib/Combinatorics/Graph/LaplacianSpectrum.lean`, December 2026, on Tau Ceti) | 3.3 when two vertices remain, 3.4, 3.6, 3.11 for `p + q ≥ 3` with `a(K_{1,1}) = 2` apart, the inequality (6) and the right side of 5° of 3.7, 4.1 and 4.2, `a` of the path, the circuit and the cube, `e` of the path and the complete graph, the bound `a(G) ≥ (e(G)/n)³/36`, and versions for weighted graphs |
| [Lean Pool](https://github.com/LeanPool/lean-pool/blob/main/LeanPool/ACMax.lean) (Lean 4, September 2026) | `a(G) ≤ 2` for the graphs with `2(n - 2)` edges |
| [Archive of Formal Proofs](https://www.isa-afp.org) (Isabelle/HOL) | the theorems of Perron and Frobenius ([2016](https://www.isa-afp.org/entries/Perron_Frobenius.html)), Menger ([2017](https://www.isa-afp.org/entries/Menger.html)) and Courant and Fischer ([2024](https://www.isa-afp.org/entries/Two_Hermitian_Results.html)); no algebraic connectivity |
| [lean4-menger1927](https://github.com/formal-network-science/lean4-menger1927) (Lean 4, of this collection) | Menger's theorem for finite graphs |

Not found elsewhere: the lemma and the remark of 3.5, 4° of 3.7, the second bound of 4.3 with the comparison of the
two bounds, and the bounds of 4.3 in the table 4.4.

## 11. What's next

### Open directions

- *The bounds of 4.3 for simple graphs.* They come from a theorem on stochastic matrices, for which the
  weight across every cut can sit between two consecutive indices. In a simple graph two vertices are
  joined by at most one edge, so that for `e(G) ≥ 2` the first bound is not attained (Section 10). What is the
  least `a(G)` of a simple graph with `n` vertices and edge connectivity `k ≥ 2`? Zhu claims an asymptotically
  sharp bound for regular graphs of growing valency, and google-deepmind/formal-papers proves
  `a(G) ≥ (k/n)³/36`, which is better than the first bound when `k` exceeds a multiple of `√n` (Section 10).

### Simpler proofs

Each of these is checked on paper only.

| Result | The paper's argument | A simpler one | What it saves |
| --- | --- | --- | --- |
| Lemma of 3.5 | the matrix `M̃ = M - λ₂ (I - n⁻¹J)` is positive semidefinite, so its diagonal is nonnegative | the vector `x = [n(n-1)]^(-1/2) (n eᵢ - e)` of `W`, which the paper uses in 3.7, has `xᵀMx = n mᵢᵢ / (n-1)`, since `Me = 0`; so `λ₂ ≤ n mᵢᵢ / (n-1)` by the minimum over `W` | the matrix `M̃`, which only the Remark needs |
| 3.7, 5°, left inequality | 3.5 for the complement | the same vector in (5) | the passage to the complement |
| 3.7, 5°, right inequality | the norm of `A(G)` | `(xᵢ - xₖ)² ≤ 2xᵢ² + 2xₖ²` for each edge gives `xᵀA(G)x ≤ 2 Σ vᵢ xᵢ²` | the theorem on eigenvalues and norms |
| 3.9, `m ≥ 2` | `b(K_m) = m` and 3° of 3.7 for the complement | 3.3: remove the `n - m` other vertices; the independent set that remains is not connected, so `a(G) - (n - m) ≤ 0` | Section 3.7, and the false case is visible: one vertex is connected |
| 4.2 | Whitney's theorem on `v(G)` disjoint paths | the textbook proof: let a least cut separate `S` from its complement `T`. If every vertex of `S` is joined to every vertex of `T`, then `e(G) = \|S\| \|T\| ≥ n - 1 ≥ v(G)`. If not, let `x` in `S` and `y` in `T` not be adjacent: the neighbours of `x` in `T` and the other vertices of `S` with a neighbour in `T` separate `x` from `y`, and are at most `e(G)` | the theorem of Menger and Whitney |

### The formalization

- [`Fiedler1973/Basic/`](../../Fiedler1973/Basic) holds the Courant–Fischer theorem for real symmetric matrices, the order of the
  eigenvalues of `1 - tM`, and the discrete Wirtinger inequalities on the path and the circuit. Mathlib has
  none of them at the version used here; Tau Ceti has the first, over `ℝ` and `ℂ`. It would go to
  `Mathlib/Analysis/Matrix/`, and needs only the spectral theorem.
- 3.1, 3.2, 3.4, 3.5 and the first part of 4.3 use only that `A(G)` is symmetric with zero row sums and entries of
  the right sign. Stating them for such matrices would cover Fiedler's extension of 1975 to graphs with
  weights on the edges; 3.3, 3.6 and 3.7 use the weight `1`.
- [`algebraicConnectivity`](../../palomar/Fiedler1973/Challenge.lean#L47) and the results of Sections 2 and 3 are the natural start of the shared library
  of the hub, for the papers on spectral graph theory that use `a(G)`.
- A bridge to the algebraic connectivity of Tau Ceti (Section 10) would let each development use the other's
  theorems. The two agree for `n ≠ 1`: for one vertex the value is `0` there and `1` here.
- [`Fiedler1973/External/`](../../Fiedler1973/External) holds statements that other formalizations can use: the simplicity of the
  Perron–Frobenius eigenvalue, the eigenvalues of a Kronecker sum, and the two bounds for symmetric
  stochastic matrices. A reading of Fiedler (1972) would allow a proof of the last two by its own
  argument.
