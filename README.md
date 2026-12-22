# Fiedler 1973, in Lean

[![Lean Action CI](https://github.com/formal-network-science/lean4-fiedler1973/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/formal-network-science/lean4-fiedler1973/actions/workflows/lean_action_ci.yml)

A Lean 4 formalization of Miroslav Fiedler (1973), "Algebraic connectivity of graphs", Czechoslovak
Mathematical Journal 23 (98), 298–305, <https://doi.org/10.21136/CMJ.1973.101168>. It belongs to the hub
[lean4-netsci-spectral](https://github.com/formal-network-science/lean4-netsci-spectral) (Spectral
graph theory), in the collection rooted at
[lean4-netsci](https://github.com/formal-network-science/lean4-netsci).

The algebraic connectivity `a(G)` of a graph `G` is the second smallest eigenvalue of its Laplacian
matrix `A(G) = D - A`, the diagonal matrix of the valencies less the adjacency matrix. It is zero exactly when
`G` is not connected. The paper shows that `a(G)` behaves as a measure of connectivity: it grows with the
edges, drops by at most one when a vertex is removed, is at most the vertex connectivity `v(G)` when `G` is
not complete, and is bounded below by the edge connectivity `e(G)`.

Every mathematical claim of the paper is formalized and proved, by the paper's argument where it gives
one, and so is every result that its proofs cite. Some statements fail as printed in a case with one or two vertices, or one
vertex of a complete graph, and one entry of the last table is misprinted: these are proved in the closest
correct form, with a theorem that refutes the printed one.

## Status

| Part of the paper | Formalization |
| --- | --- |
| Section 1, p. 298: the matrix `A(G)`, and `a(G) = 0` exactly when `G` is not connected | proved |
| Section 2, pp. 298–299: `a(G)` as a minimum, Courant's theorem | proved |
| Section 3, pp. 299–303: the properties 3.1 to 3.12 of `a(G)`, with the lemma and the remark | proved; 3.9 and 3.11 without a degenerate case (E5, E6) |
| Section 4, pp. 303–304: the connectivities, the bounds 4.1 to 4.3, the table 4.4 | proved; the last assertion of 4.3 without `K₂` (E8), the star with `n ≥ 3` (E9), and one entry of the table corrected (E10) |
| Cited results: Perron–Frobenius, Courant, MacDuffee, Whitney, Fiedler (1972) | proved |

## Main results

`n` is the number of vertices, `vᵢ` are the valencies, `q(G)` is the largest of them, `Ḡ` is the complement, and
`b(G) = n - a(Ḡ)`. All of these are in the Challenge,
[`Challenge.lean`](palomar/Fiedler1973/Challenge.lean).

| Paper | Lean | Statement |
| --- | --- | --- |
| Section 1 | [`algebraicConnectivity_eq_zero_iff`](Fiedler1973/Introduction/Connected.lean#L55) | `a(G) = 0` if and only if `G` is not connected |
| Section 2 | [`algebraicConnectivity_isLeast`](Fiedler1973/Preliminaries.lean#L189) | `a(G)` is the minimum of `xᵀA(G)x` over the unit vectors `x` with sum zero |
| 3.1, 3.2 | [`theorem3_1`](Fiedler1973/Properties/Monotone.lean#L46), [`corollary3_2`](Fiedler1973/Properties/Monotone.lean#L61) | `a(G₁) + a(G₂) ≤ a(G₁ ∪ G₂)` for edge-disjoint graphs on the same vertices; `a` grows with the edges |
| 3.3 | [`theorem3_3`](Fiedler1973/Properties/Removal.lean#L146) | removing `k` vertices lowers `a` by at most `k` |
| 3.4 | [`theorem3_4`](Fiedler1973/Properties/Product.lean#L75) | `a(G₁ × G₂) = min (a(G₁), a(G₂))` |
| 3.5 | [`theorem3_5`](Fiedler1973/Properties/Valency.lean#L94), [`lemma3_5`](Fiedler1973/Properties/Valency.lean#L79), [`remark3_5`](Fiedler1973/Properties/Valency.lean#L143) | `a(G) ≤ (n/(n-1)) min vᵢ ≤ 2\|E\|/(n-1)`, from a lemma on positive semidefinite matrices with zero row sums |
| 3.6 | [`theorem3_6`](Fiedler1973/Properties/Complete.lean#L22) | `a(K_n) = n` |
| 3.7 | [`theorem3_7_1`](Fiedler1973/Properties/Complement.lean#L97), [`equation5`](Fiedler1973/Properties/Complement.lean#L42), [`inequality6`](Fiedler1973/Properties/Complement.lean#L144), [`theorem3_7_2`](Fiedler1973/Properties/Complement.lean#L273), [`theorem3_7_3`](Fiedler1973/Properties/Complement.lean#L297), [`theorem3_7_4`](Fiedler1973/Properties/Complement.lean#L340), [`theorem3_7_5`](Fiedler1973/Properties/Complement.lean#L384) | `b(G)` is the largest eigenvalue of `A(G)`, and its properties |
| 3.8 to 3.12 | [`theorem3_8`](Fiedler1973/Properties/Consequences.lean#L20), [`theorem3_9`](Fiedler1973/Properties/Consequences.lean#L58), [`theorem3_10`](Fiedler1973/Properties/Consequences.lean#L89), [`theorem3_11`](Fiedler1973/Properties/Consequences.lean#L135), [`theorem3_12`](Fiedler1973/Properties/Removal.lean#L162) | bounds by the least valency, an independent set, a decomposition; `a(K_{p,q}) = min (p, q)` |
| 4.1, 4.2 | [`theorem4_1`](Fiedler1973/Connectivity/Vertex.lean#L16), [`theorem4_2`](Fiedler1973/Connectivity/Edge.lean#L27) | `a(G) ≤ v(G)` if `G` is not complete, and `v(G) ≤ e(G)` |
| 4.3 | [`theorem4_3_first`](Fiedler1973/Connectivity/LowerBound.lean#L113), [`theorem4_3_second`](Fiedler1973/Connectivity/LowerBound.lean#L127), [`theorem4_3_better`](Fiedler1973/Connectivity/LowerBound.lean#L147) | `a(G) ≥ 2 e(G) (1 - cos (π/n))`, a second bound with `q(G)`, and when it is the better one |
| 4.4 | [`theorem4_4_path`](Fiedler1973/Examples/Table.lean#L54), [`theorem4_4_circuit`](Fiedler1973/Examples/Table.lean#L82), [`theorem4_4_star`](Fiedler1973/Examples/Table.lean#L99), [`theorem4_4_complete`](Fiedler1973/Examples/Table.lean#L145), [`theorem4_4_cube`](Fiedler1973/Examples/Table.lean#L161) | `a`, `e`, `v` and the bound of 4.3 for the path, the circuit, the star, the complete graph and the cube |

Every claim of the paper with its Lean name and its dependencies is in
[`REPORT.md`](docs/Fiedler1973/REPORT.md), Section 8.

## What the audit found

| | Finding |
| --- | --- |
| E5, E6 | 3.9 fails for one vertex of a complete graph, and 3.11 for `K_{1,1}`: both use `b(K_m) = m`, which fails for `m = 1` |
| E8 | The second bound of 4.3 is better than the first if and only if `2e(G) > q(G)`, except for `K₂`, where the two bounds agree |
| E10 | The bound for the cube is `2m sin² (π/2^m)`, printed `2m sin² (π/2m)` |
| E1 | The theorem of Perron and Frobenius gives `a(G) > 0` for a connected graph; that `a(G) = 0` for the others needs a separate argument |
| E2 | In the proof of 3.3 the eigenvector must be chosen orthogonal to the vector of ones |

The full list is in [`REPORT.md`](docs/Fiedler1973/REPORT.md), Sections 3 to 5. The formal proofs follow the
paper's; where the paper leaves a gap, or gives no argument, one is added (Section 7). The two bounds of Fiedler (1972), a
paper that could not be read, are proved by an argument of the formalization's own (Section 2).

## Trust

- `lake build` succeeds. The only `sorry`s are the Challenge's, by design, and there is no `axiom`.
- [`scripts/Audit.lean`](scripts/Audit.lean) checks that every declaration of the library, and of the modules it uses from the
  libraries it requires beyond Mathlib, depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).
- [`scripts/route_check.py`](scripts/route_check.py) checks that each proof uses the results that the paper's proof cites; the
  differences, with their reasons, are in [`route_differences.tsv`](docs/Fiedler1973/route_differences.tsv).
- Comparator accepts the Solution against the Challenge, with Lean's kernel and with NanoDa.
- The statements, the proofs, the findings and the account of the literature were checked against the scan
  of the paper and against the sources by AI reviewers other than their writers. No person has reviewed
  the proofs.

## Dependencies

| Library | Provides |
| --- | --- |
| Mathlib | graphs and their Laplacian matrices, the spectral theorem, trigonometric functions |
| [lean4-markov-chains](https://github.com/vltanh/lean4-markov-chains) (`MarkovChains`) | the theorem of Perron and Frobenius for irreducible matrices |
| [CSLib Frontier](https://github.com/cslib-community/cslib-frontier) (`cslib-frontier`) | maximal flows and minimal cuts, for the disjoint paths of Whitney's theorem |
| [lean4-netsci](https://github.com/formal-network-science/lean4-netsci) (`NetworkScience`), [lean4-netsci-spectral](https://github.com/formal-network-science/lean4-netsci-spectral) (`NetSciSpectral`) | the libraries of the collection and of the hub, which every paper of the hub requires |

## Palomar

The submission is in [`palomar/Fiedler1973/`](palomar/Fiedler1973):
[`Challenge.lean`](palomar/Fiedler1973/Challenge.lean) states the theorems of record in Mathlib's
vocabulary, [`Solution.lean`](palomar/Fiedler1973/Solution.lean) proves them from the library, and
[`comparator.json`](palomar/Fiedler1973/comparator.json) configures Comparator. To run it:

```sh
lake env lake comparator --config=palomar/Fiedler1973/comparator.json
```

## Building

```sh
lake exe cache get
lake build
```

Lean and Mathlib `v4.37.0-rc1` ([`lean-toolchain`](lean-toolchain),
[`lake-manifest.json`](lake-manifest.json)).

## Layout

| Path | Contents |
| --- | --- |
| [`Fiedler1973/`](Fiedler1973) | the paper's library: `Defs` (the definitions of the Challenge), `Introduction`, `Preliminaries`, `Properties`, `Connectivity`, `Examples` |
| [`Fiedler1973/Basic/`](Fiedler1973/Basic) | general mathematics, in Mathlib's namespaces |
| [`Fiedler1973/External/`](Fiedler1973/External) | the cited results, one directory for each source |
| [`palomar/Fiedler1973/`](palomar/Fiedler1973) | the Palomar submission |
| [`docs/Fiedler1973/`](docs/Fiedler1973) | the report, the credits, the routes |
| [`scripts/`](scripts) | the audit, the route check and the checks of the documentation |

## Related work and credits

- Before the paper, Kelmans (1965 to 1967) related the eigenvalues of a graph to those of its complement,
  and Hall (1970) placed graphs on a line with the second eigenvector. Anderson and Morley (1971) obtained
  some of the results independently, as the paper says. The later literature starts from `a(G)`: expansion
  and diameter (Alon and Milman 1985), the graphs with `a(G) = v(G)` (Kirkland and others 2002), the
  equality in the first bound of 4.3 (Berkolaiko and others 2017).
- Other Lean formalizations, from November and December 2026, cover parts of the paper:
  [Tau Ceti](https://github.com/TauCetiProject/TauCeti) (among them 3.1, 3.2, the first inequality of 3.5, 4.1 and
  4.2) and [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers) (among them 3.3, 3.4,
  3.6, 3.11 and the algebraic connectivity of the path, the circuit and the cube). Neither was used here, and
  neither has the paper as a whole, the second bound of 4.3 or 4° of 3.7.
- The full account, with sources, is in [`REPORT.md`](docs/Fiedler1973/REPORT.md), Section 10; what could come
  next is in its Section 11.
- Written by Claude Code (Claude Opus 5.6) with the
  [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill, at the request of
  The-Anh Vu-Le, who maintains it. Details in [`CREDITS.md`](docs/Fiedler1973/CREDITS.md).
- License: Apache-2.0 ([`LICENSE`](LICENSE)).
