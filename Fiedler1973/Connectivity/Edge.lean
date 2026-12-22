module

public import Fiedler1973.Defs
public import Fiedler1973.External.Whitney1932.DisjointPaths

/-! # Section 4: 4.2, the vertex and the edge connectivity -/

@[expose] public section

open Finset

namespace Fiedler1973

/-- **Proof of 4.2** (`4.2:paths`): any two vertices of `G` are joined by `v(G)` distinct paths, no
two of which have a vertex in common except the two ends. -/
theorem exists_vertexConnectivity_paths {V : Type*} [Finite V] (G : SimpleGraph V) {u v : V}
    (huv : u ≠ v) :
    ∃ p : Fin (vertexConnectivity G) → G.Walk u v, Function.Injective p ∧ (∀ i, (p i).IsPath) ∧
      ∀ i j, i ≠ j → ∀ x ∈ (p i).support, x ∈ (p j).support → x = u ∨ x = v := by
  sorry

/-- **4.2** (`4.2`): `v(G) ≤ e(G)`. -/
theorem theorem4_2 {V : Type*} [Finite V] (G : SimpleGraph V) :
    vertexConnectivity G ≤ edgeConnectivity G := by
  sorry

/-! ### Values of the two connectivities -/

/-- The edge connectivity is at most the least valency: removing the edges at a vertex isolates
it. -/
theorem edgeConnectivity_le_minDegree {V : Type*} [Fintype V] [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : edgeConnectivity G ≤ G.minDegree := by
  sorry

/-- A connected graph on at least two vertices has vertex connectivity at least `1`. -/
theorem one_le_vertexConnectivity {V : Type*} [Finite V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) : 1 ≤ vertexConnectivity G := by
  sorry

/-- The edge connectivity is the least number of edges between a set of vertices, neither empty nor
full, and its complement. -/
theorem edgeConnectivity_eq_iInf {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (edgeConnectivity G : ℝ) = ⨅ M : {M : Finset V // M.Nonempty ∧ M ≠ univ},
      ∑ i ∈ M.1, ∑ k ∈ M.1ᶜ, if G.Adj i k then (1 : ℝ) else 0 := by
  sorry

end Fiedler1973
