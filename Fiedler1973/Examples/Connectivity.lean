module

public import Fiedler1973.Connectivity.Edge

/-! # Section 4: 4.4, the vertex and the edge connectivity of the examples

In each case the vertex connectivity is bounded below directly, and the edge connectivity above by the
least valency; 4.2 gives the rest. -/

@[expose] public section

open Finset SimpleGraph

namespace Fiedler1973

/-- **4.4, path** (`4.4:path-ev`): `e(G) = v(G) = 1` for the path on `n ≥ 2` vertices. -/
theorem connectivity_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    edgeConnectivity (pathGraph n) = 1 ∧ vertexConnectivity (pathGraph n) = 1 := by
  sorry

/-- **4.4, circuit** (`4.4:circuit-ev`): `e(G) = v(G) = 2` for the circuit on `n ≥ 3` vertices. -/
theorem connectivity_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    edgeConnectivity (cycleGraph n) = 2 ∧ vertexConnectivity (cycleGraph n) = 2 := by
  sorry

/-- **4.4, star** (`4.4:star-ev`): `e(G) = v(G) = 1` for a star on `n ≥ 2` vertices. -/
theorem connectivity_starGraph {V : Type*} [Finite V] [Nontrivial V] (r : V) :
    edgeConnectivity (starGraph r) = 1 ∧ vertexConnectivity (starGraph r) = 1 := by
  sorry

/-- **4.4, complete graph** (`4.4:complete-ev`): `e(G) = v(G) = n - 1` for the complete graph on
`n ≥ 2` vertices. -/
theorem connectivity_top {V : Type*} [Finite V] [Nontrivial V] :
    edgeConnectivity (⊤ : SimpleGraph V) = Nat.card V - 1 ∧
      vertexConnectivity (⊤ : SimpleGraph V) = Nat.card V - 1 := by
  sorry

/-- The cube of dimension `m + 1` is the product of an edge and the cube of dimension `m`. -/
def cubeSuccIso (m : ℕ) : cube (m + 1) ≃g (⊤ : SimpleGraph Bool) □ cube m where
  toEquiv := (Fin.consEquiv fun _ => Bool).symm
  map_rel_iff' := by
    sorry

/-- **4.4, cube** (`4.4:cube-ev`): `e(G) = v(G) = m` for the `m`-dimensional cube, `m ≥ 1`. -/
theorem connectivity_cube {m : ℕ} (hm : 1 ≤ m) :
    edgeConnectivity (cube m) = m ∧ vertexConnectivity (cube m) = m := by
  sorry

end Fiedler1973
