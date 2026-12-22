module

public import Fiedler1973.Connectivity.LowerBound
public import Fiedler1973.Examples.Connectivity
public import Fiedler1973.Examples.PathCycle
public import Fiedler1973.Properties.Consequences
public import Fiedler1973.Properties.Product

/-! # Section 4: 4.4, the table of examples

The columns of the table are `a(G)`, `e(G)`, `v(G)` and the bound of 4.3, that is, the better of its
two bounds (`lowerBound`). The star has `n ≥ 3` vertices here, because the star on two vertices is
`K₂`, with `a(K₂) = 2`. The bound for the cube is printed as `2m sin² (π / 2m)`; since the cube has
`n = 2 ^ m` vertices, it is `2m sin² (π / 2 ^ m)`. -/

@[expose] public section

open Finset Real SimpleGraph

namespace Fiedler1973

/-- **4.4, path** (`4.4:path`): the values for the path on `n ≥ 2` vertices. -/
theorem theorem4_4_path {n : ℕ} (hn : 2 ≤ n) [DecidableRel (pathGraph n).Adj] :
    algebraicConnectivity (pathGraph n) = 2 * (1 - cos (π / n)) ∧
      edgeConnectivity (pathGraph n) = 1 ∧ vertexConnectivity (pathGraph n) = 1 ∧
      lowerBound (pathGraph n) = 2 * (1 - cos (π / n)) := by
  sorry

/-- **4.4, circuit** (`4.4:circuit`): the values for the circuit on `n ≥ 3` vertices. -/
theorem theorem4_4_circuit {n : ℕ} (hn : 3 ≤ n) [DecidableRel (cycleGraph n).Adj] :
    algebraicConnectivity (cycleGraph n) = 2 * (1 - cos (2 * π / n)) ∧
      edgeConnectivity (cycleGraph n) = 2 ∧ vertexConnectivity (cycleGraph n) = 2 ∧
      lowerBound (cycleGraph n) = 4 * sin (π / n) ^ 2 := by
  sorry

/-- **4.4, star** (`4.4:star`): the values for a star on `n ≥ 3` vertices. -/
theorem theorem4_4_star {V : Type*} [Fintype V] (hn : 3 ≤ Fintype.card V) (r : V)
    [DecidableRel (starGraph r).Adj] :
    algebraicConnectivity (starGraph r) = 1 ∧
      edgeConnectivity (starGraph r) = 1 ∧ vertexConnectivity (starGraph r) = 1 ∧
      lowerBound (starGraph r) = 2 * (1 - cos (π / Fintype.card V)) := by
  sorry

/-- **4.4, complete graph** (`4.4:complete`): the values for the complete graph on `n ≥ 2`
vertices. -/
theorem theorem4_4_complete {V : Type*} [Fintype V] [Nontrivial V]
    [DecidableRel (⊤ : SimpleGraph V).Adj] :
    algebraicConnectivity (⊤ : SimpleGraph V) = Fintype.card V ∧
      edgeConnectivity (⊤ : SimpleGraph V) = Fintype.card V - 1 ∧
      vertexConnectivity (⊤ : SimpleGraph V) = Fintype.card V - 1 ∧
      lowerBound (⊤ : SimpleGraph V) =
        2 * (Fintype.card V - 1) * sin (π / Fintype.card V) ^ 2 := by
  sorry

/-- **4.4, cube** (`4.4:cube`): the values for the `m`-dimensional cube, `m ≥ 1`. -/
theorem theorem4_4_cube {m : ℕ} (hm : 1 ≤ m) :
    algebraicConnectivity (cube m) = 2 ∧
      edgeConnectivity (cube m) = m ∧ vertexConnectivity (cube m) = m ∧
      lowerBound (cube m) = 2 * m * sin (π / 2 ^ m) ^ 2 := by
  sorry

end Fiedler1973
