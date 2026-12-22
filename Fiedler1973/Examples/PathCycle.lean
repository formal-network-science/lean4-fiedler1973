module

public import Fiedler1973.Preliminaries
public import Fiedler1973.Basic.Analysis.DiscreteWirtinger

/-! # Section 4: 4.4, the algebraic connectivity of the path and of the circuit -/

@[expose] public section

open Matrix Finset Real SimpleGraph

namespace Fiedler1973

/-- **4.4, path** (`4.4:path-a`): `a(G) = 2 (1 - cos (π / n))` for the path on `n ≥ 2` vertices. -/
theorem algebraicConnectivity_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    algebraicConnectivity (pathGraph n) = 2 * (1 - cos (π / n)) := by
  sorry

/-- **4.4, circuit** (`4.4:circuit-a`): `a(G) = 2 (1 - cos (2π / n))` for the circuit on `n ≥ 3`
vertices. -/
theorem algebraicConnectivity_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    algebraicConnectivity (cycleGraph n) = 2 * (1 - cos (2 * π / n)) := by
  sorry

end Fiedler1973
