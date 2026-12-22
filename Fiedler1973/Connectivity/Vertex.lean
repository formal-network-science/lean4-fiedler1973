module

public import Fiedler1973.Introduction
public import Fiedler1973.Properties.Removal

/-! # Section 4: 4.1, the vertex connectivity -/

@[expose] public section

open Matrix Finset

namespace Fiedler1973

/-- **4.1** (`4.1`): if `G` is not a complete graph, then `a(G) ≤ v(G)`. -/
theorem theorem4_1 {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G ≠ ⊤) :
    algebraicConnectivity G ≤ vertexConnectivity G := by
  sorry

end Fiedler1973
