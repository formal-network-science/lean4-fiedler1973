module

public import Fiedler1973.Preliminaries

/-! # Section 3: 3.1 and 3.2 -/

@[expose] public section

open Matrix Finset

namespace Fiedler1973

variable {V : Type*} [Finite V]

/-- **3.1** (`3.1`): if `G₁` and `G₂` are edge-disjoint graphs with the same set of vertices, then
`a(G₁) + a(G₂) ≤ a(G₁ ∪ G₂)`. -/
theorem theorem3_1 [Nontrivial V] (G₁ G₂ : SimpleGraph V) (h : Disjoint G₁.edgeSet G₂.edgeSet) :
    algebraicConnectivity G₁ + algebraicConnectivity G₂ ≤ algebraicConnectivity (G₁ ⊔ G₂) := by
  sorry

/-- **Corollary 3.2** (`3.2`): `a(G₁) ≤ a(G₂)` if `G₁ ⊆ G₂` have the same set of vertices. -/
theorem corollary3_2 {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) :
    algebraicConnectivity G₁ ≤ algebraicConnectivity G₂ := by
  sorry

end Fiedler1973
