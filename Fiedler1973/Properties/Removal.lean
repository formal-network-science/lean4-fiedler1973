module

public import Fiedler1973.Properties.Monotone

/-! # Section 3: 3.3 and 3.12, the removal of vertices -/

@[expose] public section

open Matrix Finset

namespace Fiedler1973

variable {V : Type*} [Finite V]

/-- **3.3, equation (1)** (`3.3`): if `G₁` arises from `G` by removing `k` vertices and the edges at
them, then `a(G₁) ≥ a(G) - k`. -/
theorem theorem3_3 (G : SimpleGraph V) (S : Finset V) :
    algebraicConnectivity G - #S ≤ algebraicConnectivity (G.induce (S : Set V)ᶜ) := by
  sorry

/-- **3.12** (`3.12`): let `V = V₁ ∪ V₂` be a decomposition of the set of vertices, and `Gᵢ` the
subgraph of `G` generated on `Vᵢ`. Then `a(G) ≤ min (a(G₁) + |V₂|, a(G₂) + |V₁|)`. -/
theorem theorem3_12 (G : SimpleGraph V) {V₁ V₂ : Finset V} (hd : Disjoint V₁ V₂)
    (hu : ∀ v, v ∈ V₁ ∨ v ∈ V₂) :
    algebraicConnectivity G ≤ min (algebraicConnectivity (G.induce (V₁ : Set V)) + #V₂)
      (algebraicConnectivity (G.induce (V₂ : Set V)) + #V₁) := by
  sorry

end Fiedler1973
