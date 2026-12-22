module

public import Fiedler1973.Introduction.Connected
public import Fiedler1973.Connectivity.Basic
public import Fiedler1973.Properties.Removal

/-! # Section 4: 4.1, the vertex connectivity -/

@[expose] public section

open Matrix Finset

namespace Fiedler1973

/-- **4.1** (`4.1`): if `G` is not a complete graph, then `a(G) ≤ v(G)`. -/
theorem theorem4_1 {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G ≠ ⊤) :
    algebraicConnectivity G ≤ vertexConnectivity G := by
  classical
  have := Fintype.ofFinite V
  -- a vertex cut `V₁` with the least number of vertices, and `V₂ = V - V₁`
  obtain ⟨V₁, hcard, hV₁⟩ := exists_card_eq_vertexConnectivity hG
  have h2 : ((V₁ᶜ : Finset V) : Set V) = (V₁ : Set V)ᶜ := coe_compl V₁
  rw [← h2] at hV₁
  have : Nontrivial (((V₁ᶜ : Finset V) : Set V)) := by
    by_contra h
    have := not_nontrivial_iff_subsingleton.1 h
    exact hV₁ .of_subsingleton
  have h0 : algebraicConnectivity (G.induce ((V₁ᶜ : Finset V) : Set V)) = 0 :=
    (algebraicConnectivity_eq_zero_iff _).2 fun h => hV₁ h.preconnected
  have h := (theorem3_12 G (V₁ := V₁) (V₂ := V₁ᶜ) disjoint_compl_right
    fun v => by rw [mem_compl]; exact em _).trans (min_le_right _ _)
  rwa [h0, zero_add, hcard] at h

end Fiedler1973
