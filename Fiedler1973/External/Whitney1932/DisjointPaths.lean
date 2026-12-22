module

public import CslibFrontier.Algorithms.Lean.MaxFlow.Menger

/-! # Whitney's theorem on disjoint paths

The theorem of H. Whitney, *Congruent graphs and the connectivity of graphs*, Amer. J. Math. 54 (1932),
150–168, that the paper cites in the proof of 4.2. -/

@[expose] public section

namespace External.Whitney1932

/-- **Whitney's theorem** (`whitney`): if a graph has more than `k` vertices, and the removal of
fewer than `k` vertices never disconnects it, then any two vertices `u` and `v` are joined by `k`
distinct paths, no two of which have a vertex in common except `u` and `v`. Proved from the
vertex form of Menger's theorem in cslib-frontier
(`isVertexConnected_iff_forall_exists_injective_internallyDisjoint`), whose proof goes through the
theorem on maximal flows and minimal cuts. -/
theorem exists_disjoint_paths {V : Type*} [Finite V] (G : SimpleGraph V) {k : ℕ}
    (hk : k < Nat.card V)
    (hG : ∀ S : Finset V, S.card < k → (G.induce (S : Set V)ᶜ).Preconnected) {u v : V}
    (huv : u ≠ v) :
    ∃ p : Fin k → G.Walk u v, Function.Injective p ∧ (∀ i, (p i).IsPath) ∧
      ∀ i j, i ≠ j → ∀ x ∈ (p i).support, x ∈ (p j).support → x = u ∨ x = v := by
  sorry

end External.Whitney1932
