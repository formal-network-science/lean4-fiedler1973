module

public import CslibFrontier.Algorithms.Lean.MaxFlow.Menger

/-! # Whitney's theorem on disjoint paths

The theorem of H. Whitney, *Congruent graphs and the connectivity of graphs*, Amer. J. Math. 54
(1932), 150–168, that the paper cites in the proof of 4.2. -/

@[expose] public section

namespace External.Whitney1932

open Cslib.Algorithms.Lean.MaxFlow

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
  have := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card] at hk
  refine ((isVertexConnected_iff_forall_exists_injective_internallyDisjoint G k).mp
    ⟨?_, fun X hX => ?_⟩).2 huv
  · rw [ENat.card_eq_coe_fintype_card]
    exact_mod_cast hk
  · have hfin : X.Finite := X.toFinite
    have hcard : hfin.toFinset.card < k := by
      rw [hfin.encard_eq_coe_toFinset_card] at hX
      exact_mod_cast hX
    have hne : Nonempty (Xᶜ : Set V) := by
      by_contra hempty
      have hall : ∀ x, x ∈ hfin.toFinset := fun x => by
        by_contra hx
        exact hempty ⟨⟨x, fun h => hx (hfin.mem_toFinset.mpr h)⟩⟩
      rw [Finset.eq_univ_of_forall hall, Finset.card_univ] at hcard
      omega
    have h := hG hfin.toFinset hcard
    rw [hfin.coe_toFinset] at h
    exact ⟨h⟩

end External.Whitney1932
