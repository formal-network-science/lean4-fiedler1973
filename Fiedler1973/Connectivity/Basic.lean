module

public import Fiedler1973.Defs

/-! # Section 4: the minima in the definitions of the two connectivities -/

@[expose] public section

open Finset

namespace Fiedler1973

/-- If the removal of the vertices of `S` leaves a graph that is not connected, then `v(G)` is at
most the number of vertices of `S`. -/
theorem vertexConnectivity_le_card {V : Type*} [Finite V] {G : SimpleGraph V} {S : Finset V}
    (hS : ¬ (G.induce (S : Set V)ᶜ).Preconnected) : vertexConnectivity G ≤ S.card := by
  have hG : G ≠ ⊤ := by
    rintro rfl
    exact hS (by rw [SimpleGraph.induce_top]; exact SimpleGraph.preconnected_top)
  rw [vertexConnectivity, ite_eq_right hG]
  exact Nat.sInf_le ⟨S, rfl, hS⟩

/-- A graph that is not complete is disconnected by the removal of all its vertices but two that
are not adjacent. -/
private theorem exists_not_preconnected_induce {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G ≠ ⊤) :
    ∃ S : Finset V, S.card + 2 = Nat.card V ∧ ¬ (G.induce (S : Set V)ᶜ).Preconnected := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨a, b, hab, hadj⟩ := SimpleGraph.ne_top_iff_exists_not_adj.mp hG
  have hcard : ({a, b} : Finset V).card = 2 := card_pair hab
  refine ⟨({a, b} : Finset V)ᶜ, ?_, fun h => ?_⟩
  · rw [Nat.card_eq_fintype_card, ← card_compl_add_card ({a, b} : Finset V), hcard]
  · have ha : a ∈ ((({a, b} : Finset V)ᶜ : Finset V) : Set V)ᶜ := by simp
    have hb : b ∈ ((({a, b} : Finset V)ᶜ : Finset V) : Set V)ᶜ := by simp
    have hne : Nontrivial ((({a, b} : Finset V)ᶜ : Finset V) : Set V)ᶜ.Elem :=
      ⟨⟨a, ha⟩, ⟨b, hb⟩, fun h => hab (congrArg Subtype.val h)⟩
    obtain ⟨⟨c, hc⟩, hac⟩ := h.exists_adj_of_nontrivial ⟨a, ha⟩
    have hac' : G.Adj a c := hac
    have hc' : c = a ∨ c = b := by simpa [or_iff_not_imp_right] using hc
    rcases hc' with rfl | rfl
    · exact G.loopless.irrefl _ hac'
    · exact hadj hac'

/-- A graph that is not complete has a set of `v(G)` vertices whose removal disconnects it. -/
theorem exists_card_eq_vertexConnectivity {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G ≠ ⊤) :
    ∃ S : Finset V, S.card = vertexConnectivity G ∧
      ¬ (G.induce (S : Set V)ᶜ).Preconnected := by
  obtain ⟨S, -, hS⟩ := exists_not_preconnected_induce hG
  rw [vertexConnectivity, ite_eq_right hG]
  exact Nat.sInf_mem (s := {k | ∃ S : Finset V, S.card = k ∧
    ¬ (G.induce (S : Set V)ᶜ).Preconnected}) ⟨_, S, rfl, hS⟩

/-- `v(G) < n` for a graph on `n ≥ 1` vertices. -/
theorem vertexConnectivity_lt_card {V : Type*} [Finite V] [Nonempty V] (G : SimpleGraph V) :
    vertexConnectivity G < Nat.card V := by
  by_cases hG : G = ⊤
  · rw [vertexConnectivity, ite_eq_left hG]
    exact Nat.sub_lt Nat.card_pos one_pos
  · obtain ⟨S, hcard, hS⟩ := exists_not_preconnected_induce hG
    have := vertexConnectivity_le_card hS
    omega

/-- The removal of fewer than `v(G)` vertices leaves a connected graph. -/
theorem preconnected_induce_of_card_lt {V : Type*} [Finite V] {G : SimpleGraph V} {S : Finset V}
    (hS : S.card < vertexConnectivity G) : (G.induce (S : Set V)ᶜ).Preconnected := by
  by_contra h
  exact hS.not_ge (vertexConnectivity_le_card h)

/-- A lower bound for `v(G)`: if `G` has more than `k` vertices and the removal of fewer than `k`
vertices never disconnects it, then `k ≤ v(G)`. -/
theorem le_vertexConnectivity {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : k < Nat.card V)
    (hG : ∀ S : Finset V, S.card < k → (G.induce (S : Set V)ᶜ).Preconnected) :
    k ≤ vertexConnectivity G := by
  by_cases h : G = ⊤
  · rw [vertexConnectivity, ite_eq_left h]
    omega
  · rw [vertexConnectivity, ite_eq_right h]
    obtain ⟨S, -, hS⟩ := exists_not_preconnected_induce h
    refine le_csInf ⟨_, S, rfl, hS⟩ ?_
    rintro _ ⟨T, rfl, hT⟩
    by_contra! hlt
    exact hT (hG T hlt)

/-- If the removal of the edges of `F` leaves a graph that is not connected, then `e(G)` is at most
the number of edges of `F`. -/
theorem edgeConnectivity_le_card {V : Type*} {G : SimpleGraph V} {F : Finset (Sym2 V)}
    (hF : (F : Set (Sym2 V)) ⊆ G.edgeSet)
    (hG : ¬ (G.deleteEdges (F : Set (Sym2 V))).Preconnected) : edgeConnectivity G ≤ F.card :=
  Nat.sInf_le ⟨F, hF, rfl, hG⟩

/-- A graph on at least two vertices has a set of `e(G)` edges whose removal disconnects it. -/
theorem exists_card_eq_edgeConnectivity {V : Type*} [Finite V] [Nontrivial V]
    (G : SimpleGraph V) :
    ∃ F : Finset (Sym2 V), (F : Set (Sym2 V)) ⊆ G.edgeSet ∧ F.card = edgeConnectivity G ∧
      ¬ (G.deleteEdges (F : Set (Sym2 V))).Preconnected := by
  have hfin : G.edgeSet.Finite := G.edgeSet.toFinite
  refine Nat.sInf_mem (s := {k | ∃ F : Finset (Sym2 V), ↑F ⊆ G.edgeSet ∧ F.card = k ∧
    ¬ (G.deleteEdges (F : Set (Sym2 V))).Preconnected}) ⟨_, hfin.toFinset, ?_, rfl, ?_⟩
  · rw [hfin.coe_toFinset]
  · rw [hfin.coe_toFinset, SimpleGraph.deleteEdges_eq_bot.mpr subset_rfl]
    exact SimpleGraph.not_preconnected_bot

end Fiedler1973
