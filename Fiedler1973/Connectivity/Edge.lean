module

public import Fiedler1973.Defs
public import Fiedler1973.External.Whitney1932.DisjointPaths

/-! # Section 4: 4.2, the vertex and the edge connectivity -/

@[expose] public section

open Finset

namespace Fiedler1973

/-! ### The minima in the definitions of the two connectivities -/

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

/-! ### 4.2 -/

/-- **Proof of 4.2** (`4.2:paths`): any two vertices of `G` are joined by `v(G)` distinct paths, no
two of which have a vertex in common except the two ends. -/
theorem exists_vertexConnectivity_paths {V : Type*} [Finite V] (G : SimpleGraph V) {u v : V}
    (huv : u ≠ v) :
    ∃ p : Fin (vertexConnectivity G) → G.Walk u v, Function.Injective p ∧ (∀ i, (p i).IsPath) ∧
      ∀ i j, i ≠ j → ∀ x ∈ (p i).support, x ∈ (p j).support → x = u ∨ x = v :=
  have : Nonempty V := ⟨u⟩
  External.Whitney1932.exists_disjoint_paths G (vertexConnectivity_lt_card G)
    (fun _ hS => preconnected_induce_of_card_lt hS) huv

/-- **4.2** (`4.2`): `v(G) ≤ e(G)`. -/
theorem theorem4_2 {V : Type*} [Finite V] (G : SimpleGraph V) :
    vertexConnectivity G ≤ edgeConnectivity G := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · rw [vertexConnectivity, ite_eq_left (Subsingleton.elim _ _)]
    have := Finite.card_le_one_iff_subsingleton.mpr hV
    omega
  · obtain ⟨F, -, hcard, hF⟩ := exists_card_eq_edgeConnectivity G
    -- two vertices `w` and `w'` that `G - F` does not join
    obtain ⟨w, w', hw⟩ : ∃ w w', ¬ (G.deleteEdges (F : Set (Sym2 V))).Reachable w w' := by
      simpa [SimpleGraph.Preconnected] using hF
    have hne : w ≠ w' := by
      rintro rfl
      exact hw .rfl
    obtain ⟨p, hinj, hpath, hdisj⟩ := exists_vertexConnectivity_paths G hne
    -- each of the paths has an edge in `F`, and no two of them share an edge
    choose e heF he using fun i => (p i).exists_mem_edges_of_not_reachable_deleteEdges hw
    have hedge := SimpleGraph.edgeDisjoint_of_injective_internallyDisjoint hinj hpath
      fun i j hij => hdisj i j hij
    have hinje : Function.Injective fun i => (⟨e i, heF i⟩ : F) := fun i j hij => by
      by_contra hne
      have heq : e i = e j := congrArg Subtype.val hij
      exact hedge hne (e i) (he i) (heq ▸ he j)
    rw [← hcard]
    simpa using Fintype.card_le_of_injective _ hinje

/-! ### Values of the two connectivities -/

/-- The edge connectivity is at most the least valency: removing the edges at a vertex isolates
it. -/
theorem edgeConnectivity_le_minDegree {V : Type*} [Fintype V] [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : edgeConnectivity G ≤ G.minDegree := by
  classical
  obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
  obtain ⟨w, hw⟩ := exists_ne v
  rw [hv, ← G.card_incidenceFinset_eq_degree]
  refine edgeConnectivity_le_card ?_ fun h => ?_
  · rw [G.coe_incidenceFinset]
    exact G.incidenceSet_subset v
  · refine SimpleGraph.not_reachable_deleteEdges_of_forall_adj (S := {v}) rfl hw ?_ (h v w)
    rintro x rfl y hxy -
    simpa using hxy

/-- A connected graph on at least two vertices has vertex connectivity at least `1`. -/
theorem one_le_vertexConnectivity {V : Type*} [Finite V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) : 1 ≤ vertexConnectivity G := by
  refine le_vertexConnectivity Finite.one_lt_card fun S hS => ?_
  obtain rfl : S = ∅ := card_eq_zero.mp (by omega)
  rw [coe_empty, Set.compl_empty]
  exact G.induceUnivIso.preconnected_iff.mpr hG.preconnected

/-- The edges of `G` between the set of vertices `M` and its complement. -/
private def cutEdges {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (M : Finset V) : Finset (Sym2 V) :=
  ((M ×ˢ Mᶜ).filter fun p => G.Adj p.1 p.2).image fun p => s(p.1, p.2)

private theorem mem_cutEdges {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {M : Finset V} {e : Sym2 V} :
    e ∈ cutEdges G M ↔ ∃ i ∈ M, ∃ k ∉ M, G.Adj i k ∧ s(i, k) = e := by
  simp only [cutEdges, mem_image, mem_filter, mem_product, mem_compl, Prod.exists]
  constructor
  · rintro ⟨i, k, ⟨⟨hi, hk⟩, h⟩, rfl⟩
    exact ⟨i, hi, k, hk, h, rfl⟩
  · rintro ⟨i, hi, k, hk, h, rfl⟩
    exact ⟨i, k, ⟨⟨hi, hk⟩, h⟩, rfl⟩

private theorem card_cutEdges {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (M : Finset V) :
    ((cutEdges G M).card : ℝ) = ∑ i ∈ M, ∑ k ∈ Mᶜ, if G.Adj i k then (1 : ℝ) else 0 := by
  rw [cutEdges, card_image_of_injOn, card_filter, sum_product]
  · push_cast
    rfl
  · rintro ⟨i, k⟩ hp ⟨i', k'⟩ hq h
    simp only [coe_filter, mem_product, mem_compl, Set.mem_ofPred_eq] at hp hq
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd hp.1.1 hq.1.2

/-- The edge connectivity is the least number of edges between a set of vertices, neither empty nor
full, and its complement. -/
theorem edgeConnectivity_eq_iInf {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (edgeConnectivity G : ℝ) = ⨅ M : {M : Finset V // M.Nonempty ∧ M ≠ univ},
      ∑ i ∈ M.1, ∑ k ∈ M.1ᶜ, if G.Adj i k then (1 : ℝ) else 0 := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne V
  have : Nonempty {M : Finset V // M.Nonempty ∧ M ≠ univ} :=
    ⟨{a}, singleton_nonempty a, fun h => hab.symm (mem_singleton.mp (h ▸ mem_univ b))⟩
  refine le_antisymm (le_ciInf fun M => ?_) ?_
  · -- the removal of the edges between `M` and its complement disconnects `G`
    obtain ⟨M, ⟨u, hu⟩, hM⟩ := M
    obtain ⟨v, hv⟩ : ∃ v, v ∉ M := by
      by_contra! h
      exact hM (eq_univ_of_forall h)
    rw [← card_cutEdges]
    refine Nat.cast_le.mpr (edgeConnectivity_le_card ?_ fun h => ?_)
    · intro e he
      obtain ⟨i, -, k, -, h, rfl⟩ := mem_cutEdges.mp (mem_coe.mp he)
      exact h
    · refine SimpleGraph.not_reachable_deleteEdges_of_forall_adj (S := (M : Set V))
        (mem_coe.mpr hu) (fun h => hv (mem_coe.mp h)) ?_ (h u v)
      exact fun x hx y hxy hy => mem_coe.mpr (mem_cutEdges.mpr
        ⟨x, mem_coe.mp hx, y, fun h => hy (mem_coe.mpr h), hxy, rfl⟩)
  · -- the edges that leave the component of `u` in `G - F` are in `F`
    obtain ⟨F, -, hcard, hF⟩ := exists_card_eq_edgeConnectivity G
    obtain ⟨u, v, huv⟩ : ∃ u v, ¬ (G.deleteEdges (F : Set (Sym2 V))).Reachable u v := by
      simpa [SimpleGraph.Preconnected] using hF
    let M : Finset V := univ.filter fun x => (G.deleteEdges (F : Set (Sym2 V))).Reachable u x
    have hmem : ∀ x, x ∈ M ↔ (G.deleteEdges (F : Set (Sym2 V))).Reachable u x := fun x => by
      simp [M]
    have hM : M.Nonempty ∧ M ≠ univ :=
      ⟨⟨u, (hmem u).mpr .rfl⟩, fun h => huv ((hmem v).mp (h ▸ mem_univ v))⟩
    have hsub : cutEdges G M ⊆ F := fun e he => by
      obtain ⟨i, hi, k, hk, h, rfl⟩ := mem_cutEdges.mp he
      by_contra he
      refine hk ((hmem k).mpr (((hmem i).mp hi).trans (SimpleGraph.Adj.reachable ?_)))
      exact SimpleGraph.deleteEdges_adj.mpr ⟨h, fun h => he (mem_coe.mp h)⟩
    refine (ciInf_le ⟨0, ?_⟩ (⟨M, hM⟩ : {M : Finset V // M.Nonempty ∧ M ≠ univ})).trans ?_
    · rintro _ ⟨N, rfl⟩
      positivity
    · rw [← card_cutEdges, ← hcard]
      exact Nat.cast_le.mpr (card_le_card hsub)

end Fiedler1973
