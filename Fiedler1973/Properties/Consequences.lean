module

public import Fiedler1973.Properties.Complement

/-! # Section 3: 3.8 to 3.11, the consequences of 3.7

As printed, 3.9 fails for `m = 1` when `G` is complete (`theorem3_9_fails`), and 3.11 fails for
`p = q = 1` (`theorem3_11_fails`). Both proofs use `b(Kₘ) = m`, which holds for `m ≥ 2`, while
`b(K₁) = 0`. The theorems below exclude exactly these cases. -/

@[expose] public section

open Matrix Finset SimpleGraph

namespace Fiedler1973

variable {V : Type*}

/-- **3.8** (`3.8`): `a(G) ≥ 2 min vᵢ(G) - n + 2`. -/
theorem theorem3_8 [Fintype V] [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (2 * G.minDegree - Fintype.card V + 2 : ℝ) ≤ algebraicConnectivity G := by
  classical
  have h1 := (theorem3_7_5 Gᶜ).2
  rw [complementaryConnectivity, compl_compl, Nat.card_eq_fintype_card] at h1
  have h2 : Gᶜ.maxDegree + G.minDegree + 1 ≤ Fintype.card V := by
    obtain ⟨v, hv⟩ := Gᶜ.exists_maximal_degree_vertex
    have h3 : G.degree v + 1 ≤ Fintype.card V := G.degree_lt_card_verts v
    have h4 := G.minDegree_le_degree v
    rw [hv, degree_compl]
    omega
  have h3 : (Gᶜ.maxDegree + G.minDegree + 1 : ℝ) ≤ Fintype.card V := by exact_mod_cast h2
  linarith

/-- **3.9 for `m ≥ 2`**: the complement of `G` contains a complete graph with `m` vertices, for which
`b(Kₘ) = m`. -/
private theorem algebraicConnectivity_le_of_nontrivial [Finite V] (G : SimpleGraph V) {S : Finset V}
    (hS : G.IsIndepSet (S : Set V)) (hm : 2 ≤ #S) : algebraicConnectivity G ≤ Nat.card V - #S := by
  let K : Gᶜ.Subgraph :=
    { verts := S
      Adj := fun i j => i ∈ S ∧ j ∈ S ∧ i ≠ j
      adj_sub := fun {i j} h => (compl_adj _ _ _).2 ⟨h.2.2, hS h.1 h.2.1 h.2.2⟩
      edge_vert := fun h => h.1
      symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩ }
  have hK : K.coe = ⊤ := by
    ext i j
    rw [Subgraph.coe_adj, top_adj]
    exact ⟨fun h h' => h.2.2 (congrArg _ h'), fun h => ⟨i.2, j.2, fun h' => h (Subtype.ext h')⟩⟩
  have hcard : Nat.card K.verts = #S := by
    change Nat.card (S : Set V) = #S
    simp
  have : Nontrivial K.verts := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  have h := theorem3_7_3 Gᶜ K
  rw [hK, complementaryConnectivity_top, hcard, complementaryConnectivity, compl_compl] at h
  linarith

/-- **3.9** (`3.9`): if `G` has `n` vertices and contains an independent set of `m` vertices, then
`a(G) ≤ n - m`. The case of `m = 1` and a complete graph `G` is excluded: there `a(G) = n`. -/
theorem theorem3_9 [Finite V] (G : SimpleGraph V) {S : Finset V} (hS : G.IsIndepSet (S : Set V))
    (hm : #S ≠ 1 ∨ G ≠ ⊤) : algebraicConnectivity G ≤ Nat.card V - #S := by
  classical
  rcases Nat.lt_or_ge (#S) 2 with h | h
  · interval_cases h0 : #S
    · have h1 : algebraicConnectivity G ≤ algebraicConnectivity (⊤ : SimpleGraph V) :=
        corollary3_2 le_top
      rw [theorem3_6] at h1
      simpa using h1
    · -- two vertices that are not adjacent
      obtain ⟨a, b, hab, hadj⟩ := ne_top_iff_exists_not_adj.1 (hm.resolve_left (by simp))
      have h1 := algebraicConnectivity_le_of_nontrivial G (S := {a, b}) (by
        rw [coe_pair, IsIndepSet, Set.pairwise_pair]
        exact fun _ => ⟨hadj, fun h => hadj h.symm⟩) (card_pair hab).ge
      rw [card_pair hab] at h1
      push_cast at h1 ⊢
      linarith
  · exact algebraicConnectivity_le_of_nontrivial G hS h

/-- **3.9 for one vertex of a complete graph** (`3.9:fails`): a single vertex is an independent set
of `Kₙ`, and `a(Kₙ) > n - 1`. -/
theorem theorem3_9_fails [Finite V] (v : V) :
    (⊤ : SimpleGraph V).IsIndepSet (({v} : Finset V) : Set V) ∧
      ¬ algebraicConnectivity (⊤ : SimpleGraph V) ≤ Nat.card V - #({v} : Finset V) := by
  constructor
  · rw [coe_singleton]
    exact Set.pairwise_singleton _ _
  · rw [theorem3_6, card_singleton]
    norm_num

/-- **3.10** (`3.10`): if a graph `G` with `n` vertices is not complete, then `a(G) ≤ n - 2`. -/
theorem theorem3_10 [Finite V] {G : SimpleGraph V} (hG : G ≠ ⊤) :
    algebraicConnectivity G ≤ Nat.card V - 2 := by
  classical
  obtain ⟨a, b, hab, hadj⟩ := ne_top_iff_exists_not_adj.1 hG
  have h := theorem3_9 G (S := {a, b}) (by
    rw [coe_pair, IsIndepSet, Set.pairwise_pair]
    exact fun _ => ⟨hadj, fun h => hadj h.symm⟩) (.inr hG)
  rwa [card_pair hab, Nat.cast_ofNat] at h

/-- `b(C)` for a component `C` of `G` that is a complete graph on the vertices of `s`: the number of
its vertices, when there are at least two. -/
private theorem complementaryConnectivity_component [Finite V] (G : SimpleGraph V) {s : Set V}
    (hs : G.IsClique s) (hcut : ∀ i ∈ s, ∀ j, G.Adj i j → j ∈ s) {v : V} (hv : v ∈ s) :
    complementaryConnectivity (G.connectedComponentMk v).toSimpleGraph =
      if Nat.card s = 1 then 0 else (Nat.card s : ℝ) := by
  have hreach {i j : V} (p : G.Walk i j) (hi : i ∈ s) : j ∈ s := by
    induction p with
    | nil => exact hi
    | cons h _ ih => exact ih (hcut _ hi _ h)
  have hmem (j : V) : j ∈ G.connectedComponentMk v ↔ j ∈ s := by
    change G.connectedComponentMk j = G.connectedComponentMk v ↔ _
    rw [ConnectedComponent.eq]
    constructor
    · rintro ⟨p⟩
      exact hreach p.reverse hv
    · intro hj
      rcases eq_or_ne j v with rfl | h
      · exact .rfl
      · exact (hs hj hv h).reachable
  have hcard : Nat.card (G.connectedComponentMk v) = Nat.card s :=
    Nat.card_congr (Equiv.subtypeEquivRight hmem)
  have htop : (G.connectedComponentMk v).toSimpleGraph = ⊤ := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    rw [ConnectedComponent.toSimpleGraph_adj, top_adj, ne_eq, Subtype.mk.injEq]
    exact ⟨fun h => h.ne, fun h => hs ((hmem i).1 hi) ((hmem j).1 hj) h⟩
  split_ifs with h
  · have : Subsingleton (G.connectedComponentMk v) :=
      Finite.card_le_one_iff_subsingleton.1 (hcard.trans h).le
    exact complementaryConnectivity_of_subsingleton _
  · have h1 : 0 < Nat.card s := Nat.card_pos_iff.2 ⟨⟨v, hv⟩, inferInstance⟩
    have : Nontrivial (G.connectedComponentMk v) :=
      Finite.one_lt_card_iff_nontrivial.1 (by omega)
    rw [htop, complementaryConnectivity_top, hcard]

/-- **3.11** (`3.11`): `a(K_{p,q}) = min (p, q)` for the complete bipartite graph whose parts have
`p` and `q` vertices. The case `p = q = 1` is excluded: `K_{1,1} = K₂`, and `a(K₂) = 2`. -/
theorem theorem3_11 {P Q : Type*} [Finite P] [Finite Q] [Nonempty P] [Nonempty Q]
    (h : ¬ (Nat.card P = 1 ∧ Nat.card Q = 1)) :
    algebraicConnectivity (completeBipartiteGraph P Q) = min (Nat.card P) (Nat.card Q) := by
  -- the components of the complement of `K_{p,q}` are complete graphs with `p` and `q` vertices
  set H := (completeBipartiteGraph P Q)ᶜ with hH
  have hll (a b : P) : H.Adj (.inl a) (.inl b) ↔ a ≠ b := by simp [hH, compl_adj]
  have hrr (a b : Q) : H.Adj (.inr a) (.inr b) ↔ a ≠ b := by simp [hH, compl_adj]
  have hlr (a : P) (b : Q) : ¬ H.Adj (.inl a) (.inr b) := by simp [hH, compl_adj]
  have hrl (a : P) (b : Q) : ¬ H.Adj (.inr b) (.inl a) := fun h => hlr a b h.symm
  have hP (a : P) : complementaryConnectivity (H.connectedComponentMk (.inl a)).toSimpleGraph =
      if Nat.card P = 1 then 0 else (Nat.card P : ℝ) := by
    rw [complementaryConnectivity_component H (s := Set.range Sum.inl) ?_ ?_ ⟨a, rfl⟩,
      Nat.card_range_of_injective Sum.inl_injective]
    · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ h
      exact (hll a b).2 fun h' => h (congrArg _ h')
    · rintro _ ⟨a, rfl⟩ (b | b) h
      · exact ⟨b, rfl⟩
      · exact absurd h (hlr a b)
  have hQ (a : Q) : complementaryConnectivity (H.connectedComponentMk (.inr a)).toSimpleGraph =
      if Nat.card Q = 1 then 0 else (Nat.card Q : ℝ) := by
    rw [complementaryConnectivity_component H (s := Set.range Sum.inr) ?_ ?_ ⟨a, rfl⟩,
      Nat.card_range_of_injective Sum.inr_injective]
    · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ h
      exact (hrr a b).2 fun h' => h (congrArg _ h')
    · rintro _ ⟨a, rfl⟩ (b | b) h
      · exact absurd h (hrl b a)
      · exact ⟨b, rfl⟩
  have hp : 0 < Nat.card P := Nat.card_pos
  have hq : 0 < Nat.card Q := Nat.card_pos
  have hb : complementaryConnectivity H = max (Nat.card P : ℝ) (Nat.card Q) := by
    obtain ⟨⟨C, hC⟩, hle⟩ := theorem3_7_2 H
    obtain ⟨a⟩ := ‹Nonempty P›
    obtain ⟨b⟩ := ‹Nonempty Q›
    have h1 := hle ⟨H.connectedComponentMk (.inl a), hP a⟩
    have h2 := hle ⟨H.connectedComponentMk (.inr b), hQ b⟩
    have hp' : (1 : ℝ) ≤ Nat.card P := by exact_mod_cast hp
    have hq' : (1 : ℝ) ≤ Nat.card Q := by exact_mod_cast hq
    refine le_antisymm ?_ (max_le ?_ ?_)
    · rw [← hC]
      induction C using ConnectedComponent.ind with | h v => ?_
      rcases v with a | b
      · simp only [hP]
        split_ifs
        · positivity
        · exact le_max_left _ _
      · simp only [hQ]
        split_ifs
        · positivity
        · exact le_max_right _ _
    · by_cases h3 : Nat.card P = 1
      · rw [ite_eq_right fun h4 => h ⟨h3, h4⟩] at h2
        rw [h3, Nat.cast_one]
        exact hq'.trans h2
      · rwa [ite_eq_right h3] at h1
    · by_cases h3 : Nat.card Q = 1
      · rw [ite_eq_right fun h4 => h ⟨h4, h3⟩] at h1
        rw [h3, Nat.cast_one]
        exact hp'.trans h1
      · rwa [ite_eq_right h3] at h2
  rw [complementaryConnectivity, hH, compl_compl, Nat.card_sum, Nat.cast_add] at hb
  have h1 := min_add_max (Nat.card P : ℝ) (Nat.card Q)
  rw [Nat.cast_min]
  linarith

/-- **3.11 for `p = q = 1`** (`3.11:fails`): `a(K_{1,1}) = 2`. -/
theorem theorem3_11_fails :
    algebraicConnectivity (completeBipartiteGraph Unit Unit) = 2 := by
  have h : completeBipartiteGraph Unit Unit = ⊤ := by
    ext (a | a) (b | b) <;> simp
  rw [h, theorem3_6]
  norm_num [Nat.card_eq_fintype_card]

end Fiedler1973
