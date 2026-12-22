module

public import Fiedler1973.Connectivity.Edge

/-! # Section 4: 4.4, the vertex and the edge connectivity of the examples

In each case the vertex connectivity is bounded below directly, and the edge connectivity above by
the least valency; 4.2 gives the rest. -/

@[expose] public section

open Finset SimpleGraph

namespace Fiedler1973

/-- If `k ≤ v(G)` and `G` has a vertex of valency at most `k`, then `e(G) = v(G) = k`, by 4.2 and
since `e(G)` is at most the least valency. -/
private theorem connectivity_eq_of_le_of_degree_le {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : k ≤ vertexConnectivity G) (x : V)
    (hx : G.degree x ≤ k) : edgeConnectivity G = k ∧ vertexConnectivity G = k := by
  have h₁ := theorem4_2 G
  have h₂ := edgeConnectivity_le_minDegree G
  have h₃ := G.minDegree_le_degree x
  omega

/-- **4.4, path** (`4.4:path-ev`): `e(G) = v(G) = 1` for the path on `n ≥ 2` vertices. -/
theorem connectivity_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    edgeConnectivity (pathGraph n) = 1 ∧ vertexConnectivity (pathGraph n) = 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine connectivity_eq_of_le_of_degree_le
    (one_le_vertexConnectivity (connected_pathGraph_add_one (n + 1))) 0 ?_
  rw [← card_neighborFinset_eq_degree]
  refine card_le_one.mpr fun x hx y hy => ?_
  simp only [mem_neighborFinset, pathGraph_adj, Fin.val_zero] at hx hy
  omega

/-- The circuit without one of its vertices is connected: it is a path. -/
private theorem preconnected_cycleGraph_induce_compl_singleton {n : ℕ} (v : Fin (n + 2)) :
    ((cycleGraph (n + 2)).induce ({v} : Set (Fin (n + 2)))ᶜ).Preconnected := by
  let f : pathGraph (n + 1) →g (cycleGraph (n + 2)).induce ({v} : Set (Fin (n + 2)))ᶜ :=
    { toFun := fun i => ⟨v + i.succ, by simp⟩
      map_rel' := by
        intro i j hij
        have hsucc : ∀ a b : Fin (n + 1), a.val + 1 = b.val → b.succ - a.succ = 1 := by
          intro a b h
          rw [sub_eq_iff_eq_add']
          ext
          rw [Fin.val_add_one_of_lt (by rw [Fin.lt_def]; simp; omega)]
          simp [h]
        change (cycleGraph (n + 2)).Adj (v + i.succ) (v + j.succ)
        rw [cycleGraph_adj, add_sub_add_left_eq_sub, add_sub_add_left_eq_sub]
        rcases pathGraph_adj.mp hij with h | h
        · exact .inr (hsucc i j h)
        · exact .inl (hsucc j i h) }
  refine (preconnected_pathGraph (n + 1)).map f ?_
  rintro ⟨w, hw⟩
  have hne : w - v ≠ 0 := sub_ne_zero.mpr hw
  obtain ⟨i, hi⟩ := Fin.exists_succ_eq.mpr hne
  exact ⟨i, Subtype.ext (show v + i.succ = w by rw [hi]; abel)⟩

/-- **4.4, circuit** (`4.4:circuit-ev`): `e(G) = v(G) = 2` for the circuit on `n ≥ 3` vertices. -/
theorem connectivity_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    edgeConnectivity (cycleGraph n) = 2 ∧ vertexConnectivity (cycleGraph n) = 2 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine connectivity_eq_of_le_of_degree_le (le_vertexConnectivity (by simp) fun S hS => ?_) 0
    cycleGraph_degree_three_le.le
  obtain hS | hS : S.card = 0 ∨ S.card = 1 := by omega
  · obtain rfl := card_eq_zero.mp hS
    rw [coe_empty, Set.compl_empty]
    exact (cycleGraph (n + 3)).induceUnivIso.preconnected_iff.mpr preconnected_cycleGraph
  · obtain ⟨v, rfl⟩ := card_eq_one.mp hS
    rw [coe_singleton]
    exact preconnected_cycleGraph_induce_compl_singleton v

/-- **4.4, star** (`4.4:star-ev`): `e(G) = v(G) = 1` for a star on `n ≥ 2` vertices. -/
theorem connectivity_starGraph {V : Type*} [Finite V] [Nontrivial V] (r : V) :
    edgeConnectivity (starGraph r) = 1 ∧ vertexConnectivity (starGraph r) = 1 := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨x, hx⟩ := exists_ne r
  exact connectivity_eq_of_le_of_degree_le (one_le_vertexConnectivity (connected_starGraph r)) x
    (degree_starGraph_of_ne_center hx).le

/-- **4.4, complete graph** (`4.4:complete-ev`): `e(G) = v(G) = n - 1` for the complete graph on
`n ≥ 2` vertices. -/
theorem connectivity_top {V : Type*} [Finite V] [Nontrivial V] :
    edgeConnectivity (⊤ : SimpleGraph V) = Nat.card V - 1 ∧
      vertexConnectivity (⊤ : SimpleGraph V) = Nat.card V - 1 := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨x⟩ := (inferInstance : Nonempty V)
  refine connectivity_eq_of_le_of_degree_le ?_ x ?_
  · rw [vertexConnectivity, ite_eq_left rfl]
  · rw [complete_graph_degree, Nat.card_eq_fintype_card]

/-- The cube of dimension `m + 1` is the product of an edge and the cube of dimension `m`. -/
def cubeSuccIso (m : ℕ) : cube (m + 1) ≃g (⊤ : SimpleGraph Bool) □ cube m where
  toEquiv := (Fin.consEquiv fun _ => Bool).symm
  map_rel_iff' := by
    intro x y
    have hdist : hammingDist x y =
        (if x 0 ≠ y 0 then 1 else 0) + hammingDist (Fin.tail x) (Fin.tail y) := by
      rw [hammingDist, card_filter, Fin.sum_univ_succ, hammingDist, card_filter]
      rfl
    change ((⊤ : SimpleGraph Bool) □ cube m).Adj (x 0, Fin.tail x) (y 0, Fin.tail y) ↔
      hammingDist x y = 1
    rw [boxProd_adj, hdist, top_adj]
    change x 0 ≠ y 0 ∧ Fin.tail x = Fin.tail y ∨
      hammingDist (Fin.tail x) (Fin.tail y) = 1 ∧ x 0 = y 0 ↔ _
    by_cases h : x 0 = y 0
    · simp [h]
    · simp [h]

/-- Every vertex of the cube of dimension `m` has valency `m`. -/
private theorem degree_cube (m : ℕ) (x : Fin m → Bool) : (cube m).degree x = m := by
  induction m with
  | zero =>
    rw [← card_neighborFinset_eq_degree, card_eq_zero, eq_empty_iff_forall_notMem]
    intro y hy
    rw [mem_neighborFinset, Subsingleton.elim y x] at hy
    exact (cube 0).loopless.irrefl x hy
  | succ m ih =>
    rw [← (cubeSuccIso m).degree_eq x, degree_boxProd, ih, complete_graph_degree, Fintype.card_bool,
      add_comm]

/-- The cube of dimension `m` stays connected when fewer than `m` vertices are removed. In the cube
of dimension `m + 1`, which is two copies of the cube of dimension `m` with an edge between any two
corresponding vertices, at most `m` vertices are removed. If they are all in one copy, the other
copy is intact, and every remaining vertex is in it or adjacent to a vertex of it. If not, each copy
loses fewer than `m` vertices and stays connected, and since `m < 2 ^ m` there are two corresponding
vertices that both remain. -/
private theorem preconnected_cube_induce (m : ℕ) (S : Finset (Fin m → Bool)) (hS : S.card < m) :
    ((cube m).induce (S : Set (Fin m → Bool))ᶜ).Preconnected := by
  induction m with
  | zero => omega
  | succ m ih =>
    -- `T b` is the set of the vertices removed from the copy `b` of the cube of dimension `m`
    let T : Bool → Finset (Fin m → Bool) := fun b => univ.filter fun x => Fin.cons b x ∈ S
    have hT : ∀ b x, x ∈ T b ↔ (Fin.cons b x : Fin (m + 1) → Bool) ∈ S := fun b x => by simp [T]
    have hcard : (T false).card + (T true).card ≤ S.card := by
      rw [← card_image_of_injective (T false) (Fin.cons_right_injective (α := fun _ => Bool) false),
        ← card_image_of_injective (T true) (Fin.cons_right_injective (α := fun _ => Bool) true),
        ← card_union_of_disjoint]
      · refine card_le_card (union_subset ?_ ?_) <;>
        · intro _ h
          obtain ⟨x, hx, rfl⟩ := mem_image.mp h
          exact (hT _ x).mp hx
      · refine disjoint_left.mpr fun _ h h' => ?_
        obtain ⟨x, -, rfl⟩ := mem_image.mp h
        obtain ⟨y, -, hy⟩ := mem_image.mp h'
        simpa using congrFun hy 0
    have hadj : ∀ b c x y, (cube (m + 1)).Adj (Fin.cons b x) (Fin.cons c y) ↔
        ((⊤ : SimpleGraph Bool) □ cube m).Adj (b, x) (c, y) := fun b c x y =>
      (cubeSuccIso m).symm.map_adj_iff (v := (b, x)) (w := (c, y))
    -- a copy that stays connected joins its remaining vertices
    have hcopy : ∀ b, ((cube m).induce (T b : Set (Fin m → Bool))ᶜ).Preconnected →
        ∀ x y (hx : Fin.cons b x ∉ S) (hy : Fin.cons b y ∉ S),
          ((cube (m + 1)).induce (S : Set (Fin (m + 1) → Bool))ᶜ).Reachable
            ⟨Fin.cons b x, hx⟩ ⟨Fin.cons b y, hy⟩ := by
      intro b hb x y hx hy
      let f : (cube m).induce (T b : Set (Fin m → Bool))ᶜ →g
          (cube (m + 1)).induce (S : Set (Fin (m + 1) → Bool))ᶜ :=
        { toFun := fun x => ⟨Fin.cons b x.1, fun h => x.2 ((hT b x.1).mpr h)⟩
          map_rel' := fun {x y} h => (hadj b b x.1 y.1).mpr (boxProd_adj_right.mpr h) }
      exact (hb ⟨x, fun h => hx ((hT b x).mp h)⟩ ⟨y, fun h => hy ((hT b y).mp h)⟩).map f
    -- two corresponding vertices of the two copies are adjacent
    have hmatch : ∀ b c x (hb : Fin.cons b x ∉ S) (hc : Fin.cons c x ∉ S),
        ((cube (m + 1)).induce (S : Set (Fin (m + 1) → Bool))ᶜ).Reachable
          ⟨Fin.cons b x, hb⟩ ⟨Fin.cons c x, hc⟩ := by
      intro b c x hb hc
      by_cases hbc : b = c
      · subst hbc
        exact .rfl
      · exact SimpleGraph.Adj.reachable ((hadj b c x x).mpr (boxProd_adj_left.mpr hbc))
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    obtain ⟨b, x, rfl⟩ : ∃ b x, u = Fin.cons b x := ⟨u 0, Fin.tail u, (Fin.cons_self_tail u).symm⟩
    obtain ⟨c, y, rfl⟩ : ∃ c y, v = Fin.cons c y := ⟨v 0, Fin.tail v, (Fin.cons_self_tail v).symm⟩
    by_cases h : ∃ d, T d = ∅
    · -- the copy `d` is intact
      obtain ⟨d, hd⟩ := h
      have hmem : ∀ z, (Fin.cons d z : Fin (m + 1) → Bool) ∉ S := fun z hz => by
        simpa [hd] using (hT d z).mpr hz
      have hconn : ((cube m).induce (T d : Set (Fin m → Bool))ᶜ).Preconnected := by
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · exact .of_subsingleton
        · exact ih (T d) (by simpa [hd] using hm)
      exact ((hmatch b d x hu (hmem x)).trans (hcopy d hconn x y (hmem x) (hmem y))).trans
        (hmatch d c y (hmem y) hv)
    · -- both copies lose a vertex, and two corresponding vertices `z` remain
      have hpos : ∀ d, 0 < (T d).card := fun d =>
        card_pos.mpr (ne_empty_iff_nonempty.mp fun hd => h ⟨d, hd⟩)
      have hfalse := hpos false
      have htrue := hpos true
      have hlt : ∀ d, (T d).card < m := by
        rintro (_ | _) <;> omega
      obtain ⟨z, -, hz⟩ : ∃ z ∈ univ, z ∉ T false ∪ T true := by
        refine exists_mem_notMem_of_card_lt_card ((card_union_le _ _).trans_lt ?_)
        have : m < 2 ^ m := Nat.lt_two_pow_self
        simp only [card_univ, Fintype.card_pi, Fintype.card_bool, prod_const, Fintype.card_fin]
        omega
      have hmem : ∀ d, (Fin.cons d z : Fin (m + 1) → Bool) ∉ S := fun d hd => by
        rw [mem_union, not_or] at hz
        rcases d with _ | _
        · exact hz.1 ((hT _ z).mpr hd)
        · exact hz.2 ((hT _ z).mpr hd)
      exact ((hcopy b (ih _ (hlt b)) x z hu (hmem b)).trans (hmatch b c z (hmem b) (hmem c))).trans
        (hcopy c (ih _ (hlt c)) z y (hmem c) hv)

/-- **4.4, cube** (`4.4:cube-ev`): `e(G) = v(G) = m` for the `m`-dimensional cube, `m ≥ 1`. -/
theorem connectivity_cube {m : ℕ} (hm : 1 ≤ m) :
    edgeConnectivity (cube m) = m ∧ vertexConnectivity (cube m) = m := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  refine connectivity_eq_of_le_of_degree_le
    (le_vertexConnectivity ?_ (preconnected_cube_induce m)) (fun _ => false) (degree_cube m _).le
  simpa using Nat.lt_two_pow_self

end Fiedler1973
