module

public import Fiedler1973.Properties.Complete
public import Fiedler1973.Properties.Monotone

/-! # Section 3: 3.3 and 3.12, the removal of vertices -/

@[expose] public section

open Matrix Finset SimpleGraph

namespace Fiedler1973

variable {V : Type*} [Finite V]

private theorem sum_eq_add_sum_compl_singleton {V : Type*} [Fintype V] [DecidableEq V] (v : V)
    (f : V → ℝ) : ∑ j, f j = f v + ∑ j : (({v} : Set V)ᶜ : Set V), f j := by
  rw [Fintype.sum_eq_add_sum_compl v]
  congr 1
  exact sum_subtype _ (fun x => by simp) f

/-- **Proof of 3.3, the matrix `A(G')`** (`3.3:eigenvector`): let `G'` be a graph in which the vertex
`v` is adjacent to all the others, and `G₁` the graph that remains when `v` is removed. If `x` is an
eigenvector of `A(G₁)` for the eigenvalue `l`, orthogonal to `e`, then `(x, 0)` is an eigenvector of
`A(G')` for the eigenvalue `l + 1`. -/
theorem lapMatrix_mulVec_extend {V : Type*} [Fintype V] [DecidableEq V] {G' : SimpleGraph V}
    [DecidableRel G'.Adj] {v : V} (hv : ∀ j, j ≠ v → G'.Adj j v)
    [DecidableRel (G'.induce ({v} : Set V)ᶜ).Adj] {x : (({v} : Set V)ᶜ : Set V) → ℝ} {l : ℝ}
    (hxe : x ⬝ᵥ 1 = 0) (hx : (G'.induce ({v} : Set V)ᶜ).lapMatrix ℝ *ᵥ x = l • x) :
    G'.lapMatrix ℝ *ᵥ (fun i => if h : i ∈ ({v} : Set V)ᶜ then x ⟨i, h⟩ else 0) =
      (l + 1) • fun i => if h : i ∈ ({v} : Set V)ᶜ then x ⟨i, h⟩ else 0 := by
  ext i
  rw [lapMatrix_mulVec_eq_sum, sum_eq_add_sum_compl_singleton v]
  have hvv : v ∉ ({v} : Set V)ᶜ := by simp
  by_cases hi : i ∈ ({v} : Set V)ᶜ
  · have h1 := congrFun hx ⟨i, hi⟩
    rw [lapMatrix_mulVec_eq_sum] at h1
    simp only [Pi.smul_apply, smul_eq_mul, dite_eq_left hi, dite_eq_right hvv, sub_zero,
      ite_eq_left (hv i hi), Subtype.coe_prop, dite_true]
    simp only [comap_adj, Function.Embedding.subtype_apply, Pi.smul_apply, smul_eq_mul] at h1
    rw [h1]
    ring
  · obtain rfl : i = v := by simpa using hi
    have h1 : ∑ j : (({i} : Set V)ᶜ : Set V), x j = 0 := by simpa [dotProduct] using hxe
    have h2 (j : (({i} : Set V)ᶜ : Set V)) : G'.Adj i j := (hv j j.2).symm
    simp only [Pi.smul_apply, smul_eq_mul, dite_eq_right hvv, Subtype.coe_prop, dite_true, h2,
      ite_true, zero_sub, sum_neg_distrib, h1]
    simp

/-- **3.3 for `k = 1`** (`3.3:one`): if `G₁` arises from `G` by removing one vertex and the edges at
it, then `a(G₁) ≥ a(G) - 1`. -/
theorem sub_one_le_algebraicConnectivity_induce (G : SimpleGraph V) (v : V) :
    algebraicConnectivity G - 1 ≤ algebraicConnectivity (G.induce ({v} : Set V)ᶜ) := by
  classical
  have := Fintype.ofFinite V
  by_cases hV : Nontrivial (({v} : Set V)ᶜ : Set V)
  · have : Nontrivial V := (Subtype.val_injective (p := (· ∈ ({v} : Set V)ᶜ))).nontrivial
    -- `G'` arises from `G₁` by adding a vertex and its edges to all the vertices of `G₁`
    let G' : SimpleGraph V := G ⊔ starGraph v
    have hG' : G'.induce ({v} : Set V)ᶜ = G.induce ({v} : Set V)ᶜ := by
      ext ⟨i, hi⟩ ⟨j, hj⟩
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hi hj
      simp [G', starGraph_adj, hi, hj]
    obtain ⟨x, ⟨hx1, hxe⟩, hx⟩ := exists_eigenvector (G'.induce ({v} : Set V)ᶜ)
    have hy := lapMatrix_mulVec_extend (G' := G') (v := v)
      (fun j hj => by simp [G', starGraph_adj, hj]) hxe hx
    set y : V → ℝ := fun i => if h : i ∈ ({v} : Set V)ᶜ then x ⟨i, h⟩ else 0 with hydef
    have hvv : v ∉ ({v} : Set V)ᶜ := by simp
    have hy1 : y ⬝ᵥ y = 1 := by
      rw [dotProduct, sum_eq_add_sum_compl_singleton v]
      simp only [hydef, dite_eq_right hvv, Subtype.coe_prop, dite_true, mul_zero, zero_add]
      exact hx1
    have hye : y ⬝ᵥ 1 = 0 := by
      rw [dotProduct, sum_eq_add_sum_compl_singleton v]
      simp only [hydef, dite_eq_right hvv, Subtype.coe_prop, dite_true, zero_mul, zero_add]
      exact hxe
    have h1 := algebraicConnectivity_mul_le G' hye
    rw [hy, dotProduct_smul, hy1, smul_eq_mul, mul_one, mul_one, hG'] at h1
    have h2 : algebraicConnectivity G ≤ algebraicConnectivity G' := corollary3_2 le_sup_left
    linarith
  · -- at most one vertex remains
    have h1 : algebraicConnectivity G ≤ Nat.card V := (corollary3_2 le_top).trans_eq theorem3_6
    have h2 : Nat.card (({v} : Set V)ᶜ : Set V) + 1 = Nat.card V := by
      rw [Nat.card_coe_set_eq, ← Set.ncard_singleton v, add_comm, Set.ncard_add_ncard_compl]
    have h3 : (Nat.card (({v} : Set V)ᶜ : Set V) : ℝ) + 1 = Nat.card V := by exact_mod_cast h2
    have h4 : algebraicConnectivity (G.induce ({v} : Set V)ᶜ) =
        Nat.card (({v} : Set V)ᶜ : Set V) := by
      rw [algebraicConnectivity, dite_eq_right hV]
    linarith

/-- Removing the vertices of `S`, and then `v`, is removing the vertices of `S ∪ {v}`. -/
private def induceInsertIso [DecidableEq V] (G : SimpleGraph V) (S : Finset V) {v : V}
    (hv : v ∈ (S : Set V)ᶜ) :
    (G.induce (S : Set V)ᶜ).induce ({⟨v, hv⟩} : Set ((S : Set V)ᶜ : Set V))ᶜ ≃g
      G.induce ((insert v S : Finset V) : Set V)ᶜ where
  toFun x := ⟨x.1.1, by
    have h1 : x.1.1 ∉ S := fun h => x.1.2 (mem_coe.2 h)
    have h2 : x.1.1 ≠ v := fun h => x.2 (Subtype.ext h)
    simpa [h2] using h1⟩
  invFun x := ⟨⟨x.1, by have := x.2; simp at this ⊢; exact this.2⟩, by
    have := x.2
    simp at this
    simpa [Subtype.ext_iff] using this.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- **3.3, equation (1)** (`3.3`): if `G₁` arises from `G` by removing `k` vertices and the edges at
them, then `a(G₁) ≥ a(G) - k`. -/
theorem theorem3_3 (G : SimpleGraph V) (S : Finset V) :
    algebraicConnectivity G - #S ≤ algebraicConnectivity (G.induce (S : Set V)ᶜ) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [coe_empty, Set.compl_empty, algebraicConnectivity_congr G.induceUnivIso]
    simp
  | insert v S hv ih =>
    have h := sub_one_le_algebraicConnectivity_induce (G.induce (S : Set V)ᶜ) ⟨v, hv⟩
    rw [algebraicConnectivity_congr (induceInsertIso G S hv)] at h
    rw [card_insert_of_notMem hv]
    push_cast
    linarith

/-- **3.12** (`3.12`): let `V = V₁ ∪ V₂` be a decomposition of the set of vertices, and `Gᵢ` the
subgraph of `G` generated on `Vᵢ`. Then `a(G) ≤ min (a(G₁) + |V₂|, a(G₂) + |V₁|)`. -/
theorem theorem3_12 (G : SimpleGraph V) {V₁ V₂ : Finset V} (hd : Disjoint V₁ V₂)
    (hu : ∀ v, v ∈ V₁ ∨ v ∈ V₂) :
    algebraicConnectivity G ≤ min (algebraicConnectivity (G.induce (V₁ : Set V)) + #V₂)
      (algebraicConnectivity (G.induce (V₂ : Set V)) + #V₁) := by
  have h1 : (V₁ : Set V) = (V₂ : Set V)ᶜ := by
    ext v
    have := hu v
    have : v ∈ V₁ → v ∉ V₂ := fun h => Finset.disjoint_left.1 hd h
    simp only [mem_coe, Set.mem_compl_iff]
    tauto
  have h2 : (V₂ : Set V) = (V₁ : Set V)ᶜ := by rw [h1, compl_compl]
  refine le_min ?_ ?_
  · rw [h1]
    linarith [theorem3_3 G V₂]
  · rw [h2]
    linarith [theorem3_3 G V₁]

end Fiedler1973
