module

public import Fiedler1973.Preliminaries

/-! # Section 3: 3.1 and 3.2 -/

@[expose] public section

open Matrix Finset SimpleGraph

namespace Fiedler1973

variable {V : Type*} [Finite V]

/-- **Proof of 3.7, 4°** (`3.7:union`): `A(G₁ ∪ G₂) = A(G₁) + A(G₂) - A(G₁ ∩ G₂)` for graphs with the
same set of vertices. -/
theorem lapMatrix_sup {V : Type*} [Fintype V] [DecidableEq V] (G₁ G₂ : SimpleGraph V)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel (G₁ ⊔ G₂).Adj]
    [DecidableRel (G₁ ⊓ G₂).Adj] :
    (G₁ ⊔ G₂).lapMatrix ℝ = G₁.lapMatrix ℝ + G₂.lapMatrix ℝ - (G₁ ⊓ G₂).lapMatrix ℝ := by
  have hoff (i j : V) : (if (G₁ ⊔ G₂).Adj i j then (1 : ℝ) else 0) =
      (if G₁.Adj i j then 1 else 0) + (if G₂.Adj i j then 1 else 0) -
        if (G₁ ⊓ G₂).Adj i j then 1 else 0 := by
    by_cases h1 : G₁.Adj i j <;> by_cases h2 : G₂.Adj i j <;> simp [h1, h2]
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · simp only [Matrix.sub_apply, Matrix.add_apply, (lapMatrix_entries _).2, degree_eq_sum_if_adj,
      hoff, sum_add_distrib, sum_sub_distrib]
  · simp only [Matrix.sub_apply, Matrix.add_apply, (lapMatrix_entries _).1 i j hij]
    by_cases h1 : G₁.Adj i j <;> by_cases h2 : G₂.Adj i j <;> simp [h1, h2]

/-- **Proof of 3.1** (`3.1:matrix`): `A(G₁ ∪ G₂) = A(G₁) + A(G₂)` for edge-disjoint graphs with the
same set of vertices. -/
theorem lapMatrix_sup_of_disjoint {V : Type*} [Fintype V] [DecidableEq V] {G₁ G₂ : SimpleGraph V}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel (G₁ ⊔ G₂).Adj]
    (h : Disjoint G₁.edgeSet G₂.edgeSet) :
    (G₁ ⊔ G₂).lapMatrix ℝ = G₁.lapMatrix ℝ + G₂.lapMatrix ℝ := by
  classical
  have h0 : (G₁ ⊓ G₂).lapMatrix ℝ = 0 := by
    convert lapMatrix_bot (V := V) ℝ
    exact disjoint_iff.1 (disjoint_edgeSet.1 h)
  rw [lapMatrix_sup, h0, sub_zero]

/-- **3.1** (`3.1`): if `G₁` and `G₂` are edge-disjoint graphs with the same set of vertices, then
`a(G₁) + a(G₂) ≤ a(G₁ ∪ G₂)`. -/
theorem theorem3_1 [Nontrivial V] (G₁ G₂ : SimpleGraph V) (h : Disjoint G₁.edgeSet G₂.edgeSet) :
    algebraicConnectivity G₁ + algebraicConnectivity G₂ ≤ algebraicConnectivity (G₁ ⊔ G₂) := by
  classical
  have := Fintype.ofFinite V
  -- a vector at which the minimum for `G₁ ∪ G₂` is attained
  obtain ⟨⟨x, ⟨hx1, hxe⟩, hx⟩, -⟩ := algebraicConnectivity_isLeast (G₁ ⊔ G₂)
  have h1 := algebraicConnectivity_mul_le G₁ hxe
  have h2 := algebraicConnectivity_mul_le G₂ hxe
  rw [hx1, mul_one] at h1 h2
  rw [← hx]
  simp only
  rw [lapMatrix_sup_of_disjoint h, add_mulVec, dotProduct_add]
  exact add_le_add h1 h2

/-- **Corollary 3.2** (`3.2`): `a(G₁) ≤ a(G₂)` if `G₁ ⊆ G₂` have the same set of vertices. -/
theorem corollary3_2 {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) :
    algebraicConnectivity G₁ ≤ algebraicConnectivity G₂ := by
  by_cases hV : Nontrivial V
  · -- `G₂` is the union of `G₁` and of the graph of the edges of `G₂` that are not in `G₁`
    have hd : Disjoint G₁.edgeSet (G₂ \ G₁).edgeSet := by
      rw [edgeSet_sdiff]
      exact Set.disjoint_sdiff_right
    have h31 := theorem3_1 G₁ (G₂ \ G₁) hd
    rw [sup_sdiff_cancel_right h] at h31
    linarith [algebraicConnectivity_nonneg (G₂ \ G₁)]
  · simp only [algebraicConnectivity, dite_eq_right hV, le_refl]

end Fiedler1973
