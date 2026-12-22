module

public import Fiedler1973.Preliminaries
public import Fiedler1973.External.PerronFrobenius.Simple

/-! # Section 1: introduction

The matrix `A(G)` and its first properties, and the theorem that `a(G) = 0` exactly when `G` is not
connected. -/

@[expose] public section

open Matrix Finset

namespace Fiedler1973

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Section 1, p. 298** (`intro:entries`): the entries of `A(G)`. Off the diagonal they are `-1`
at the pairs of adjacent vertices and `0` elsewhere; on the diagonal they are the valencies. -/
theorem lapMatrix_entries :
    (∀ i k, i ≠ k → G.lapMatrix ℝ i k = if G.Adj i k then -1 else 0) ∧
      ∀ i, G.lapMatrix ℝ i i = G.degree i := by
  sorry

/-- **Section 1, p. 298** (`intro:matrix`): `A(G)` is symmetric, singular, has zero row sums, and is
positive semidefinite. -/
theorem lapMatrix_properties [Nonempty V] :
    (G.lapMatrix ℝ).IsSymm ∧ (G.lapMatrix ℝ).det = 0 ∧ (∀ i, ∑ k, G.lapMatrix ℝ i k = 0) ∧
      (G.lapMatrix ℝ).PosSemidef := by
  sorry

/-- The `(0, 1, -1)` vertex-edge matrix `U` of a graph whose edges `e` are directed from `tail e` to
`head e`. -/
def orientedIncidence {E : Type*} (tail head : E → V) : Matrix V E ℝ :=
  Matrix.of fun v e => if v = tail e then 1 else if v = head e then -1 else 0

/-- **Section 1, p. 298** (`intro:factor`): `A(G) = UUᵀ` for the `(0, 1, -1)` vertex-edge matrix `U`
of `G`, whichever way its edges are directed. -/
theorem lapMatrix_eq_mul_transpose (tail head : G.edgeSet → V)
    (h : ∀ e : G.edgeSet, s(tail e, head e) = (e : Sym2 V)) :
    G.lapMatrix ℝ = orientedIncidence tail head * (orientedIncidence tail head)ᵀ := by
  sorry

/-- **Section 1, p. 298** (`intro:lambda1`): the smallest eigenvalue `λ₁` of `A(G)` is `0`. -/
theorem smallest_eigenvalue_eq_zero [Nonempty V] :
    (G.isHermitian_lapMatrix ℝ).eigenvalues₀
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ = 0 := by
  sorry

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- **Section 1, p. 298** (`intro:zero`): `a(G) = 0` if and only if `G` is not connected. -/
theorem algebraicConnectivity_eq_zero_iff [Finite V] [Nontrivial V] :
    algebraicConnectivity G = 0 ↔ ¬ G.Connected := by
  sorry

end Fiedler1973
