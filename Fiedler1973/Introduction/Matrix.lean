module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef
public import Fiedler1973.Basic.Analysis.Matrix.CourantFischer
public import Fiedler1973.Defs

/-! # Section 1: the matrix `A(G)`

The entries of `A(G)`, its factorization `A(G) = UUᵀ`, and the properties that follow: it is symmetric,
singular and positive semidefinite, and its smallest eigenvalue is `0`. -/

@[expose] public section

open Matrix Finset SimpleGraph

namespace Fiedler1973

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Section 1, p. 298** (`intro:entries`): the entries of `A(G)`. Off the diagonal they are `-1`
at the pairs of adjacent vertices and `0` elsewhere; on the diagonal they are the valencies. -/
theorem lapMatrix_entries :
    (∀ i k, i ≠ k → G.lapMatrix ℝ i k = if G.Adj i k then -1 else 0) ∧
      ∀ i, G.lapMatrix ℝ i i = G.degree i := by
  refine ⟨fun i k h => ?_, fun i => ?_⟩
  · by_cases hik : G.Adj i k <;> simp [lapMatrix, degMatrix, adjMatrix_apply, h, hik]
  · simp [lapMatrix, degMatrix]

/-- The `(0, 1, -1)` vertex-edge matrix `U` of a graph whose edges `e` are directed from `tail e` to
`head e`. -/
def orientedIncidence {E : Type*} (tail head : E → V) : Matrix V E ℝ :=
  Matrix.of fun v e => if v = tail e then 1 else if v = head e then -1 else 0

/-- **Section 1, p. 298** (`intro:factor`): `A(G) = UUᵀ` for the `(0, 1, -1)` vertex-edge matrix `U`
of `G`, whichever way its edges are directed. -/
theorem lapMatrix_eq_mul_transpose (tail head : G.edgeSet → V)
    (h : ∀ e : G.edgeSet, s(tail e, head e) = (e : Sym2 V)) :
    G.lapMatrix ℝ = orientedIncidence tail head * (orientedIncidence tail head)ᵀ := by
  -- the product of the entries of two rows of `U` in the column of an edge
  have key (i j : V) (e : G.edgeSet) :
      orientedIncidence tail head i e * orientedIncidence tail head j e =
        if i = j then (if i ∈ (e : Sym2 V) then 1 else 0)
        else if (e : Sym2 V) = s(i, j) then -1 else 0 := by
    have hne : tail e ≠ head e := by
      have := e.2
      rw [← h e, mem_edgeSet] at this
      exact this.ne
    rw [← h e]
    simp only [orientedIncidence, Matrix.of_apply, Sym2.mem_iff, Sym2.eq_iff]
    grind
  ext i j
  simp only [Matrix.mul_apply, transpose_apply, key]
  rcases eq_or_ne i j with rfl | hij
  · rw [(lapMatrix_entries G).2, ← card_incidenceFinset_eq_degree, incidenceFinset_eq_filter,
      card_filter, edgeFinset, Nat.cast_sum]
    simp only [ite_true, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact sum_subtype _ (fun e => mem_edgeFinset (G := G) (e := e)) fun e : Sym2 V =>
      if i ∈ e then (1 : ℝ) else 0
  · rw [(lapMatrix_entries G).1 i j hij]
    simp only [ite_eq_right hij]
    by_cases hadj : G.Adj i j
    · rw [ite_eq_left hadj, sum_eq_single ⟨s(i, j), hadj⟩]
      · simp
      · intro e _ he
        rw [ite_eq_right fun h => he (Subtype.ext h)]
      · simp
    · rw [ite_eq_right hadj, sum_eq_zero]
      intro e _
      rw [ite_eq_right]
      intro he
      exact hadj (by simpa [he] using e.2)

/-- **Section 1, p. 298** (`intro:matrix`): `A(G)` is symmetric, singular, has zero row sums, and is
positive semidefinite. -/
theorem lapMatrix_properties [Nonempty V] :
    (G.lapMatrix ℝ).IsSymm ∧ (G.lapMatrix ℝ).det = 0 ∧ (∀ i, ∑ k, G.lapMatrix ℝ i k = 0) ∧
      (G.lapMatrix ℝ).PosSemidef := by
  refine ⟨G.isSymm_lapMatrix ℝ, G.det_lapMatrix_eq_zero ℝ, fun i => ?_, ?_⟩
  · simpa [mulVec, dotProduct] using congrFun (G.lapMatrix_mulVec_one_eq_zero ℝ) i
  · -- `A(G) = UUᵀ`, with the edges directed in some way
    rw [lapMatrix_eq_mul_transpose G (fun e => (Quot.out (e : Sym2 V)).1)
      (fun e => (Quot.out (e : Sym2 V)).2) fun e => Quot.out_eq (e : Sym2 V),
      ← conjTranspose_eq_transpose_of_trivial]
    exact posSemidef_self_mul_conjTranspose _

/-- **Section 1, p. 298** (`intro:lambda1`): the smallest eigenvalue `λ₁` of `A(G)` is `0`. -/
theorem smallest_eigenvalue_eq_zero [Nonempty V] :
    (G.isHermitian_lapMatrix ℝ).eigenvalues₀
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ = 0 := by
  obtain ⟨-, hdet, -, hM⟩ := lapMatrix_properties G
  have h0 : (0 : ℝ) ∈ spectrum ℝ (G.lapMatrix ℝ) :=
    spectrum.zero_mem ℝ fun h => ((isUnit_iff_isUnit_det _).1 h).ne_zero hdet
  rw [(G.isHermitian_lapMatrix ℝ).spectrum_real_eq_range_eigenvalues] at h0
  obtain ⟨i, hi⟩ := h0
  refine le_antisymm ?_ ?_
  · rw [← hi, Matrix.IsHermitian.eigenvalues_eq_eigenvalues₀_rank]
    refine (G.isHermitian_lapMatrix ℝ).eigenvalues₀_antitone (Fin.le_def.2 ?_)
    have := ((G.isHermitian_lapMatrix ℝ).rank i).2
    simp only
    omega
  · have := hM.eigenvalues_nonneg ((G.isHermitian_lapMatrix ℝ).rank.symm
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩)
    rwa [Matrix.IsHermitian.eigenvalues_eq_eigenvalues₀_rank, Equiv.apply_symm_apply] at this

end Fiedler1973
