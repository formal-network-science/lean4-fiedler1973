module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef
public import Fiedler1973.Preliminaries
public import Fiedler1973.External.PerronFrobenius.Simple

/-! # Section 1: introduction

The matrix `A(G)` and its first properties, and the theorem that `a(G) = 0` exactly when `G` is not
connected. -/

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

/-- The matrix `(n - 1) I - A(G)`, to which the paper applies the Perron–Frobenius theorem, is
irreducible when `G` is connected. -/
theorem isIrreducible_sub_lapMatrix [Nontrivial V] (hG : G.Connected) :
    ((Fintype.card V - 1 : ℝ) • (1 : Matrix V V ℝ) - G.lapMatrix ℝ).IsIrreducible := by
  have hoff (i j : V) (h : i ≠ j) :
      ((Fintype.card V - 1 : ℝ) • (1 : Matrix V V ℝ) - G.lapMatrix ℝ) i j =
        if G.Adj i j then 1 else 0 := by
    rw [Matrix.sub_apply, (lapMatrix_entries G).1 i j h]
    by_cases hij : G.Adj i j <;> simp [h, hij]
  refine ⟨fun i j => ?_, ?_⟩
  · rcases eq_or_ne i j with rfl | h
    · have h1 : (G.degree i : ℝ) + 1 ≤ Fintype.card V := by exact_mod_cast G.degree_lt_card_verts i
      rw [Matrix.sub_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one,
        (lapMatrix_entries G).2]
      linarith
    · rw [hoff i j h]
      positivity
  · let _ := toQuiver ((Fintype.card V - 1 : ℝ) • (1 : Matrix V V ℝ) - G.lapMatrix ℝ)
    have hedge {i j : V} (h : G.Adj i j) : Nonempty (i ⟶ j) :=
      ⟨⟨by rw [hoff i j h.ne, ite_eq_left h]; exact one_pos⟩⟩
    have hwalk {i j : V} (p : G.Walk i j) : Nonempty (Quiver.Path i j) := by
      induction p with
      | nil => exact ⟨.nil⟩
      | cons h _ ih =>
        obtain ⟨a⟩ := hedge h
        obtain ⟨q⟩ := ih
        exact ⟨a.toPath.comp q⟩
    intro i j
    obtain ⟨k, hk⟩ := hG.preconnected.exists_adj_of_nontrivial i
    obtain ⟨a⟩ := hedge hk
    obtain ⟨q⟩ := hwalk (hG.preconnected k j).some
    exact ⟨a.toPath.comp q, by simp⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- **Section 1, p. 298** (`intro:zero`): `a(G) = 0` if and only if `G` is not connected. -/
theorem algebraicConnectivity_eq_zero_iff [Finite V] [Nontrivial V] :
    algebraicConnectivity G = 0 ↔ ¬ G.Connected := by
  classical
  have := Fintype.ofFinite V
  constructor
  · intro h hG
    obtain ⟨⟨x, ⟨hx1, hxe⟩, hx⟩, -⟩ := algebraicConnectivity_isLeast G
    rw [h] at hx
    have hLx : G.lapMatrix ℝ *ᵥ x = 0 :=
      (posSemidef_lapMatrix ℝ G).dotProduct_mulVec_zero_iff.1 (by simpa using hx)
    obtain ⟨c, rfl⟩ := External.PerronFrobenius.eigenvector_unique
      (isIrreducible_sub_lapMatrix G hG) (v := 1) (fun _ => one_pos) (r := Fintype.card V - 1)
      (by rw [sub_mulVec, smul_mulVec, one_mulVec, G.lapMatrix_mulVec_one_eq_zero ℝ, sub_zero])
      (w := x) (by rw [sub_mulVec, smul_mulVec, one_mulVec, hLx, sub_zero])
    have hc : c = 0 := by simpa [smul_dotProduct] using hxe
    simp [hc] at hx1
  · intro hG
    refine le_antisymm ?_ (algebraicConnectivity_nonneg G)
    have hG' : ¬ G.Preconnected := fun h => hG ⟨h⟩
    simp only [Preconnected, not_forall] at hG'
    obtain ⟨u, w, huw⟩ := hG'
    -- the vector `e` of the component of `u`, less its mean
    let z : V → ℝ := fun i => if G.Reachable u i then 1 else 0
    let c : ℝ := (∑ i, z i) / Fintype.card V
    have hy : (z - c • 1) ⬝ᵥ 1 = 0 := by
      have : (Fintype.card V : ℝ) ≠ 0 := by simp
      rw [sub_dotProduct, smul_dotProduct, dotProduct_one, dotProduct_one]
      simp only [Pi.one_apply, sum_const, card_univ, nsmul_eq_mul, mul_one, smul_eq_mul, c]
      field_simp
      ring
    have hL : G.lapMatrix ℝ *ᵥ (z - c • 1) = 0 := by
      rw [mulVec_sub, mulVec_smul, G.lapMatrix_mulVec_one_eq_zero ℝ, smul_zero, sub_zero,
        lapMatrix_mulVec_eq_zero_iff_forall_reachable]
      intro i j hij
      simp only [z]
      exact if_congr ⟨fun h => h.trans hij, fun h => h.trans hij.symm⟩ rfl rfl
    have h := algebraicConnectivity_mul_le G hy
    rw [hL, dotProduct_zero] at h
    refine nonpos_of_mul_nonpos_left h (lt_of_le_of_ne (sum_nonneg fun i _ => mul_self_nonneg _)
      fun h0 => ?_)
    have h0' := dotProduct_self_eq_zero.1 h0.symm
    have hu := congrFun h0' u
    have hw := congrFun h0' w
    simp only [z, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, Reachable.refl, ite_true, ite_eq_right huw,
      Pi.zero_apply, smul_eq_mul] at hu hw
    linarith

end Fiedler1973
