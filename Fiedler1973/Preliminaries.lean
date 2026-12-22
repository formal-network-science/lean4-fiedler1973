module

public import Fiedler1973.Defs
public import Fiedler1973.External.Courant.MinMax

/-! # Section 2: notation and conventions

The second smallest eigenvalue of a positive semidefinite matrix with zero row sums is the minimum of
`xᵀMx` over the set `W` of the unit vectors orthogonal to `e` (`secondSmallestEigenvalue_isLeast`),
and in particular `a(G)` is the minimum of `xᵀA(G)x` over `W` (`algebraicConnectivity_isLeast`). -/

@[expose] public section

open Matrix Finset Module SimpleGraph

namespace Fiedler1973

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- **Section 2, p. 298** (`sec2:eigenvector`): a square matrix with zero row sums has the
eigenvalue `0`, and `e` is a corresponding eigenvector. -/
theorem hasEigenvector_one [DecidableEq V] [Nonempty V] {M : Matrix V V ℝ}
    (hM : ∀ i, ∑ k, M i k = 0) : Module.End.HasEigenvector (toLin' M) 0 1 := by
  refine ⟨Module.End.mem_eigenspace_iff.2 ?_, one_ne_zero⟩
  ext i
  simp [mulVec, dotProduct, hM]

omit [DecidableEq V] in
/-- The vectors orthogonal to `e` form a subspace of dimension `n - 1`. -/
private theorem finrank_ker_dotProduct_one [Nonempty V] :
    finrank ℝ (LinearMap.ker (dotProductBilin ℝ ℝ (1 : V → ℝ))) + 1 = Fintype.card V := by
  have h := LinearMap.finrank_range_add_finrank_ker (dotProductBilin ℝ ℝ (1 : V → ℝ))
  have h1 : LinearMap.range (dotProductBilin ℝ ℝ (1 : V → ℝ)) = ⊤ :=
    LinearMap.range_eq_top.2 (LinearMap.surjective (fun h0 => by
      have := LinearMap.congr_fun h0 (1 : V → ℝ)
      simp [dotProduct] at this))
  rw [h1, finrank_top, finrank_self, finrank_fintype_fun_eq_card] at h
  omega

/-- **Section 2, p. 299, and equation (3)** (`sec2:courant`): if a positive semidefinite matrix `M`
satisfies `Me = 0`, its second smallest eigenvalue is `min xᵀMx` over `x ∈ W`. -/
theorem secondSmallestEigenvalue_isLeast [Nontrivial V] {M : Matrix V V ℝ} (hM : M.PosSemidef)
    (hMe : M *ᵥ 1 = 0) :
    IsLeast ((fun x => x ⬝ᵥ M *ᵥ x) '' W V) (secondSmallestEigenvalue hM.isHermitian) := by
  have hcard : 1 < Fintype.card V := Fintype.one_lt_card
  have hW (x : V → ℝ) : x ∈ LinearMap.ker (dotProductBilin ℝ ℝ (1 : V → ℝ)) ↔ x ⬝ᵥ 1 = 0 := by
    rw [LinearMap.mem_ker, dotProductBilin_apply_apply, dotProduct_comm]
  -- every value on `W` is at least `λ₂`: Courant's theorem for the span of `e` and `x`
  have hge : ∀ x ∈ W V, secondSmallestEigenvalue hM.isHermitian ≤ x ⬝ᵥ M *ᵥ x := by
    rintro x ⟨hx1, hxe⟩
    have hli : LinearIndependent ℝ ![(1 : V → ℝ), x] := by
      refine LinearIndependent.pair_iff.2 fun s t h => ?_
      have ht : t = 0 := by simpa [hx1, hxe] using congrArg (x ⬝ᵥ ·) h
      have hs : s = 0 := by simpa [ht, funext_iff] using h
      exact ⟨hs, ht⟩
    have hdim : finrank ℝ (Submodule.span ℝ (Set.range ![(1 : V → ℝ), x])) = 2 := by
      simpa using finrank_span_eq_card hli
    obtain ⟨m, hm⟩ := exists_isGreatest_unit M (Submodule.span ℝ (Set.range ![(1 : V → ℝ), x]))
      ⟨x, Submodule.subset_span ⟨1, rfl⟩, hx1⟩
    obtain ⟨⟨y, ⟨hyU, hy1⟩, rfl⟩, -⟩ := id hm
    have hle := (External.Courant.minimax hM.isHermitian
      ⟨Fintype.card V - 2, Nat.sub_lt Fintype.card_pos two_pos⟩).2
      ⟨_, by rw [hdim]; simp only; omega, hm⟩
    refine hle.trans ?_
    simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union]
      at hyU
    obtain ⟨α, β, rfl⟩ := Submodule.mem_span_pair.1 hyU
    have hxe' : (1 : V → ℝ) ⬝ᵥ x = 0 := by rw [dotProduct_comm, hxe]
    have hMx : (1 : V → ℝ) ⬝ᵥ M *ᵥ x = 0 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, ← conjTranspose_eq_transpose_of_trivial,
        hM.isHermitian, hMe, zero_dotProduct]
    have h0 : 0 ≤ x ⬝ᵥ M *ᵥ x := by simpa using hM.dotProduct_mulVec_nonneg x
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hx1, hxe, hxe', mul_zero, mul_one, add_zero, zero_add, mulVec_add, mulVec_smul, hMe,
      smul_zero, hMx] at hy1 ⊢
    have h1 : 0 ≤ (1 : V → ℝ) ⬝ᵥ 1 := by simp
    nlinarith [mul_nonneg (mul_self_nonneg α) h1, mul_self_nonneg β]
  -- and the minimum on `W` is at most `λ₂`: Courant's theorem for the subspace orthogonal to `e`
  obtain ⟨u, hu, hu1, -⟩ := hM.isHermitian.exists_le_eigenvalues₀
    ⟨0, Fintype.card_pos⟩ (LinearMap.ker (dotProductBilin ℝ ℝ (1 : V → ℝ)))
    (by have := finrank_ker_dotProduct_one (V := V); simp only; omega)
  obtain ⟨m, hm⟩ := exists_isLeast_unit M _ ⟨u, hu, hu1⟩
  have hle := (External.Courant.maximin hM.isHermitian
    ⟨Fintype.card V - 2, Nat.sub_lt Fintype.card_pos two_pos⟩).2
    ⟨_, by have := finrank_ker_dotProduct_one (V := V); simp only; omega, hm⟩
  obtain ⟨⟨x, ⟨hxU, hx1⟩, rfl⟩, -⟩ := id hm
  have hxW : x ∈ W V := ⟨hx1, (hW x).1 hxU⟩
  exact ⟨⟨x, hxW, le_antisymm hle (hge x hxW)⟩, by rintro _ ⟨y, hy, rfl⟩; exact hge y hy⟩

/-- The algebraic connectivity in terms of any instances. -/
theorem algebraicConnectivity_eq [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    algebraicConnectivity G = secondSmallestEigenvalue (G.isHermitian_lapMatrix ℝ) := by
  rw [algebraicConnectivity, dite_eq_left ‹Nontrivial V›]
  congr!

/-- **Section 2, p. 299** (`sec2:min`): `a(G) = min xᵀA(G)x` over `x ∈ W`. -/
theorem algebraicConnectivity_isLeast [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsLeast ((fun x => x ⬝ᵥ G.lapMatrix ℝ *ᵥ x) '' W V) (algebraicConnectivity G) := by
  rw [algebraicConnectivity_eq]
  exact secondSmallestEigenvalue_isLeast (posSemidef_lapMatrix ℝ G)
    (G.lapMatrix_mulVec_one_eq_zero ℝ)

/-- The form of `A(G)` is half the sum of `(xᵢ - xⱼ)²` over the ordered pairs of adjacent
vertices. -/
theorem dotProduct_lapMatrix_mulVec (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) :
    x ⬝ᵥ G.lapMatrix ℝ *ᵥ x = (∑ i, ∑ j, if G.Adj i j then (x i - x j) ^ 2 else 0) / 2 := by
  rw [← lapMatrix_toLinearMap₂', toLinearMap₂'_apply']

/-- `a(G) yᵀy ≤ yᵀA(G)y` for every vector `y` orthogonal to `e`. -/
theorem algebraicConnectivity_mul_le [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {y : V → ℝ} (hy : y ⬝ᵥ 1 = 0) :
    algebraicConnectivity G * (y ⬝ᵥ y) ≤ y ⬝ᵥ G.lapMatrix ℝ *ᵥ y := by
  rcases eq_or_ne y 0 with rfl | h0
  · simp
  have hpos : 0 < y ⬝ᵥ y := by
    refine lt_of_le_of_ne (sum_nonneg fun i _ => mul_self_nonneg _) fun h => h0 ?_
    exact dotProduct_self_eq_zero.1 h.symm
  have hs : √(y ⬝ᵥ y) * √(y ⬝ᵥ y) = y ⬝ᵥ y := Real.mul_self_sqrt hpos.le
  have hs0 : √(y ⬝ᵥ y) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have h := (algebraicConnectivity_isLeast G).2 ⟨(√(y ⬝ᵥ y))⁻¹ • y, ⟨by
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    nth_rw 3 [← hs]
    field_simp, by simp [smul_dotProduct, hy]⟩, rfl⟩
  simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at h
  rwa [← mul_assoc, ← mul_inv, hs, ← div_eq_inv_mul, le_div_iff₀ hpos] at h

/-- `a(G) ≥ 0`. -/
theorem algebraicConnectivity_nonneg {V : Type*} [Finite V] (G : SimpleGraph V) :
    0 ≤ algebraicConnectivity G := by
  classical
  have := Fintype.ofFinite V
  by_cases h : Nontrivial V
  · obtain ⟨⟨x, -, hx⟩, -⟩ := algebraicConnectivity_isLeast G
    rw [← hx]
    simpa using (posSemidef_lapMatrix ℝ G).dotProduct_mulVec_nonneg x
  · rw [algebraicConnectivity, dite_eq_right h]
    positivity

end Fiedler1973
