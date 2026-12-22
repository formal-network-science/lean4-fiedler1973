module

public import Fiedler1973.External.Courant.MinMax
public import Fiedler1973.Introduction.Matrix

/-! # Section 2: notation and conventions

The second smallest eigenvalue of a positive semidefinite matrix with zero row sums is the minimum of
`xᵀMx` over the set `W` of the unit vectors orthogonal to `e` (`secondSmallestEigenvalue_isLeast`),
and in particular `a(G)` is the minimum of `xᵀA(G)x` over `W` (`algebraicConnectivity_isLeast`). -/

@[expose] public section

open Matrix Finset Module SimpleGraph

namespace Fiedler1973

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Section 2, p. 298** (`sec2:eigenvector`): a square matrix with zero row sums has the
eigenvalue `0`, and `e` is a corresponding eigenvector. -/
theorem hasEigenvector_one [Nonempty V] {M : Matrix V V ℝ}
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

omit [DecidableEq V] in
/-- A nonzero vector `y` orthogonal to `e` is a multiple of a vector `x ∈ W`, and
`yᵀMy = (yᵀy) xᵀMx`. -/
theorem exists_mem_W_of_ne_zero {y : V → ℝ} (h0 : y ≠ 0) (hy : y ⬝ᵥ 1 = 0) :
    0 < y ⬝ᵥ y ∧ ∃ x ∈ W V, ∀ M : Matrix V V ℝ, y ⬝ᵥ M *ᵥ y = (y ⬝ᵥ y) * (x ⬝ᵥ M *ᵥ x) := by
  have hpos : 0 < y ⬝ᵥ y := by
    refine lt_of_le_of_ne (sum_nonneg fun i _ => mul_self_nonneg _) fun h => h0 ?_
    exact dotProduct_self_eq_zero.1 h.symm
  have hs : √(y ⬝ᵥ y) * √(y ⬝ᵥ y) = y ⬝ᵥ y := Real.mul_self_sqrt hpos.le
  refine ⟨hpos, (√(y ⬝ᵥ y))⁻¹ • y, ⟨?_, by rw [smul_dotProduct, hy, smul_zero]⟩, fun M => ?_⟩
  · rw [smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul, ← mul_inv, hs,
      inv_mul_cancel₀ hpos.ne']
  · rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul, ← mul_inv, hs,
      mul_inv_cancel_left₀ hpos.ne']

/-- `λ₂ yᵀy ≤ yᵀMy` for every vector `y` orthogonal to `e`. -/
theorem secondSmallestEigenvalue_mul_le [Nontrivial V] {M : Matrix V V ℝ} (hM : M.PosSemidef)
    (hMe : M *ᵥ 1 = 0) {y : V → ℝ} (hy : y ⬝ᵥ 1 = 0) :
    secondSmallestEigenvalue hM.isHermitian * (y ⬝ᵥ y) ≤ y ⬝ᵥ M *ᵥ y := by
  rcases eq_or_ne y 0 with rfl | h0
  · simp
  obtain ⟨hpos, x, hx, h⟩ := exists_mem_W_of_ne_zero h0 hy
  rw [h, mul_comm]
  exact mul_le_mul_of_nonneg_left ((secondSmallestEigenvalue_isLeast hM hMe).2 ⟨x, hx, rfl⟩)
    hpos.le

/-- A positive semidefinite matrix `M` with `Me = 0` has an eigenvector in `W` for its second
smallest eigenvalue `λ₂`. If `λ₂ ≠ 0`, every eigenvector for `λ₂` is orthogonal to `e`. If `λ₂ = 0`,
then `0` has two independent eigenvectors, and a combination of them is orthogonal to `e`. -/
theorem exists_eigenvector_secondSmallestEigenvalue [Nontrivial V] {M : Matrix V V ℝ}
    (hM : M.PosSemidef) (hMe : M *ᵥ 1 = 0) :
    ∃ x ∈ W V, M *ᵥ x = secondSmallestEigenvalue hM.isHermitian • x := by
  have h := hM.isHermitian
  have h2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
  -- eigenvectors `u` and `u'` for the two smallest eigenvalues
  let i := h.rank.symm ⟨Fintype.card V - 2, Nat.sub_lt Fintype.card_pos two_pos⟩
  let j := h.rank.symm ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
  have hij : i ≠ j := fun h' => by
    have := congrArg Fin.val (h.rank.symm.injective h')
    simp only at this
    omega
  let u : V → ℝ := h.eigenvectorBasis i
  let u' : V → ℝ := h.eigenvectorBasis j
  have hi : h.eigenvalues i = secondSmallestEigenvalue h := by
    rw [Matrix.IsHermitian.eigenvalues_eq_eigenvalues₀_rank, Equiv.apply_symm_apply]
    rfl
  have hu : M *ᵥ u = secondSmallestEigenvalue h • u := by
    rw [← hi]
    exact h.mulVec_eigenvectorBasis i
  have hu' : M *ᵥ u' = h.eigenvalues j • u' := h.mulVec_eigenvectorBasis j
  have hdot (a b : V) : (h.eigenvectorBasis a : V → ℝ) ⬝ᵥ h.eigenvectorBasis b =
      if b = a then 1 else 0 := by
    change h.eigenCoord a _ = _
    rw [Matrix.IsHermitian.eigenCoord_eq_repr, WithLp.toLp_ofLp, OrthonormalBasis.repr_self]
    simp [eq_comm]
  have huu : u ⬝ᵥ u = 1 := by simpa using hdot i i
  have huu' : u ⬝ᵥ u' = 0 := by simpa [hij.symm] using hdot i j
  have hu'u' : u' ⬝ᵥ u' = 1 := by simpa using hdot j j
  -- a nonzero eigenvector orthogonal to `e` gives one in `W`
  suffices ∃ w : V → ℝ, w ≠ 0 ∧ w ⬝ᵥ 1 = 0 ∧ M *ᵥ w = secondSmallestEigenvalue h • w by
    obtain ⟨w, hw0, hwe, hw⟩ := this
    have hpos : 0 < w ⬝ᵥ w := by
      refine lt_of_le_of_ne (sum_nonneg fun i _ => mul_self_nonneg _) fun h => hw0 ?_
      exact dotProduct_self_eq_zero.1 h.symm
    refine ⟨(√(w ⬝ᵥ w))⁻¹ • w, ⟨?_, by rw [smul_dotProduct, hwe, smul_zero]⟩, ?_⟩
    · rw [smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul, ← mul_inv,
        Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
    · rw [mulVec_smul, hw, smul_comm]
  by_cases hue : u ⬝ᵥ 1 = 0
  · exact ⟨u, fun h0 => by simp [h0] at huu, hue, hu⟩
  · have h0 : secondSmallestEigenvalue h = 0 := by
      have h1 : (M *ᵥ u) ⬝ᵥ 1 = 0 := by
        rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose,
          ← conjTranspose_eq_transpose_of_trivial, h, hMe, zero_dotProduct]
      rw [hu, smul_dotProduct, smul_eq_mul] at h1
      exact (mul_eq_zero.1 h1).resolve_right hue
    have h0' : h.eigenvalues j = 0 := by
      refine le_antisymm ?_ (hM.eigenvalues_nonneg j)
      rw [← h0, ← hi, Matrix.IsHermitian.eigenvalues_eq_eigenvalues₀_rank,
        Matrix.IsHermitian.eigenvalues_eq_eigenvalues₀_rank, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      exact h.eigenvalues₀_antitone (Fin.le_def.2 (by simp only; omega))
    rw [h0, zero_smul] at hu
    rw [h0', zero_smul] at hu'
    refine ⟨(u' ⬝ᵥ 1) • u - (u ⬝ᵥ 1) • u', fun hw => hue ?_, ?_, ?_⟩
    · have h1 := congrArg (· ⬝ᵥ u') hw
      simpa [sub_dotProduct, huu', hu'u'] using h1
    · simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul]
      ring
    · rw [mulVec_sub, mulVec_smul, mulVec_smul, hu, hu', h0]
      simp

/-- The algebraic connectivity in terms of any instances. -/
theorem algebraicConnectivity_eq [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    algebraicConnectivity G = secondSmallestEigenvalue (G.isHermitian_lapMatrix ℝ) := by
  rw [algebraicConnectivity, dite_eq_left ‹Nontrivial V›]
  congr!

/-- **Section 2, p. 299** (`sec2:min`): `a(G) = min xᵀA(G)x` over `x ∈ W`. -/
theorem algebraicConnectivity_isLeast [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsLeast ((fun x => x ⬝ᵥ G.lapMatrix ℝ *ᵥ x) '' W V) (algebraicConnectivity G) := by
  rw [algebraicConnectivity_eq]
  exact secondSmallestEigenvalue_isLeast (lapMatrix_properties G).2.2.2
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
  rw [algebraicConnectivity_eq]
  exact secondSmallestEigenvalue_mul_le (lapMatrix_properties G).2.2.2
    (G.lapMatrix_mulVec_one_eq_zero ℝ) hy

/-- `A(G)` has an eigenvector in `W` for the eigenvalue `a(G)`. -/
theorem exists_eigenvector [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ x ∈ W V, G.lapMatrix ℝ *ᵥ x = algebraicConnectivity G • x := by
  rw [algebraicConnectivity_eq]
  exact exists_eigenvector_secondSmallestEigenvalue (lapMatrix_properties G).2.2.2
    (G.lapMatrix_mulVec_one_eq_zero ℝ)

/-- `a(G) ≥ 0`. -/
theorem algebraicConnectivity_nonneg {V : Type*} [Finite V] (G : SimpleGraph V) :
    0 ≤ algebraicConnectivity G := by
  classical
  have := Fintype.ofFinite V
  by_cases h : Nontrivial V
  · obtain ⟨⟨x, -, hx⟩, -⟩ := algebraicConnectivity_isLeast G
    rw [← hx]
    simpa using (lapMatrix_properties G).2.2.2.dotProduct_mulVec_nonneg x
  · rw [algebraicConnectivity, dite_eq_right h]
    positivity

/-- `(A(G)x)ᵢ` is the sum of `xᵢ - xⱼ` over the vertices `j` adjacent to `i`. -/
theorem lapMatrix_mulVec_eq_sum (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) (i : V) :
    (G.lapMatrix ℝ *ᵥ x) i = ∑ j, if G.Adj i j then x i - x j else 0 := by
  rw [lapMatrix_mulVec_apply', ← sum_filter, neighborFinset_eq_filter]

private theorem algebraicConnectivity_le_of_iso {V V' : Type*} [Fintype V] [Fintype V']
    [Nontrivial V] [Nontrivial V'] {G : SimpleGraph V} {H : SimpleGraph V'} (e : G ≃g H) :
    algebraicConnectivity G ≤ algebraicConnectivity H := by
  classical
  obtain ⟨⟨y, ⟨hy1, hye⟩, hy⟩, -⟩ := algebraicConnectivity_isLeast H
  refine (algebraicConnectivity_isLeast G).2 ⟨y ∘ e, ⟨?_, ?_⟩, ?_⟩
  · rw [← hy1]
    exact e.toEquiv.sum_comp fun i => y i * y i
  · rw [← hye]
    exact e.toEquiv.sum_comp fun i => y i * 1
  · rw [← hy]
    simp only [dotProduct_lapMatrix_mulVec]
    rw [← e.toEquiv.sum_comp]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [← e.toEquiv.sum_comp]
    exact sum_congr rfl fun j _ => if_congr e.map_adj_iff.symm rfl rfl

/-- Isomorphic graphs have the same algebraic connectivity. -/
theorem algebraicConnectivity_congr {V V' : Type*} [Finite V] [Finite V'] {G : SimpleGraph V}
    {H : SimpleGraph V'} (e : G ≃g H) : algebraicConnectivity G = algebraicConnectivity H := by
  have := Fintype.ofFinite V
  have := Fintype.ofFinite V'
  by_cases hV : Nontrivial V
  · have : Nontrivial V' := e.toEquiv.nontrivial_congr.1 hV
    exact le_antisymm (algebraicConnectivity_le_of_iso e) (algebraicConnectivity_le_of_iso e.symm)
  · have hV' : ¬ Nontrivial V' := fun h => hV (e.toEquiv.nontrivial_congr.2 h)
    simp only [algebraicConnectivity, dite_eq_right hV, dite_eq_right hV',
      Nat.card_congr e.toEquiv]

end Fiedler1973
