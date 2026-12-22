module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # The Courant–Fischer theorem for real symmetric matrices

For a real symmetric matrix `M` with eigenvalues `λ₀ ≥ λ₁ ≥ …` (`Matrix.IsHermitian.eigenvalues₀`),
`λₖ` is the largest minimum of `xᵀMx` over the unit vectors of a subspace of dimension `k + 1`
(`Matrix.IsHermitian.isGreatest_eigenvalues₀`), and the least maximum of `xᵀMx` over the unit vectors
of a subspace of dimension `n - k` (`Matrix.IsHermitian.isLeast_eigenvalues₀`).

Both follow from the expansion of `xᵀx` and `xᵀMx` in an orthonormal basis of eigenvectors, and a
count of dimensions: a subspace of dimension `d` contains a nonzero vector orthogonal to any `d - 1`
given vectors. -/

@[expose] public section

open Module Finset

namespace Matrix.IsHermitian

variable {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℝ} (hM : M.IsHermitian)

/-- The coordinates of a vector in the orthonormal basis of eigenvectors of `M`. -/
noncomputable def eigenCoord (i : n) : (n → ℝ) →ₗ[ℝ] ℝ where
  toFun x := (hM.eigenvectorBasis i : n → ℝ) ⬝ᵥ x
  map_add' _ _ := dotProduct_add _ _ _
  map_smul' _ _ := dotProduct_smul _ _ _

theorem eigenCoord_eq_repr (i : n) (x : n → ℝ) :
    hM.eigenCoord i x = hM.eigenvectorBasis.repr (WithLp.toLp 2 x) i := by
  rw [OrthonormalBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
  simp [eigenCoord, dotProduct_comm]

theorem dotProduct_self_eq_sum (x : n → ℝ) : x ⬝ᵥ x = ∑ i, hM.eigenCoord i x ^ 2 := by
  have h := hM.eigenvectorBasis.repr.norm_map (WithLp.toLp 2 x)
  have h2 := congrArg (· ^ 2) h
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] at h2
  simp only [eigenCoord_eq_repr, dotProduct, ← sq]
  exact h2.symm

theorem eigenCoord_mulVec (i : n) (x : n → ℝ) :
    hM.eigenCoord i (M *ᵥ x) = hM.eigenvalues i * hM.eigenCoord i x := by
  have hT : Mᵀ = M := by simpa [conjTranspose_eq_transpose_of_trivial] using hM.eq
  change (hM.eigenvectorBasis i : n → ℝ) ⬝ᵥ M *ᵥ x = _ * ((hM.eigenvectorBasis i : n → ℝ) ⬝ᵥ x)
  rw [dotProduct_mulVec, ← mulVec_transpose, hT, hM.mulVec_eigenvectorBasis, smul_dotProduct,
    smul_eq_mul]

theorem dotProduct_eq_sum (x y : n → ℝ) :
    x ⬝ᵥ y = ∑ i, hM.eigenCoord i x * hM.eigenCoord i y := by
  have h := hM.dotProduct_self_eq_sum (x + y)
  simp only [map_add, add_dotProduct, dotProduct_add, add_sq, sum_add_distrib,
    ← hM.dotProduct_self_eq_sum, mul_assoc, ← mul_sum] at h
  have := dotProduct_comm x y
  linarith

theorem dotProduct_mulVec_eq_sum (x : n → ℝ) :
    x ⬝ᵥ M *ᵥ x = ∑ i, hM.eigenvalues i * hM.eigenCoord i x ^ 2 := by
  rw [hM.dotProduct_eq_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [eigenCoord_mulVec]; ring

/-- A subspace of dimension greater than the number of indices outside `T` contains a unit vector
whose coordinates outside `T` vanish. -/
theorem exists_unit_mem_eigenCoord_eq_zero (T : Finset n) (U : Submodule ℝ (n → ℝ))
    (hU : #(univ \ T) < finrank ℝ U) :
    ∃ x ∈ U, x ⬝ᵥ x = 1 ∧ ∀ i ∉ T, hM.eigenCoord i x = 0 := by
  let f : U →ₗ[ℝ] ((univ \ T : Finset n) → ℝ) :=
    LinearMap.pi fun i => (hM.eigenCoord i.1).comp U.subtype
  obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt (f := f)
    (by rwa [finrank_fintype_fun_eq_card, Fintype.card_coe]))
  have hpos : 0 < (y : n → ℝ) ⬝ᵥ y := by
    have : (y : n → ℝ) ≠ 0 := fun h => hy0 (Subtype.ext h)
    exact lt_of_le_of_ne (sum_nonneg fun i _ => mul_self_nonneg _)
      fun h => this (dotProduct_self_eq_zero.1 h.symm)
  refine ⟨(√((y : n → ℝ) ⬝ᵥ y))⁻¹ • (y : n → ℝ), U.smul_mem _ y.2, ?_, fun i hi => ?_⟩
  · rw [smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul, ← mul_inv, Real.mul_self_sqrt hpos.le,
      inv_mul_cancel₀ hpos.ne']
  · have : f y ⟨i, by simp [hi]⟩ = 0 := by rw [LinearMap.mem_ker.1 hy]; rfl
    rw [map_smul, show hM.eigenCoord i (y : n → ℝ) = 0 from this, smul_zero]

/-- The position of an index of `n` in the decreasing order of the eigenvalues. -/
noncomputable def rank (_ : M.IsHermitian) : n ≃ Fin (Fintype.card n) :=
  (Fintype.equivOfCardEq (Fintype.card_fin _)).symm

theorem eigenvalues_eq_eigenvalues₀_rank (i : n) : hM.eigenvalues i = hM.eigenvalues₀ (hM.rank i) := rfl

/-- Every subspace of dimension at least `n - k` has a unit vector `x` with `λₖ ≤ xᵀMx`. -/
theorem exists_eigenvalues₀_le (k : Fin (Fintype.card n)) (U : Submodule ℝ (n → ℝ))
    (hU : Fintype.card n - k ≤ finrank ℝ U) :
    ∃ x ∈ U, x ⬝ᵥ x = 1 ∧ hM.eigenvalues₀ k ≤ x ⬝ᵥ M *ᵥ x := by
  let T : Finset n := univ.filter fun i => hM.rank i ≤ k
  have hT : #T = k + 1 := by
    rw [← Fin.card_Iic k, ← card_map hM.rank.toEmbedding]
    congr 1; ext j; simp [T]
  obtain ⟨x, hxU, hx1, hx⟩ := hM.exists_unit_mem_eigenCoord_eq_zero T U (by
    rw [card_sdiff_of_subset (subset_univ _), hT, card_univ]; have := k.2; omega)
  refine ⟨x, hxU, hx1, ?_⟩
  rw [hM.dotProduct_mulVec_eq_sum, ← mul_one (hM.eigenvalues₀ k), ← hx1, hM.dotProduct_self_eq_sum,
    mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : i ∈ T
  · exact mul_le_mul_of_nonneg_right (hM.eigenvalues₀_antitone (mem_filter.1 hi).2) (sq_nonneg _)
  · simp [hx i hi]

/-- Every subspace of dimension at least `k + 1` has a unit vector `x` with `xᵀMx ≤ λₖ`. -/
theorem exists_le_eigenvalues₀ (k : Fin (Fintype.card n)) (U : Submodule ℝ (n → ℝ))
    (hU : k + 1 ≤ finrank ℝ U) :
    ∃ x ∈ U, x ⬝ᵥ x = 1 ∧ x ⬝ᵥ M *ᵥ x ≤ hM.eigenvalues₀ k := by
  let T : Finset n := univ.filter fun i => k ≤ hM.rank i
  have hT : #T = Fintype.card n - k := by
    rw [← Fin.card_Ici k, ← card_map hM.rank.toEmbedding]
    congr 1; ext j; simp [T]
  obtain ⟨x, hxU, hx1, hx⟩ := hM.exists_unit_mem_eigenCoord_eq_zero T U (by
    rw [card_sdiff_of_subset (subset_univ _), hT, card_univ]; have := k.2; omega)
  refine ⟨x, hxU, hx1, ?_⟩
  rw [hM.dotProduct_mulVec_eq_sum, ← mul_one (hM.eigenvalues₀ k), ← hx1, hM.dotProduct_self_eq_sum,
    mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : i ∈ T
  · exact mul_le_mul_of_nonneg_right (hM.eigenvalues₀_antitone (mem_filter.1 hi).2) (sq_nonneg _)
  · simp [hx i hi]

omit [DecidableEq n] in
/-- The unit vectors of a subspace form a compact set. -/
theorem _root_.Matrix.isCompact_unit_submodule (U : Submodule ℝ (n → ℝ)) :
    IsCompact {x | x ∈ U ∧ x ⬝ᵥ x = 1} := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact U.isClosed_of_finiteDimensional.inter
      (isClosed_eq (by simp only [dotProduct]; fun_prop) continuous_const)
  · refine (Metric.isBounded_closedBall (x := (0 : n → ℝ)) (r := 1)).subset fun x hx => ?_
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one, ← hx.2, sq]
    exact single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg _) (mem_univ i)

omit [DecidableEq n] in
theorem _root_.Matrix.continuous_dotProduct_mulVec (M : Matrix n n ℝ) :
    Continuous fun x : n → ℝ => x ⬝ᵥ M *ᵥ x := by
  simp only [dotProduct, mulVec]; fun_prop

omit [DecidableEq n] in
/-- A subspace that contains a unit vector has one at which `xᵀMx` is least among them. -/
theorem _root_.Matrix.exists_isLeast_unit (M : Matrix n n ℝ) (U : Submodule ℝ (n → ℝ))
    (hU : ∃ x ∈ U, x ⬝ᵥ x = 1) :
    ∃ m, IsLeast ((fun x => x ⬝ᵥ M *ᵥ x) '' {x | x ∈ U ∧ x ⬝ᵥ x = 1}) m :=
  ((isCompact_unit_submodule U).image (continuous_dotProduct_mulVec M)).exists_isLeast
    (Set.Nonempty.image _ (by simpa [Set.Nonempty] using hU))

omit [DecidableEq n] in
/-- A subspace that contains a unit vector has one at which `xᵀMx` is greatest among them. -/
theorem _root_.Matrix.exists_isGreatest_unit (M : Matrix n n ℝ) (U : Submodule ℝ (n → ℝ))
    (hU : ∃ x ∈ U, x ⬝ᵥ x = 1) :
    ∃ m, IsGreatest ((fun x => x ⬝ᵥ M *ᵥ x) '' {x | x ∈ U ∧ x ⬝ᵥ x = 1}) m :=
  ((isCompact_unit_submodule U).image (continuous_dotProduct_mulVec M)).exists_isGreatest
    (Set.Nonempty.image _ (by simpa [Set.Nonempty] using hU))

/-- The span of the eigenvectors whose indices are in `T`, as the common kernel of the coordinates
outside `T`. -/
noncomputable def eigenSpan (T : Finset n) : Submodule ℝ (n → ℝ) :=
  ⨅ i ∉ T, LinearMap.ker (hM.eigenCoord i)

theorem mem_eigenSpan {T : Finset n} {x : n → ℝ} :
    x ∈ hM.eigenSpan T ↔ ∀ i ∉ T, hM.eigenCoord i x = 0 := by
  simp [eigenSpan, Submodule.mem_iInf]

/-- The linear equivalence of `n → ℝ` with the coordinates in the basis of eigenvectors. -/
noncomputable def eigenEquiv : (n → ℝ) ≃ₗ[ℝ] (n → ℝ) :=
  LinearEquiv.ofInjectiveEndo (LinearMap.pi hM.eigenCoord) <| by
    refine (injective_iff_map_eq_zero _).2 fun x hx => dotProduct_self_eq_zero.1 ?_
    rw [hM.dotProduct_self_eq_sum]
    exact sum_eq_zero fun i _ => by
      have : hM.eigenCoord i x = 0 := congrFun hx i
      simp [this]

theorem eigenEquiv_apply (x : n → ℝ) (i : n) : hM.eigenEquiv x i = hM.eigenCoord i x := rfl

theorem finrank_eigenSpan (T : Finset n) : finrank ℝ (hM.eigenSpan T) = #T := by
  let e : hM.eigenSpan T ≃ₗ[ℝ] (T → ℝ) :=
    { toFun := fun x i => hM.eigenCoord i.1 x
      map_add' := fun x y => by ext i; simp
      map_smul' := fun c x => by ext i; simp
      invFun := fun c => ⟨hM.eigenEquiv.symm fun i => if h : i ∈ T then c ⟨i, h⟩ else 0, by
        rw [mem_eigenSpan]; intro i hi
        rw [← eigenEquiv_apply, LinearEquiv.apply_symm_apply, dite_eq_right hi]⟩
      left_inv := fun x => by
        refine Subtype.ext (hM.eigenEquiv.injective ?_)
        rw [LinearEquiv.apply_symm_apply]
        ext i
        by_cases hi : i ∈ T
        · rw [dite_eq_left hi]; rfl
        · rw [dite_eq_right hi, eigenEquiv_apply, hM.mem_eigenSpan.1 x.2 i hi]
      right_inv := fun c => by
        ext i
        change hM.eigenCoord i.1 _ = _
        rw [← eigenEquiv_apply, LinearEquiv.apply_symm_apply, dite_eq_left i.2] }
  rw [e.finrank_eq, finrank_fintype_fun_eq_card, Fintype.card_coe]

/-- **The Courant–Fischer theorem**, maximin form: the eigenvalue `λₖ` of a real symmetric matrix,
the eigenvalues being `λ₀ ≥ λ₁ ≥ …`, is the greatest of the minima of `xᵀMx` over the unit vectors
of the subspaces of dimension `k + 1`. -/
theorem isGreatest_eigenvalues₀ (k : Fin (Fintype.card n)) :
    IsGreatest {m | ∃ U : Submodule ℝ (n → ℝ), finrank ℝ U = k + 1 ∧
      IsLeast ((fun x => x ⬝ᵥ M *ᵥ x) '' {x | x ∈ U ∧ x ⬝ᵥ x = 1}) m} (hM.eigenvalues₀ k) := by
  constructor
  · let T : Finset n := univ.filter fun i => hM.rank i ≤ k
    have hT : #T = k + 1 := by
      rw [← Fin.card_Iic k, ← card_map hM.rank.toEmbedding]
      congr 1; ext j; simp [T]
    refine ⟨hM.eigenSpan T, by rw [finrank_eigenSpan, hT], ?_⟩
    have hlow : ∀ x ∈ hM.eigenSpan T, x ⬝ᵥ x = 1 → hM.eigenvalues₀ k ≤ x ⬝ᵥ M *ᵥ x := by
      intro x hx hx1
      rw [hM.dotProduct_mulVec_eq_sum, ← mul_one (hM.eigenvalues₀ k), ← hx1,
        hM.dotProduct_self_eq_sum, mul_sum]
      refine sum_le_sum fun i _ => ?_
      by_cases hi : i ∈ T
      · exact mul_le_mul_of_nonneg_right (hM.eigenvalues₀_antitone (mem_filter.1 hi).2)
          (sq_nonneg _)
      · simp [hM.mem_eigenSpan.1 hx i hi]
    obtain ⟨x, hxU, hx1, hx⟩ := hM.exists_le_eigenvalues₀ k (hM.eigenSpan T)
      (by rw [finrank_eigenSpan, hT])
    refine ⟨⟨x, ⟨hxU, hx1⟩, le_antisymm hx (hlow x hxU hx1)⟩, ?_⟩
    rintro _ ⟨y, ⟨hy, hy1⟩, rfl⟩
    exact hlow y hy hy1
  · rintro m ⟨U, hU, hm⟩
    obtain ⟨x, hxU, hx1, hx⟩ := hM.exists_le_eigenvalues₀ k U hU.ge
    exact (hm.2 ⟨x, ⟨hxU, hx1⟩, rfl⟩).trans hx

/-- **The Courant–Fischer theorem**, minimax form: the eigenvalue `λₖ` of a real symmetric matrix
with `n` rows, the eigenvalues being `λ₀ ≥ λ₁ ≥ …`, is the least of the maxima of `xᵀMx` over the unit
vectors of the subspaces of dimension `n - k`. -/
theorem isLeast_eigenvalues₀ (k : Fin (Fintype.card n)) :
    IsLeast {m | ∃ U : Submodule ℝ (n → ℝ), finrank ℝ U = Fintype.card n - k ∧
      IsGreatest ((fun x => x ⬝ᵥ M *ᵥ x) '' {x | x ∈ U ∧ x ⬝ᵥ x = 1}) m} (hM.eigenvalues₀ k) := by
  constructor
  · let T : Finset n := univ.filter fun i => k ≤ hM.rank i
    have hT : #T = Fintype.card n - k := by
      rw [← Fin.card_Ici k, ← card_map hM.rank.toEmbedding]
      congr 1; ext j; simp [T]
    refine ⟨hM.eigenSpan T, by rw [finrank_eigenSpan, hT], ?_⟩
    have hup : ∀ x ∈ hM.eigenSpan T, x ⬝ᵥ x = 1 → x ⬝ᵥ M *ᵥ x ≤ hM.eigenvalues₀ k := by
      intro x hx hx1
      rw [hM.dotProduct_mulVec_eq_sum, ← mul_one (hM.eigenvalues₀ k), ← hx1,
        hM.dotProduct_self_eq_sum, mul_sum]
      refine sum_le_sum fun i _ => ?_
      by_cases hi : i ∈ T
      · exact mul_le_mul_of_nonneg_right (hM.eigenvalues₀_antitone (mem_filter.1 hi).2)
          (sq_nonneg _)
      · simp [hM.mem_eigenSpan.1 hx i hi]
    obtain ⟨x, hxU, hx1, hx⟩ := hM.exists_eigenvalues₀_le k (hM.eigenSpan T)
      (by rw [finrank_eigenSpan, hT])
    refine ⟨⟨x, ⟨hxU, hx1⟩, le_antisymm (hup x hxU hx1) hx⟩, ?_⟩
    rintro _ ⟨y, ⟨hy, hy1⟩, rfl⟩
    exact hup y hy hy1
  · rintro m ⟨U, hU, hm⟩
    obtain ⟨x, hxU, hx1, hx⟩ := hM.exists_eigenvalues₀_le k U hU.ge
    exact hx.trans (hm.2 ⟨x, ⟨hxU, hx1⟩, rfl⟩)

end Matrix.IsHermitian
