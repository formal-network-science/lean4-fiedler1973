module

public import Fiedler1973.Preliminaries

/-! # Section 3: 3.5, its lemma and the remark after it -/

@[expose] public section

open Matrix Finset SimpleGraph

namespace Fiedler1973

variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]

/-- `λ₂ (zᵀz - (zᵀe)² / n) ≤ zᵀMz` for every vector `z`, by the preceding inequality for the
projection `z - (zᵀe / n) e` of `z` on the subspace orthogonal to `e`. -/
private theorem secondSmallestEigenvalue_mul_sub_le {M : Matrix V V ℝ} (hM : M.PosSemidef)
    (hMe : M *ᵥ 1 = 0) (z : V → ℝ) :
    secondSmallestEigenvalue hM.isHermitian * (z ⬝ᵥ z - (z ⬝ᵥ 1) ^ 2 / Fintype.card V) ≤
      z ⬝ᵥ M *ᵥ z := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := by simp
  have hone : (1 : V → ℝ) ⬝ᵥ 1 = Fintype.card V := by simp
  have hez : (1 : V → ℝ) ⬝ᵥ z = z ⬝ᵥ 1 := dotProduct_comm _ _
  have hMz : (1 : V → ℝ) ⬝ᵥ M *ᵥ z = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, ← conjTranspose_eq_transpose_of_trivial,
      hM.isHermitian, hMe, zero_dotProduct]
  have h := secondSmallestEigenvalue_mul_le hM hMe (y := z - (z ⬝ᵥ 1 / Fintype.card V) • 1) (by
    rw [sub_dotProduct, smul_dotProduct, hone, smul_eq_mul, div_mul_cancel₀ _ hn, sub_self])
  simp only [mulVec_sub, mulVec_smul, hMe, smul_zero, sub_zero, sub_dotProduct, dotProduct_sub,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, hone, hez, hMz, mul_zero] at h
  refine le_trans (le_of_eq ?_) h
  field_simp
  ring

omit [Nontrivial V] in
private theorem sub_smul_mulVec (M : Matrix V V ℝ) (l : ℝ) (z : V → ℝ) :
    (M - l • (1 - (Fintype.card V : ℝ)⁻¹ • Matrix.of 1)) *ᵥ z =
      M *ᵥ z - l • (z - (z ⬝ᵥ 1 / Fintype.card V) • 1) := by
  have hJ : (Matrix.of 1 : Matrix V V ℝ) *ᵥ z = (z ⬝ᵥ 1) • 1 := by
    ext i; simp [mulVec, dotProduct]
  simp only [sub_mulVec, smul_mulVec, one_mulVec, hJ, smul_smul]
  rw [div_eq_inv_mul]

/-- **Lemma of 3.5, the matrix `M̃`** (`lemma3.5:tilde`): if `M` is positive semidefinite and
`Me = 0`, then `M̃ = M - λ₂ (I - n⁻¹ J)` is positive semidefinite, and `M̃e = 0`. A vector `y` has the
form `c₁ e + c₂ x` with `x ∈ W`, and `yᵀM̃y = c₂² (xᵀMx - λ₂) ≥ 0`. -/
theorem posSemidef_tilde {M : Matrix V V ℝ} (hM : M.PosSemidef) (hMe : M *ᵥ 1 = 0) :
    (M - secondSmallestEigenvalue hM.isHermitian •
        (1 - (Fintype.card V : ℝ)⁻¹ • Matrix.of 1)).PosSemidef ∧
      (M - secondSmallestEigenvalue hM.isHermitian •
        (1 - (Fintype.card V : ℝ)⁻¹ • Matrix.of 1)) *ᵥ 1 = 0 := by
  refine ⟨?_, ?_⟩
  · refine .of_dotProduct_mulVec_nonneg ?_ fun z => ?_
    · refine hM.isHermitian.sub ?_
      ext i j
      simp [Matrix.one_apply, eq_comm]
    · rw [star_trivial, sub_smul_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_sub,
        dotProduct_smul, sub_nonneg]
      refine le_trans (le_of_eq ?_) (secondSmallestEigenvalue_mul_sub_le hM hMe z)
      simp only [smul_eq_mul]
      ring
  have hJ : (Matrix.of 1 : Matrix V V ℝ) *ᵥ 1 = (Fintype.card V : ℝ) • 1 := by
    ext i; simp [mulVec, dotProduct]
  have hn : (Fintype.card V : ℝ) ≠ 0 := by simp
  rw [sub_mulVec, hMe, smul_mulVec, sub_mulVec, one_mulVec, smul_mulVec, hJ, smul_smul,
    inv_mul_cancel₀ hn, one_smul, sub_self, smul_zero, sub_zero]

/-- The diagonal entries of `M̃` are `mᵢᵢ - ((n - 1) / n) λ₂`. -/
private theorem tilde_apply_self (M : Matrix V V ℝ) (l : ℝ) (i : V) :
    (M - l • (1 - (Fintype.card V : ℝ)⁻¹ • Matrix.of 1) : Matrix V V ℝ) i i =
      M i i - (Fintype.card V - 1) / Fintype.card V * l := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := by simp
  simp only [Matrix.sub_apply, Matrix.smul_apply, one_apply_eq, Matrix.of_apply, Pi.one_apply,
    smul_eq_mul, mul_one]
  field_simp

/-- **Lemma of 3.5, inequality (2)** (`lemma3.5`): if `M` is positive semidefinite and `Me = 0`, its
second smallest eigenvalue satisfies `λ₂ ≤ (n / (n - 1)) min mᵢᵢ`. -/
theorem lemma3_5 {M : Matrix V V ℝ} (hM : M.PosSemidef) (hMe : M *ᵥ 1 = 0) :
    secondSmallestEigenvalue hM.isHermitian ≤
      Fintype.card V / (Fintype.card V - 1) * ⨅ i, M i i := by
  have hn : (1 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.one_lt_card
  obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := fun i => M i i)
  -- the least diagonal entry of `M̃` is nonnegative
  have h := (posSemidef_tilde hM hMe).1.diag_nonneg (i := i)
  rw [tilde_apply_self, sub_nonneg] at h
  rw [← hi, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)] at h
  linarith

omit [DecidableEq V] in
/-- **3.5** (`3.5`): `a(G) ≤ (n / (n - 1)) min vᵢ ≤ 2 |E| / (n - 1)`, where `vᵢ` are the
valencies. -/
theorem theorem3_5 (G : SimpleGraph V) [DecidableRel G.Adj] :
    algebraicConnectivity G ≤ Fintype.card V / (Fintype.card V - 1) * G.minDegree ∧
      (Fintype.card V / (Fintype.card V - 1) * G.minDegree : ℝ) ≤
        2 * #G.edgeFinset / (Fintype.card V - 1) := by
  classical
  have hn : (1 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.one_lt_card
  constructor
  · rw [algebraicConnectivity_eq]
    refine (lemma3_5 (lapMatrix_properties G).2.2.2 (G.lapMatrix_mulVec_one_eq_zero ℝ)).trans ?_
    obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (by linarith) (by linarith))
    rw [hv, ← (lapMatrix_entries G).2 v]
    exact ciInf_le (Set.finite_range _).bddBelow v
  · rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    have h := card_nsmul_le_sum univ (fun v => G.degree v) G.minDegree fun v _ =>
      G.minDegree_le_degree v
    rw [G.sum_degrees_eq_twice_card_edges, card_univ, smul_eq_mul] at h
    exact_mod_cast h

omit [Nontrivial V] in
/-- **Remark after 3.5, the vectors `uᵢ`** (`remark3.5:gram`): if `M` is positive semidefinite and
`Me = 0`, then `M` is the Gram matrix of a system of vectors `u₁, …, uₙ` with sum `0`. -/
theorem exists_gram {M : Matrix V V ℝ} (hM : M.PosSemidef) (hMe : M *ᵥ 1 = 0) :
    ∃ u : V → EuclideanSpace ℝ V, (∀ i k, M i k = inner ℝ (u i) (u k)) ∧ ∑ i, u i = 0 := by
  have h := hM.isHermitian
  refine ⟨fun i => WithLp.toLp 2 fun j => √(h.eigenvalues j) * h.eigenCoord j (Pi.single i 1),
    fun i k => ?_, ?_⟩
  · have h1 : M i k = Pi.single i 1 ⬝ᵥ M *ᵥ Pi.single k 1 := by simp
    rw [h1, h.dotProduct_eq_sum, PiLp.inner_apply]
    refine sum_congr rfl fun j _ => ?_
    rw [h.eigenCoord_mulVec, real_inner_eq_re_inner, RCLike.inner_apply]
    simp only [conj_trivial, RCLike.re_to_real]
    nth_rw 1 [← Real.mul_self_sqrt (hM.eigenvalues_nonneg j)]
    ring
  · ext j
    have h1 : ∑ i, h.eigenCoord j (Pi.single i 1) = h.eigenCoord j 1 := by
      rw [← map_sum]
      congr 1
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    have h2 := h.eigenCoord_mulVec j 1
    rw [hMe, map_zero, eq_comm, mul_eq_zero] at h2
    simp only [WithLp.ofLp_sum, Finset.sum_apply, ← mul_sum, h1]
    rcases h2 with h2 | h2 <;> simp [h2]

omit [DecidableEq V] [Nontrivial V] in
/-- **Remark after 3.5, the polygonal inequality (4)** (`remark3.5:4`): if `M` is positive
semidefinite and `Me = 0`, then `2 max mᵢᵢ^(1/2) ≤ ∑ mᵢᵢ^(1/2)`. -/
theorem remark3_5 [Nonempty V] {M : Matrix V V ℝ} (hM : M.PosSemidef) (hMe : M *ᵥ 1 = 0) :
    2 * ⨆ i, √(M i i) ≤ ∑ i, √(M i i) := by
  classical
  obtain ⟨u, hu, hsum⟩ := exists_gram hM hMe
  have hnorm (i : V) : √(M i i) = ‖u i‖ := by
    rw [hu, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  simp only [hnorm]
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => ‖u i‖)
  -- `|uᵢ| ≤ ∑ |uₖ|` over `k ≠ i`
  have h : ‖u i‖ ≤ ∑ k ∈ univ.erase i, ‖u k‖ := by
    rw [← add_sum_erase _ _ (mem_univ i), add_eq_zero_iff_eq_neg] at hsum
    rw [hsum, norm_neg]
    exact norm_sum_le _ _
  rw [← hi, ← add_sum_erase _ _ (mem_univ i), two_mul]
  exact add_le_add_right h _

/-- **Remark after 3.5, for `M̃`** (`remark3.5:tilde`):
`2 max (mᵢᵢ - ((n - 1) / n) λ₂)^(1/2) ≤ ∑ (mᵢᵢ - ((n - 1) / n) λ₂)^(1/2)`. -/
theorem remark3_5_tilde {M : Matrix V V ℝ} (hM : M.PosSemidef) (hMe : M *ᵥ 1 = 0) :
    2 * ⨆ i, √(M i i - (Fintype.card V - 1) / Fintype.card V *
        secondSmallestEigenvalue hM.isHermitian) ≤
      ∑ i, √(M i i - (Fintype.card V - 1) / Fintype.card V *
        secondSmallestEigenvalue hM.isHermitian) := by
  obtain ⟨h1, h2⟩ := posSemidef_tilde hM hMe
  simpa only [tilde_apply_self] using remark3_5 h1 h2

omit [DecidableEq V] in
/-- **Remark after 3.5, in terms of the graph** (`remark3.5:graph`):
`2 max (n vᵢ - (n - 1) a(G))^(1/2) ≤ ∑ (n vᵢ - (n - 1) a(G))^(1/2)`. -/
theorem remark3_5_graph (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * ⨆ i, √(Fintype.card V * G.degree i - (Fintype.card V - 1) * algebraicConnectivity G) ≤
      ∑ i, √(Fintype.card V * G.degree i - (Fintype.card V - 1) * algebraicConnectivity G) := by
  classical
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have h := remark3_5_tilde (lapMatrix_properties G).2.2.2 (G.lapMatrix_mulVec_one_eq_zero ℝ)
  rw [← algebraicConnectivity_eq] at h
  have hs (i : V) : √(Fintype.card V * G.degree i - (Fintype.card V - 1) * algebraicConnectivity G) =
      √(Fintype.card V) * √(G.lapMatrix ℝ i i - (Fintype.card V - 1) / Fintype.card V *
        algebraicConnectivity G) := by
    rw [← Real.sqrt_mul hn.le, (lapMatrix_entries G).2]
    congr 1
    field_simp
  simp only [hs]
  rw [← Real.mul_iSup_of_nonneg (Real.sqrt_nonneg _), ← mul_sum, mul_left_comm]
  exact mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)

end Fiedler1973
