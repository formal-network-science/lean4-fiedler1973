module

public import Fiedler1973.Basic.Analysis.Matrix.EigenvaluesOneSub
public import Fiedler1973.Preliminaries
public import Fiedler1973.Connectivity.Edge
public import Fiedler1973.External.Fiedler1972.Bounds

/-! # Section 4: 4.3, the lower bounds by the edge connectivity

As printed, the last assertion of 4.3 fails for `K₂` (`theorem4_3_better_fails`): there
`2 e(G) = 2 > 1 = q(G)`, and both bounds are `2`, because `cos (π / 2) = 0`. -/

@[expose] public section

open Matrix Finset Module Real SimpleGraph

namespace Fiedler1973

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A graph with an edge has a vertex of positive valency. -/
private theorem maxDegree_pos_of_ne_bot {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G ≠ ⊥) : 0 < G.maxDegree := by
  obtain ⟨u, w, huw⟩ := ne_bot_iff_exists_adj.1 hG
  exact ((G.degree_pos_iff_exists_adj u).2 ⟨w, huw⟩).trans_le (G.degree_le_maxDegree u)

/-- The largest eigenvalue of a symmetric stochastic matrix `S` is `1`: `xᵀSx ≤ xᵀx` for every vector
`x`, with equality for `e`. -/
private theorem largest_eigenvalue_eq_one [DecidableEq V] [Nonempty V] {S : Matrix V V ℝ}
    (hS : S.IsHermitian) (h0 : ∀ i j, 0 ≤ S i j) (h1 : ∀ i, ∑ j, S i j = 1) :
    hS.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = 1 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨x, -, hx1, hx⟩ := hS.exists_eigenvalues₀_le ⟨0, Fintype.card_pos⟩ ⊤ (by simp)
    have h2 : 0 ≤ ∑ i, ∑ k, S i k * (x i - x k) ^ 2 :=
      sum_nonneg fun i _ => sum_nonneg fun k _ => mul_nonneg (h0 i k) (sq_nonneg _)
    rw [External.Fiedler1972.sum_mul_sub_sq hS h1, hx1] at h2
    linarith
  · have hne : (1 : V → ℝ) ≠ 0 := one_ne_zero
    obtain ⟨x, hx, hx1, hx2⟩ := hS.exists_le_eigenvalues₀ ⟨0, Fintype.card_pos⟩
      (Submodule.span ℝ {(1 : V → ℝ)}) (by rw [finrank_span_singleton hne])
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    have h2 : S *ᵥ (c • 1) = c • 1 := by
      ext i
      simp [mulVec, dotProduct, ← sum_mul, h1]
    rwa [h2, hx1] at hx2

/-- **Proof of 4.3** (`4.3:matrix`): the matrix `S = I - q⁻¹(G) A(G)` is symmetric and stochastic,
its largest eigenvalue is `σ₁ = 1`, the second largest is `σ₂ = 1 - a(G) / q(G)`, and its measure of
irreducibility is `μ = e(G) / q(G)`. The matrix is defined when `G` has an edge, so that
`q(G) > 0`. -/
theorem stochastic_matrix [DecidableEq V] [Nontrivial V] (hG : G ≠ ⊥) :
    ∃ hS : (1 - (G.maxDegree : ℝ)⁻¹ • G.lapMatrix ℝ).IsHermitian,
      (∀ i j, 0 ≤ (1 - (G.maxDegree : ℝ)⁻¹ • G.lapMatrix ℝ) i j) ∧
      (∀ i, ∑ j, (1 - (G.maxDegree : ℝ)⁻¹ • G.lapMatrix ℝ) i j = 1) ∧
      hS.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = 1 ∧
      hS.eigenvalues₀ ⟨1, Fintype.one_lt_card⟩ = 1 - algebraicConnectivity G / G.maxDegree ∧
      External.Fiedler1972.measureOfIrreducibility (1 - (G.maxDegree : ℝ)⁻¹ • G.lapMatrix ℝ) =
        edgeConnectivity G / G.maxDegree := by
  have hq : (0 : ℝ) < G.maxDegree := by exact_mod_cast maxDegree_pos_of_ne_bot hG
  have hL := G.isHermitian_lapMatrix ℝ
  have hS : (1 - (G.maxDegree : ℝ)⁻¹ • G.lapMatrix ℝ).IsHermitian := by
    ext i j
    have h1 : G.lapMatrix ℝ j i = G.lapMatrix ℝ i j := (G.isSymm_lapMatrix ℝ).apply i j
    simp [h1, Matrix.one_apply, eq_comm]
  have hoff (i j : V) (h : i ≠ j) : (1 - (G.maxDegree : ℝ)⁻¹ • G.lapMatrix ℝ) i j =
      (G.maxDegree : ℝ)⁻¹ * if G.Adj i j then 1 else 0 := by
    rw [Matrix.sub_apply, Matrix.smul_apply, (lapMatrix_entries G).1 i j h, one_apply_ne h]
    split_ifs <;> simp
  have hnonneg (i j : V) : 0 ≤ (1 - (G.maxDegree : ℝ)⁻¹ • G.lapMatrix ℝ) i j := by
    rcases eq_or_ne i j with rfl | h
    · rw [Matrix.sub_apply, Matrix.smul_apply, (lapMatrix_entries G).2, one_apply_eq, smul_eq_mul,
        sub_nonneg, inv_mul_le_iff₀ hq, mul_one]
      exact_mod_cast G.degree_le_maxDegree i
    · rw [hoff i j h]
      positivity
  have hrow (i : V) : ∑ j, (1 - (G.maxDegree : ℝ)⁻¹ • G.lapMatrix ℝ) i j = 1 := by
    have h1 := (lapMatrix_properties G).2.2.1 i
    simp [Matrix.sub_apply, Matrix.smul_apply, sum_sub_distrib, ← mul_sum, h1, Matrix.one_apply]
  refine ⟨hS, hnonneg, hrow, ?_, ?_, ?_⟩
  · exact largest_eigenvalue_eq_one hS hnonneg hrow
  · rw [hL.eigenvalues₀_one_sub_smul (inv_nonneg.2 hq.le) hS, algebraicConnectivity_eq,
      secondSmallestEigenvalue, div_eq_inv_mul]
    have h1 : (⟨1, Fintype.one_lt_card⟩ : Fin (Fintype.card V)).rev =
        ⟨Fintype.card V - 2, Nat.sub_lt Fintype.card_pos two_pos⟩ := by
      ext; simp [Fin.val_rev]
    rw [h1]
  · rw [edgeConnectivity_eq_iInf, div_eq_inv_mul, Real.mul_iInf_of_nonneg (inv_nonneg.2 hq.le),
      External.Fiedler1972.measureOfIrreducibility]
    refine iInf_congr fun M => ?_
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [mul_sum]
    refine sum_congr rfl fun k hk => hoff i k ?_
    rintro rfl
    exact mem_compl.1 hk hi

private theorem maxDegree_bot {V : Type*} [Fintype V] [DecidableRel (⊥ : SimpleGraph V).Adj] :
    (⊥ : SimpleGraph V).maxDegree = 0 := by
  refine Nat.le_zero.1 (maxDegree_le_of_forall_degree_le _ _ fun v => ?_)
  by_contra h
  obtain ⟨w, hw⟩ := (degree_pos_iff_exists_adj _ v).1 (not_le.1 h)
  exact hw

/-- `e(G) = 0` for a graph `G` with no edges. -/
private theorem edgeConnectivity_bot {V : Type*} [Nontrivial V] :
    edgeConnectivity (⊥ : SimpleGraph V) = 0 := by
  have h := edgeConnectivity_le_card (G := (⊥ : SimpleGraph V)) (F := ∅) (by simp) (by
    simpa using not_preconnected_bot)
  simpa using h

omit [DecidableRel G.Adj] in
/-- **4.3, the first bound** (`4.3:1`): `a(G) ≥ 2 e(G) (1 - cos (π / n))`. -/
theorem theorem4_3_first [Nontrivial V] :
    2 * edgeConnectivity G * (1 - cos (π / Fintype.card V)) ≤ algebraicConnectivity G := by
  classical
  rcases eq_or_ne G ⊥ with rfl | hG
  · rw [edgeConnectivity_bot]
    simpa using algebraicConnectivity_nonneg (⊥ : SimpleGraph V)
  · have hq : (0 : ℝ) < G.maxDegree := by exact_mod_cast maxDegree_pos_of_ne_bot hG
    obtain ⟨hS, h0, h1, -, h2, hμ⟩ := stochastic_matrix G hG
    have h := External.Fiedler1972.two_mul_one_sub_cos_mul_le hS h0 h1
    rw [h2, hμ, sub_sub_cancel, mul_div_assoc', div_le_div_iff_of_pos_right hq] at h
    linarith

/-- **4.3, the second bound** (`4.3:2`): `a(G) ≥ C₁ e(G) - C₂ q(G)`, where `q(G)` is the maximum
valency. -/
theorem theorem4_3_second [Nontrivial V] :
    C₁ (Fintype.card V) * edgeConnectivity G - C₂ (Fintype.card V) * G.maxDegree ≤
      algebraicConnectivity G := by
  classical
  rcases eq_or_ne G ⊥ with rfl | hG
  · rw [edgeConnectivity_bot, maxDegree_bot]
    simpa using algebraicConnectivity_nonneg (⊥ : SimpleGraph V)
  · have hq : (0 : ℝ) < G.maxDegree := by exact_mod_cast maxDegree_pos_of_ne_bot hG
    obtain ⟨hS, h0, h1, -, h2, hμ⟩ := stochastic_matrix G hG
    have h := External.Fiedler1972.one_sub_two_mul_le hS h0 h1
    have hcos : cos (2 * π / Fintype.card V) = 2 * cos (π / Fintype.card V) ^ 2 - 1 := by
      rw [mul_div_assoc, cos_two_mul]
    rw [h2, hμ, sub_sub_cancel, le_div_iff₀ hq, hcos] at h
    rw [C₁, C₂, hcos]
    refine le_trans (le_of_eq ?_) h
    field_simp
    ring

/-- **4.3, the comparison of the bounds** (`4.3:better`): the second bound is better than the first if
and only if `2 e(G) > q(G)`. The graph `K₂` is excluded. -/
theorem theorem4_3_better [Nontrivial V] (h : ¬ (Fintype.card V = 2 ∧ G = ⊤)) :
    2 * edgeConnectivity G * (1 - cos (π / Fintype.card V)) <
        C₁ (Fintype.card V) * edgeConnectivity G - C₂ (Fintype.card V) * G.maxDegree ↔
      G.maxDegree < 2 * edgeConnectivity G := by
  classical
  have h2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
  rcases eq_or_lt_of_le h2 with hn | hn
  · -- a graph on two vertices that is not `K₂` has no edges
    have hG : G = ⊥ := by
      by_contra hG
      obtain ⟨u, w, huw⟩ := ne_bot_iff_exists_adj.1 hG
      obtain ⟨a, b, hab, hadj⟩ := ne_top_iff_exists_not_adj.1 fun h' => h ⟨hn.symm, h'⟩
      have hu : ({u, w} : Finset V) = univ :=
        eq_univ_of_card _ ((card_pair huw.ne).trans hn)
      have ha : a ∈ ({u, w} : Finset V) := hu ▸ mem_univ a
      have hb : b ∈ ({u, w} : Finset V) := hu ▸ mem_univ b
      rw [mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact hab rfl
      · exact hadj huw
      · exact hadj huw.symm
      · exact hab rfl
    subst hG
    rw [edgeConnectivity_bot, maxDegree_bot]
    simp
  · -- the difference of the bounds is `2 (1 - cos (π / n)) cos (π / n) (2 e(G) - q(G))`
    have hn' : (2 : ℝ) < Fintype.card V := by exact_mod_cast hn
    have ht0 : 0 < π / Fintype.card V := by positivity
    have ht : π / Fintype.card V < π / 2 := div_lt_div_of_pos_left pi_pos two_pos hn'
    have hc0 : 0 < cos (π / Fintype.card V) := cos_pos_of_mem_Ioo ⟨by linarith, ht⟩
    have hc1 : cos (π / Fintype.card V) < 1 := by
      rw [← cos_zero]
      exact cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [pi_pos]) ht0
    have hcos : cos (2 * π / Fintype.card V) = 2 * cos (π / Fintype.card V) ^ 2 - 1 := by
      rw [mul_div_assoc, cos_two_mul]
    have hd : C₁ (Fintype.card V) * edgeConnectivity G - C₂ (Fintype.card V) * G.maxDegree -
        2 * edgeConnectivity G * (1 - cos (π / Fintype.card V)) =
        2 * (1 - cos (π / Fintype.card V)) * cos (π / Fintype.card V) *
          (2 * edgeConnectivity G - G.maxDegree) := by
      rw [C₁, C₂, hcos]
      ring
    have hpos : 0 < 2 * (1 - cos (π / Fintype.card V)) * cos (π / Fintype.card V) :=
      mul_pos (mul_pos two_pos (by linarith)) hc0
    rw [← sub_pos, hd, mul_pos_iff_of_pos_left hpos, sub_pos]
    exact_mod_cast Iff.rfl

/-- **4.3, the comparison of the bounds for `K₂`** (`4.3:better-fails`): `2 e(K₂) > q(K₂)`, and the
second bound is not better than the first. -/
theorem theorem4_3_better_fails :
    (⊤ : SimpleGraph (Fin 2)).maxDegree < 2 * edgeConnectivity (⊤ : SimpleGraph (Fin 2)) ∧
      ¬ 2 * edgeConnectivity (⊤ : SimpleGraph (Fin 2)) * (1 - cos (π / (2 : ℕ))) <
        C₁ 2 * edgeConnectivity (⊤ : SimpleGraph (Fin 2)) -
          C₂ 2 * (⊤ : SimpleGraph (Fin 2)).maxDegree := by
  have hq : (⊤ : SimpleGraph (Fin 2)).maxDegree = 1 := by simp
  have h1 : 1 ≤ edgeConnectivity (⊤ : SimpleGraph (Fin 2)) :=
    (one_le_vertexConnectivity connected_top).trans (theorem4_2 _)
  have h2 : edgeConnectivity (⊤ : SimpleGraph (Fin 2)) ≤ 1 :=
    (edgeConnectivity_le_minDegree _).trans ((minDegree_le_maxDegree _).trans hq.le)
  have he : edgeConnectivity (⊤ : SimpleGraph (Fin 2)) = 1 := le_antisymm h2 h1
  rw [he, hq, C₁, C₂]
  norm_num

end Fiedler1973
