module

public import Fiedler1973.Introduction
public import Fiedler1973.Connectivity.Edge
public import Fiedler1973.External.Fiedler1972.Bounds

/-! # Section 4: 4.3, the lower bounds by the edge connectivity

As printed, the last assertion of 4.3 fails for `K₂` (`theorem4_3_better_fails`): there
`2 e(G) = 2 > 1 = q(G)`, and both bounds are `2`, because `cos (π / 2) = 0`. -/

@[expose] public section

open Matrix Finset Real

namespace Fiedler1973

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Proof of 4.3** (`4.3:matrix`): the matrix `S = I - q⁻¹(G) A(G)` is symmetric and stochastic,
its second largest eigenvalue is `σ₂ = 1 - a(G) / q(G)`, and its measure of irreducibility is
`μ = e(G) / q(G)`. The matrix is defined when `G` has an edge, so that `q(G) > 0`. -/
theorem stochastic_matrix [DecidableEq V] [Nontrivial V] (hG : G ≠ ⊥) :
    ∃ hS : (1 - (G.maxDegree : ℝ)⁻¹ • G.lapMatrix ℝ).IsHermitian,
      (∀ i j, 0 ≤ (1 - (G.maxDegree : ℝ)⁻¹ • G.lapMatrix ℝ) i j) ∧
      (∀ i, ∑ j, (1 - (G.maxDegree : ℝ)⁻¹ • G.lapMatrix ℝ) i j = 1) ∧
      hS.eigenvalues₀ ⟨1, Fintype.one_lt_card⟩ = 1 - algebraicConnectivity G / G.maxDegree ∧
      External.Fiedler1972.measureOfIrreducibility (1 - (G.maxDegree : ℝ)⁻¹ • G.lapMatrix ℝ) =
        edgeConnectivity G / G.maxDegree := by
  sorry

/-- **4.3, the first bound** (`4.3:1`): `a(G) ≥ 2 e(G) (1 - cos (π / n))`. -/
theorem theorem4_3_first [Nontrivial V] :
    2 * edgeConnectivity G * (1 - cos (π / Fintype.card V)) ≤ algebraicConnectivity G := by
  sorry

/-- **4.3, the second bound** (`4.3:2`): `a(G) ≥ C₁ e(G) - C₂ q(G)`, where `q(G)` is the maximum
valency. -/
theorem theorem4_3_second [Nontrivial V] :
    C₁ (Fintype.card V) * edgeConnectivity G - C₂ (Fintype.card V) * G.maxDegree ≤
      algebraicConnectivity G := by
  sorry

/-- **4.3, the comparison of the bounds** (`4.3:better`): for `n ≥ 3`, the second bound is better than
the first if and only if `2 e(G) > q(G)`. -/
theorem theorem4_3_better (hn : 3 ≤ Fintype.card V) :
    2 * edgeConnectivity G * (1 - cos (π / Fintype.card V)) <
        C₁ (Fintype.card V) * edgeConnectivity G - C₂ (Fintype.card V) * G.maxDegree ↔
      G.maxDegree < 2 * edgeConnectivity G := by
  sorry

/-- **4.3, the comparison of the bounds for `K₂`** (`4.3:better-fails`): `2 e(K₂) > q(K₂)`, and the
second bound is not better than the first. -/
theorem theorem4_3_better_fails :
    (⊤ : SimpleGraph (Fin 2)).maxDegree < 2 * edgeConnectivity (⊤ : SimpleGraph (Fin 2)) ∧
      ¬ 2 * edgeConnectivity (⊤ : SimpleGraph (Fin 2)) * (1 - cos (π / (2 : ℕ))) <
        C₁ 2 * edgeConnectivity (⊤ : SimpleGraph (Fin 2)) -
          C₂ 2 * (⊤ : SimpleGraph (Fin 2)).maxDegree := by
  sorry

end Fiedler1973
