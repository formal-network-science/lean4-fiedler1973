module

public import Fiedler1973.Introduction
public import Fiedler1973.Properties.Valency

/-! # Section 3: 3.6 and 3.7, the complete graph and the number `b(G)` -/

@[expose] public section

open Matrix Finset

namespace Fiedler1973

variable {V : Type*}

/-- **3.6** (`3.6`): `a(Kₙ) = n` for the complete graph `Kₙ` with `n` vertices. -/
theorem theorem3_6 [Finite V] : algebraicConnectivity (⊤ : SimpleGraph V) = Nat.card V := by
  sorry

/-- **Proof of 3.7** (`3.7:sum`): `A(G) + A(Ḡ) = nI - J`. -/
theorem lapMatrix_add_lapMatrix_compl [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.lapMatrix ℝ + Gᶜ.lapMatrix ℝ = (Fintype.card V : ℝ) • 1 - Matrix.of 1 := by
  sorry

/-- **3.7, 1°** (`3.7.1`): `b(G)` is the maximum eigenvalue of `A(G)`. -/
theorem theorem3_7_1 [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    IsGreatest (spectrum ℝ (G.lapMatrix ℝ)) (complementaryConnectivity G) := by
  sorry

/-- **3.7, 1°, equation (5)** (`3.7:5`): `b(G) = max xᵀA(G)x` over `x ∈ W`. -/
theorem equation5 [Fintype V] [DecidableEq V] [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    IsGreatest ((fun x => x ⬝ᵥ G.lapMatrix ℝ *ᵥ x) '' W V) (complementaryConnectivity G) := by
  sorry

/-- **3.7, 1°, inequality (6)** (`3.7:6`): `a(G) ≤ b(G)`, with equality if and only if `G` is a
complete graph or a void graph. -/
theorem inequality6 [Finite V] [Nontrivial V] (G : SimpleGraph V) :
    algebraicConnectivity G ≤ complementaryConnectivity G ∧
      (algebraicConnectivity G = complementaryConnectivity G ↔ G = ⊤ ∨ G = ⊥) := by
  sorry

/-- **3.7, 2°** (`3.7.2`): `b(G) = max b(Gᵢ)`, where `G₁, …, Gᵣ` are all components of `G`. -/
theorem theorem3_7_2 [Finite V] [Nonempty V] (G : SimpleGraph V) :
    IsGreatest (Set.range fun C : G.ConnectedComponent =>
      complementaryConnectivity C.toSimpleGraph) (complementaryConnectivity G) := by
  sorry

/-- **3.7, 3°** (`3.7.3`): `b(G₁) ≤ b(G₂)` if `G₁ ⊆ G₂`, that is, `V₁ ⊆ V₂` and `E₁ ⊆ E₂`. -/
theorem theorem3_7_3 [Finite V] (G₂ : SimpleGraph V) (G₁ : G₂.Subgraph) :
    complementaryConnectivity G₁.coe ≤ complementaryConnectivity G₂ := by
  sorry

/-- **3.7, 4°** (`3.7.4`): `b(G₁ ∪ G₂) ≤ b(G₁) + b(G₂) - a(G₁ ∩ G₂)`, for graphs with the same set of
vertices. -/
theorem theorem3_7_4 [Finite V] [Nontrivial V] (G₁ G₂ : SimpleGraph V) :
    complementaryConnectivity (G₁ ⊔ G₂) ≤
      complementaryConnectivity G₁ + complementaryConnectivity G₂ -
        algebraicConnectivity (G₁ ⊓ G₂) := by
  sorry

/-- **3.7, 5°** (`3.7.5`): `(n / (n - 1)) max vᵢ(G) ≤ b(G) ≤ 2 max vᵢ(G)`. -/
theorem theorem3_7_5 [Fintype V] [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fintype.card V / (Fintype.card V - 1) * G.maxDegree ≤ complementaryConnectivity G ∧
      complementaryConnectivity G ≤ 2 * G.maxDegree := by
  sorry

end Fiedler1973
