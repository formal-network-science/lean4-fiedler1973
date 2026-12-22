module

public import Fiedler1973.Preliminaries

/-! # Section 3: 3.5, its lemma and the remark after it -/

@[expose] public section

open Matrix Finset

namespace Fiedler1973

variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]

/-- **Lemma of 3.5, the matrix `M̃`** (`lemma3.5:tilde`): if `M` is positive semidefinite and
`Me = 0`, then `M̃ = M - λ₂ (I - n⁻¹ J)` is positive semidefinite, and `M̃e = 0`. -/
theorem posSemidef_tilde {M : Matrix V V ℝ} (hM : M.PosSemidef) (hMe : M *ᵥ 1 = 0) :
    (M - secondSmallestEigenvalue hM.isHermitian •
        (1 - (Fintype.card V : ℝ)⁻¹ • Matrix.of 1)).PosSemidef ∧
      (M - secondSmallestEigenvalue hM.isHermitian •
        (1 - (Fintype.card V : ℝ)⁻¹ • Matrix.of 1)) *ᵥ 1 = 0 := by
  sorry

/-- **Lemma of 3.5, inequality (2)** (`lemma3.5`): if `M` is positive semidefinite and `Me = 0`, its
second smallest eigenvalue satisfies `λ₂ ≤ (n / (n - 1)) min mᵢᵢ`. -/
theorem lemma3_5 {M : Matrix V V ℝ} (hM : M.PosSemidef) (hMe : M *ᵥ 1 = 0) :
    secondSmallestEigenvalue hM.isHermitian ≤
      Fintype.card V / (Fintype.card V - 1) * ⨅ i, M i i := by
  sorry

omit [DecidableEq V] in
/-- **3.5** (`3.5`): `a(G) ≤ (n / (n - 1)) min vᵢ ≤ 2 |E| / (n - 1)`, where `vᵢ` are the
valencies. -/
theorem theorem3_5 (G : SimpleGraph V) [DecidableRel G.Adj] :
    algebraicConnectivity G ≤ Fintype.card V / (Fintype.card V - 1) * G.minDegree ∧
      (Fintype.card V / (Fintype.card V - 1) * G.minDegree : ℝ) ≤
        2 * #G.edgeFinset / (Fintype.card V - 1) := by
  sorry

omit [DecidableEq V] [Nontrivial V] in
/-- **Remark after 3.5, the polygonal inequality (4)** (`remark3.5:4`): if `M` is positive
semidefinite and `Me = 0`, then `2 max mᵢᵢ^(1/2) ≤ ∑ mᵢᵢ^(1/2)`. -/
theorem remark3_5 [Nonempty V] {M : Matrix V V ℝ} (hM : M.PosSemidef) (hMe : M *ᵥ 1 = 0) :
    2 * ⨆ i, √(M i i) ≤ ∑ i, √(M i i) := by
  sorry

/-- **Remark after 3.5, for `M̃`** (`remark3.5:tilde`):
`2 max (mᵢᵢ - ((n - 1) / n) λ₂)^(1/2) ≤ ∑ (mᵢᵢ - ((n - 1) / n) λ₂)^(1/2)`. -/
theorem remark3_5_tilde {M : Matrix V V ℝ} (hM : M.PosSemidef) (hMe : M *ᵥ 1 = 0) :
    2 * ⨆ i, √(M i i - (Fintype.card V - 1) / Fintype.card V *
        secondSmallestEigenvalue hM.isHermitian) ≤
      ∑ i, √(M i i - (Fintype.card V - 1) / Fintype.card V *
        secondSmallestEigenvalue hM.isHermitian) := by
  sorry

omit [DecidableEq V] in
/-- **Remark after 3.5, in terms of the graph** (`remark3.5:graph`):
`2 max (n vᵢ - (n - 1) a(G))^(1/2) ≤ ∑ (n vᵢ - (n - 1) a(G))^(1/2)`. -/
theorem remark3_5_graph (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * ⨆ i, √(Fintype.card V * G.degree i - (Fintype.card V - 1) * algebraicConnectivity G) ≤
      ∑ i, √(Fintype.card V * G.degree i - (Fintype.card V - 1) * algebraicConnectivity G) := by
  sorry

end Fiedler1973
