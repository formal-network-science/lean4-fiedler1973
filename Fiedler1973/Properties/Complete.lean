module

public import Fiedler1973.Preliminaries

/-! # Section 3: 3.6, the complete graph -/

@[expose] public section

open Matrix Finset SimpleGraph

namespace Fiedler1973

/-- **Proof of 3.7** (`3.7:J`): `xᵀ(nI - J)x = n` for `x ∈ W`. The matrix `nI - J` is `A(Kₙ)`. -/
theorem dotProduct_sub_mulVec {V : Type*} [Fintype V] [DecidableEq V] {x : V → ℝ} (hx : x ∈ W V) :
    x ⬝ᵥ ((Fintype.card V : ℝ) • (1 : Matrix V V ℝ) - Matrix.of 1) *ᵥ x = Fintype.card V := by
  have hJ : (Matrix.of 1 : Matrix V V ℝ) *ᵥ x = (x ⬝ᵥ 1) • 1 := by
    ext i; simp [mulVec, dotProduct]
  rw [sub_mulVec, smul_mulVec, one_mulVec, hJ, hx.2, zero_smul, sub_zero, dotProduct_smul, hx.1,
    smul_eq_mul, mul_one]

/-- **3.6** (`3.6`): `a(Kₙ) = n` for the complete graph `Kₙ` with `n` vertices. -/
theorem theorem3_6 {V : Type*} [Finite V] :
    algebraicConnectivity (⊤ : SimpleGraph V) = Nat.card V := by
  classical
  have := Fintype.ofFinite V
  by_cases hV : Nontrivial V
  · obtain ⟨⟨x, hx, h⟩, -⟩ := algebraicConnectivity_isLeast (⊤ : SimpleGraph V)
    simp only at h
    rw [← h, lapMatrix_top, Nat.card_eq_fintype_card, ← dotProduct_sub_mulVec hx,
      Nat.cast_smul_eq_nsmul, nsmul_one]
  · rw [algebraicConnectivity, dite_eq_right hV]

end Fiedler1973
