module

public import Fiedler1973.Preliminaries
public import Fiedler1973.External.MacDuffee1933.KroneckerSum

/-! # Section 3: 3.4, the product of two graphs -/

@[expose] public section

open Matrix Finset Kronecker

namespace Fiedler1973

variable {V₁ V₂ : Type*}

/-- **Proof of 3.4** (`3.4:matrix`): `A(G₁ × G₂) = A(G₁) × I₂ + I₁ × A(G₂)`. -/
theorem lapMatrix_boxProd [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    [DecidableRel (G₁ □ G₂).Adj] :
    (G₁ □ G₂).lapMatrix ℝ =
      G₁.lapMatrix ℝ ⊗ₖ (1 : Matrix V₂ V₂ ℝ) + (1 : Matrix V₁ V₁ ℝ) ⊗ₖ G₂.lapMatrix ℝ := by
  sorry

/-- **3.4** (`3.4`): `a(G₁ × G₂) = min (a(G₁), a(G₂))`. -/
theorem theorem3_4 [Finite V₁] [Finite V₂] [Nontrivial V₁] [Nontrivial V₂] (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) :
    algebraicConnectivity (G₁ □ G₂) =
      min (algebraicConnectivity G₁) (algebraicConnectivity G₂) := by
  sorry

end Fiedler1973
