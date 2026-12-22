module

public import Fiedler1973.Basic.Analysis.Matrix.CourantFischer

/-! # Courant's theorem

The minimax characterization of the eigenvalues of a real symmetric matrix, which the paper calls
"the well known Courant's theorem" (p. 299). -/

@[expose] public section

open Module Matrix

namespace External.Courant

variable {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℝ}

/-- **Courant's theorem** (`courant:maximin`), maximin form. The eigenvalues of `M` are
`λ₀ ≥ λ₁ ≥ …`, and `λₖ` is the greatest of the minima of `xᵀMx` over the unit vectors of the subspaces
of dimension `k + 1`. Proved by a count of dimensions in a basis of eigenvectors
(`Matrix.IsHermitian.isGreatest_eigenvalues₀`). -/
theorem maximin (hM : M.IsHermitian) (k : Fin (Fintype.card n)) :
    IsGreatest {m | ∃ U : Submodule ℝ (n → ℝ), finrank ℝ U = k + 1 ∧
      IsLeast ((fun x => x ⬝ᵥ M *ᵥ x) '' {x | x ∈ U ∧ x ⬝ᵥ x = 1}) m} (hM.eigenvalues₀ k) :=
  hM.isGreatest_eigenvalues₀ k

/-- **Courant's theorem** (`courant:minimax`), minimax form. The eigenvalues of `M` are
`λ₀ ≥ λ₁ ≥ …`, and `λₖ` is the least of the maxima of `xᵀMx` over the unit vectors of the subspaces of
dimension `n - k`. Proved by a count of dimensions in a basis of eigenvectors
(`Matrix.IsHermitian.isLeast_eigenvalues₀`). -/
theorem minimax (hM : M.IsHermitian) (k : Fin (Fintype.card n)) :
    IsLeast {m | ∃ U : Submodule ℝ (n → ℝ), finrank ℝ U = Fintype.card n - k ∧
      IsGreatest ((fun x => x ⬝ᵥ M *ᵥ x) '' {x | x ∈ U ∧ x ⬝ᵥ x = 1}) m} (hM.eigenvalues₀ k) :=
  hM.isLeast_eigenvalues₀ k

end External.Courant
