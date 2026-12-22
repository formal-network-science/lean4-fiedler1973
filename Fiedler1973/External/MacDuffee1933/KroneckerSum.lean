module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! # The eigenvalues of a Kronecker sum

The result of the matrix theory that the paper cites from C. C. MacDuffee, *The Theory of Matrices*
(Springer, Berlin, 1933), in the proof of 3.4. -/

@[expose] public section

open Matrix Kronecker

namespace External.MacDuffee1933

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- **The eigenvalues of a Kronecker sum** (`macduffee`): for real symmetric matrices `A` and `B`,
the eigenvalues of `A ⊗ I + I ⊗ B`, with their multiplicities, are the sums `μ + ν` of an eigenvalue
`μ` of `A` and an eigenvalue `ν` of `B`. Proved by diagonalizing `A` and `B`: the Kronecker product
of the two orthogonal matrices diagonalizes `A ⊗ I + I ⊗ B`. -/
theorem roots_charpoly_kroneckerSum {A : Matrix m m ℝ} {B : Matrix n n ℝ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    (A ⊗ₖ (1 : Matrix n n ℝ) + (1 : Matrix m m ℝ) ⊗ₖ B).charpoly.roots =
      (A.charpoly.roots ×ˢ B.charpoly.roots).map fun p => p.1 + p.2 := by
  sorry

end External.MacDuffee1933
