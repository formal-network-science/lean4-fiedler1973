module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! # The eigenvalues of a Kronecker sum

The result of the matrix theory that the paper cites from C. C. MacDuffee, *The Theory of Matrices*
(Springer, Berlin, 1933), in the proof of 3.4, as "a well known result". The book was not consulted. -/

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
  set P : Matrix m m ℝ := hA.eigenvectorUnitary.1 with hP
  set Q : Matrix n n ℝ := hB.eigenvectorUnitary.1 with hQ
  have hP1 : P * star P = 1 := Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.2
  have hP2 : star P * P = 1 := Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2
  have hQ1 : Q * star Q = 1 := Unitary.mul_star_self_of_mem hB.eigenvectorUnitary.2
  have hQ2 : star Q * Q = 1 := Unitary.star_mul_self_of_mem hB.eigenvectorUnitary.2
  have hA' : A = P * diagonal hA.eigenvalues * star P := hA.spectral_theorem
  have hB' : B = Q * diagonal hB.eigenvalues * star Q := hB.spectral_theorem
  have h1 : A ⊗ₖ (1 : Matrix n n ℝ) + (1 : Matrix m m ℝ) ⊗ₖ B =
      P ⊗ₖ Q * diagonal (fun p : m × n => hA.eigenvalues p.1 + hB.eigenvalues p.2) *
        (star P ⊗ₖ star Q) := by
    have hd : diagonal (fun p : m × n => hA.eigenvalues p.1 + hB.eigenvalues p.2) =
        diagonal hA.eigenvalues ⊗ₖ (1 : Matrix n n ℝ) +
          (1 : Matrix m m ℝ) ⊗ₖ diagonal hB.eigenvalues := by
      rw [← diagonal_one, ← diagonal_one, diagonal_kronecker_diagonal, diagonal_kronecker_diagonal,
        diagonal_add]
      simp
    rw [hd, mul_add, add_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
      ← mul_kronecker_mul, mul_one, mul_one, hP1, hQ1, ← hA', ← hB']
  rw [h1, charpoly_mul_comm, ← mul_assoc, ← mul_kronecker_mul, hP2, hQ2, one_kronecker_one, one_mul,
    charpoly_diagonal, hA.roots_charpoly_eq_eigenvalues, hB.roots_charpoly_eq_eigenvalues]
  have h2 : ∏ p : m × n, (Polynomial.X - Polynomial.C (hA.eigenvalues p.1 + hB.eigenvalues p.2)) =
      ((Finset.univ.val.map fun p : m × n => hA.eigenvalues p.1 + hB.eigenvalues p.2).map
        fun a => Polynomial.X - Polynomial.C a).prod := by
    rw [Multiset.map_map]; rfl
  rw [h2, Polynomial.roots_multiset_prod_X_sub_C, ← Finset.univ_product_univ, Finset.product_val]
  simp [SProd.sprod, Multiset.product, Multiset.bind_map, Multiset.map_bind]

end External.MacDuffee1933
