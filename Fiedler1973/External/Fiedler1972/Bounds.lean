module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Fiedler1973.Basic.Analysis.Matrix.CourantFischer
public import Fiedler1973.Basic.Analysis.DiscreteWirtinger

/-! # Fiedler's bounds for the second eigenvalue of a symmetric stochastic matrix

The theorem of M. Fiedler, *Bounds for eigenvalues of doubly stochastic matrices*, Linear Algebra and
Its Applications 5 (1972), 299–310, that the paper cites in the proof of 4.3. -/

@[expose] public section

open Finset Real Matrix

namespace External.Fiedler1972

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The measure of irreducibility `μ(S)` of a matrix: the least sum of the entries `s_ik` with
`i ∈ M` and `k ∉ M`, over the sets `M` of indices that are neither empty nor full. -/
noncomputable def measureOfIrreducibility (S : Matrix V V ℝ) : ℝ :=
  ⨅ M : {M : Finset V // M.Nonempty ∧ M ≠ univ}, ∑ i ∈ M.1, ∑ k ∈ M.1ᶜ, S i k

/-- **Fiedler's first bound** (`fiedler1972:1`): if `S` is symmetric and stochastic with `n ≥ 2`
rows, with eigenvalues `σ₁ ≥ σ₂ ≥ …`, then `1 - σ₂ ≥ 2 (1 - cos (π / n)) μ(S)`. -/
theorem two_mul_one_sub_cos_mul_le [Nontrivial V] {S : Matrix V V ℝ} (hS : S.IsHermitian)
    (h0 : ∀ i j, 0 ≤ S i j) (h1 : ∀ i, ∑ j, S i j = 1) :
    2 * (1 - cos (π / Fintype.card V)) * measureOfIrreducibility S ≤
      1 - hS.eigenvalues₀ ⟨1, Fintype.one_lt_card⟩ := by
  sorry

/-- **Fiedler's second bound** (`fiedler1972:2`): if `S` is symmetric and stochastic with `n ≥ 2`
rows, with eigenvalues `σ₁ ≥ σ₂ ≥ …`, and `μ = μ(S)`, then
`1 - σ₂ ≥ 1 - 2 (1 - μ) cos (π / n) - (2 μ - 1) cos (2π / n)`. -/
theorem one_sub_two_mul_le [Nontrivial V] {S : Matrix V V ℝ} (hS : S.IsHermitian)
    (h0 : ∀ i j, 0 ≤ S i j) (h1 : ∀ i, ∑ j, S i j = 1) :
    1 - 2 * (1 - measureOfIrreducibility S) * cos (π / Fintype.card V) -
        (2 * measureOfIrreducibility S - 1) * cos (2 * π / Fintype.card V) ≤
      1 - hS.eigenvalues₀ ⟨1, Fintype.one_lt_card⟩ := by
  sorry

end External.Fiedler1972
