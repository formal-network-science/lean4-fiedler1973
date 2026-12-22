module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Discrete Wirtinger inequalities

For real numbers `x₀, …, xₙ₋₁` with sum `0`, the sum of the squares of the successive differences is
at least `2 (1 - cos (π / n)) ∑ xᵢ²`, and, with the difference `xₙ₋₁ - x₀` included, at least
`2 (1 - cos (2π / n)) ∑ xᵢ²` (K. Fan, O. Taussky and J. Todd, *Discrete analogs of inequalities of
Wirtinger*, Monatsh. Math. 59 (1955), 73–90). The constants are the second smallest eigenvalues of
the Laplacian matrices of the path and of the cycle on `n` vertices. -/

@[expose] public section

open Finset Real

/-- The discrete Wirtinger inequality on a path. -/
theorem Finset.wirtinger_path (n : ℕ) (x : ℕ → ℝ) (hx : ∑ i ∈ range n, x i = 0) :
    2 * (1 - cos (π / n)) * ∑ i ∈ range n, x i ^ 2 ≤
      ∑ i ∈ range (n - 1), (x i - x (i + 1)) ^ 2 := by
  sorry

/-- The discrete Wirtinger inequality on a cycle. -/
theorem Finset.wirtinger_cycle {n : ℕ} (hn : 3 ≤ n) (x : ℕ → ℝ) (hx : ∑ i ∈ range n, x i = 0) :
    2 * (1 - cos (2 * π / n)) * ∑ i ∈ range n, x i ^ 2 ≤
      ∑ i ∈ range (n - 1), (x i - x (i + 1)) ^ 2 + (x (n - 1) - x 0) ^ 2 := by
  sorry
