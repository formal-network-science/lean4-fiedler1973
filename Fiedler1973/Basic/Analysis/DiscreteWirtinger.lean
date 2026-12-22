module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Fiedler1973.Basic.Analysis.Matrix.CourantFischer

/-! # Discrete Wirtinger inequalities

For real numbers `x₀, …, xₙ₋₁` with sum `0`, the sum of the squares of the successive differences is
at least `2 (1 - cos (π / n)) ∑ xᵢ²`, and, with the difference `xₙ₋₁ - x₀` included, at least
`2 (1 - cos (2π / n)) ∑ xᵢ²` (K. Fan, O. Taussky and J. Todd, *Discrete analogs of inequalities of
Wirtinger*, Monatsh. Math. 59 (1955), 73–90). The constants are the second smallest eigenvalues of
the Laplacian matrices of the path and of the cycle on `n` vertices.

The inequality on the cycle is proved by expanding `x` in an orthonormal basis of eigenvectors of
the matrix of the quadratic form. An eigenvector of an eigenvalue `l < 2 (1 - cos (2π / n))` is a
sequence of period `n` with `f k + f (k + 2) = (2 - l) f (k + 1)`, and is constant, so that `x` is
orthogonal to it. The inequality on the path is the one on the cycle for the sequence
`x₀, …, xₙ₋₁, xₙ₋₁, …, x₀` of length `2n`. -/

@[expose] public section

open Finset Real

/-- A real sequence of period `n` with `f k + f (k + 2) = (2 - l) f (k + 1)`, where
`0 < l < 2 (1 - cos (2π / n))`, is zero. With `2 - l = 2 cos t` and `0 < t < 2π / n`, the numbers
`f (k + 1) - exp (it) f k` form a geometric sequence of ratio `exp (-it)`, which has the period `n`
only if it is zero. -/
private theorem eq_zero_of_periodic_of_recurrence {n : ℕ} (hn : 3 ≤ n) {f : ℕ → ℝ} {l : ℝ}
    (hf : ∀ k, f (k + n) = f k) (h : ∀ k, f k + f (k + 2) = (2 - l) * f (k + 1)) (hl0 : 0 < l)
    (hl : l < 2 * (1 - cos (2 * π / n))) (k : ℕ) : f k = 0 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hle : 2 * π / n ≤ π := by
    rw [div_le_iff₀ hn0]; nlinarith [pi_pos]
  have hpos : 0 ≤ 2 * π / n := by positivity
  have hcos := neg_one_le_cos (2 * π / n)
  set t := arccos (1 - l / 2) with ht
  have hct : cos t = 1 - l / 2 := cos_arccos (by linarith) (by linarith)
  have ht0 : 0 < t := arccos_pos.2 (by linarith)
  have htn : t < 2 * π / n := by
    rw [← arccos_cos hpos hle]
    exact arccos_lt_arccos hcos (by linarith) (by linarith)
  have hst : sin t ≠ 0 := (sin_pos_of_pos_of_lt_pi ht0 (htn.trans_le hle)).ne'
  set w := Complex.exp (t * Complex.I) with hw
  have hw0 : w ≠ 0 := Complex.exp_ne_zero _
  have hww : w + w⁻¹ = 2 - l := by
    rw [hw, ← Complex.exp_neg, ← neg_mul, ← Complex.two_cos, ← Complex.ofReal_cos, hct]
    push_cast; ring
  have hstep : ∀ k, (f (k + 2) : ℂ) - w * f (k + 1) = w⁻¹ * (f (k + 1) - w * f k) := by
    intro k
    have h1 : (f k + f (k + 2) : ℂ) = (w + w⁻¹) * f (k + 1) := by
      rw [hww]; exact_mod_cast h k
    rw [mul_sub, inv_mul_cancel_left₀ hw0]
    linear_combination h1
  have hgeom : ∀ m, (f (m + 1) : ℂ) - w * f m = w⁻¹ ^ m * (f 1 - w * f 0) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [hstep, ih, pow_succ']; ring
  have hwn : w ^ n ≠ 1 := by
    rw [hw, ← Complex.exp_natCast_mul, Ne, Complex.exp_eq_one_iff]
    rintro ⟨m, hm⟩
    have hm' : (n : ℝ) * t = m * (2 * π) := by
      have := congrArg Complex.im hm
      simpa using this
    have h1 : (n : ℝ) * t < 1 * (2 * π) := by
      rw [lt_div_iff₀ hn0] at htn; linarith
    rw [hm'] at h1
    have h2 : (0 : ℝ) * (2 * π) < m * (2 * π) := by rw [← hm']; simp; positivity
    have h3 := lt_of_mul_lt_mul_right h1 two_pi_pos.le
    have h4 := lt_of_mul_lt_mul_right h2 two_pi_pos.le
    have h5 : m < 1 := by exact_mod_cast h3
    have h6 : 0 < m := by exact_mod_cast h4
    omega
  have hu : (f 1 : ℂ) - w * f 0 = 0 := by
    have h1 := hgeom n
    have h2 := hf 0
    have h3 := hf 1
    rw [zero_add] at h2
    rw [add_comm n 1, h2, h3, inv_pow] at h1
    by_contra hne
    exact hwn (inv_eq_one.1 (mul_right_cancel₀ hne (by rw [one_mul]; exact h1.symm)))
  have hall : ∀ m, (f (m + 1) : ℂ) = w * f m := fun m => by
    have := hgeom m
    rw [hu, mul_zero] at this
    exact sub_eq_zero.1 this
  have him := congrArg Complex.im (hall k)
  rw [hw, Complex.im_mul_ofReal, Complex.exp_ofReal_mul_I_im, Complex.ofReal_im] at him
  exact (mul_eq_zero.1 him.symm).resolve_left hst

/-- The matrix of the quadratic form `∑ (x i - x (i + 1)) ^ 2` of a cycle. -/
private def cycleMatrix (n : ℕ) [NeZero n] : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    2 * (if i = j then 1 else 0) - (if i + 1 = j then 1 else 0) - (if j + 1 = i then 1 else 0)

private theorem isHermitian_cycleMatrix (n : ℕ) [NeZero n] : (cycleMatrix n).IsHermitian := by
  ext i j
  simp only [cycleMatrix, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial,
    eq_comm (a := j)]
  ring

private theorem cycleMatrix_mulVec {n : ℕ} [NeZero n] (x : Fin n → ℝ) (i : Fin n) :
    (cycleMatrix n).mulVec x i = 2 * x i - x (i + 1) - x (i - 1) := by
  have h : ∀ j, j + 1 = i ↔ j = i - 1 := fun j => eq_sub_iff_add_eq.symm
  simp [cycleMatrix, Matrix.mulVec, dotProduct, sub_mul, sum_sub_distrib, h]

private theorem dotProduct_cycleMatrix {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    dotProduct x ((cycleMatrix n).mulVec x) = ∑ i, (x i - x (i + 1)) ^ 2 := by
  have h1 : ∑ i, x (i + 1) ^ 2 = ∑ i, x i ^ 2 :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin n)) fun i => x i ^ 2
  have h2 : ∑ i, x (i + 1) * x i = ∑ i, x i * x (i - 1) := by
    rw [← Equiv.sum_comp (Equiv.addRight (1 : Fin n)) fun i => x i * x (i - 1)]
    simp
  have h3 : ∑ i, x i * x (i + 1) = ∑ i, x (i + 1) * x i := sum_congr rfl fun _ _ => mul_comm _ _
  simp only [dotProduct, cycleMatrix_mulVec, sub_sq, mul_sub, sum_add_distrib, sum_sub_distrib]
  rw [h1, ← h2, ← h3]
  simp only [mul_left_comm _ (2 : ℝ), mul_assoc, ← mul_sum, ← sq]
  ring

/-- The discrete Wirtinger inequality on a cycle, for functions on `Fin n`. -/
private theorem wirtinger_cycle_fin {n : ℕ} [NeZero n] (hn : 3 ≤ n) (x : Fin n → ℝ)
    (hx : ∑ i, x i = 0) :
    2 * (1 - cos (2 * π / n)) * ∑ i, x i ^ 2 ≤ ∑ i, (x i - x (i + 1)) ^ 2 := by
  have hM := isHermitian_cycleMatrix n
  have hxx : ∑ i, x i ^ 2 = dotProduct x x := sum_congr rfl fun i _ => sq _
  rw [← dotProduct_cycleMatrix, hM.dotProduct_mulVec_eq_sum, hxx, hM.dotProduct_self_eq_sum,
    mul_sum]
  refine sum_le_sum fun j _ => ?_
  rcases le_or_gt (2 * (1 - cos (2 * π / n))) (hM.eigenvalues j) with hj | hj
  · exact mul_le_mul_of_nonneg_right hj (sq_nonneg _)
  -- The eigenvector `v` of `j` is constant.
  set v : Fin n → ℝ := ⇑(hM.eigenvectorBasis j) with hv
  have hMv : (cycleMatrix n).mulVec v = hM.eigenvalues j • v := hM.mulVec_eigenvectorBasis j
  have hform : ∑ i, (v i - v (i + 1)) ^ 2 = hM.eigenvalues j * dotProduct v v := by
    rw [← dotProduct_cycleMatrix, hMv, dotProduct_smul, smul_eq_mul]
  have hvv : 0 ≤ dotProduct v v := sum_nonneg fun i _ => mul_self_nonneg _
  have hconst : ∀ i, v i = v (i + 1) := by
    rcases lt_or_ge 0 (hM.eigenvalues j) with h0 | h0
    · have hzero : ∀ k : ℕ, v (Fin.ofNat n k) = 0 := by
        refine eq_zero_of_periodic_of_recurrence hn (l := hM.eigenvalues j) (fun k => ?_)
          (fun k => ?_) h0 hj
        · congr 1; ext; simp
        · have h1 := congrFun hMv (Fin.ofNat n (k + 1))
          rw [cycleMatrix_mulVec, Pi.smul_apply, smul_eq_mul] at h1
          have h2 : Fin.ofNat n (k + 1) + 1 = Fin.ofNat n (k + 2) := by
            ext; simp [Fin.val_add]
          have h3 : Fin.ofNat n (k + 1) - 1 = Fin.ofNat n k := by
            rw [sub_eq_iff_eq_add]; ext; simp [Fin.val_add]
          rw [h2, h3] at h1
          linarith
      have : ∀ i, v i = 0 := fun i => by simpa using hzero i
      intro i; rw [this, this]
    · have h1 : ∑ i, (v i - v (i + 1)) ^ 2 = 0 :=
        le_antisymm (hform.trans_le (mul_nonpos_of_nonpos_of_nonneg h0 hvv))
          (sum_nonneg fun i _ => sq_nonneg _)
      intro i
      exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
        ((sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 h1 i (mem_univ i)))
  have hcast : ∀ k : ℕ, v (Fin.ofNat n k) = v 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← ih, hconst (Fin.ofNat n k)]
      congr 1; ext; simp [Fin.val_add]
  have hall : ∀ i, v i = v 0 := fun i => by simpa using hcast i
  have hc : hM.eigenCoord j x = 0 := by
    change dotProduct v x = 0
    simp only [dotProduct, hall]
    rw [← mul_sum, hx, mul_zero]
  simp [hc]

/-- The discrete Wirtinger inequality on a cycle. -/
theorem Finset.wirtinger_cycle {n : ℕ} (hn : 3 ≤ n) (x : ℕ → ℝ) (hx : ∑ i ∈ range n, x i = 0) :
    2 * (1 - cos (2 * π / n)) * ∑ i ∈ range n, x i ^ 2 ≤
      ∑ i ∈ range (n - 1), (x i - x (i + 1)) ^ 2 + (x (n - 1) - x 0) ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := wirtinger_cycle_fin hn (fun i => x i) (by rwa [sum_range] at hx)
  rw [Fin.sum_univ_castSucc (fun i : Fin (m + 1) => (x i - x ↑(i + 1)) ^ 2)] at h
  rw [sum_range, Nat.add_sub_cancel, sum_range]
  simpa using h

/-- The discrete Wirtinger inequality on a path. -/
theorem Finset.wirtinger_path (n : ℕ) (x : ℕ → ℝ) (hx : ∑ i ∈ range n, x i = 0) :
    2 * (1 - cos (π / n)) * ∑ i ∈ range n, x i ^ 2 ≤
      ∑ i ∈ range (n - 1), (x i - x (i + 1)) ^ 2 := by
  obtain hn | hn := lt_or_ge n 2
  · interval_cases n <;> simp_all
  -- The sequence `x₀, …, xₙ₋₁, xₙ₋₁, …, x₀`.
  let y : ℕ → ℝ := fun k => if k < n then x k else x (n - 1 - (k - n))
  have hy1 : ∀ k < n, y k = x k := fun k hk => ite_eq_left hk
  have hy2 : ∀ k, y (n + k) = x (n - 1 - k) := fun k => by
    simp [y]
  have hsum : ∀ g : ℝ → ℝ, ∑ i ∈ range (n + n), g (y i) = 2 * ∑ i ∈ range n, g (x i) := by
    intro g
    rw [sum_range_add, two_mul]
    congr 1
    · exact sum_congr rfl fun i hi => by rw [hy1 i (mem_range.1 hi)]
    · simp only [hy2]
      exact sum_range_reflect (fun i => g (x i)) n
  have h := wirtinger_cycle (n := n + n) (by omega) y (by rw [hsum fun a => a, hx, mul_zero])
  rw [hsum fun a => a ^ 2] at h
  have hd : ∑ i ∈ range (n + n - 1), (y i - y (i + 1)) ^ 2 =
      2 * ∑ i ∈ range (n - 1), (x i - x (i + 1)) ^ 2 := by
    rw [show n + n - 1 = (n - 1) + 1 + (n - 1) by omega, sum_range_add, sum_range_succ, two_mul]
    have h1 : y (n - 1) - y (n - 1 + 1) = 0 := by
      rw [show n - 1 + 1 = n + 0 by omega, hy2, hy1 _ (by omega)]; simp
    rw [h1, zero_pow two_ne_zero, add_zero]
    congr 1
    · refine sum_congr rfl fun i hi => ?_
      have := mem_range.1 hi
      rw [hy1 i (by omega), hy1 (i + 1) (by omega)]
    · rw [← sum_range_reflect]
      refine sum_congr rfl fun i hi => ?_
      have := mem_range.1 hi
      rw [show n - 1 + 1 + (n - 1 - 1 - i) = n + (n - 1 - 1 - i) by omega, add_assoc, hy2, hy2,
        show n - 1 - (n - 1 - 1 - i) = i + 1 by omega,
        show n - 1 - (n - 1 - 1 - i + 1) = i by omega]
      ring
  have hends : y (n + n - 1) - y 0 = 0 := by
    rw [show n + n - 1 = n + (n - 1) by omega, hy2, hy1 0 (by omega)]; simp
  have hcos : 2 * π / ((n + n : ℕ) : ℝ) = π / n := by
    push_cast; rw [← two_mul, mul_div_mul_left _ _ two_ne_zero]
  rw [hd, hends, hcos] at h
  linarith
