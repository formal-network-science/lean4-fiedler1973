module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Fiedler1973.Basic.Analysis.Matrix.CourantFischer
public import Fiedler1973.Basic.Analysis.DiscreteWirtinger

/-! # Fiedler's bounds for the second eigenvalue of a symmetric stochastic matrix

The theorem of M. Fiedler, *Bounds for eigenvalues of doubly stochastic matrices*, Linear Algebra
and Its Applications 5 (1972), 299–310, that the paper cites in the proof of 4.3.

The source was not read. The definition of the measure of irreducibility and the first bound agree
with their quotation in M. Fiedler, *A minimaximin formula and its application to doubly stochastic
matrices*, Mat. Čas. 25 (1975), 139–144. The proof below is the formalization's own.

There is a unit vector `x` with sum `0` and `1 - σ₂ ≥ ½ ∑ s_ik (x_i - x_k)²`. Its coordinates are
put in decreasing order, with the differences `d_j = x_j - x_{j+1} ≥ 0`. The expansion of
`x_i - x_k = d_i + ⋯ + d_{k-1}` bounds the form from below by
`∑ c_j d_j² + 2 ∑ c'_j d_j d_{j+1}`, where `c_j` is the sum of the entries `s_ik` with `i ≤ j < k`,
which is at least `μ`, and `c'_j` the sum of those with `i ≤ j` and `j + 1 < k`, which is at least
`μ - ½`. The first bound is then the discrete Wirtinger inequality on the path. For the second, when
`μ ≥ ½`, the form is at least `(1 - μ) P + (μ - ½) Z`, where `P = ∑ d_j²` is the form of the path
and `Z = d_0² + d_{n-2}² + ∑ (d_j + d_{j+1})²` the form of the cycle `0, 2, 4, …, 5, 3, 1`, and the
discrete Wirtinger inequalities on both give the bound. When `μ < ½`, the first bound is at least as
good as the second. -/

@[expose] public section

open Finset Real Matrix

namespace External.Fiedler1972

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The measure of irreducibility `μ(S)` of a matrix: the least sum of the entries `s_ik` with
`i ∈ M` and `k ∉ M`, over the sets `M` of indices that are neither empty nor full. -/
noncomputable def measureOfIrreducibility (S : Matrix V V ℝ) : ℝ :=
  ⨅ M : {M : Finset V // M.Nonempty ∧ M ≠ univ}, ∑ i ∈ M.1, ∑ k ∈ M.1ᶜ, S i k

/-! ### The form of the cycle `0, 2, 4, …, 5, 3, 1` -/

/-- The order `0, 2, 4, …, 5, 3, 1` of the numbers less than `n`. -/
private def interleave (n i : ℕ) : ℕ := if 2 * i < n then 2 * i else 2 * (n - 1 - i) + 1

private theorem sum_interleave (n : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range n, f (interleave n i) = ∑ i ∈ range n, f i := by
  refine sum_nbij' (interleave n) (fun j => if j % 2 = 0 then j / 2 else n - 1 - j / 2)
    ?_ ?_ ?_ ?_ fun _ _ => rfl
  all_goals
    intro i hi
    simp only [mem_range, interleave] at hi ⊢
    split_ifs <;> omega

/-- The discrete Wirtinger inequality on the cycle `0, 2, 4, …, 5, 3, 1`. -/
private theorem wirtinger_interleave (m : ℕ) (X : ℕ → ℝ) (hX : ∑ i ∈ range (m + 3), X i = 0) :
    2 * (1 - cos (2 * π / (m + 3 : ℕ))) * ∑ i ∈ range (m + 3), X i ^ 2 ≤
      (X 0 - X 1) ^ 2 + (X (m + 1) - X (m + 2)) ^ 2 +
        ∑ j ∈ range (m + 1), (X j - X (j + 2)) ^ 2 := by
  have h := wirtinger_cycle (n := m + 3) (by omega) (fun i => X (interleave (m + 3) i))
    (by rw [sum_interleave _ X, hX])
  rw [sum_interleave _ fun i => X i ^ 2] at h
  let g : ℕ → ℝ := fun j =>
    if j < m + 1 then (X j - X (j + 2)) ^ 2 else (X (m + 1) - X (m + 2)) ^ 2
  have h1 : ∑ i ∈ range (m + 3 - 1),
      (X (interleave (m + 3) i) - X (interleave (m + 3) (i + 1))) ^ 2 =
      ∑ j ∈ range (m + 1), (X j - X (j + 2)) ^ 2 + (X (m + 1) - X (m + 2)) ^ 2 := by
    calc _ = ∑ i ∈ range (m + 2), g (interleave (m + 2) i) := by
          refine sum_congr rfl fun i hi => ?_
          have hi := mem_range.1 hi
          rcases lt_trichotomy (2 * i) (m + 1) with h2 | h2 | h2
          · have e1 : interleave (m + 3) i = 2 * i := by simp only [interleave]; split_ifs <;> omega
            have e2 : interleave (m + 3) (i + 1) = 2 * i + 2 := by
              simp only [interleave]; split_ifs <;> omega
            have e3 : interleave (m + 2) i = 2 * i := by simp only [interleave]; split_ifs <;> omega
            rw [e1, e2, e3]; exact (ite_eq_left h2).symm
          · have e1 : interleave (m + 3) i = m + 1 := by
              simp only [interleave]; split_ifs <;> omega
            have e2 : interleave (m + 3) (i + 1) = m + 2 := by
              simp only [interleave]; split_ifs <;> omega
            have e3 : interleave (m + 2) i = m + 1 := by simp only [interleave]; split_ifs <;> omega
            rw [e1, e2, e3]; exact (ite_eq_right (lt_irrefl _)).symm
          · rcases eq_or_ne (2 * i) (m + 2) with h3 | h3
            · have e1 : interleave (m + 3) i = m + 2 := by
                simp only [interleave]; split_ifs <;> omega
              have e2 : interleave (m + 3) (i + 1) = m + 1 := by
                simp only [interleave]; split_ifs <;> omega
              have e3 : interleave (m + 2) i = m + 1 := by
                simp only [interleave]; split_ifs <;> omega
              rw [e1, e2, e3, ← neg_sub, neg_sq]; exact (ite_eq_right (lt_irrefl _)).symm
            · have e1 : interleave (m + 3) i = 2 * (m + 1 - i) + 1 + 2 := by
                simp only [interleave]; split_ifs <;> omega
              have e2 : interleave (m + 3) (i + 1) = 2 * (m + 1 - i) + 1 := by
                simp only [interleave]; split_ifs <;> omega
              have e3 : interleave (m + 2) i = 2 * (m + 1 - i) + 1 := by
                simp only [interleave]; split_ifs <;> omega
              rw [e1, e2, e3, ← neg_sub, neg_sq]
              exact (ite_eq_left (by omega)).symm
      _ = ∑ j ∈ range (m + 2), g j := sum_interleave _ _
      _ = _ := by
          rw [sum_range_succ]
          congr 1
          · exact sum_congr rfl fun j hj => ite_eq_left (mem_range.1 hj)
          · exact ite_eq_right (lt_irrefl _)
  have e0 : interleave (m + 3) 0 = 0 := by simp [interleave]
  have e1 : interleave (m + 3) (m + 3 - 1) = 1 := by simp only [interleave]; split_ifs <;> omega
  rw [h1, e0, e1, ← neg_sub (X 0), neg_sq] at h
  linarith

/-! ### The form of a stochastic matrix at a decreasing sequence -/

private theorem sum_sq_add_le_sq_sum (d : ℕ → ℝ) (m : ℕ) (hd : ∀ l < m, 0 ≤ d l) :
    ∑ l ∈ range m, d l ^ 2 + 2 * ∑ l ∈ range (m - 1), d l * d (l + 1) ≤
      (∑ l ∈ range m, d l) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have ih := ih fun l hl => hd l (by omega)
    obtain _ | m := m
    · simp
    have h1 : d m ≤ ∑ l ∈ range (m + 1), d l :=
      single_le_sum (fun l hl => hd l (by have := mem_range.1 hl; omega)) (self_mem_range_succ m)
    have h2 := mul_le_mul_of_nonneg_right h1 (hd (m + 1) (by omega))
    rw [Nat.add_sub_cancel] at ih ⊢
    rw [sum_range_succ (fun l => d l ^ 2), sum_range_succ (fun l => d l * d (l + 1)),
      sum_range_succ d (m + 1)]
    linarith

/-- The part of `(X i - X k) ^ 2` made of the squares of the successive differences between `i` and
`k` and of the products of two consecutive ones, for `i < k`; and `0` for `k ≤ i`. -/
private noncomputable def partialSq (n : ℕ) (X : ℕ → ℝ) (i k : ℕ) : ℝ :=
  ∑ j ∈ range (n - 1), (if i ≤ j ∧ j < k then (X j - X (j + 1)) ^ 2 else 0) +
    2 * ∑ j ∈ range (n - 2),
      if i ≤ j ∧ j + 1 < k then (X j - X (j + 1)) * (X (j + 1) - X (j + 2)) else 0

private theorem partialSq_eq_zero (n : ℕ) (X : ℕ → ℝ) {i k : ℕ} (h : k ≤ i) :
    partialSq n X i k = 0 := by
  rw [partialSq, sum_eq_zero, sum_eq_zero, mul_zero, add_zero]
  · exact fun j _ => ite_eq_right (by omega)
  · exact fun j _ => ite_eq_right (by omega)

private theorem partialSq_le {n : ℕ} {X : ℕ → ℝ} (hX : ∀ j, j + 1 < n → X (j + 1) ≤ X j) {i k : ℕ}
    (hik : i ≤ k) (hk : k < n) : partialSq n X i k ≤ (X i - X k) ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hik
  have h := sum_sq_add_le_sq_sum (fun l => X (i + l) - X (i + l + 1)) m
    fun l hl => sub_nonneg.2 (hX _ (by omega))
  have h1 : ∑ l ∈ range m, (X (i + l) - X (i + l + 1)) = X i - X (i + m) := by
    exact sum_range_sub' (fun l => X (i + l)) m
  rw [h1] at h
  refine le_of_eq_of_le ?_ h
  rw [partialSq, ← sum_filter, ← sum_filter]
  have h2 : (range (n - 1)).filter (fun j => i ≤ j ∧ j < i + m) = Ico i (i + m) := by
    ext j; simp only [mem_filter, mem_range, mem_Ico]; omega
  have h3 : (range (n - 2)).filter (fun j => i ≤ j ∧ j + 1 < i + m) = Ico i (i + (m - 1)) := by
    ext j; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [h2, h3, sum_Ico_eq_sum_range, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left,
    Nat.add_sub_cancel_left]
  rfl

variable {n : ℕ}

/-- The sum of the entries `T i k` with `i ≤ j` and `j + r < k`. -/
private noncomputable def cut (T : Fin n → Fin n → ℝ) (r j : ℕ) : ℝ :=
  ∑ i : Fin n, ∑ k : Fin n, if (i : ℕ) ≤ j ∧ j + r < k then T i k else 0

private theorem cut_nonneg {T : Fin n → Fin n → ℝ} (h0 : ∀ i k, 0 ≤ T i k) (r j : ℕ) :
    0 ≤ cut T r j :=
  sum_nonneg fun i _ => sum_nonneg fun k _ => by split_ifs <;> simp [h0]

/-- Two consecutive cuts exceed twice their common part by at most a row sum. -/
private theorem cut_add_cut_le {T : Fin n → Fin n → ℝ} (hT : ∀ i k, T i k = T k i)
    (h0 : ∀ i k, 0 ≤ T i k) (h1 : ∀ i, ∑ k, T i k = 1) {j : ℕ} (hj : j + 1 < n) :
    cut T 0 j + cut T 0 (j + 1) ≤ 2 * cut T 1 j + 1 := by
  let a : Fin n := ⟨j + 1, hj⟩
  have h2 : cut T 0 j = cut T 1 j + ∑ i : Fin n, if (i : ℕ) ≤ j then T a i else 0 := by
    rw [cut, cut, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have h3 : (if (i : ℕ) ≤ j then T a i else 0) =
        ∑ k, if k = a then (if (i : ℕ) ≤ j then T i k else 0) else 0 := by
      rw [sum_ite_eq' univ a, ite_eq_left (mem_univ a), hT a i]
    rw [h3, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    have : k = a ↔ (k : ℕ) = j + 1 := Fin.ext_iff
    simp only [this]
    split_ifs <;> first | omega | simp
  have h3 : cut T 0 (j + 1) = cut T 1 j + ∑ k : Fin n, if j + 1 < (k : ℕ) then T a k else 0 := by
    have h4 : (∑ k : Fin n, if j + 1 < (k : ℕ) then T a k else 0) =
        ∑ i, if i = a then (∑ k : Fin n, if j + 1 < (k : ℕ) then T i k else 0) else 0 := by
      rw [sum_ite_eq' univ a, ite_eq_left (mem_univ a)]
    rw [h4, cut, cut, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have : i = a ↔ (i : ℕ) = j + 1 := Fin.ext_iff
    simp only [this]
    split_ifs with h5
    · rw [← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      split_ifs <;> first | omega | simp
    · refine Eq.trans (sum_congr rfl fun k _ => ?_) (add_zero _).symm
      split_ifs <;> first | omega | rfl
  have h4 : (∑ i : Fin n, if (i : ℕ) ≤ j then T a i else 0) +
      (∑ k : Fin n, if j + 1 < (k : ℕ) then T a k else 0) ≤ 1 := by
    refine le_of_le_of_eq ?_ (h1 a)
    rw [← sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    have := h0 a k
    split_ifs <;> first | omega | simp [this]
  linarith

private theorem sum_mul_sum_ite (T : Fin n → Fin n → ℝ) (s : Finset ℕ) (r : ℕ) (g : ℕ → ℝ) :
    ∑ i : Fin n, ∑ k : Fin n, T i k * ∑ j ∈ s, (if (i : ℕ) ≤ j ∧ j + r < k then g j else 0) =
      ∑ j ∈ s, cut T r j * g j := by
  simp only [cut, mul_sum, sum_mul]
  rw [sum_comm (s := s)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

/-- The form of a symmetric nonnegative matrix at a decreasing sequence, in terms of the cuts. -/
private theorem sum_cut_le {T : Fin n → Fin n → ℝ} (hT : ∀ i k, T i k = T k i)
    (h0 : ∀ i k, 0 ≤ T i k) {X : ℕ → ℝ} (hX : ∀ j, j + 1 < n → X (j + 1) ≤ X j) :
    2 * (∑ j ∈ range (n - 1), cut T 0 j * (X j - X (j + 1)) ^ 2 +
      2 * ∑ j ∈ range (n - 2), cut T 1 j * ((X j - X (j + 1)) * (X (j + 1) - X (j + 2)))) ≤
      ∑ i : Fin n, ∑ k : Fin n, T i k * (X i - X k) ^ 2 := by
  have h1 : ∑ i : Fin n, ∑ k : Fin n, T i k * partialSq n X i k =
      ∑ j ∈ range (n - 1), cut T 0 j * (X j - X (j + 1)) ^ 2 +
        2 * ∑ j ∈ range (n - 2), cut T 1 j * ((X j - X (j + 1)) * (X (j + 1) - X (j + 2))) := by
    rw [← sum_mul_sum_ite, ← sum_mul_sum_ite]
    simp only [partialSq, mul_add, sum_add_distrib, mul_sum, add_zero, mul_left_comm (2 : ℝ)]
  have h2 : ∑ i : Fin n, ∑ k : Fin n, T i k * partialSq n X k i =
      ∑ i : Fin n, ∑ k : Fin n, T i k * partialSq n X i k := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by rw [hT]
  rw [← h1, two_mul]
  nth_rw 2 [← h2]
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (h0 i k)
  rcases le_total (i : ℕ) k with h | h
  · rw [partialSq_eq_zero n X h, add_zero]; exact partialSq_le hX h k.2
  · rw [partialSq_eq_zero n X h, zero_add, ← neg_sub, neg_sq]; exact partialSq_le hX h i.2

/-! ### The two bounds -/

private theorem bddBelow_range_cut (S : Matrix V V ℝ) :
    BddBelow (Set.range fun M : {M : Finset V // M.Nonempty ∧ M ≠ univ} =>
      ∑ i ∈ M.1, ∑ k ∈ M.1ᶜ, S i k) :=
  (Set.finite_range _).bddBelow

/-- The measure of irreducibility of a nonnegative matrix is nonnegative. -/
theorem measureOfIrreducibility_nonneg {S : Matrix V V ℝ} (h0 : ∀ i j, 0 ≤ S i j) :
    0 ≤ measureOfIrreducibility S :=
  Real.iInf_nonneg fun _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => h0 _ _

/-- The measure of irreducibility of a stochastic matrix is at most `1`: the cut of one index is a
part of a row sum. -/
theorem measureOfIrreducibility_le_one [Nontrivial V] {S : Matrix V V ℝ}
    (h0 : ∀ i j, 0 ≤ S i j) (h1 : ∀ i, ∑ j, S i j = 1) : measureOfIrreducibility S ≤ 1 := by
  obtain ⟨v, w, hvw⟩ := exists_pair_ne V
  refine (ciInf_le (bddBelow_range_cut S) ⟨{v}, singleton_nonempty v, fun h => hvw ?_⟩).trans ?_
  · exact (mem_singleton.1 (h ▸ mem_univ w : w ∈ ({v} : Finset V))).symm
  · rw [sum_singleton, ← h1 v]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => h0 _ _

omit [DecidableEq V] in
/-- A symmetric matrix with row sums `1` has the form `xᵀx - xᵀSx = ½ ∑ s_ik (x_i - x_k)²`. -/
theorem sum_mul_sub_sq {S : Matrix V V ℝ} (hS : S.IsHermitian) (h1 : ∀ i, ∑ j, S i j = 1)
    (x : V → ℝ) :
    ∑ i, ∑ k, S i k * (x i - x k) ^ 2 = 2 * (x ⬝ᵥ x - x ⬝ᵥ S *ᵥ x) := by
  have h2 : ∑ i, ∑ k, S i k * x i ^ 2 = x ⬝ᵥ x := by
    simp only [← sum_mul, h1, one_mul, dotProduct, sq]
  have h3 : ∑ i, ∑ k, S i k * x k ^ 2 = x ⬝ᵥ x := by
    rw [sum_comm, ← h2]
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by
      rw [show S k i = S i k from hS.apply i k]
  have h4 : x ⬝ᵥ S *ᵥ x = ∑ i, ∑ k, S i k * (x i * x k) := by
    simp only [dotProduct, mulVec, mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
  calc _ = ∑ i, ∑ k, (S i k * x i ^ 2 + S i k * x k ^ 2 - 2 * (S i k * (x i * x k))) :=
        sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
    _ = _ := by
        simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum]
        rw [h2, h3, h4]; ring

omit [DecidableEq V] in
private theorem card_sub_one_le_finrank_ker :
    Fintype.card V - 1 ≤
      Module.finrank ℝ (LinearMap.ker (∑ i, LinearMap.proj i : (V → ℝ) →ₗ[ℝ] ℝ)) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (∑ i, LinearMap.proj i : (V → ℝ) →ₗ[ℝ] ℝ)
  have h2 := Submodule.finrank_le (LinearMap.range (∑ i, LinearMap.proj i : (V → ℝ) →ₗ[ℝ] ℝ))
  rw [Module.finrank_fintype_fun_eq_card] at h1
  rw [Module.finrank_self] at h2
  omega

/-- The coordinates in decreasing order of a unit vector `x` with sum `0` and `σ₂ ≤ xᵀSx`, and the
lower bounds of `1 - σ₂` in terms of their successive differences. -/
private theorem exists_antitone_sequence [Nontrivial V] {S : Matrix V V ℝ} (hS : S.IsHermitian)
    (h0 : ∀ i j, 0 ≤ S i j) (h1 : ∀ i, ∑ j, S i j = 1) :
    ∃ X : ℕ → ℝ, ∑ i ∈ range (Fintype.card V), X i = 0 ∧
      ∑ i ∈ range (Fintype.card V), X i ^ 2 = 1 ∧
      measureOfIrreducibility S * ∑ j ∈ range (Fintype.card V - 1), (X j - X (j + 1)) ^ 2 ≤
        1 - hS.eigenvalues₀ ⟨1, Fintype.one_lt_card⟩ ∧
      (1 / 2 ≤ measureOfIrreducibility S →
        measureOfIrreducibility S * ∑ j ∈ range (Fintype.card V - 1), (X j - X (j + 1)) ^ 2 +
          (2 * measureOfIrreducibility S - 1) *
            ∑ j ∈ range (Fintype.card V - 2), (X j - X (j + 1)) * (X (j + 1) - X (j + 2)) ≤
        1 - hS.eigenvalues₀ ⟨1, Fintype.one_lt_card⟩) := by
  obtain ⟨x, hxU, hx1, hx⟩ := hS.exists_eigenvalues₀_le ⟨1, Fintype.one_lt_card⟩ _
    card_sub_one_le_finrank_ker
  have hx0 : ∑ i, x i = 0 := by simpa using hxU
  -- The coordinates of `x` in decreasing order.
  let e₀ := (Fintype.equivFin V).symm
  let e : Fin (Fintype.card V) ≃ V := (Tuple.sortDesc (x ∘ e₀)).trans e₀
  have he : Antitone (x ∘ e) := Tuple.antitone_sortDesc (x ∘ e₀)
  let X : ℕ → ℝ := fun j => if h : j < Fintype.card V then x (e ⟨j, h⟩) else 0
  have hXe : ∀ i : Fin (Fintype.card V), X i = x (e i) := fun i => dite_eq_left i.2
  have hX : ∀ j, j + 1 < Fintype.card V → X (j + 1) ≤ X j := by
    intro j hj
    rw [show X (j + 1) = x (e ⟨j + 1, hj⟩) from hXe ⟨j + 1, hj⟩,
      show X j = x (e ⟨j, by omega⟩) from hXe ⟨j, by omega⟩]
    exact he (Fin.mk_le_mk.2 (Nat.le_succ j))
  let T : Fin (Fintype.card V) → Fin (Fintype.card V) → ℝ := fun i k => S (e i) (e k)
  have hT : ∀ i k, T i k = T k i := fun i k => (hS.apply (e i) (e k)).symm
  have hT0 : ∀ i k, 0 ≤ T i k := fun i k => h0 _ _
  have hT1 : ∀ i, ∑ k, T i k = 1 := fun i => (Equiv.sum_comp e fun k => S (e i) k).trans (h1 _)
  have hform : ∑ i : Fin (Fintype.card V), ∑ k : Fin (Fintype.card V), T i k * (X i - X k) ^ 2 =
      2 * (1 - x ⬝ᵥ S *ᵥ x) := by
    rw [← hx1, ← sum_mul_sub_sq hS h1, ← Equiv.sum_comp e]
    refine sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp e]
    exact sum_congr rfl fun k _ => by rw [hXe, hXe]
  have hcut : ∀ j, j + 1 < Fintype.card V → measureOfIrreducibility S ≤ cut T 0 j := by
    intro j hj
    let M : Finset V := univ.filter fun v => (e.symm v : ℕ) ≤ j
    have hM1 : M.Nonempty := ⟨e ⟨j, by omega⟩, by simp [M]⟩
    have hM2 : M ≠ univ := fun h => by
      have : e ⟨j + 1, hj⟩ ∈ M := h ▸ mem_univ _
      simp [M] at this
    refine (ciInf_le (bddBelow_range_cut S) ⟨M, hM1, hM2⟩).trans_eq ?_
    simp only [M, compl_filter, sum_filter, cut]
    rw [← Equiv.sum_comp e]
    refine sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp e]
    simp only [Equiv.symm_apply_apply, not_le, add_zero, T]
    split_ifs with h
    · simp [h]
    · simp [h]
  have hmain := (sum_cut_le hT hT0 hX).trans_eq hform
  have hd : ∀ j, j + 1 < Fintype.card V → 0 ≤ X j - X (j + 1) := fun j hj => sub_nonneg.2 (hX j hj)
  have hP : measureOfIrreducibility S * ∑ j ∈ range (Fintype.card V - 1), (X j - X (j + 1)) ^ 2 ≤
      ∑ j ∈ range (Fintype.card V - 1), cut T 0 j * (X j - X (j + 1)) ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hcut j ?_) (sq_nonneg _)
    have := mem_range.1 hj; omega
  refine ⟨X, ?_, ?_, ?_, fun hμ => ?_⟩
  · rw [sum_range]
    exact (sum_congr rfl fun i _ => hXe i).trans ((Equiv.sum_comp e x).trans hx0)
  · rw [sum_range, ← hx1, dotProduct, ← Equiv.sum_comp e]
    exact sum_congr rfl fun i _ => by rw [hXe, sq]
  · have hR : 0 ≤ ∑ j ∈ range (Fintype.card V - 2),
        cut T 1 j * ((X j - X (j + 1)) * (X (j + 1) - X (j + 2))) :=
      sum_nonneg fun j hj => by
        have := mem_range.1 hj
        exact mul_nonneg (cut_nonneg hT0 1 j) (mul_nonneg (hd j (by omega)) (hd (j + 1) (by omega)))
    linarith
  · have hR : (2 * measureOfIrreducibility S - 1) *
        ∑ j ∈ range (Fintype.card V - 2), (X j - X (j + 1)) * (X (j + 1) - X (j + 2)) ≤
        2 * ∑ j ∈ range (Fintype.card V - 2),
          cut T 1 j * ((X j - X (j + 1)) * (X (j + 1) - X (j + 2))) := by
      rw [mul_sum, mul_sum]
      refine sum_le_sum fun j hj => ?_
      have := mem_range.1 hj
      rw [← mul_assoc 2]
      refine mul_le_mul_of_nonneg_right ?_
        (mul_nonneg (hd j (by omega)) (hd (j + 1) (by omega)))
      have h2 := cut_add_cut_le hT hT0 hT1 (j := j) (by omega)
      have h3 := hcut j (by omega)
      have h4 := hcut (j + 1) (by omega)
      linarith
    linarith

/-- **Fiedler's first bound** (`fiedler1972:1`): if `S` is symmetric and stochastic with `n ≥ 2`
rows, with eigenvalues `σ₁ ≥ σ₂ ≥ …`, then `1 - σ₂ ≥ 2 (1 - cos (π / n)) μ(S)`.

The proof orders the coordinates of a vector and compares its form with the form of the path; it is
not taken from the source, which was not read. -/
theorem two_mul_one_sub_cos_mul_le [Nontrivial V] {S : Matrix V V ℝ} (hS : S.IsHermitian)
    (h0 : ∀ i j, 0 ≤ S i j) (h1 : ∀ i, ∑ j, S i j = 1) :
    2 * (1 - cos (π / Fintype.card V)) * measureOfIrreducibility S ≤
      1 - hS.eigenvalues₀ ⟨1, Fintype.one_lt_card⟩ := by
  obtain ⟨X, hX0, hX1, h, -⟩ := exists_antitone_sequence hS h0 h1
  have h2 := wirtinger_path (Fintype.card V) X hX0
  rw [hX1, mul_one] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 (measureOfIrreducibility_nonneg h0)
  linarith

/-- **Fiedler's second bound** (`fiedler1972:2`): if `S` is symmetric and stochastic with `n ≥ 2`
rows, with eigenvalues `σ₁ ≥ σ₂ ≥ …`, and `μ = μ(S)`, then
`1 - σ₂ ≥ 1 - 2 (1 - μ) cos (π / n) - (2 μ - 1) cos (2π / n)`.

The proof orders the coordinates of a vector and compares its form with the forms of the path and of
the cycle `0, 2, 4, …, 5, 3, 1`; it is not taken from the source, which was not read. -/
theorem one_sub_two_mul_le [Nontrivial V] {S : Matrix V V ℝ} (hS : S.IsHermitian)
    (h0 : ∀ i j, 0 ≤ S i j) (h1 : ∀ i, ∑ j, S i j = 1) :
    1 - 2 * (1 - measureOfIrreducibility S) * cos (π / Fintype.card V) -
        (2 * measureOfIrreducibility S - 1) * cos (2 * π / Fintype.card V) ≤
      1 - hS.eigenvalues₀ ⟨1, Fintype.one_lt_card⟩ := by
  set c := cos (π / Fintype.card V) with hc
  set μ := measureOfIrreducibility S with hμ
  have hn : 2 ≤ Fintype.card V := Fintype.one_lt_card
  have hn' : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hc0 : 0 ≤ c := cos_nonneg_of_neg_pi_div_two_le_of_le
    (by have : 0 ≤ π / Fintype.card V := by positivity
        linarith [pi_pos])
    (div_le_div_of_nonneg_left pi_pos.le two_pos hn')
  by_cases hcase : (2 * μ - 1) * c ≤ 0
  · -- The second bound is weaker than the first.
    have h2 : cos (2 * π / Fintype.card V) = 2 * c ^ 2 - 1 := by rw [mul_div_assoc, cos_two_mul]
    have h3 := two_mul_one_sub_cos_mul_le hS h0 h1
    have h4 := mul_nonneg_of_nonpos_of_nonpos hcase (by linarith [cos_le_one (π / Fintype.card V)] :
      c - 1 ≤ 0)
    rw [← hc, ← hμ] at h3
    rw [h2]
    nlinarith
  · have hμ1 : μ ≤ 1 := measureOfIrreducibility_le_one h0 h1
    have hμ2 : 1 / 2 ≤ μ := by
      by_contra h
      exact hcase (mul_nonpos_of_nonpos_of_nonneg (by linarith) hc0)
    have hn3 : 3 ≤ Fintype.card V := by
      by_contra h
      have h2 : Fintype.card V = 2 := by omega
      exact hcase (by rw [hc, h2, Nat.cast_ofNat, cos_pi_div_two, mul_zero])
    obtain ⟨X, hX0, hX1, -, h⟩ := exists_antitone_sequence hS h0 h1
    have h := h hμ2
    rw [← hμ] at h
    have hP := wirtinger_path (Fintype.card V) X hX0
    obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 3 := ⟨Fintype.card V - 3, by omega⟩
    have hZ := wirtinger_interleave m X (by rwa [hm] at hX0)
    rw [← hm, hX1, mul_one] at hZ
    rw [hX1, mul_one, ← hc] at hP
    -- The form of the cycle in terms of the successive differences.
    have hZ2 : (X 0 - X 1) ^ 2 + (X (m + 1) - X (m + 2)) ^ 2 +
        ∑ j ∈ range (m + 1), (X j - X (j + 2)) ^ 2 =
        2 * ∑ j ∈ range (Fintype.card V - 1), (X j - X (j + 1)) ^ 2 +
        2 * ∑ j ∈ range (Fintype.card V - 2), (X j - X (j + 1)) * (X (j + 1) - X (j + 2)) := by
      have h2 := sum_range_succ (fun j => (X j - X (j + 1)) ^ 2) (m + 1)
      have h3 := sum_range_succ' (fun j => (X j - X (j + 1)) ^ 2) (m + 1)
      have h4 : ∑ j ∈ range (m + 1), (X j - X (j + 2)) ^ 2 =
          ∑ j ∈ range (m + 1), (X j - X (j + 1)) ^ 2 +
          ∑ j ∈ range (m + 1), (X (j + 1) - X (j + 1 + 1)) ^ 2 +
          2 * ∑ j ∈ range (m + 1), (X j - X (j + 1)) * (X (j + 1) - X (j + 2)) := by
        rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun j _ => by ring
      rw [hm, show m + 3 - 1 = m + 1 + 1 by omega, show m + 3 - 2 = m + 1 by omega, h4]
      simp only [zero_add] at h3
      linarith
    have h5 := mul_le_mul_of_nonneg_left hP (sub_nonneg.2 hμ1)
    have h6 := mul_le_mul_of_nonneg_left hZ (sub_nonneg.2 hμ2)
    rw [hZ2] at h6
    linarith

end External.Fiedler1972
