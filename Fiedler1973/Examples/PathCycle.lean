module

public import Fiedler1973.Preliminaries
public import Fiedler1973.Basic.Analysis.DiscreteWirtinger

/-! # Section 4: 4.4, the algebraic connectivity of the path and of the circuit

The forms `xᵀA(G)x` of the path and of the circuit are the sums of the squares of the successive
differences, so that the discrete Wirtinger inequalities bound `a(G)` from below. The values are
attained at the eigenvectors `(cos ((2k + 1)π / (2n)))ₖ` of the path and `(cos (2πk / n))ₖ` of the
circuit. -/

@[expose] public section

open Matrix Finset Real SimpleGraph

namespace Fiedler1973

/-- A nonzero eigenvalue `l` of `A(G)` with `l xᵀx ≤ xᵀA(G)x` for the vectors `x` orthogonal to `e`
is `a(G)`. -/
theorem algebraicConnectivity_eq_of_eigenvector {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj] {l : ℝ} (hl : l ≠ 0) {v : V → ℝ}
    (hv : v ≠ 0) (hGv : G.lapMatrix ℝ *ᵥ v = l • v)
    (hle : ∀ x : V → ℝ, ∑ i, x i = 0 → l * ∑ i, x i ^ 2 ≤ x ⬝ᵥ G.lapMatrix ℝ *ᵥ x) :
    algebraicConnectivity G = l := by
  refine (algebraicConnectivity_isLeast G).unique ⟨?_, ?_⟩
  · have hv1 : v ⬝ᵥ 1 = 0 := by
      have h1 : (1 : V → ℝ) ⬝ᵥ G.lapMatrix ℝ *ᵥ v = 0 := by
        rw [dotProduct_mulVec, ← mulVec_transpose, G.isSymm_lapMatrix (R := ℝ),
          G.lapMatrix_mulVec_one_eq_zero ℝ, zero_dotProduct]
      rw [hGv, dotProduct_smul, smul_eq_mul, dotProduct_comm] at h1
      exact (mul_eq_zero.1 h1).resolve_left hl
    have hpos : 0 < v ⬝ᵥ v := lt_of_le_of_ne (sum_nonneg fun i _ => mul_self_nonneg _)
      fun h => hv (dotProduct_self_eq_zero.1 h.symm)
    have h1 : ((√(v ⬝ᵥ v))⁻¹ • v) ⬝ᵥ ((√(v ⬝ᵥ v))⁻¹ • v) = 1 := by
      rw [smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul, ← mul_inv,
        Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
    refine ⟨(√(v ⬝ᵥ v))⁻¹ • v, ⟨h1, by rw [smul_dotProduct, hv1, smul_zero]⟩, ?_⟩
    change _ ⬝ᵥ _ = l
    rw [mulVec_smul, hGv, smul_comm, dotProduct_smul, h1, smul_eq_mul, mul_one]
  · rintro _ ⟨x, ⟨hx1, hx0⟩, rfl⟩
    have h1 := hle x (by simpa [dotProduct] using hx0)
    have h2 : ∑ i, x i ^ 2 = 1 := by rw [← hx1]; exact sum_congr rfl fun i _ => sq _
    rwa [h2, mul_one] at h1

private theorem one_sub_cos_ne_zero {t : ℝ} (h0 : 0 < t) (h1 : t ≤ π) : 2 * (1 - cos t) ≠ 0 := by
  have := cos_lt_cos_of_nonneg_of_le_pi le_rfl h1 h0
  rw [cos_zero] at this
  exact (by linarith : 0 < 2 * (1 - cos t)).ne'

/-! ### The path -/

/-- The form of the path is the sum of the squares of the successive differences. -/
private theorem dotProduct_lapMatrix_pathGraph (m : ℕ) [DecidableRel (pathGraph (m + 1)).Adj]
    (X : ℕ → ℝ) :
    (fun i : Fin (m + 1) => X i) ⬝ᵥ (pathGraph (m + 1)).lapMatrix ℝ *ᵥ (fun i => X i) =
      ∑ j ∈ range m, (X j - X (j + 1)) ^ 2 := by
  have h1 : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      (if (i : ℕ) + 1 = j then (X i - X j) ^ 2 else 0) = ∑ j ∈ range m, (X j - X (j + 1)) ^ 2 := by
    rw [Fin.sum_univ_castSucc, sum_eq_zero (s := univ) (f := fun j : Fin (m + 1) =>
      if ((Fin.last m : Fin (m + 1)) : ℕ) + 1 = j then (X (Fin.last m) - X j) ^ 2 else 0)
      fun j _ => ite_eq_right (by have := j.2; simp only [Fin.val_last]; omega), add_zero,
      sum_range]
    refine sum_congr rfl fun i _ => ?_
    have h2 : ∀ j : Fin (m + 1), (i.castSucc : ℕ) + 1 = j ↔ i.succ = j := fun j => by
      simp [Fin.ext_iff]
    simp only [h2, sum_ite_eq, mem_univ, ite_true]
    simp
  have h3 : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      (if (j : ℕ) + 1 = i then (X i - X j) ^ 2 else 0) = ∑ j ∈ range m, (X j - X (j + 1)) ^ 2 := by
    rw [← h1, sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [← neg_sub, neg_sq]
  rw [dotProduct_lapMatrix_mulVec, div_eq_iff two_ne_zero, mul_two]
  nth_rw 1 [← h1]
  rw [← h3, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [pathGraph_adj]
  split_ifs <;> first | omega | simp

/-- The rows of the equation of an eigenvector of the path, for a sequence of the form
`(cos ((2k + 1)t))ₖ` whose terms of indices `m` and `m + 1` are equal. -/
private theorem lapMatrix_pathGraph_mulVec (m : ℕ) [DecidableRel (pathGraph (m + 1)).Adj] (t : ℝ)
    (ht : cos ((2 * m + 1) * t) = cos ((2 * (m + 1) + 1) * t)) :
    (pathGraph (m + 1)).lapMatrix ℝ *ᵥ (fun i => cos ((2 * (i : ℕ) + 1) * t)) =
      (2 * (1 - cos (2 * t))) • fun i : Fin (m + 1) => cos ((2 * (i : ℕ) + 1) * t) := by
  let X : ℕ → ℝ := fun k => cos ((2 * k + 1) * t)
  change (pathGraph (m + 1)).lapMatrix ℝ *ᵥ (fun i => X i) = _
  ext i
  have h1 : (∑ j : Fin (m + 1), if (i : ℕ) + 1 = j then X i - X j else 0) = X i - X (i + 1) := by
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 i.2) with hi | hi
    · rw [sum_eq_zero fun j _ => ite_eq_right (by have := j.2; omega), hi]
      simp only [X]; push_cast; rw [ht, sub_self]
    · rw [sum_eq_single_of_mem (⟨i + 1, by omega⟩ : Fin (m + 1)) (mem_univ _) fun j _ hj =>
        ite_eq_right fun h => hj (Fin.ext h.symm)]
      simp
  have h2 : (∑ j : Fin (m + 1), if (j : ℕ) + 1 = i then X i - X j else 0) =
      X i - cos ((2 * (i : ℕ) - 1) * t) := by
    rcases Nat.eq_zero_or_pos (i : ℕ) with hi | hi
    · rw [sum_eq_zero fun j _ => ite_eq_right (by omega), hi]
      simp [X]
    · rw [sum_eq_single_of_mem (⟨i - 1, by omega⟩ : Fin (m + 1)) (mem_univ _) fun j _ hj =>
        ite_eq_right fun h => hj (Fin.ext (by simp only; omega)), ite_eq_left (by simp only; omega)]
      simp only [X]; rw [Nat.cast_sub hi]; push_cast; ring_nf
  have h3 : ((pathGraph (m + 1)).lapMatrix ℝ *ᵥ (fun i => X i)) i =
      (X i - X (i + 1)) + (X i - cos ((2 * (i : ℕ) - 1) * t)) := by
    rw [← h1, ← h2, lapMatrix_mulVec_eq_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [pathGraph_adj]
    split_ifs <;> first | omega | simp
  have h4 : X (i + 1) + cos ((2 * (i : ℕ) - 1) * t) = 2 * cos (2 * t) * X i := by
    simp only [X]; push_cast
    rw [show (2 * ((i : ℕ) + 1 : ℝ) + 1) * t = (2 * (i : ℕ) + 1) * t + 2 * t by ring,
      show (2 * (i : ℕ) - 1 : ℝ) * t = (2 * (i : ℕ) + 1) * t - 2 * t by ring, cos_add, cos_sub]
    ring
  rw [h3, Pi.smul_apply, smul_eq_mul]
  change _ = 2 * (1 - cos (2 * t)) * X i
  linarith

/-- **4.4, path** (`4.4:path-a`): `a(G) = 2 (1 - cos (π / n))` for the path on `n ≥ 2` vertices. -/
theorem algebraicConnectivity_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    algebraicConnectivity (pathGraph n) = 2 * (1 - cos (π / n)) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have : Nontrivial (Fin (m + 1)) := Fin.nontrivial_iff_two_le.2 hn
  have hn0 : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  have hn2 : (2 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast hn
  set t : ℝ := π / (2 * (m + 1 : ℕ)) with ht
  have h2t : 2 * t = π / (m + 1 : ℕ) := by rw [ht]; field_simp
  have hnt : (m + 1 : ℝ) * (2 * t) = π := by rw [h2t]; push_cast; field_simp
  have ht0 : 0 < t := by positivity
  have h2tpi : 2 * t ≤ π / 2 := by
    rw [h2t]; exact div_le_div_of_nonneg_left pi_pos.le two_pos hn2
  rw [← h2t]
  refine algebraicConnectivity_eq_of_eigenvector _
    (one_sub_cos_ne_zero (by linarith) (by linarith [pi_pos]))
    (v := fun i => cos ((2 * (i : ℕ) + 1) * t)) (fun h => ?_)
    (lapMatrix_pathGraph_mulVec m t ?_) fun x hx => ?_
  · have h0 := congrFun h 0
    simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_add, one_mul, Pi.zero_apply] at h0
    exact (cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne' h0
  · rw [show (2 * m + 1 : ℝ) * t = π - t by rw [← hnt]; ring,
      show (2 * (m + 1) + 1 : ℝ) * t = t + π by rw [← hnt]; ring, cos_pi_sub, cos_add_pi]
  · obtain ⟨X, rfl⟩ : ∃ X : ℕ → ℝ, x = fun i : Fin (m + 1) => X i :=
      ⟨fun j => if h : j < m + 1 then x ⟨j, h⟩ else 0,
        funext fun i => by beta_reduce; rw [dite_eq_left i.2]⟩
    have h := wirtinger_path (m + 1) X (by rwa [sum_range])
    rwa [dotProduct_lapMatrix_pathGraph, h2t, ← sum_range fun i => X i ^ 2]

/-! ### The circuit -/

private theorem sum_ite_cycleGraph_adj (m : ℕ) [DecidableRel (cycleGraph (m + 3)).Adj]
    (i : Fin (m + 3)) (f : Fin (m + 3) → ℝ) :
    (∑ j, if (cycleGraph (m + 3)).Adj i j then f j else 0) = f (i - 1) + f (i + 1) := by
  have hne : i - 1 ≠ i + 1 := by
    simp only [ne_eq, sub_eq_iff_eq_add, add_assoc i, left_eq_add]
    exact ne_of_beq_false rfl
  rw [← sum_filter, ← sum_pair hne]
  refine sum_congr ?_ fun _ _ => rfl
  ext j
  rw [mem_filter, cycleGraph_adj, sub_eq_iff_eq_add', sub_eq_iff_eq_add', mem_insert, mem_singleton,
    eq_sub_iff_add_eq, eq_comm (a := i)]
  simp

/-- The form of the circuit is the sum of the squares of the successive differences. -/
private theorem dotProduct_lapMatrix_cycleGraph (m : ℕ) [DecidableRel (cycleGraph (m + 3)).Adj]
    (X : ℕ → ℝ) :
    (fun i : Fin (m + 3) => X i) ⬝ᵥ (cycleGraph (m + 3)).lapMatrix ℝ *ᵥ (fun i => X i) =
      ∑ j ∈ range (m + 2), (X j - X (j + 1)) ^ 2 + (X (m + 2) - X 0) ^ 2 := by
  have h1 : ∑ i : Fin (m + 3), (X i - X ↑(i - 1)) ^ 2 =
      ∑ i : Fin (m + 3), (X i - X ↑(i + 1)) ^ 2 := by
    rw [← Equiv.sum_comp (Equiv.addRight (1 : Fin (m + 3)))]
    refine sum_congr rfl fun i _ => ?_
    rw [Equiv.coe_addRight, add_sub_cancel_right, ← neg_sub, neg_sq]
  rw [dotProduct_lapMatrix_mulVec, div_eq_iff two_ne_zero]
  simp only [sum_ite_cycleGraph_adj, sum_add_distrib]
  rw [h1, ← mul_two, Fin.sum_univ_castSucc, sum_range]
  simp

private theorem lapMatrix_cycleGraph_mulVec (m : ℕ) [DecidableRel (cycleGraph (m + 3)).Adj] (t : ℝ)
    (ht : (m + 3) * t = 2 * π) :
    (cycleGraph (m + 3)).lapMatrix ℝ *ᵥ (fun i => cos ((i : ℕ) * t)) =
      (2 * (1 - cos t)) • fun i : Fin (m + 3) => cos ((i : ℕ) * t) := by
  have hmod : ∀ k : ℕ, cos ((k % (m + 3) : ℕ) * t) = cos (k * t) := fun k => by
    conv_rhs => rw [← Nat.mod_add_div k (m + 3)]
    push_cast
    rw [show ((k % (m + 3) : ℕ) + (m + 3) * (k / (m + 3) : ℕ) : ℝ) * t =
      (k % (m + 3) : ℕ) * t + (k / (m + 3) : ℕ) * (2 * π) by rw [← ht]; ring,
      cos_add_nat_mul_two_pi]
  ext i
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, (sub_add_cancel i 1).symm⟩
  have h1 : cos (((j + 1 : Fin (m + 3)) : ℕ) * t) = cos ((j : ℕ) * t + t) := by
    rw [show ((j + 1 : Fin (m + 3)) : ℕ) = ((j : ℕ) + 1) % (m + 3) by simp [Fin.val_add], hmod]
    push_cast; ring_nf
  have h2 : cos (((j + 1 + 1 : Fin (m + 3)) : ℕ) * t) = cos ((j : ℕ) * t + t + t) := by
    rw [show ((j + 1 + 1 : Fin (m + 3)) : ℕ) = ((j : ℕ) + 2) % (m + 3) by simp [Fin.val_add], hmod]
    push_cast; ring_nf
  rw [lapMatrix_mulVec_eq_sum, sum_ite_cycleGraph_adj, add_sub_cancel_right, Pi.smul_apply,
    smul_eq_mul, h1, h2, cos_add (_ + t) t]
  have h3 : cos ((j : ℕ) * t) = cos ((j : ℕ) * t + t) * cos t + sin ((j : ℕ) * t + t) * sin t := by
    rw [← cos_sub, add_sub_cancel_right]
  linarith

/-- **4.4, circuit** (`4.4:circuit-a`): `a(G) = 2 (1 - cos (2π / n))` for the circuit on `n ≥ 3`
vertices. -/
theorem algebraicConnectivity_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    algebraicConnectivity (cycleGraph n) = 2 * (1 - cos (2 * π / n)) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have : Nontrivial (Fin (m + 3)) := Fin.nontrivial_iff_two_le.2 (by omega)
  have hn3 : (3 : ℝ) ≤ (m + 3 : ℕ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (m + 3 : ℕ) := by linarith
  refine algebraicConnectivity_eq_of_eigenvector _ (one_sub_cos_ne_zero (by positivity) ?_)
    (v := fun i => cos ((i : ℕ) * (2 * π / (m + 3 : ℕ)))) (fun h => ?_)
    (lapMatrix_cycleGraph_mulVec m _ ?_) fun x hx => ?_
  · rw [div_le_iff₀ hn0]; nlinarith [pi_pos]
  · have h0 := congrFun h 0
    simp at h0
  · push_cast at hn0 ⊢; field_simp
  · obtain ⟨X, rfl⟩ : ∃ X : ℕ → ℝ, x = fun i : Fin (m + 3) => X i :=
      ⟨fun j => if h : j < m + 3 then x ⟨j, h⟩ else 0,
        funext fun i => by beta_reduce; rw [dite_eq_left i.2]⟩
    have h := wirtinger_cycle hn X (by rwa [sum_range])
    rwa [dotProduct_lapMatrix_cycleGraph, ← sum_range fun i => X i ^ 2]

end Fiedler1973
