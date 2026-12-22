module

public import Mathlib.Analysis.Matrix.Spectrum

/-! # The eigenvalues of `I - tM`

For a real symmetric matrix `M` with the eigenvalues `λ₀ ≥ λ₁ ≥ … ≥ λₙ₋₁` and `t ≥ 0`, the eigenvalues
of `I - tM`, in decreasing order, are `1 - t λₙ₋₁ ≥ … ≥ 1 - t λ₀`. -/

@[expose] public section

open Finset

namespace Matrix.IsHermitian

variable {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℝ}

private theorem roots_charpoly_one_sub_smul (hM : M.IsHermitian) (t : ℝ) :
    (1 - t • M).charpoly.roots = univ.val.map fun i => 1 - t * hM.eigenvalues i := by
  set P : Matrix n n ℝ := hM.eigenvectorUnitary.1
  have hP1 : P * star P = 1 := Unitary.mul_star_self_of_mem hM.eigenvectorUnitary.2
  have hP2 : star P * P = 1 := Unitary.star_mul_self_of_mem hM.eigenvectorUnitary.2
  have hM' : M = P * diagonal hM.eigenvalues * star P := hM.spectral_theorem
  have h1 : 1 - t • M = P * diagonal (fun i => 1 - t * hM.eigenvalues i) * star P := by
    have h2 : diagonal (fun i => 1 - t * hM.eigenvalues i) =
        (1 : Matrix n n ℝ) - t • diagonal hM.eigenvalues := by
      rw [← diagonal_one, ← diagonal_smul, diagonal_sub]
      rfl
    rw [h2, mul_sub, sub_mul, mul_one, hP1, mul_smul_comm, smul_mul_assoc, ← hM']
  have h3 : ∏ i, (Polynomial.X - Polynomial.C (1 - t * hM.eigenvalues i)) =
      ((univ.val.map fun i => 1 - t * hM.eigenvalues i).map
        fun a => Polynomial.X - Polynomial.C a).prod := by
    rw [Multiset.map_map]; rfl
  rw [h1, charpoly_mul_comm, ← mul_assoc, hP2, one_mul, charpoly_diagonal, h3,
    Polynomial.roots_multiset_prod_X_sub_C]

/-- The eigenvalues of `I - tM`, in decreasing order, for `t ≥ 0`. -/
theorem eigenvalues₀_one_sub_smul (hM : M.IsHermitian) {t : ℝ} (ht : 0 ≤ t)
    (hN : (1 - t • M).IsHermitian) (i : Fin (Fintype.card n)) :
    hN.eigenvalues₀ i = 1 - t * hM.eigenvalues₀ i.rev := by
  have hg : Antitone fun i : Fin (Fintype.card n) => 1 - t * hM.eigenvalues₀ i.rev :=
    fun i j hij => sub_le_sub_left
      (mul_le_mul_of_nonneg_left (hM.eigenvalues₀_antitone (Fin.rev_le_rev.2 hij)) ht) _
  refine congrFun (List.ofFn_inj.1 (List.Perm.eq_of_sortedGE
    hN.eigenvalues₀_antitone.sortedGE_ofFn hg.sortedGE_ofFn (Multiset.coe_eq_coe.1 ?_))) i
  have h1 := hN.roots_charpoly_eq_eigenvalues₀
  rw [roots_charpoly_one_sub_smul hM t] at h1
  rw [← Fin.univ_val_map, ← Fin.univ_val_map]
  refine Eq.trans h1.symm ?_
  have h2 (e : n ≃ Fin (Fintype.card n)) (f : Fin (Fintype.card n) → ℝ) :
      univ.val.map (fun i => f (e i)) = univ.val.map f := by
    rw [← Finset.map_univ_equiv e, Finset.map_val, Multiset.map_map]
    rfl
  exact (h2 ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm.trans Fin.revPerm)
    fun i => 1 - t * hM.eigenvalues₀ i.rev) ▸ (by
      simp only [Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_rev]
      rfl)

end Matrix.IsHermitian
