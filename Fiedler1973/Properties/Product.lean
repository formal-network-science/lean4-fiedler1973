module

public import Fiedler1973.Introduction
public import Fiedler1973.External.MacDuffee1933.KroneckerSum

/-! # Section 3: 3.4, the product of two graphs -/

@[expose] public section

open Matrix Finset Kronecker SimpleGraph

namespace Fiedler1973

variable {V₁ V₂ : Type*}

/-- **Proof of 3.4** (`3.4:matrix`): `A(G₁ × G₂) = A(G₁) × I₂ + I₁ × A(G₂)`. -/
theorem lapMatrix_boxProd [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    [DecidableRel (G₁ □ G₂).Adj] :
    (G₁ □ G₂).lapMatrix ℝ =
      G₁.lapMatrix ℝ ⊗ₖ (1 : Matrix V₂ V₂ ℝ) + (1 : Matrix V₁ V₁ ℝ) ⊗ₖ G₂.lapMatrix ℝ := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [lapMatrix, degMatrix, Matrix.sub_apply, Matrix.add_apply, diagonal_apply,
    adjMatrix_apply, kroneckerMap_apply, degree_boxProd, boxProd_adj, Prod.mk.injEq]
  rcases eq_or_ne i k with rfl | hik <;> rcases eq_or_ne j l with rfl | hjl <;> simp [*]

/-- The roots of the characteristic polynomial of a symmetric matrix with `n ≥ 2` rows are its
smallest eigenvalue, its second smallest eigenvalue `λ₂`, and others that are at least `λ₂`. -/
private theorem exists_roots_charpoly_eq {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) :
    ∃ t : Multiset ℝ, M.charpoly.roots =
        hM.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ ::ₘ
          secondSmallestEigenvalue hM ::ₘ t ∧
      hM.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ ≤
        secondSmallestEigenvalue hM ∧
      ∀ c ∈ t, secondSmallestEigenvalue hM ≤ c := by
  have hc : 1 < Fintype.card V := Fintype.one_lt_card
  set i₁ : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
    with h₁
  set i₂ : Fin (Fintype.card V) := ⟨Fintype.card V - 2, Nat.sub_lt Fintype.card_pos two_pos⟩
    with h₂
  have hne : i₂ ≠ i₁ := by simp only [h₁, h₂, ne_eq, Fin.mk.injEq]; omega
  have hmem : i₂ ∈ univ.erase i₁ := mem_erase.2 ⟨hne, mem_univ _⟩
  refine ⟨((univ.erase i₁).erase i₂).val.map hM.eigenvalues₀, ?_, ?_, ?_⟩
  · rw [secondSmallestEigenvalue, ← Multiset.map_cons, ← insert_val_of_notMem (notMem_erase _ _),
      insert_erase hmem, ← Multiset.map_cons, ← insert_val_of_notMem (notMem_erase _ _),
      insert_erase (mem_univ _), hM.roots_charpoly_eq_eigenvalues₀]
    rfl
  · exact hM.eigenvalues₀_antitone (Fin.le_def.2 (by simp only [h₁]; omega))
  · intro c hc
    obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 hc
    have hj' := mem_erase.1 (show j ∈ (univ.erase i₁).erase i₂ from hj)
    have h1 : (j : ℕ) ≠ i₂ := fun h => hj'.1 (Fin.ext h)
    have h2 : (j : ℕ) ≠ i₁ := fun h => (mem_erase.1 hj'.2).1 (Fin.ext h)
    refine hM.eigenvalues₀_antitone (Fin.le_def.2 ?_)
    have := j.2
    simp only [h₁, h₂] at h1 h2 ⊢
    omega

/-- The second smallest element of a multiset of real numbers is determined by the multiset. -/
private theorem second_unique {a b a' b' : ℝ} {t t' : Multiset ℝ}
    (h : a ::ₘ b ::ₘ t = a' ::ₘ b' ::ₘ t') (hab : a ≤ b) (hab' : a' ≤ b')
    (ht : ∀ c ∈ t, b ≤ c) (ht' : ∀ c ∈ t', b' ≤ c) : b = b' := by
  have key {a b a' b' : ℝ} {t t' : Multiset ℝ} (h : a ::ₘ b ::ₘ t = a' ::ₘ b' ::ₘ t')
      (hab' : a' ≤ b') (ht : ∀ c ∈ t, b ≤ c) : b ≤ b' := by
    by_contra! hlt
    have h1 := congrArg (fun s => (s.filter (· < b)).card) h
    have h2 : t.filter (· < b) = 0 := Multiset.filter_eq_nil.2 fun c hc => (ht c hc).not_gt
    simp only [Multiset.filter_cons, lt_irrefl, h2, hlt, hab'.trans_lt hlt, ite_true, ite_false,
      Multiset.card_add, Multiset.card_singleton, Multiset.card_zero] at h1
    split_ifs at h1 <;> · simp at h1; omega
  exact le_antisymm (key h hab' ht) (key h.symm hab ht')

/-- **3.4** (`3.4`): `a(G₁ × G₂) = min (a(G₁), a(G₂))`. -/
theorem theorem3_4 [Finite V₁] [Finite V₂] [Nontrivial V₁] [Nontrivial V₂] (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) :
    algebraicConnectivity (G₁ □ G₂) =
      min (algebraicConnectivity G₁) (algebraicConnectivity G₂) := by
  classical
  have := Fintype.ofFinite V₁
  have := Fintype.ofFinite V₂
  simp only [algebraicConnectivity_eq]
  obtain ⟨t, ht, hle, htl⟩ := exists_roots_charpoly_eq ((G₁ □ G₂).isHermitian_lapMatrix ℝ)
  obtain ⟨t₁, ht₁, hle₁, htl₁⟩ := exists_roots_charpoly_eq (G₁.isHermitian_lapMatrix ℝ)
  obtain ⟨t₂, ht₂, hle₂, htl₂⟩ := exists_roots_charpoly_eq (G₂.isHermitian_lapMatrix ℝ)
  rw [smallest_eigenvalue_eq_zero] at ht₁ ht₂ ht hle hle₁ hle₂
  set a₁ := secondSmallestEigenvalue (G₁.isHermitian_lapMatrix ℝ)
  set a₂ := secondSmallestEigenvalue (G₂.isHermitian_lapMatrix ℝ)
  set a := secondSmallestEigenvalue ((G₁ □ G₂).isHermitian_lapMatrix ℝ)
  -- the eigenvalues of `A(G₁ × G₂)` are the sums of an eigenvalue of `A(G₁)` and one of `A(G₂)`
  rw [lapMatrix_boxProd, External.MacDuffee1933.roots_charpoly_kroneckerSum
    (G₁.isHermitian_lapMatrix ℝ) (G₂.isHermitian_lapMatrix ℝ), ht₁, ht₂] at ht
  simp only [Multiset.cons_product, Multiset.product_cons, Multiset.map_add, Multiset.map_map,
    Multiset.map_cons, Function.comp_def, add_zero, zero_add, Multiset.map_id'] at ht
  have hr : ∀ c ∈ t₁ + ((a₁ + a₂) ::ₘ Multiset.map (fun x => x + a₂) t₁ +
      (t₂ + (Multiset.map (fun x => a₁ + x) t₂ +
        Multiset.map (fun x : ℝ × ℝ => x.1 + x.2) (t₁ ×ˢ t₂)))), min a₁ a₂ ≤ c := by
    intro c hc
    simp only [Multiset.mem_add, Multiset.mem_cons, Multiset.mem_map, Multiset.mem_product,
      Prod.exists] at hc
    rcases hc with h | (rfl | ⟨x, h, rfl⟩) | h | ⟨x, h, rfl⟩ | ⟨x, y, ⟨h, h'⟩, rfl⟩
    · exact (min_le_left _ _).trans (htl₁ c h)
    · exact (min_le_left _ _).trans (le_add_of_nonneg_right hle₂)
    · exact (min_le_right _ _).trans (le_add_of_nonneg_left (hle₁.trans (htl₁ x h)))
    · exact (min_le_right _ _).trans (htl₂ c h)
    · exact (min_le_left _ _).trans (le_add_of_nonneg_right (hle₂.trans (htl₂ x h)))
    · exact (min_le_left _ _).trans ((htl₁ x h).trans
        (le_add_of_nonneg_right (hle₂.trans (htl₂ y h'))))
  -- the least of them after `0` is the smaller of `a(G₁)` and `a(G₂)`
  rcases le_total a₁ a₂ with h | h
  · rw [min_eq_left h] at hr ⊢
    refine second_unique (a := 0) (a' := 0) (t := t) (t' := a₂ ::ₘ _) (ht.symm.trans ?_) hle hle₁
      htl (Multiset.forall_mem_cons.2 ⟨h, hr⟩)
    simp only [← Multiset.singleton_add]
    abel
  · rw [min_eq_right h] at hr ⊢
    refine second_unique (a := 0) (a' := 0) (t := t) (t' := a₁ ::ₘ _) (ht.symm.trans ?_) hle hle₂
      htl (Multiset.forall_mem_cons.2 ⟨h, hr⟩)
    simp only [← Multiset.singleton_add]
    abel

end Fiedler1973
