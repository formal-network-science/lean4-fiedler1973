module

public import Fiedler1973.Preliminaries
public import Fiedler1973.External.PerronFrobenius.Simple

/-! # Section 1: `a(G) = 0` exactly when `G` is not connected -/

@[expose] public section

open Matrix Finset SimpleGraph

namespace Fiedler1973

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The matrix `(n - 1) I - A(G)`, to which the paper applies the Perron–Frobenius theorem, is
irreducible when `G` is connected. -/
theorem isIrreducible_sub_lapMatrix [Nontrivial V] (hG : G.Connected) :
    ((Fintype.card V - 1 : ℝ) • (1 : Matrix V V ℝ) - G.lapMatrix ℝ).IsIrreducible := by
  have hoff (i j : V) (h : i ≠ j) :
      ((Fintype.card V - 1 : ℝ) • (1 : Matrix V V ℝ) - G.lapMatrix ℝ) i j =
        if G.Adj i j then 1 else 0 := by
    rw [Matrix.sub_apply, (lapMatrix_entries G).1 i j h]
    by_cases hij : G.Adj i j <;> simp [h, hij]
  refine ⟨fun i j => ?_, ?_⟩
  · rcases eq_or_ne i j with rfl | h
    · have h1 : (G.degree i : ℝ) + 1 ≤ Fintype.card V := by exact_mod_cast G.degree_lt_card_verts i
      rw [Matrix.sub_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one,
        (lapMatrix_entries G).2]
      linarith
    · rw [hoff i j h]
      positivity
  · let _ := toQuiver ((Fintype.card V - 1 : ℝ) • (1 : Matrix V V ℝ) - G.lapMatrix ℝ)
    have hedge {i j : V} (h : G.Adj i j) : Nonempty (i ⟶ j) :=
      ⟨⟨by rw [hoff i j h.ne, ite_eq_left h]; exact one_pos⟩⟩
    have hwalk {i j : V} (p : G.Walk i j) : Nonempty (Quiver.Path i j) := by
      induction p with
      | nil => exact ⟨.nil⟩
      | cons h _ ih =>
        obtain ⟨a⟩ := hedge h
        obtain ⟨q⟩ := ih
        exact ⟨a.toPath.comp q⟩
    intro i j
    obtain ⟨k, hk⟩ := hG.preconnected.exists_adj_of_nontrivial i
    obtain ⟨a⟩ := hedge hk
    obtain ⟨q⟩ := hwalk (hG.preconnected k j).some
    exact ⟨a.toPath.comp q, by simp⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- **Section 1, p. 298** (`intro:zero`): `a(G) = 0` if and only if `G` is not connected. The paper
derives both directions from the Perron–Frobenius theorem, applied to `(n - 1) I - A(G)`. For a
connected graph it gives that `0` is a simple eigenvalue. It says nothing directly about a graph that
is not connected, whose matrix is reducible: there the vector `e` of a component, less its mean, is a
second eigenvector for `0`. -/
theorem algebraicConnectivity_eq_zero_iff [Finite V] [Nontrivial V] :
    algebraicConnectivity G = 0 ↔ ¬ G.Connected := by
  classical
  have := Fintype.ofFinite V
  constructor
  · intro h hG
    obtain ⟨⟨x, ⟨hx1, hxe⟩, hx⟩, -⟩ := algebraicConnectivity_isLeast G
    rw [h] at hx
    have hLx : G.lapMatrix ℝ *ᵥ x = 0 :=
      (lapMatrix_properties G).2.2.2.dotProduct_mulVec_zero_iff.1 (by simpa using hx)
    obtain ⟨c, rfl⟩ := External.PerronFrobenius.eigenvector_unique
      (isIrreducible_sub_lapMatrix G hG) (v := 1) (fun _ => one_pos) (r := Fintype.card V - 1)
      (by rw [sub_mulVec, smul_mulVec, one_mulVec, G.lapMatrix_mulVec_one_eq_zero ℝ, sub_zero])
      (w := x) (by rw [sub_mulVec, smul_mulVec, one_mulVec, hLx, sub_zero])
    have hc : c = 0 := by simpa [smul_dotProduct] using hxe
    simp [hc] at hx1
  · intro hG
    refine le_antisymm ?_ (algebraicConnectivity_nonneg G)
    have hG' : ¬ G.Preconnected := fun h => hG ⟨h⟩
    simp only [Preconnected, not_forall] at hG'
    obtain ⟨u, w, huw⟩ := hG'
    -- the vector `e` of the component of `u`, less its mean
    let z : V → ℝ := fun i => if G.Reachable u i then 1 else 0
    let c : ℝ := (∑ i, z i) / Fintype.card V
    have hy : (z - c • 1) ⬝ᵥ 1 = 0 := by
      have : (Fintype.card V : ℝ) ≠ 0 := by simp
      rw [sub_dotProduct, smul_dotProduct, dotProduct_one, dotProduct_one]
      simp only [Pi.one_apply, sum_const, card_univ, nsmul_eq_mul, mul_one, smul_eq_mul, c]
      field_simp
      ring
    have hL : G.lapMatrix ℝ *ᵥ (z - c • 1) = 0 := by
      rw [mulVec_sub, mulVec_smul, G.lapMatrix_mulVec_one_eq_zero ℝ, smul_zero, sub_zero,
        lapMatrix_mulVec_eq_zero_iff_forall_reachable]
      intro i j hij
      simp only [z]
      exact if_congr ⟨fun h => h.trans hij, fun h => h.trans hij.symm⟩ rfl rfl
    have h := algebraicConnectivity_mul_le G hy
    rw [hL, dotProduct_zero] at h
    refine nonpos_of_mul_nonpos_left h (lt_of_le_of_ne (sum_nonneg fun i _ => mul_self_nonneg _)
      fun h0 => ?_)
    have h0' := dotProduct_self_eq_zero.1 h0.symm
    have hu := congrFun h0' u
    have hw := congrFun h0' w
    simp only [z, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, Reachable.refl, ite_true, ite_eq_right huw,
      Pi.zero_apply, smul_eq_mul] at hu hw
    linarith

end Fiedler1973
