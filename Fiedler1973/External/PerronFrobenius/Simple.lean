module

public import MarkovChains.PerronFrobenius.Basic

/-! # The Perron–Frobenius theorem

The part of the theorem that the paper uses on p. 298: the eigenvalue of an irreducible nonnegative
matrix that has a positive eigenvector is geometrically simple. -/

@[expose] public section

open Matrix

namespace External.PerronFrobenius

/-- **The Perron–Frobenius theorem** (`perron-frobenius`): an irreducible nonnegative matrix with a
positive eigenvector `v` for the eigenvalue `r` has no other eigenvectors for `r` than the multiples
of `v`. Proved from the uniqueness of the nonnegative eigenvector
(`Matrix.IsIrreducible.eigenvector_eq_smul` of lean4-markov-chains), applied to `w + t v`, which is
positive for large `t`. -/
theorem eigenvector_unique {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.IsIrreducible) {v : n → ℝ} (hv : ∀ i, 0 < v i) {r : ℝ}
    (hAv : A *ᵥ v = r • v) {w : n → ℝ} (hAw : A *ᵥ w = r • w) : ∃ c : ℝ, w = c • v := by
  have hr := eq_perronRoot_of_pos_eigenvector hA.nonneg hv hAv
  -- `t v` exceeds `-w` in every coordinate
  obtain ⟨o, ho⟩ := Finite.exists_max fun i => -w i / v i
  set t := -w o / v o + 1 with ht
  have hpos (i : n) : 0 < (w + t • v) i := by
    have h1 := (div_le_iff₀ (hv i)).1 (ho i)
    have h2 := hv i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ht]
    nlinarith
  obtain ⟨-, c, -, hc⟩ := hA.eigenvector_eq_smul hv (hr ▸ hAv) (fun i => (hpos i).le)
    (fun h => (hpos o).ne' (congrFun h o)) (μ := r)
    (by rw [mulVec_add, mulVec_smul, hAv, hAw, smul_add, smul_comm t r])
  exact ⟨c - t, by rw [sub_smul, ← hc, add_sub_cancel_right]⟩

end External.PerronFrobenius
