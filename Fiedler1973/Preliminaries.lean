module

public import Fiedler1973.Defs
public import Fiedler1973.External.Courant.MinMax

/-! # Section 2: notation and conventions

The second smallest eigenvalue of a positive semidefinite matrix with zero row sums is the minimum of
`xᵀMx` over the set `W` of the unit vectors orthogonal to `e` (`secondSmallestEigenvalue_isLeast`),
and in particular `a(G)` is the minimum of `xᵀA(G)x` over `W` (`algebraicConnectivity_isLeast`). -/

@[expose] public section

open Matrix Finset

namespace Fiedler1973

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- **Section 2, p. 298** (`sec2:eigenvector`): a square matrix with zero row sums has the
eigenvalue `0`, and `e` is a corresponding eigenvector. -/
theorem hasEigenvector_one [DecidableEq V] [Nonempty V] {M : Matrix V V ℝ}
    (hM : ∀ i, ∑ k, M i k = 0) : Module.End.HasEigenvector (toLin' M) 0 1 := by
  sorry

/-- **Section 2, p. 299, and equation (3)** (`sec2:courant`): if a positive semidefinite matrix `M`
satisfies `Me = 0`, its second smallest eigenvalue is `min xᵀMx` over `x ∈ W`. -/
theorem secondSmallestEigenvalue_isLeast [Nontrivial V] {M : Matrix V V ℝ} (hM : M.PosSemidef)
    (hMe : M *ᵥ 1 = 0) :
    IsLeast ((fun x => x ⬝ᵥ M *ᵥ x) '' W V) (secondSmallestEigenvalue hM.isHermitian) := by
  sorry

/-- The algebraic connectivity in terms of any instances. -/
theorem algebraicConnectivity_eq [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    algebraicConnectivity G = secondSmallestEigenvalue (G.isHermitian_lapMatrix ℝ) := by
  sorry

/-- **Section 2, p. 299** (`sec2:min`): `a(G) = min xᵀA(G)x` over `x ∈ W`. -/
theorem algebraicConnectivity_isLeast [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsLeast ((fun x => x ⬝ᵥ G.lapMatrix ℝ *ᵥ x) '' W V) (algebraicConnectivity G) := by
  sorry

end Fiedler1973
