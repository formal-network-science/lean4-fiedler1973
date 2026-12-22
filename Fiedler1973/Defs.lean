module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.InformationTheory.Hamming

/-! # The definitions of the Challenge

The definitions that the Challenge states its theorems with, between the markers of
`scripts/sync_challenge_defs.py`, which copies them word for word into the Challenge,
`palomar/Fiedler1973/Challenge.lean`.

The matrix `A(G)` of the paper is Mathlib's Laplacian matrix `G.lapMatrix ℝ`, the graph `G₁ × G₂`
is the box product `G₁ □ G₂`, and the union, the intersection and the complement of graphs on one
set of vertices are the lattice operations of `SimpleGraph V`. This module imports only Mathlib. -/

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace Fiedler1973

open Matrix Real

/-- The set `W` of the vectors `x` with `xᵀx = 1` and `xᵀe = 0`, where `e = (1, …, 1)ᵀ`. -/
def W (V : Type*) [Fintype V] : Set (V → ℝ) :=
  {x | x ⬝ᵥ x = 1 ∧ x ⬝ᵥ 1 = 0}

/-- The second smallest eigenvalue `λ₂` of a real symmetric matrix with `n ≥ 2` rows, its
eigenvalues counted with multiplicity. Mathlib lists them in decreasing order, from the index `0`,
so that `λ₂` has the index `n - 2`. -/
noncomputable def secondSmallestEigenvalue {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) : ℝ :=
  hM.eigenvalues₀ ⟨Fintype.card V - 2, Nat.sub_lt Fintype.card_pos two_pos⟩

open Classical in
/-- The algebraic connectivity `a(G)`: the second smallest eigenvalue of the Laplacian matrix of
`G`. The paper defines it for `n ≥ 2` vertices. On `n ≤ 1` vertices its value here is `n`. For
`n = 1` this is the only value for which 3.6 holds for `K₁`, and for which `b(K₁) = 1 - a(K₁)` is
the largest eigenvalue `0` of the matrix of `K₁`, as 3.7 needs when `G` has a component of one
vertex. -/
noncomputable def algebraicConnectivity {V : Type*} [Finite V] (G : SimpleGraph V) : ℝ :=
  letI := Fintype.ofFinite V
  if _h : Nontrivial V then secondSmallestEigenvalue (G.isHermitian_lapMatrix ℝ) else Nat.card V

/-- The number `b(G) = n - a(Ḡ)`, where `Ḡ` is the complement of the graph `G` on `n` vertices. -/
noncomputable def complementaryConnectivity {V : Type*} [Finite V] (G : SimpleGraph V) : ℝ :=
  Nat.card V - algebraicConnectivity Gᶜ

/-- The edge connectivity `e(G)`: the least number of edges whose removal leaves a graph that is
not connected. -/
noncomputable def edgeConnectivity {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ F : Finset (Sym2 V), ↑F ⊆ G.edgeSet ∧ F.card = k ∧
    ¬ (G.deleteEdges (F : Set (Sym2 V))).Preconnected}

open Classical in
/-- The vertex connectivity `v(G)`: the least number of vertices whose removal, with the edges at
them, leaves a graph that is not connected; and `n - 1` for the complete graph on `n` vertices,
which has no such set of vertices. -/
noncomputable def vertexConnectivity {V : Type*} [Finite V] (G : SimpleGraph V) : ℕ :=
  if G = ⊤ then Nat.card V - 1
  else sInf {k | ∃ S : Finset V, S.card = k ∧ ¬ (G.induce (S : Set V)ᶜ).Preconnected}

/-- The constant `C₁ = 2 (cos (π / n) - cos (2π / n))` of 4.3. -/
noncomputable def C₁ (n : ℕ) : ℝ := 2 * (cos (π / n) - cos (2 * π / n))

/-- The constant `C₂ = 2 cos (π / n) (1 - cos (π / n))` of 4.3. -/
noncomputable def C₂ (n : ℕ) : ℝ := 2 * cos (π / n) * (1 - cos (π / n))

/-- The better of the two lower bounds of 4.3 for `a(G)`, with `q(G)` the maximum valency. -/
noncomputable def lowerBound {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  max (2 * edgeConnectivity G * (1 - cos (π / Fintype.card V)))
    (C₁ (Fintype.card V) * edgeConnectivity G - C₂ (Fintype.card V) * G.maxDegree)

/-- The graph of the `m`-dimensional cube: its `2 ^ m` vertices are the vectors of `m` bits, and two
of them are adjacent when they differ in exactly one bit. -/
def cube (m : ℕ) : SimpleGraph (Fin m → Bool) where
  Adj x y := hammingDist x y = 1
  symm.symm x y h := by rwa [hammingDist_comm]
  loopless.irrefl x h := by simp at h

instance (m : ℕ) : DecidableRel (cube m).Adj := fun x y =>
  inferInstanceAs (Decidable (hammingDist x y = 1))

end Fiedler1973
-- END SHARED DEFINITIONS
