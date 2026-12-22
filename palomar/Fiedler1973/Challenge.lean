module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.InformationTheory.Hamming

/-! # Fiedler 1973: the statements of record

M. Fiedler, *Algebraic connectivity of graphs*, Czechoslovak Mathematical Journal 23 (98) (1973),
298–305, <https://doi.org/10.21136/CMJ.1973.101168>.

The numbered results of the paper, the theorem that `a(G) = 0` exactly when `G` is not connected, and
the remark after 3.5, with `sorry` proofs, in Mathlib's vocabulary. Graphs are finite simple graphs;
the matrix `A(G)` is Mathlib's Laplacian matrix `G.lapMatrix ℝ`. Three statements exclude a case in
which the printed one is false: 3.9 (one vertex of a complete graph), 3.11 (`p = q = 1`), and the
last assertion of 4.3 (`K₂`). In the table 4.4 the star has at least three
vertices, and the last entry of the cube has `2 ^ m` for the printed `2m`. -/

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

namespace Fiedler1973Challenge

open Fiedler1973 Matrix Real SimpleGraph

/-- **Section 1**: `a(G) = 0` if and only if `G` is not connected. -/
theorem algebraicConnectivity_eq_zero_iff {V : Type*} [Finite V] [Nontrivial V]
    (G : SimpleGraph V) : algebraicConnectivity G = 0 ↔ ¬ G.Connected := by
  sorry

/-- **Section 2**: `a(G) = min xᵀA(G)x` over the unit vectors `x` orthogonal to `e`. -/
theorem algebraicConnectivity_isLeast {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsLeast ((fun x => x ⬝ᵥ G.lapMatrix ℝ *ᵥ x) '' W V) (algebraicConnectivity G) := by
  sorry

/-- **3.1**: `a(G₁) + a(G₂) ≤ a(G₁ ∪ G₂)` for edge-disjoint graphs with the same vertices. -/
theorem theorem3_1 {V : Type*} [Finite V] [Nontrivial V] (G₁ G₂ : SimpleGraph V)
    (h : Disjoint G₁.edgeSet G₂.edgeSet) :
    algebraicConnectivity G₁ + algebraicConnectivity G₂ ≤ algebraicConnectivity (G₁ ⊔ G₂) := by
  sorry

/-- **3.2**: `a(G₁) ≤ a(G₂)` if `G₁ ⊆ G₂` have the same vertices. -/
theorem corollary3_2 {V : Type*} [Finite V] {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) :
    algebraicConnectivity G₁ ≤ algebraicConnectivity G₂ := by
  sorry

/-- **3.3**: removing `k` vertices, and the edges at them, lowers `a` by at most `k`. -/
theorem theorem3_3 {V : Type*} [Finite V] (G : SimpleGraph V) (S : Finset V) :
    algebraicConnectivity G - S.card ≤ algebraicConnectivity (G.induce (S : Set V)ᶜ) := by
  sorry

/-- **3.4**: `a(G₁ × G₂) = min (a(G₁), a(G₂))`. -/
theorem theorem3_4 {V₁ V₂ : Type*} [Finite V₁] [Finite V₂] [Nontrivial V₁] [Nontrivial V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    algebraicConnectivity (G₁ □ G₂) =
      min (algebraicConnectivity G₁) (algebraicConnectivity G₂) := by
  sorry

/-- **3.5**: `a(G) ≤ (n / (n - 1)) min vᵢ ≤ 2 |E| / (n - 1)`, where `vᵢ` are the valencies. -/
theorem theorem3_5 {V : Type*} [Fintype V] [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    algebraicConnectivity G ≤ Fintype.card V / (Fintype.card V - 1) * G.minDegree ∧
      (Fintype.card V / (Fintype.card V - 1) * G.minDegree : ℝ) ≤
        2 * G.edgeFinset.card / (Fintype.card V - 1) := by
  sorry

/-- **Lemma of 3.5**: `λ₂ ≤ (n / (n - 1)) min mᵢᵢ` for a positive semidefinite matrix `M` with
`Me = 0`. -/
theorem lemma3_5 {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {M : Matrix V V ℝ}
    (hM : M.PosSemidef) (hMe : M *ᵥ 1 = 0) :
    secondSmallestEigenvalue hM.isHermitian ≤
      Fintype.card V / (Fintype.card V - 1) * ⨅ i, M i i := by
  sorry

/-- **Remark after 3.5**: `2 max mᵢᵢ^(1/2) ≤ ∑ mᵢᵢ^(1/2)` for a positive semidefinite matrix `M` with
`Me = 0`. -/
theorem remark3_5 {V : Type*} [Fintype V] [Nonempty V] {M : Matrix V V ℝ} (hM : M.PosSemidef)
    (hMe : M *ᵥ 1 = 0) : 2 * ⨆ i, √(M i i) ≤ ∑ i, √(M i i) := by
  sorry

/-- **Remark after 3.5, in terms of the graph**:
`2 max (n vᵢ - (n - 1) a(G))^(1/2) ≤ ∑ (n vᵢ - (n - 1) a(G))^(1/2)`. -/
theorem remark3_5_graph {V : Type*} [Fintype V] [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    2 * ⨆ i, √(Fintype.card V * G.degree i - (Fintype.card V - 1) * algebraicConnectivity G) ≤
      ∑ i, √(Fintype.card V * G.degree i - (Fintype.card V - 1) * algebraicConnectivity G) := by
  sorry

/-- **3.6**: `a(Kₙ) = n`. -/
theorem theorem3_6 {V : Type*} [Finite V] :
    algebraicConnectivity (⊤ : SimpleGraph V) = Nat.card V := by
  sorry

/-- **3.7, 1°**: `b(G)` is the maximum eigenvalue of `A(G)`. -/
theorem theorem3_7_1 {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    IsGreatest (spectrum ℝ (G.lapMatrix ℝ)) (complementaryConnectivity G) := by
  sorry

/-- **3.7, 1°, equation (5)**: `b(G) = max xᵀA(G)x` over the unit vectors `x` orthogonal to `e`. -/
theorem equation5 {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    IsGreatest ((fun x => x ⬝ᵥ G.lapMatrix ℝ *ᵥ x) '' W V) (complementaryConnectivity G) := by
  sorry

/-- **3.7, 1°, inequality (6)**: `a(G) ≤ b(G)`, with equality if and only if `G` is a complete graph
or a void graph. -/
theorem inequality6 {V : Type*} [Finite V] [Nontrivial V] (G : SimpleGraph V) :
    algebraicConnectivity G ≤ complementaryConnectivity G ∧
      (algebraicConnectivity G = complementaryConnectivity G ↔ G = ⊤ ∨ G = ⊥) := by
  sorry

/-- **3.7, 2°**: `b(G) = max b(Gᵢ)`, where `G₁, …, Gᵣ` are all components of `G`. -/
theorem theorem3_7_2 {V : Type*} [Finite V] [Nonempty V] (G : SimpleGraph V) :
    IsGreatest (Set.range fun C : G.ConnectedComponent =>
      complementaryConnectivity C.toSimpleGraph) (complementaryConnectivity G) := by
  sorry

/-- **3.7, 3°**: `b(G₁) ≤ b(G₂)` if `G₁ ⊆ G₂`, with `V₁ ⊆ V₂` and `E₁ ⊆ E₂`. -/
theorem theorem3_7_3 {V : Type*} [Finite V] (G₂ : SimpleGraph V) (G₁ : G₂.Subgraph) :
    complementaryConnectivity G₁.coe ≤ complementaryConnectivity G₂ := by
  sorry

/-- **3.7, 4°**: `b(G₁ ∪ G₂) ≤ b(G₁) + b(G₂) - a(G₁ ∩ G₂)` for graphs with the same vertices. -/
theorem theorem3_7_4 {V : Type*} [Finite V] [Nontrivial V] (G₁ G₂ : SimpleGraph V) :
    complementaryConnectivity (G₁ ⊔ G₂) ≤
      complementaryConnectivity G₁ + complementaryConnectivity G₂ -
        algebraicConnectivity (G₁ ⊓ G₂) := by
  sorry

/-- **3.7, 5°**: `(n / (n - 1)) max vᵢ(G) ≤ b(G) ≤ 2 max vᵢ(G)`. -/
theorem theorem3_7_5 {V : Type*} [Fintype V] [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    Fintype.card V / (Fintype.card V - 1) * G.maxDegree ≤ complementaryConnectivity G ∧
      complementaryConnectivity G ≤ 2 * G.maxDegree := by
  sorry

/-- **3.8**: `a(G) ≥ 2 min vᵢ(G) - n + 2`. -/
theorem theorem3_8 {V : Type*} [Fintype V] [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (2 * G.minDegree - Fintype.card V + 2 : ℝ) ≤ algebraicConnectivity G := by
  sorry

/-- **3.9**: `a(G) ≤ n - m` if `G` contains an independent set of `m` vertices. The case of `m = 1`
and a complete graph `G` is excluded: there `a(G) = n`, by 3.6. -/
theorem theorem3_9 {V : Type*} [Finite V] (G : SimpleGraph V) {S : Finset V}
    (hS : G.IsIndepSet (S : Set V)) (hm : S.card ≠ 1 ∨ G ≠ ⊤) :
    algebraicConnectivity G ≤ Nat.card V - S.card := by
  sorry

/-- **3.10**: `a(G) ≤ n - 2` if `G` is not complete. -/
theorem theorem3_10 {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G ≠ ⊤) :
    algebraicConnectivity G ≤ Nat.card V - 2 := by
  sorry

/-- **3.11**: `a(K_{p,q}) = min (p, q)`. The case `p = q = 1` is excluded: `K_{1,1} = K₂`, and
`a(K₂) = 2`, by 3.6. -/
theorem theorem3_11 {P Q : Type*} [Finite P] [Finite Q] [Nonempty P] [Nonempty Q]
    (h : ¬ (Nat.card P = 1 ∧ Nat.card Q = 1)) :
    algebraicConnectivity (completeBipartiteGraph P Q) = min (Nat.card P) (Nat.card Q) := by
  sorry

/-- **3.12**: `a(G) ≤ min (a(G₁) + |V₂|, a(G₂) + |V₁|)`, where `V = V₁ ∪ V₂` is a decomposition of the
set of vertices, and `Gᵢ` is the subgraph of `G` generated on `Vᵢ`. -/
theorem theorem3_12 {V : Type*} [Finite V] (G : SimpleGraph V) {V₁ V₂ : Finset V}
    (hd : Disjoint V₁ V₂) (hu : ∀ v, v ∈ V₁ ∨ v ∈ V₂) :
    algebraicConnectivity G ≤ min (algebraicConnectivity (G.induce (V₁ : Set V)) + V₂.card)
      (algebraicConnectivity (G.induce (V₂ : Set V)) + V₁.card) := by
  sorry

/-- **4.1**: `a(G) ≤ v(G)` if `G` is not complete. -/
theorem theorem4_1 {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G ≠ ⊤) :
    algebraicConnectivity G ≤ vertexConnectivity G := by
  sorry

/-- **4.2**: `v(G) ≤ e(G)`. -/
theorem theorem4_2 {V : Type*} [Finite V] (G : SimpleGraph V) :
    vertexConnectivity G ≤ edgeConnectivity G := by
  sorry

/-- **4.3, the first bound**: `a(G) ≥ 2 e(G) (1 - cos (π / n))`. -/
theorem theorem4_3_first {V : Type*} [Fintype V] [Nontrivial V] (G : SimpleGraph V) :
    2 * edgeConnectivity G * (1 - cos (π / Fintype.card V)) ≤ algebraicConnectivity G := by
  sorry

/-- **4.3, the second bound**: `a(G) ≥ C₁ e(G) - C₂ q(G)`, where `q(G)` is the maximum valency. -/
theorem theorem4_3_second {V : Type*} [Fintype V] [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    C₁ (Fintype.card V) * edgeConnectivity G - C₂ (Fintype.card V) * G.maxDegree ≤
      algebraicConnectivity G := by
  sorry

/-- **4.3, the comparison of the bounds**: the second bound is better than the first if and only if
`2 e(G) > q(G)`. The graph `K₂` is excluded: there `2 e(G) > q(G)`, and both bounds are `2`. -/
theorem theorem4_3_better {V : Type*} [Fintype V] [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : ¬ (Fintype.card V = 2 ∧ G = ⊤)) :
    2 * edgeConnectivity G * (1 - cos (π / Fintype.card V)) <
        C₁ (Fintype.card V) * edgeConnectivity G - C₂ (Fintype.card V) * G.maxDegree ↔
      G.maxDegree < 2 * edgeConnectivity G := by
  sorry

/-- **4.4, path** on `n ≥ 2` vertices. -/
theorem theorem4_4_path {n : ℕ} (hn : 2 ≤ n) [DecidableRel (pathGraph n).Adj] :
    algebraicConnectivity (pathGraph n) = 2 * (1 - cos (π / n)) ∧
      edgeConnectivity (pathGraph n) = 1 ∧ vertexConnectivity (pathGraph n) = 1 ∧
      lowerBound (pathGraph n) = 2 * (1 - cos (π / n)) := by
  sorry

/-- **4.4, circuit** on `n ≥ 3` vertices. -/
theorem theorem4_4_circuit {n : ℕ} (hn : 3 ≤ n) [DecidableRel (cycleGraph n).Adj] :
    algebraicConnectivity (cycleGraph n) = 2 * (1 - cos (2 * π / n)) ∧
      edgeConnectivity (cycleGraph n) = 2 ∧ vertexConnectivity (cycleGraph n) = 2 ∧
      lowerBound (cycleGraph n) = 4 * sin (π / n) ^ 2 := by
  sorry

/-- **4.4, star** on `n ≥ 3` vertices. -/
theorem theorem4_4_star {V : Type*} [Fintype V] (hn : 3 ≤ Fintype.card V) (r : V)
    [DecidableRel (starGraph r).Adj] :
    algebraicConnectivity (starGraph r) = 1 ∧
      edgeConnectivity (starGraph r) = 1 ∧ vertexConnectivity (starGraph r) = 1 ∧
      lowerBound (starGraph r) = 2 * (1 - cos (π / Fintype.card V)) := by
  sorry

/-- **4.4, complete graph** on `n ≥ 2` vertices. -/
theorem theorem4_4_complete {V : Type*} [Fintype V] [Nontrivial V]
    [DecidableRel (⊤ : SimpleGraph V).Adj] :
    algebraicConnectivity (⊤ : SimpleGraph V) = Fintype.card V ∧
      edgeConnectivity (⊤ : SimpleGraph V) = Fintype.card V - 1 ∧
      vertexConnectivity (⊤ : SimpleGraph V) = Fintype.card V - 1 ∧
      lowerBound (⊤ : SimpleGraph V) =
        2 * (Fintype.card V - 1) * sin (π / Fintype.card V) ^ 2 := by
  sorry

/-- **4.4, cube** of dimension `m ≥ 1`. The last entry, printed `2m sin² (π / 2m)`, is
`2m sin² (π / 2 ^ m)`: the cube has `2 ^ m` vertices. -/
theorem theorem4_4_cube {m : ℕ} (hm : 1 ≤ m) :
    algebraicConnectivity (cube m) = 2 ∧
      edgeConnectivity (cube m) = m ∧ vertexConnectivity (cube m) = m ∧
      lowerBound (cube m) = 2 * m * sin (π / 2 ^ m) ^ 2 := by
  sorry

end Fiedler1973Challenge
