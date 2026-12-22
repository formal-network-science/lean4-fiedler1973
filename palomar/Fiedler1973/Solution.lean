module

public import Fiedler1973.Connectivity.Vertex
public import Fiedler1973.Examples.Table
public import Fiedler1973.Properties.Removal

/-! # Fiedler 1973: the proofs of the statements of record

Each theorem of `Fiedler1973.Challenge`, restated word for word in the namespace
`Fiedler1973Challenge` and proved from the library, of which this module is the entry point. -/

@[expose] public section

namespace Fiedler1973Challenge

open Fiedler1973 Matrix Real SimpleGraph

/-- **Section 1**: `a(G) = 0` if and only if `G` is not connected. -/
theorem algebraicConnectivity_eq_zero_iff {V : Type*} [Finite V] [Nontrivial V]
    (G : SimpleGraph V) : algebraicConnectivity G = 0 ↔ ¬ G.Connected :=
  Fiedler1973.algebraicConnectivity_eq_zero_iff G

/-- **Section 2**: `a(G) = min xᵀA(G)x` over the unit vectors `x` orthogonal to `e`. -/
theorem algebraicConnectivity_isLeast {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsLeast ((fun x => x ⬝ᵥ G.lapMatrix ℝ *ᵥ x) '' W V) (algebraicConnectivity G) :=
  Fiedler1973.algebraicConnectivity_isLeast G

/-- **3.1**: `a(G₁) + a(G₂) ≤ a(G₁ ∪ G₂)` for edge-disjoint graphs with the same vertices. -/
theorem theorem3_1 {V : Type*} [Finite V] [Nontrivial V] (G₁ G₂ : SimpleGraph V)
    (h : Disjoint G₁.edgeSet G₂.edgeSet) :
    algebraicConnectivity G₁ + algebraicConnectivity G₂ ≤ algebraicConnectivity (G₁ ⊔ G₂) :=
  Fiedler1973.theorem3_1 G₁ G₂ h

/-- **3.2**: `a(G₁) ≤ a(G₂)` if `G₁ ⊆ G₂` have the same vertices. -/
theorem corollary3_2 {V : Type*} [Finite V] {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) :
    algebraicConnectivity G₁ ≤ algebraicConnectivity G₂ :=
  Fiedler1973.corollary3_2 h

/-- **3.3**: removing `k` vertices, and the edges at them, lowers `a` by at most `k`. -/
theorem theorem3_3 {V : Type*} [Finite V] (G : SimpleGraph V) (S : Finset V) :
    algebraicConnectivity G - S.card ≤ algebraicConnectivity (G.induce (S : Set V)ᶜ) :=
  Fiedler1973.theorem3_3 G S

/-- **3.4**: `a(G₁ × G₂) = min (a(G₁), a(G₂))`. -/
theorem theorem3_4 {V₁ V₂ : Type*} [Finite V₁] [Finite V₂] [Nontrivial V₁] [Nontrivial V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    algebraicConnectivity (G₁ □ G₂) =
      min (algebraicConnectivity G₁) (algebraicConnectivity G₂) :=
  Fiedler1973.theorem3_4 G₁ G₂

/-- **3.5**: `a(G) ≤ (n / (n - 1)) min vᵢ ≤ 2 |E| / (n - 1)`, where `vᵢ` are the valencies. -/
theorem theorem3_5 {V : Type*} [Fintype V] [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    algebraicConnectivity G ≤ Fintype.card V / (Fintype.card V - 1) * G.minDegree ∧
      (Fintype.card V / (Fintype.card V - 1) * G.minDegree : ℝ) ≤
        2 * G.edgeFinset.card / (Fintype.card V - 1) :=
  Fiedler1973.theorem3_5 G

/-- **Lemma of 3.5**: `λ₂ ≤ (n / (n - 1)) min mᵢᵢ` for a positive semidefinite matrix `M` with
`Me = 0`. -/
theorem lemma3_5 {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {M : Matrix V V ℝ}
    (hM : M.PosSemidef) (hMe : M *ᵥ 1 = 0) :
    secondSmallestEigenvalue hM.isHermitian ≤
      Fintype.card V / (Fintype.card V - 1) * ⨅ i, M i i :=
  Fiedler1973.lemma3_5 hM hMe

/-- **Remark after 3.5**: `2 max mᵢᵢ^(1/2) ≤ ∑ mᵢᵢ^(1/2)` for a positive semidefinite matrix `M` with
`Me = 0`. -/
theorem remark3_5 {V : Type*} [Fintype V] [Nonempty V] {M : Matrix V V ℝ} (hM : M.PosSemidef)
    (hMe : M *ᵥ 1 = 0) : 2 * ⨆ i, √(M i i) ≤ ∑ i, √(M i i) :=
  Fiedler1973.remark3_5 hM hMe

/-- **Remark after 3.5, in terms of the graph**:
`2 max (n vᵢ - (n - 1) a(G))^(1/2) ≤ ∑ (n vᵢ - (n - 1) a(G))^(1/2)`. -/
theorem remark3_5_graph {V : Type*} [Fintype V] [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    2 * ⨆ i, √(Fintype.card V * G.degree i - (Fintype.card V - 1) * algebraicConnectivity G) ≤
      ∑ i, √(Fintype.card V * G.degree i - (Fintype.card V - 1) * algebraicConnectivity G) :=
  Fiedler1973.remark3_5_graph G

/-- **3.6**: `a(Kₙ) = n`. -/
theorem theorem3_6 {V : Type*} [Finite V] :
    algebraicConnectivity (⊤ : SimpleGraph V) = Nat.card V :=
  Fiedler1973.theorem3_6

/-- **3.7, 1°**: `b(G)` is the maximum eigenvalue of `A(G)`. -/
theorem theorem3_7_1 {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    IsGreatest (spectrum ℝ (G.lapMatrix ℝ)) (complementaryConnectivity G) :=
  Fiedler1973.theorem3_7_1 G

/-- **3.7, 1°, equation (5)**: `b(G) = max xᵀA(G)x` over the unit vectors `x` orthogonal to `e`. -/
theorem equation5 {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    IsGreatest ((fun x => x ⬝ᵥ G.lapMatrix ℝ *ᵥ x) '' W V) (complementaryConnectivity G) :=
  Fiedler1973.equation5 G

/-- **3.7, 1°, inequality (6)**: `a(G) ≤ b(G)`, with equality if and only if `G` is a complete graph
or a void graph. -/
theorem inequality6 {V : Type*} [Finite V] [Nontrivial V] (G : SimpleGraph V) :
    algebraicConnectivity G ≤ complementaryConnectivity G ∧
      (algebraicConnectivity G = complementaryConnectivity G ↔ G = ⊤ ∨ G = ⊥) :=
  Fiedler1973.inequality6 G

/-- **3.7, 2°**: `b(G) = max b(Gᵢ)`, where `G₁, …, Gᵣ` are all components of `G`. -/
theorem theorem3_7_2 {V : Type*} [Finite V] [Nonempty V] (G : SimpleGraph V) :
    IsGreatest (Set.range fun C : G.ConnectedComponent =>
      complementaryConnectivity C.toSimpleGraph) (complementaryConnectivity G) :=
  Fiedler1973.theorem3_7_2 G

/-- **3.7, 3°**: `b(G₁) ≤ b(G₂)` if `G₁ ⊆ G₂`, with `V₁ ⊆ V₂` and `E₁ ⊆ E₂`. -/
theorem theorem3_7_3 {V : Type*} [Finite V] (G₂ : SimpleGraph V) (G₁ : G₂.Subgraph) :
    complementaryConnectivity G₁.coe ≤ complementaryConnectivity G₂ :=
  Fiedler1973.theorem3_7_3 G₂ G₁

/-- **3.7, 4°**: `b(G₁ ∪ G₂) ≤ b(G₁) + b(G₂) - a(G₁ ∩ G₂)` for graphs with the same vertices. -/
theorem theorem3_7_4 {V : Type*} [Finite V] [Nontrivial V] (G₁ G₂ : SimpleGraph V) :
    complementaryConnectivity (G₁ ⊔ G₂) ≤
      complementaryConnectivity G₁ + complementaryConnectivity G₂ -
        algebraicConnectivity (G₁ ⊓ G₂) :=
  Fiedler1973.theorem3_7_4 G₁ G₂

/-- **3.7, 5°**: `(n / (n - 1)) max vᵢ(G) ≤ b(G) ≤ 2 max vᵢ(G)`. -/
theorem theorem3_7_5 {V : Type*} [Fintype V] [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    Fintype.card V / (Fintype.card V - 1) * G.maxDegree ≤ complementaryConnectivity G ∧
      complementaryConnectivity G ≤ 2 * G.maxDegree :=
  Fiedler1973.theorem3_7_5 G

/-- **3.8**: `a(G) ≥ 2 min vᵢ(G) - n + 2`. -/
theorem theorem3_8 {V : Type*} [Fintype V] [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (2 * G.minDegree - Fintype.card V + 2 : ℝ) ≤ algebraicConnectivity G :=
  Fiedler1973.theorem3_8 G

/-- **3.9**: `a(G) ≤ n - m` if `G` contains an independent set of `m` vertices. The case of `m = 1`
and a complete graph `G` is excluded: there `a(G) = n`, by 3.6. -/
theorem theorem3_9 {V : Type*} [Finite V] (G : SimpleGraph V) {S : Finset V}
    (hS : G.IsIndepSet (S : Set V)) (hm : S.card ≠ 1 ∨ G ≠ ⊤) :
    algebraicConnectivity G ≤ Nat.card V - S.card :=
  Fiedler1973.theorem3_9 G hS hm

/-- **3.10**: `a(G) ≤ n - 2` if `G` is not complete. -/
theorem theorem3_10 {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G ≠ ⊤) :
    algebraicConnectivity G ≤ Nat.card V - 2 :=
  Fiedler1973.theorem3_10 hG

/-- **3.11**: `a(K_{p,q}) = min (p, q)`. The case `p = q = 1` is excluded: `K_{1,1} = K₂`, and
`a(K₂) = 2`, by 3.6. -/
theorem theorem3_11 {P Q : Type*} [Finite P] [Finite Q] [Nonempty P] [Nonempty Q]
    (h : ¬ (Nat.card P = 1 ∧ Nat.card Q = 1)) :
    algebraicConnectivity (completeBipartiteGraph P Q) = min (Nat.card P) (Nat.card Q) :=
  Fiedler1973.theorem3_11 h

/-- **3.12**: `a(G) ≤ min (a(G₁) + |V₂|, a(G₂) + |V₁|)`, where `V = V₁ ∪ V₂` is a decomposition of the
set of vertices, and `Gᵢ` is the subgraph of `G` generated on `Vᵢ`. -/
theorem theorem3_12 {V : Type*} [Finite V] (G : SimpleGraph V) {V₁ V₂ : Finset V}
    (hd : Disjoint V₁ V₂) (hu : ∀ v, v ∈ V₁ ∨ v ∈ V₂) :
    algebraicConnectivity G ≤ min (algebraicConnectivity (G.induce (V₁ : Set V)) + V₂.card)
      (algebraicConnectivity (G.induce (V₂ : Set V)) + V₁.card) :=
  Fiedler1973.theorem3_12 G hd hu

/-- **4.1**: `a(G) ≤ v(G)` if `G` is not complete. -/
theorem theorem4_1 {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G ≠ ⊤) :
    algebraicConnectivity G ≤ vertexConnectivity G :=
  Fiedler1973.theorem4_1 hG

/-- **4.2**: `v(G) ≤ e(G)`. -/
theorem theorem4_2 {V : Type*} [Finite V] (G : SimpleGraph V) :
    vertexConnectivity G ≤ edgeConnectivity G :=
  Fiedler1973.theorem4_2 G

/-- **4.3, the first bound**: `a(G) ≥ 2 e(G) (1 - cos (π / n))`. -/
theorem theorem4_3_first {V : Type*} [Fintype V] [Nontrivial V] (G : SimpleGraph V) :
    2 * edgeConnectivity G * (1 - cos (π / Fintype.card V)) ≤ algebraicConnectivity G :=
  Fiedler1973.theorem4_3_first G

/-- **4.3, the second bound**: `a(G) ≥ C₁ e(G) - C₂ q(G)`, where `q(G)` is the maximum valency. -/
theorem theorem4_3_second {V : Type*} [Fintype V] [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    C₁ (Fintype.card V) * edgeConnectivity G - C₂ (Fintype.card V) * G.maxDegree ≤
      algebraicConnectivity G :=
  Fiedler1973.theorem4_3_second G

/-- **4.3, the comparison of the bounds**: the second bound is better than the first if and only if
`2 e(G) > q(G)`. The graph `K₂` is excluded: there `2 e(G) > q(G)`, and both bounds are `2`. -/
theorem theorem4_3_better {V : Type*} [Fintype V] [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : ¬ (Fintype.card V = 2 ∧ G = ⊤)) :
    2 * edgeConnectivity G * (1 - cos (π / Fintype.card V)) <
        C₁ (Fintype.card V) * edgeConnectivity G - C₂ (Fintype.card V) * G.maxDegree ↔
      G.maxDegree < 2 * edgeConnectivity G :=
  Fiedler1973.theorem4_3_better G h

/-- **4.4, path** on `n ≥ 2` vertices. -/
theorem theorem4_4_path {n : ℕ} (hn : 2 ≤ n) [DecidableRel (pathGraph n).Adj] :
    algebraicConnectivity (pathGraph n) = 2 * (1 - cos (π / n)) ∧
      edgeConnectivity (pathGraph n) = 1 ∧ vertexConnectivity (pathGraph n) = 1 ∧
      lowerBound (pathGraph n) = 2 * (1 - cos (π / n)) :=
  Fiedler1973.theorem4_4_path hn

/-- **4.4, circuit** on `n ≥ 3` vertices. -/
theorem theorem4_4_circuit {n : ℕ} (hn : 3 ≤ n) [DecidableRel (cycleGraph n).Adj] :
    algebraicConnectivity (cycleGraph n) = 2 * (1 - cos (2 * π / n)) ∧
      edgeConnectivity (cycleGraph n) = 2 ∧ vertexConnectivity (cycleGraph n) = 2 ∧
      lowerBound (cycleGraph n) = 4 * sin (π / n) ^ 2 :=
  Fiedler1973.theorem4_4_circuit hn

/-- **4.4, star** on `n ≥ 3` vertices. -/
theorem theorem4_4_star {V : Type*} [Fintype V] (hn : 3 ≤ Fintype.card V) (r : V)
    [DecidableRel (starGraph r).Adj] :
    algebraicConnectivity (starGraph r) = 1 ∧
      edgeConnectivity (starGraph r) = 1 ∧ vertexConnectivity (starGraph r) = 1 ∧
      lowerBound (starGraph r) = 2 * (1 - cos (π / Fintype.card V)) :=
  Fiedler1973.theorem4_4_star hn r

/-- **4.4, complete graph** on `n ≥ 2` vertices. -/
theorem theorem4_4_complete {V : Type*} [Fintype V] [Nontrivial V]
    [DecidableRel (⊤ : SimpleGraph V).Adj] :
    algebraicConnectivity (⊤ : SimpleGraph V) = Fintype.card V ∧
      edgeConnectivity (⊤ : SimpleGraph V) = Fintype.card V - 1 ∧
      vertexConnectivity (⊤ : SimpleGraph V) = Fintype.card V - 1 ∧
      lowerBound (⊤ : SimpleGraph V) =
        2 * (Fintype.card V - 1) * sin (π / Fintype.card V) ^ 2 :=
  Fiedler1973.theorem4_4_complete

/-- **4.4, cube** of dimension `m ≥ 1`. The last entry, printed `2m sin² (π / 2m)`, is
`2m sin² (π / 2 ^ m)`: the cube has `2 ^ m` vertices. -/
theorem theorem4_4_cube {m : ℕ} (hm : 1 ≤ m) :
    algebraicConnectivity (cube m) = 2 ∧
      edgeConnectivity (cube m) = m ∧ vertexConnectivity (cube m) = m ∧
      lowerBound (cube m) = 2 * m * sin (π / 2 ^ m) ^ 2 :=
  Fiedler1973.theorem4_4_cube hm

end Fiedler1973Challenge
