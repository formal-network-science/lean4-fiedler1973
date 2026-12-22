module

public import Fiedler1973.Properties.Complement

/-! # Section 3: 3.8 to 3.11, the consequences of 3.7

As printed, 3.9 fails for `m = 1` when `G` is complete (`theorem3_9_fails`), and 3.11 fails for
`p = q = 1` (`theorem3_11_fails`). Both proofs use `b(Kₘ) = m`, which holds for `m ≥ 2`, while
`b(K₁) = 0`. The theorems below exclude exactly these cases. -/

@[expose] public section

open Matrix Finset

namespace Fiedler1973

variable {V : Type*}

/-- **3.8** (`3.8`): `a(G) ≥ 2 min vᵢ(G) - n + 2`. -/
theorem theorem3_8 [Fintype V] [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (2 * G.minDegree - Fintype.card V + 2 : ℝ) ≤ algebraicConnectivity G := by
  sorry

/-- **3.9** (`3.9`): if `G` has `n` vertices and contains an independent set of `m` vertices, then
`a(G) ≤ n - m`. The case of `m = 1` and a complete graph `G` is excluded: there `a(G) = n`. -/
theorem theorem3_9 [Finite V] (G : SimpleGraph V) {S : Finset V} (hS : G.IsIndepSet (S : Set V))
    (hm : #S ≠ 1 ∨ G ≠ ⊤) : algebraicConnectivity G ≤ Nat.card V - #S := by
  sorry

/-- **3.9 for one vertex of a complete graph** (`3.9:fails`): a single vertex is an independent set
of `Kₙ`, and `a(Kₙ) > n - 1`. -/
theorem theorem3_9_fails [Finite V] (v : V) :
    (⊤ : SimpleGraph V).IsIndepSet (({v} : Finset V) : Set V) ∧
      ¬ algebraicConnectivity (⊤ : SimpleGraph V) ≤ Nat.card V - #({v} : Finset V) := by
  sorry

/-- **3.10** (`3.10`): if a graph `G` with `n` vertices is not complete, then `a(G) ≤ n - 2`. -/
theorem theorem3_10 [Finite V] {G : SimpleGraph V} (hG : G ≠ ⊤) :
    algebraicConnectivity G ≤ Nat.card V - 2 := by
  sorry

/-- **3.11** (`3.11`): `a(K_{p,q}) = min (p, q)` for the complete bipartite graph whose parts have
`p` and `q` vertices. The case `p = q = 1` is excluded: `K_{1,1} = K₂`, and `a(K₂) = 2`. -/
theorem theorem3_11 {P Q : Type*} [Finite P] [Finite Q] [Nonempty P] [Nonempty Q]
    (h : ¬ (Nat.card P = 1 ∧ Nat.card Q = 1)) :
    algebraicConnectivity (completeBipartiteGraph P Q) = min (Nat.card P) (Nat.card Q) := by
  sorry

/-- **3.11 for `p = q = 1`** (`3.11:fails`): `a(K_{1,1}) = 2`. -/
theorem theorem3_11_fails :
    algebraicConnectivity (completeBipartiteGraph Unit Unit) = 2 := by
  sorry

end Fiedler1973
