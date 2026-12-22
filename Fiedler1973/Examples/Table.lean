module

public import Fiedler1973.Connectivity.LowerBound
public import Fiedler1973.Examples.Connectivity
public import Fiedler1973.Examples.PathCycle
public import Fiedler1973.Properties.Consequences
public import Fiedler1973.Properties.Product

/-! # Section 4: 4.4, the table of examples

The columns of the table are `a(G)`, `e(G)`, `v(G)` and the bound of 4.3, that is, the better of its
two bounds (`lowerBound`). The star has `n ≥ 3` vertices here, because the star on two vertices is
`K₂`, with `a(K₂) = 2`. The bound for the cube is printed as `2m sin² (π / 2m)`; since the cube has
`n = 2 ^ m` vertices, it is `2m sin² (π / 2 ^ m)`. -/

@[expose] public section

open Finset Real SimpleGraph

namespace Fiedler1973

/-- `lowerBound G` in terms of the two connectivities of `G` and its maximum valency, when
`2 e(G) ≤ q(G)`: the first bound of 4.3. -/
private theorem lowerBound_eq_first {V : Type*} [Fintype V] [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : ¬ (Fintype.card V = 2 ∧ G = ⊤))
    (h : 2 * edgeConnectivity G ≤ G.maxDegree) :
    lowerBound G = 2 * edgeConnectivity G * (1 - cos (π / Fintype.card V)) :=
  max_eq_left (not_lt.1 fun h' => h.not_gt ((theorem4_3_better G hG).1 h'))

/-- The second bound of 4.3 is `2 k sin² (π / n)` when `e(G) = q(G) = k`. -/
private theorem second_bound_eq (n : ℕ) (k : ℝ) :
    C₁ n * k - C₂ n * k = 2 * k * sin (π / n) ^ 2 := by
  have hcos : cos (2 * π / n) = 2 * cos (π / n) ^ 2 - 1 := by rw [mul_div_assoc, cos_two_mul]
  rw [C₁, C₂, hcos, sin_sq]
  ring

/-- `lowerBound G = 2 k sin² (π / n)` when `e(G) = q(G) = k`: the second bound of 4.3. -/
private theorem lowerBound_eq_second {V : Type*} [Fintype V] [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (he : edgeConnectivity G = k) (hq : G.maxDegree = k) :
    lowerBound G = 2 * k * sin (π / Fintype.card V) ^ 2 := by
  rw [lowerBound, he, hq, second_bound_eq]
  refine max_eq_right ?_
  have hn : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.one_lt_card (α := V)
  have hc0 : 0 ≤ cos (π / Fintype.card V) := by
    refine cos_nonneg_of_neg_pi_div_two_le_of_le ?_ ?_
    · exact le_trans (by linarith [pi_pos]) (div_nonneg pi_pos.le (by linarith))
    · exact div_le_div_of_nonneg_left pi_pos.le two_pos hn
  have hc1 := cos_le_one (π / Fintype.card V)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [sin_sq]
  nlinarith

/-- **4.4, path** (`4.4:path`): the values for the path on `n ≥ 2` vertices. -/
theorem theorem4_4_path {n : ℕ} (hn : 2 ≤ n) [DecidableRel (pathGraph n).Adj] :
    algebraicConnectivity (pathGraph n) = 2 * (1 - cos (π / n)) ∧
      edgeConnectivity (pathGraph n) = 1 ∧ vertexConnectivity (pathGraph n) = 1 ∧
      lowerBound (pathGraph n) = 2 * (1 - cos (π / n)) := by
  obtain ⟨he, hv⟩ := connectivity_pathGraph hn
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  refine ⟨algebraicConnectivity_pathGraph hn, he, hv, ?_⟩
  rcases eq_or_lt_of_le hn with rfl | hn3
  · -- the path on two vertices is `K₂`, for which the two bounds coincide
    have hq : (pathGraph 2).maxDegree = 1 := by
      refine le_antisymm (maxDegree_le_of_forall_degree_le _ _ fun v => ?_) ?_
      · exact Nat.lt_succ_iff.1 (by simpa using (pathGraph 2).degree_lt_card_verts v)
      · rw [← he]
        exact (edgeConnectivity_le_minDegree _).trans (minDegree_le_maxDegree _)
    rw [lowerBound_eq_second _ he hq]
    norm_num
  · -- a vertex inside the path has valency `2`
    have hq : 2 ≤ (pathGraph n).maxDegree := by
      refine le_trans ?_ (degree_le_maxDegree _ (⟨1, by omega⟩ : Fin n))
      rw [← card_neighborFinset_eq_degree, ← card_pair (a := (⟨0, by omega⟩ : Fin n))
        (b := ⟨2, by omega⟩) (by simp)]
      refine card_le_card fun i hi => ?_
      rw [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl <;> simp [pathGraph_adj]
    rw [lowerBound_eq_first _ (fun h => by simp at h; omega) (by rw [he]; exact hq), he]
    simp

/-- **4.4, circuit** (`4.4:circuit`): the values for the circuit on `n ≥ 3` vertices. -/
theorem theorem4_4_circuit {n : ℕ} (hn : 3 ≤ n) [DecidableRel (cycleGraph n).Adj] :
    algebraicConnectivity (cycleGraph n) = 2 * (1 - cos (2 * π / n)) ∧
      edgeConnectivity (cycleGraph n) = 2 ∧ vertexConnectivity (cycleGraph n) = 2 ∧
      lowerBound (cycleGraph n) = 4 * sin (π / n) ^ 2 := by
  obtain ⟨he, hv⟩ := connectivity_cycleGraph hn
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 (by omega)
  refine ⟨algebraicConnectivity_cycleGraph hn, he, hv, ?_⟩
  have hq : (cycleGraph n).maxDegree = 2 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hdeg (v : Fin (m + 3)) : (cycleGraph (m + 3)).degree v = 2 := by
      convert cycleGraph_degree_three_le (v := v)
    exact le_antisymm (maxDegree_le_of_forall_degree_le _ _ fun v => (hdeg v).le)
      ((hdeg 0).ge.trans (degree_le_maxDegree _ 0))
  rw [lowerBound_eq_second _ he hq, Fintype.card_fin]
  norm_num

/-- **4.4, star** (`4.4:star`): the values for a star on `n ≥ 3` vertices. -/
theorem theorem4_4_star {V : Type*} [Fintype V] (hn : 3 ≤ Fintype.card V) (r : V)
    [DecidableRel (starGraph r).Adj] :
    algebraicConnectivity (starGraph r) = 1 ∧
      edgeConnectivity (starGraph r) = 1 ∧ vertexConnectivity (starGraph r) = 1 ∧
      lowerBound (starGraph r) = 2 * (1 - cos (π / Fintype.card V)) := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨he, hv⟩ := connectivity_starGraph r
  refine ⟨?_, he, hv, ?_⟩
  · -- the star is the complete bipartite graph with parts of `1` and `n - 1` vertices
    let e : starGraph r ≃g completeBipartiteGraph {v // v = r} {v // ¬ v = r} :=
      { toEquiv := (Equiv.sumCompl (· = r)).symm
        map_rel_iff' := by
          intro a b
          by_cases ha : a = r <;> by_cases hb : b = r <;>
            simp [ha, hb, Equiv.sumCompl_symm_apply_of_pos, Equiv.sumCompl_symm_apply_of_neg]
          exact fun h => hb (h ▸ rfl) }
    have h1 : Nat.card {v // v = r} = 1 := by simp
    have h2 : Nat.card {v // ¬ v = r} = Fintype.card V - 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have : Nonempty {v // v = r} := ⟨⟨r, rfl⟩⟩
    have : Nonempty {v // ¬ v = r} := (exists_ne r).elim fun v hv => ⟨⟨v, hv⟩⟩
    rw [algebraicConnectivity_congr e, theorem3_11 (by omega), h1, h2, min_eq_left (by omega)]
    simp
  · have hq : 2 ≤ (starGraph r).maxDegree := by
      have h1 : (starGraph r).degree r = Fintype.card V - 1 := by
        rw [← card_neighborFinset_eq_degree, ← card_univ, ← card_erase_of_mem (mem_univ r)]
        congr 1
        ext v
        simp [starGraph_adj, eq_comm]
      have h2 := (starGraph r).degree_le_maxDegree r
      omega
    rw [lowerBound_eq_first _ (by omega) (by rw [he]; exact hq), he]
    simp

/-- **4.4, star, for two vertices** (`4.4:star-fails`): the star on two vertices is `K₂`, whose
algebraic connectivity is `2`, not the `1` of the table. -/
theorem theorem4_4_star_fails : algebraicConnectivity (starGraph (0 : Fin 2)) ≠ 1 := by
  have h : starGraph (0 : Fin 2) = ⊤ := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [starGraph_adj]
  rw [h, theorem3_6]
  norm_num

/-- **4.4, complete graph** (`4.4:complete`): the values for the complete graph on `n ≥ 2`
vertices. -/
theorem theorem4_4_complete {V : Type*} [Fintype V] [Nontrivial V]
    [DecidableRel (⊤ : SimpleGraph V).Adj] :
    algebraicConnectivity (⊤ : SimpleGraph V) = Fintype.card V ∧
      edgeConnectivity (⊤ : SimpleGraph V) = Fintype.card V - 1 ∧
      vertexConnectivity (⊤ : SimpleGraph V) = Fintype.card V - 1 ∧
      lowerBound (⊤ : SimpleGraph V) =
        2 * (Fintype.card V - 1) * sin (π / Fintype.card V) ^ 2 := by
  classical
  obtain ⟨he, hv⟩ := connectivity_top (V := V)
  rw [Nat.card_eq_fintype_card] at he hv
  refine ⟨by rw [theorem3_6, Nat.card_eq_fintype_card], he, hv, ?_⟩
  have hq : (⊤ : SimpleGraph V).maxDegree = Fintype.card V - 1 := by
    convert maxDegree_top (V := V)
  rw [lowerBound_eq_second _ he hq, Nat.cast_pred Fintype.card_pos]

/-- **4.4, cube** (`4.4:cube`): the values for the `m`-dimensional cube, `m ≥ 1`. -/
theorem theorem4_4_cube {m : ℕ} (hm : 1 ≤ m) :
    algebraicConnectivity (cube m) = 2 ∧
      edgeConnectivity (cube m) = m ∧ vertexConnectivity (cube m) = m ∧
      lowerBound (cube m) = 2 * m * sin (π / 2 ^ m) ^ 2 := by
  obtain ⟨he, hv⟩ := connectivity_cube hm
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  refine ⟨?_, he, hv, ?_⟩
  · induction m, hm using Nat.le_induction with
    | base =>
      -- the cube of dimension `1` is `K₂`
      have h : cube 1 = ⊤ := by
        ext x y
        rw [top_adj, ← hammingDist_ne_zero]
        have h1 : hammingDist x y ≤ 1 := by simpa using hammingDist_le_card_fintype (x := x) (y := y)
        change hammingDist x y = 1 ↔ _
        omega
      rw [h, theorem3_6]
      simp
    | succ m hm ih =>
      -- the cube of dimension `m + 1` is the product of `K₂` and the cube of dimension `m`
      have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      rw [algebraicConnectivity_congr (cubeSuccIso m), theorem3_4, theorem3_6,
        ih (connectivity_cube hm).1 (connectivity_cube hm).2 this]
      simp
  · have hq : (cube m).maxDegree = m := by
      refine le_antisymm (maxDegree_le_of_forall_degree_le _ _ fun v => (degree_cube m v).le) ?_
      exact (degree_cube m fun _ => false).ge.trans (degree_le_maxDegree _ _)
    rw [lowerBound_eq_second _ he hq]
    simp

/-- **4.4, cube, the bound as printed** (`4.4:cube-fails`): for the cube of dimension `3`, the bound of
4.3 is not `2m sin² (π / 2m)`. -/
theorem theorem4_4_cube_fails :
    lowerBound (cube 3) < 2 * (3 : ℕ) * sin (π / (2 * (3 : ℕ))) ^ 2 := by
  rw [(theorem4_4_cube (m := 3) (by norm_num)).2.2.2]
  have h1 : 0 < sin (π / 2 ^ 3) := sin_pos_of_pos_of_lt_pi (by positivity) (by
    rw [div_lt_iff₀ (by norm_num)]
    linarith [pi_pos])
  have h2 : sin (π / 2 ^ 3) < sin (π / (2 * (3 : ℕ))) := by
    refine sin_lt_sin_of_lt_of_le_pi_div_two ?_ ?_ ?_
    · have h3 : 0 < π / 2 ^ 3 := by positivity
      linarith [pi_pos]
    · exact div_le_div_of_nonneg_left pi_pos.le two_pos (by norm_num)
    · exact div_lt_div_of_pos_left pi_pos (by norm_num) (by norm_num)
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h2 h1.le two_ne_zero) (by norm_num)

end Fiedler1973
