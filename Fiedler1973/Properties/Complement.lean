module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Fiedler1973.Introduction.Connected
public import Fiedler1973.Properties.Complete
public import Fiedler1973.Properties.Monotone
public import Fiedler1973.Properties.Valency

/-! # Section 3: 3.7, the number `b(G)` -/

@[expose] public section

open Matrix Finset SimpleGraph

namespace Fiedler1973

variable {V : Type*}

/-- **Proof of 3.7** (`3.7:sum`): `A(G) + A(Ḡ) = nI - J`. -/
theorem lapMatrix_add_lapMatrix_compl [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.lapMatrix ℝ + Gᶜ.lapMatrix ℝ = (Fintype.card V : ℝ) • 1 - Matrix.of 1 := by
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · have h1 : G.degree i + 1 ≤ Fintype.card V := G.degree_lt_card_verts i
    have h2 : G.degree i + Gᶜ.degree i + 1 = Fintype.card V := by rw [degree_compl]; omega
    have h3 : (G.degree i + Gᶜ.degree i + 1 : ℝ) = Fintype.card V := by exact_mod_cast h2
    rw [Matrix.add_apply, (lapMatrix_entries G).2, (lapMatrix_entries Gᶜ).2, Matrix.sub_apply,
      Matrix.smul_apply, one_apply_eq, ← h3]
    simp
  · rw [Matrix.add_apply, (lapMatrix_entries G).1 i j hij, (lapMatrix_entries Gᶜ).1 i j hij]
    by_cases h : G.Adj i j <;> simp [h, hij]

/-- `xᵀA(G)x + xᵀA(Ḡ)x = n` for `x ∈ W`. -/
private theorem form_add_form_compl [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {x : V → ℝ} (hx : x ∈ W V) :
    x ⬝ᵥ G.lapMatrix ℝ *ᵥ x + x ⬝ᵥ Gᶜ.lapMatrix ℝ *ᵥ x = Fintype.card V := by
  rw [← dotProduct_add, ← add_mulVec, lapMatrix_add_lapMatrix_compl, dotProduct_sub_mulVec hx]

/-- **3.7, 1°, equation (5)** (`3.7:5`): `b(G) = max xᵀA(G)x` over `x ∈ W`. -/
theorem equation5 [Fintype V] [DecidableEq V] [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    IsGreatest ((fun x => x ⬝ᵥ G.lapMatrix ℝ *ᵥ x) '' W V) (complementaryConnectivity G) := by
  obtain ⟨⟨x, hx, hmin⟩, hle⟩ := algebraicConnectivity_isLeast Gᶜ
  simp only at hmin
  rw [complementaryConnectivity, Nat.card_eq_fintype_card]
  refine ⟨⟨x, hx, ?_⟩, ?_⟩
  · simp only
    linarith [form_add_form_compl G hx]
  · rintro _ ⟨y, hy, rfl⟩
    have := hle ⟨y, hy, rfl⟩
    simp only at this ⊢
    linarith [form_add_form_compl G hy]

/-- `yᵀA(G)y ≤ b(G) yᵀy` for every vector `y` orthogonal to `e`. -/
theorem le_complementaryConnectivity_mul [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {y : V → ℝ} (hy : y ⬝ᵥ 1 = 0) :
    y ⬝ᵥ G.lapMatrix ℝ *ᵥ y ≤ complementaryConnectivity G * (y ⬝ᵥ y) := by
  rcases eq_or_ne y 0 with rfl | h0
  · simp
  obtain ⟨hpos, x, hx, h⟩ := exists_mem_W_of_ne_zero h0 hy
  rw [h, mul_comm]
  exact mul_le_mul_of_nonneg_right ((equation5 G).2 ⟨x, hx, rfl⟩) hpos.le

/-- `b(K₁) = 0`. -/
theorem complementaryConnectivity_of_subsingleton [Finite V] [Subsingleton V] (G : SimpleGraph V) :
    complementaryConnectivity G = 0 := by
  rw [complementaryConnectivity, algebraicConnectivity,
    dite_eq_right (not_nontrivial_iff_subsingleton.2 inferInstance), sub_self]

/-- `b(G) ≥ 0`. -/
theorem complementaryConnectivity_nonneg [Finite V] (G : SimpleGraph V) :
    0 ≤ complementaryConnectivity G := by
  classical
  have := Fintype.ofFinite V
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact (complementaryConnectivity_of_subsingleton G).ge
  · obtain ⟨⟨x, -, hx⟩, -⟩ := equation5 G
    rw [← hx]
    simpa using (lapMatrix_properties G).2.2.2.dotProduct_mulVec_nonneg x

/-- The eigenvalues of a matrix are the numbers with a nonzero eigenvector. -/
theorem mem_spectrum_iff_exists [Fintype V] [DecidableEq V] {M : Matrix V V ℝ} {l : ℝ} :
    l ∈ spectrum ℝ M ↔ ∃ x : V → ℝ, x ≠ 0 ∧ M *ᵥ x = l • x := by
  rw [← spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · intro h
    obtain ⟨x, hx⟩ := h.exists_hasEigenvector
    exact ⟨x, hx.2, by simpa using hx.apply_eq_smul⟩
  · rintro ⟨x, hx0, hx⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.2 (by simpa using hx), hx0⟩


/-- **3.7, 1°** (`3.7.1`): `b(G)` is the maximum eigenvalue of `A(G)`. -/
theorem theorem3_7_1 [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    IsGreatest (spectrum ℝ (G.lapMatrix ℝ)) (complementaryConnectivity G) := by
  by_cases hV : Nontrivial V
  · obtain ⟨x, ⟨hx1, hxe⟩, hx⟩ := exists_eigenvector Gᶜ
    constructor
    · refine mem_spectrum_iff_exists.2 ⟨x, fun h => by simp [h] at hx1, ?_⟩
      have hJ : (Matrix.of 1 : Matrix V V ℝ) *ᵥ x = (x ⬝ᵥ 1) • 1 := by
        ext i; simp [mulVec, dotProduct]
      rw [eq_sub_of_add_eq (lapMatrix_add_lapMatrix_compl G), sub_mulVec, sub_mulVec, smul_mulVec,
        one_mulVec, hJ, hxe, zero_smul, sub_zero, hx, complementaryConnectivity,
        Nat.card_eq_fintype_card, sub_smul]
    · intro l hl
      obtain ⟨y, hy0, hy⟩ := mem_spectrum_iff_exists.1 hl
      rcases eq_or_ne l 0 with rfl | hl0
      · exact complementaryConnectivity_nonneg G
      -- an eigenvector for an eigenvalue other than `0` is orthogonal to `e`
      have hye : y ⬝ᵥ 1 = 0 := by
        have h1 : (1 : V → ℝ) ⬝ᵥ G.lapMatrix ℝ *ᵥ y = 0 := by
          rw [dotProduct_mulVec, ← mulVec_transpose, G.isSymm_lapMatrix (R := ℝ),
            G.lapMatrix_mulVec_one_eq_zero ℝ, zero_dotProduct]
        rw [hy, dotProduct_smul, smul_eq_mul, dotProduct_comm] at h1
        exact (mul_eq_zero.1 h1).resolve_left hl0
      have hpos : 0 < y ⬝ᵥ y := lt_of_le_of_ne (sum_nonneg fun i _ => mul_self_nonneg _)
        fun h => hy0 (dotProduct_self_eq_zero.1 h.symm)
      have h1 := le_complementaryConnectivity_mul G hye
      rw [hy, dotProduct_smul, smul_eq_mul] at h1
      exact le_of_mul_le_mul_right h1 hpos
  · have : Subsingleton V := not_nontrivial_iff_subsingleton.1 hV
    have hc : Nat.card V = 1 := Nat.card_eq_one_iff_unique.2 ⟨this, ‹_›⟩
    have h0 : G.lapMatrix ℝ = 0 := by
      ext i j
      have h1 := G.degree_lt_card_verts i
      rw [← Nat.card_eq_fintype_card, hc, Nat.lt_one_iff] at h1
      rw [Subsingleton.elim j i, (lapMatrix_entries G).2, h1]
      simp
    rw [complementaryConnectivity_of_subsingleton, h0, spectrum.zero_eq]
    exact isGreatest_singleton

/-- `b(Kₙ) = n` for `n ≥ 2` (`3.9:complete`). -/
theorem complementaryConnectivity_top [Finite V] [Nontrivial V] :
    complementaryConnectivity (⊤ : SimpleGraph V) = Nat.card V := by
  rw [complementaryConnectivity, compl_top,
    (algebraicConnectivity_eq_zero_iff _).2 fun h => not_preconnected_bot h.preconnected, sub_zero]

/-- **3.7, 1°, inequality (6)** (`3.7:6`): `a(G) ≤ b(G)`, with equality if and only if `G` is a
complete graph or a void graph. -/
theorem inequality6 [Finite V] [Nontrivial V] (G : SimpleGraph V) :
    algebraicConnectivity G ≤ complementaryConnectivity G ∧
      (algebraicConnectivity G = complementaryConnectivity G ↔ G = ⊤ ∨ G = ⊥) := by
  classical
  have := Fintype.ofFinite V
  refine ⟨?_, fun h => ?_, ?_⟩
  · obtain ⟨⟨x, hx, h⟩, -⟩ := algebraicConnectivity_isLeast G
    exact (equation5 G).2 ⟨x, hx, h⟩
  · -- `yᵀA(G)y = c yᵀy` for every vector `y` orthogonal to `e`
    set c := algebraicConnectivity G
    have hc {y : V → ℝ} (hy : y ⬝ᵥ 1 = 0) : y ⬝ᵥ G.lapMatrix ℝ *ᵥ y = c * (y ⬝ᵥ y) :=
      le_antisymm (h ▸ le_complementaryConnectivity_mul G hy) (algebraicConnectivity_mul_le G hy)
    have hL1 : G.lapMatrix ℝ *ᵥ 1 = 0 := G.lapMatrix_mulVec_one_eq_zero ℝ
    have h1L (y : V → ℝ) : (1 : V → ℝ) ⬝ᵥ G.lapMatrix ℝ *ᵥ y = 0 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, G.isSymm_lapMatrix (R := ℝ), hL1,
        zero_dotProduct]
    -- with `y = n eᵢ - e`, the diagonal entries are equal
    have hdiag (i : V) : (Fintype.card V : ℝ) * G.lapMatrix ℝ i i = c * (Fintype.card V - 1) := by
      have hn : (Fintype.card V : ℝ) ≠ 0 := by simp
      set y : V → ℝ := (Fintype.card V : ℝ) • Pi.single i 1 - 1 with hy
      have hyw (w : V → ℝ) : y ⬝ᵥ w = Fintype.card V * w i - 1 ⬝ᵥ w := by
        simp [hy, sub_dotProduct, smul_dotProduct]
      have hye : y ⬝ᵥ 1 = 0 := by rw [hyw]; simp
      have hLy : (G.lapMatrix ℝ *ᵥ y) i = Fintype.card V * G.lapMatrix ℝ i i := by
        simp [hy, mulVec_sub, mulVec_smul, hL1, Matrix.col_apply]
      have hyi : y i = Fintype.card V - 1 := by simp [hy]
      have h1 := hc hye
      rw [hyw, hyw, h1L, hLy, hyi, dotProduct_comm 1 y, hye] at h1
      have h2 : (Fintype.card V : ℝ) * (Fintype.card V * G.lapMatrix ℝ i i) =
          Fintype.card V * (c * (Fintype.card V - 1)) := by linarith
      exact mul_left_cancel₀ hn h2
    -- with `y = eᵢ - eₖ`, the entries off the diagonal are equal
    have hoff (i k : V) (hik : i ≠ k) :
        G.lapMatrix ℝ i i + G.lapMatrix ℝ k k - 2 * G.lapMatrix ℝ i k = 2 * c := by
      have h1 := hc (y := Pi.single i 1 - Pi.single k 1) (by simp [sub_dotProduct])
      simp only [mulVec_sub, sub_dotProduct, dotProduct_sub, mulVec_single_one, single_dotProduct,
        one_mul, Matrix.col_apply, Pi.single_eq_same, Pi.single_eq_of_ne hik,
        Pi.single_eq_of_ne hik.symm] at h1
      have h2 : G.lapMatrix ℝ k i = G.lapMatrix ℝ i k := (G.isSymm_lapMatrix ℝ).apply i k
      linarith
    by_contra! hne
    obtain ⟨a, b, hab, hadj⟩ := ne_top_iff_exists_not_adj.1 hne.1
    obtain ⟨u, w, huw⟩ := ne_bot_iff_exists_adj.1 hne.2
    have h1 := hoff a b hab
    have h2 := hoff u w huw.ne
    rw [(lapMatrix_entries G).1 a b hab, ite_eq_right hadj] at h1
    rw [(lapMatrix_entries G).1 u w huw.ne, ite_eq_left huw] at h2
    have hn : (Fintype.card V : ℝ) ≠ 0 := by simp
    have hd (i k : V) : G.lapMatrix ℝ i i = G.lapMatrix ℝ k k :=
      mul_left_cancel₀ hn ((hdiag i).trans (hdiag k).symm)
    rw [hd a u, hd b u] at h1
    rw [hd w u] at h2
    linarith
  · rintro (rfl | rfl)
    · rw [theorem3_6, complementaryConnectivity_top]
    · rw [complementaryConnectivity, compl_bot, theorem3_6, sub_self]
      exact (algebraicConnectivity_eq_zero_iff _).2 fun h => not_preconnected_bot h.preconnected

/-- **Proof of 3.7, 2°** (`3.7.2:sum`): `A(G)` is the direct sum of the matrices `A(Gᵢ)` of the
components of `G`. The rows and columns of the vertices of `Gᵢ` form `A(Gᵢ)`, and the entries at two
vertices of different components are `0`. -/
theorem lapMatrix_directSum [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∀ (C : G.ConnectedComponent) [Fintype C] [DecidableEq C] [DecidableRel C.toSimpleGraph.Adj],
      (G.lapMatrix ℝ).submatrix ((↑) : C → V) (↑) = C.toSimpleGraph.lapMatrix ℝ) ∧
    ∀ i j, G.connectedComponentMk i ≠ G.connectedComponentMk j → G.lapMatrix ℝ i j = 0 := by
  refine ⟨fun C _ _ _ => ?_, fun i j hij => ?_⟩
  · ext i j
    rw [submatrix_apply]
    rcases eq_or_ne i j with rfl | hij
    · rw [(lapMatrix_entries G).2, (lapMatrix_entries C.toSimpleGraph).2]
      congr 1
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
      refine (card_nbij (fun k : C => (k : V)) (fun k hk => ?_) (fun _ _ _ _ h => Subtype.ext h)
        fun k hk => ?_).symm
      · simp only [mem_coe, mem_neighborFinset] at hk ⊢
        exact (C.toSimpleGraph_adj i.2 k.2).1 hk
      · simp only [mem_coe, mem_neighborFinset] at hk
        have hkC : k ∈ C.supp := C.mem_supp_of_adj_mem_supp i.2 hk
        refine ⟨⟨k, hkC⟩, ?_, rfl⟩
        simp only [mem_coe, mem_neighborFinset]
        exact (C.toSimpleGraph_adj i.2 hkC).2 hk
    · rw [(lapMatrix_entries G).1 i j fun h => hij (Subtype.ext h),
        (lapMatrix_entries C.toSimpleGraph).1 i j hij]
      exact if_congr (C.toSimpleGraph_adj i.2 j.2).symm rfl rfl
  · rw [(lapMatrix_entries G).1 i j fun h => hij (h ▸ rfl), ite_eq_right]
    exact fun h => hij (ConnectedComponent.sound h.reachable)

/-- At a vertex of the component `C`, the vector `A(G)x` has the value of `A(C)y`, where `y` is the
restriction of `x` to `C`. -/
private theorem lapMatrix_mulVec_component [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : G.ConnectedComponent) [Fintype C] [DecidableEq C]
    [DecidableRel C.toSimpleGraph.Adj] (x : V → ℝ) (i : C) :
    (C.toSimpleGraph.lapMatrix ℝ *ᵥ fun j => x j) i = (G.lapMatrix ℝ *ᵥ x) i := by
  classical
  rw [← (lapMatrix_directSum G).1 C, mulVec, mulVec, dotProduct, dotProduct]
  have h1 : ∑ j, G.lapMatrix ℝ i j * x j = ∑ j with j ∈ C.supp, G.lapMatrix ℝ i j * x j := by
    refine (sum_filter_of_ne fun j _ hj => ?_).symm
    by_contra h
    refine hj ?_
    rw [(lapMatrix_directSum G).2 i j fun h' => h (h'.symm.trans i.2), zero_mul]
  rw [h1, sum_subtype (p := (· ∈ C.supp)) (F := ‹Fintype C›) _ (fun j => by simp)]
  exact sum_congr (by ext; simp) fun j _ => rfl

/-- An eigenvector of the matrix of a component, extended by zero, is an eigenvector of `A(G)`. -/
private theorem mem_spectrum_component [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : G.ConnectedComponent) [Fintype C] [DecidableEq C]
    [DecidableRel C.toSimpleGraph.Adj] {y : C → ℝ} {l : ℝ} (hy0 : y ≠ 0)
    (hy : C.toSimpleGraph.lapMatrix ℝ *ᵥ y = l • y) : l ∈ spectrum ℝ (G.lapMatrix ℝ) := by
  classical
  let z : V → ℝ := fun i => if h : i ∈ C.supp then y ⟨i, h⟩ else 0
  have hz : (fun j : C => z j) = y := funext fun j => dite_eq_left j.2
  refine mem_spectrum_iff_exists.2 ⟨z, fun h => hy0 ?_, ?_⟩
  · rw [← hz, h]
    rfl
  · ext i
    by_cases hi : i ∈ C.supp
    · have h1 := lapMatrix_mulVec_component G C z ⟨i, hi⟩
      rw [hz] at h1
      rw [← h1, hy]
      have hzi : z i = y ⟨i, hi⟩ := dite_eq_left hi
      rw [Pi.smul_apply, Pi.smul_apply, hzi]
    · have hzi : z i = 0 := dite_eq_right hi
      rw [Pi.smul_apply, hzi, smul_zero, mulVec, dotProduct]
      refine sum_eq_zero fun j _ => ?_
      by_cases hj : j ∈ C.supp
      · rw [(lapMatrix_directSum G).2 i j fun h => hi (h.trans hj), zero_mul]
      · rw [show z j = 0 from dite_eq_right hj, mul_zero]

/-- **3.7, 2°** (`3.7.2`): `b(G) = max b(Gᵢ)`, where `G₁, …, Gᵣ` are all components of `G`. -/
theorem theorem3_7_2 [Finite V] [Nonempty V] (G : SimpleGraph V) :
    IsGreatest (Set.range fun C : G.ConnectedComponent =>
      complementaryConnectivity C.toSimpleGraph) (complementaryConnectivity G) := by
  classical
  have := Fintype.ofFinite V
  -- an eigenvector of `A(Gᵢ)` for `b(Gᵢ)`, extended by zero
  have hle (C : G.ConnectedComponent) :
      complementaryConnectivity C.toSimpleGraph ≤ complementaryConnectivity G := by
    have : Nonempty C := C.nonempty_supp.to_subtype
    obtain ⟨y, hy0, hy⟩ := mem_spectrum_iff_exists.1 (theorem3_7_1 C.toSimpleGraph).1
    exact (theorem3_7_1 G).2 (mem_spectrum_component G C hy0 hy)
  refine ⟨?_, by rintro _ ⟨C, rfl⟩; exact hle C⟩
  -- an eigenvector of `A(G)` for `b(G)`, restricted to a component on which it is not zero
  obtain ⟨x, hx0, hx⟩ := mem_spectrum_iff_exists.1 (theorem3_7_1 G).1
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx0
  let C := G.connectedComponentMk i
  have : Nonempty C := ⟨⟨i, rfl⟩⟩
  refine ⟨C, le_antisymm (hle C) ((theorem3_7_1 C.toSimpleGraph).2 (mem_spectrum_iff_exists.2
    ⟨fun j => x j, fun h => hi (congrFun h ⟨i, rfl⟩), ?_⟩))⟩
  ext j
  rw [lapMatrix_mulVec_component, hx]
  rfl

/-- **3.7, 3°** (`3.7.3`): `b(G₁) ≤ b(G₂)` if `G₁ ⊆ G₂`, that is, `V₁ ⊆ V₂` and `E₁ ⊆ E₂`. -/
theorem theorem3_7_3 [Finite V] (G₂ : SimpleGraph V) (G₁ : G₂.Subgraph) :
    complementaryConnectivity G₁.coe ≤ complementaryConnectivity G₂ := by
  classical
  have := Fintype.ofFinite V
  by_cases hV : Nontrivial G₁.verts
  · have : Nontrivial V := (Subtype.val_injective (p := (· ∈ G₁.verts))).nontrivial
    obtain ⟨⟨x, ⟨hx1, hxe⟩, hx⟩, -⟩ := equation5 G₁.coe
    simp only at hx
    -- the vector `x`, extended by zero
    let y : V → ℝ := fun i => if h : i ∈ G₁.verts then x ⟨i, h⟩ else 0
    have hy (i : G₁.verts) : y i = x i := dite_eq_left i.2
    have hsum {f : V → ℝ} (hf : ∀ i ∉ G₁.verts, f i = 0) : ∑ i, f i = ∑ i : G₁.verts, f i := by
      rw [← sum_subtype (univ.filter (· ∈ G₁.verts)) (fun i => by simp) f]
      refine (sum_filter_of_ne fun i _ hi => ?_).symm
      by_contra h
      exact hi (hf i h)
    have hle {f : V → ℝ} (hf : ∀ i, 0 ≤ f i) : ∑ i : G₁.verts, f i ≤ ∑ i, f i := by
      rw [← sum_subtype (univ.filter (· ∈ G₁.verts)) (fun i => by simp) f]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hf i
    have hyW : y ∈ W V := by
      constructor
      · rw [← hx1, dotProduct, hsum fun i hi => by simp [y, hi]]
        exact sum_congr rfl fun i _ => by rw [hy]
      · rw [← hxe, dotProduct, hsum fun i hi => by simp [y, hi]]
        exact sum_congr rfl fun i _ => by rw [hy]; rfl
    refine le_trans ?_ ((equation5 G₂).2 ⟨y, hyW, rfl⟩)
    simp only
    rw [← hx, dotProduct_lapMatrix_mulVec, dotProduct_lapMatrix_mulVec]
    refine div_le_div_of_nonneg_right ?_ two_pos.le
    have hnn (i j : V) : 0 ≤ if G₂.Adj i j then (y i - y j) ^ 2 else 0 := by positivity
    refine le_trans (sum_le_sum fun i _ => ?_) (hle fun i => sum_nonneg fun j _ => hnn i j)
    refine le_trans (sum_le_sum fun j _ => ?_) (hle fun j => hnn i j)
    rw [hy, hy]
    by_cases h : G₁.Adj i j
    · simp [h, G₁.adj_sub h]
    · rw [ite_eq_right (by simpa using h)]
      positivity
  · have : Subsingleton G₁.verts := not_nontrivial_iff_subsingleton.1 hV
    rw [complementaryConnectivity_of_subsingleton]
    exact complementaryConnectivity_nonneg G₂

/-- **3.7, 4°** (`3.7.4`): `b(G₁ ∪ G₂) ≤ b(G₁) + b(G₂) - a(G₁ ∩ G₂)`, for graphs with the same set of
vertices. -/
theorem theorem3_7_4 [Finite V] [Nontrivial V] (G₁ G₂ : SimpleGraph V) :
    complementaryConnectivity (G₁ ⊔ G₂) ≤
      complementaryConnectivity G₁ + complementaryConnectivity G₂ -
        algebraicConnectivity (G₁ ⊓ G₂) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨⟨x, hx, h⟩, -⟩ := equation5 (G₁ ⊔ G₂)
  have h1 := (equation5 G₁).2 ⟨x, hx, rfl⟩
  have h2 := (equation5 G₂).2 ⟨x, hx, rfl⟩
  have h3 := (algebraicConnectivity_isLeast (G₁ ⊓ G₂)).2 ⟨x, hx, rfl⟩
  simp only at h h1 h2 h3
  rw [← h, lapMatrix_sup, sub_mulVec, add_mulVec, dotProduct_sub, dotProduct_add]
  linarith

section Norm

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- **Proof of 3.7, 5°** (`3.7.5:norm`): the norm of `A(G)` with respect to the vector norm
`max |xᵢ|`, which is `max ∑ₖ |aᵢₖ|`, is `2 max vᵢ(G)`. -/
theorem norm_lapMatrix [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ‖G.lapMatrix ℝ‖ = 2 * G.maxDegree := by
  have hrow (i : V) : ∑ j, ‖G.lapMatrix ℝ i j‖₊ = 2 * G.degree i := by
    rw [← add_sum_erase _ _ (mem_univ i), (lapMatrix_entries G).2, two_mul]
    congr 1
    · simp
    · rw [degree_eq_sum_if_adj, ← add_sum_erase _ _ (mem_univ i), ite_eq_right (G.irrefl), zero_add]
      refine sum_congr rfl fun j hj => ?_
      rw [(lapMatrix_entries G).1 i j (ne_of_mem_erase hj).symm]
      split_ifs <;> simp
  rw [linfty_opNorm_def]
  simp only [hrow]
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  have h1 : univ.sup (fun i => (2 * G.degree i : NNReal)) = 2 * G.maxDegree := by
    refine le_antisymm (Finset.sup_le fun i _ => ?_) ?_
    · exact mul_le_mul_right (Nat.cast_le.2 (G.degree_le_maxDegree i)) _
    · rw [hv]
      exact le_sup (f := fun i => (2 * G.degree i : NNReal)) (mem_univ v)
  rw [h1]
  simp

end Norm

/-- **3.7, 5°** (`3.7.5`): `(n / (n - 1)) max vᵢ(G) ≤ b(G) ≤ 2 max vᵢ(G)`. -/
theorem theorem3_7_5 [Fintype V] [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fintype.card V / (Fintype.card V - 1) * G.maxDegree ≤ complementaryConnectivity G ∧
      complementaryConnectivity G ≤ 2 * G.maxDegree := by
  classical
  have hn : (1 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.one_lt_card
  constructor
  · -- 3.5 for the complementary graph
    have h1 := (theorem3_5 Gᶜ).1
    obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    have h2 : (Gᶜ.minDegree : ℝ) ≤ Fintype.card V - 1 - G.maxDegree := by
      have h3 := Gᶜ.minDegree_le_degree v
      have h4 : G.degree v + 1 ≤ Fintype.card V := G.degree_lt_card_verts v
      rw [degree_compl, ← hv] at h3
      have h5 : Gᶜ.minDegree + G.maxDegree + 1 ≤ Fintype.card V := by omega
      have h6 : (Gᶜ.minDegree + G.maxDegree + 1 : ℝ) ≤ Fintype.card V := by exact_mod_cast h5
      linarith
    have h3 : algebraicConnectivity Gᶜ ≤
        Fintype.card V / (Fintype.card V - 1) * (Fintype.card V - 1 - G.maxDegree) :=
      h1.trans (mul_le_mul_of_nonneg_left h2 (div_nonneg (by linarith) (by linarith)))
    rw [mul_sub, div_mul_cancel₀ _ (by linarith)] at h3
    rw [complementaryConnectivity, Nat.card_eq_fintype_card]
    linarith
  · let _ : NormedRing (Matrix V V ℝ) := Matrix.linftyOpNormedRing
    let _ : NormedAlgebra ℝ (Matrix V V ℝ) := Matrix.linftyOpNormedAlgebra
    rw [← norm_lapMatrix G]
    exact (Real.le_norm_self _).trans (spectrum.norm_le_norm_of_mem (theorem3_7_1 G).1)

end Fiedler1973
