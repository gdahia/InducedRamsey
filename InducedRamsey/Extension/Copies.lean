/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import InducedRamsey.Extension.FinsetMeasure
public import InducedRamsey.InducedCopies

/-!
# Copies extended by a new vertex

The setting of Lemma 5.1 of Aragão, Campos, Dahia, Filipe and Marciano,
*An exponential upper bound for induced Ramsey numbers*. A graph `G₀` on a set `U` is extended by
a vertex `v ∉ U` with neighbourhood `N ⊆ U`, which gives the graph `G₀.withNeighbours U v N`.

An `InducedRamsey.ExtensionSetup` records the graph `F` on `Fin n` with its last vertex `w`, the
graphs `G₀' ≤ G₀`, the set `U`, the parameter `P` and a measure `μ` on the copies of `F` in `U`.
From it we define

* `ExtensionSetup.auxEdge L`, the edge `E_L ⊆ U × Bool` of Section 3 for a copy `L` of `F⁻`: it
  pairs each `u ∈ L` with whether the corresponding vertex of `F⁻` is adjacent to `w`;
* `ExtensionSetup.light`, the hypergraph of the copies of `F⁻` in `U` of load at most `1 / 4`;
* `ExtensionSetup.lightIn N M`, the light copies `L` with `E_L⁽⁰⁾ ⊆ U \ N` and `E_L⁽¹⁾ ⊆ M`, which
  `v` extends to copies of `F` when `M` is its neighbourhood in a subgraph (Observation 3.2,
  `ExtensionSetup.insert_mem_edgeSet`).
-/

@[expose] public section

open Finset
open scoped Hypergraph

namespace SimpleGraph

variable {V : Type*}

/-- The graph that agrees with `G` on `U` and in which `v` is adjacent exactly to the vertices of
`N` other than `v`; it has no other edges. -/
def withNeighbours (G : SimpleGraph V) (U : Set V) (v : V) (N : Set V) : SimpleGraph V where
  Adj x y := (x ∈ U ∧ y ∈ U ∧ G.Adj x y) ∨ (x = v ∧ y ∈ N ∧ y ≠ v) ∨ (y = v ∧ x ∈ N ∧ x ≠ v)
  symm := ⟨fun x y h ↦ by have := @G.adj_symm; grind⟩
  loopless := ⟨fun x h ↦ by have := G.loopless.irrefl x; grind⟩

variable {G : SimpleGraph V} {U N : Set V} {v x y : V}

lemma withNeighbours_adj_of_mem (hv : v ∉ U) (hx : x ∈ U) (hy : y ∈ U) :
    (G.withNeighbours U v N).Adj x y ↔ G.Adj x y := by
  simp only [withNeighbours]
  grind

lemma withNeighbours_adj_left (hv : v ∉ U) (hx : x ∈ U) :
    (G.withNeighbours U v N).Adj v x ↔ x ∈ N := by
  simp only [withNeighbours]
  grind

end SimpleGraph

namespace InducedRamsey

open SimpleGraph

variable {V : Type*}

/-- The data of Lemma 5.1: a graph `F` on `Fin n` with a vertex `w`, graphs `G₀'` and `G₀`, the set
`U`, the parameter `P` and a measure `μ`. -/
structure ExtensionSetup (V : Type*) where
  /-- The number of vertices of `F`. -/
  n : ℕ
  /-- The graph whose copies are extended. -/
  F : SimpleGraph (Fin n)
  /-- The vertex of `F` played by the new vertex. -/
  w : Fin n
  /-- The graph whose copies are counted. -/
  G₀' : SimpleGraph V
  /-- The graph in which the copies are induced. -/
  G₀ : SimpleGraph V
  /-- The set of old vertices. -/
  U : Finset V
  /-- The parameter of the Janson property. -/
  P : ℝ
  /-- A measure on the copies of `F` in `U`. -/
  μ : Finset V → ℝ

namespace ExtensionSetup

variable (D : ExtensionSetup V)

/-- The copies of `F⁻` in `G₀'` that are induced in `G₀`. -/
abbrev copies : Hypergraph V := inducedCopies D.F.deleteLast D.G₀' D.G₀

/-- A chosen embedding of `F⁻` with vertex set `L`, for a copy `L`. -/
noncomputable def emb {L : Set V} (h : L ∈ E(D.copies)) : D.F.deleteLast ↪g D.G₀ :=
  Classical.choose h

variable {D}

lemma range_emb {L : Set V} (h : L ∈ E(D.copies)) : Set.range (D.emb h) = L :=
  (Classical.choose_spec h).1

lemma emb_adj {L : Set V} (h : L ∈ E(D.copies)) {x y : Fin (D.n - 1)}
    (hxy : D.F.deleteLast.Adj x y) : D.G₀'.Adj (D.emb h x) (D.emb h y) :=
  (Classical.choose_spec h).2 hxy

variable (D)

open scoped Classical in
/-- The edge `E_L` for a copy `L` of `F⁻`: the pairs `(φ x, b)` where `φ` embeds `F⁻` onto `L` and
`b` records whether `x` is adjacent to `w` in `F`. It is empty if `L` is not a copy. -/
noncomputable def auxEdge (L : Set V) : Set (V × Bool) :=
  if h : L ∈ E(D.copies) then
    Set.range fun x ↦ (D.emb h x, decide (D.F.Adj (Fin.castLE (Nat.sub_le D.n 1) x) D.w))
  else ∅

variable {D}

open scoped Classical in
lemma mem_auxEdge {L : Set V} (h : L ∈ E(D.copies)) (x : Fin (D.n - 1)) :
    (D.emb h x, decide (D.F.Adj (Fin.castLE (Nat.sub_le D.n 1) x) D.w)) ∈ D.auxEdge L := by
  unfold auxEdge
  simp only [h, ↓reduceDIte]
  exact ⟨x, rfl⟩

lemma fst_mem_of_mem_auxEdge {L : Set V} {e : V × Bool} (he : e ∈ D.auxEdge L) : e.1 ∈ L := by
  classical
  unfold auxEdge at he
  split_ifs at he with h
  · obtain ⟨x, rfl⟩ := he
    exact (range_emb h).subset ⟨x, rfl⟩
  · exact he.elim

lemma image_fst_auxEdge {L : Set V} (h : L ∈ E(D.copies)) : Prod.fst '' D.auxEdge L = L := by
  refine (Set.image_subset_iff.2 fun e he ↦ fst_mem_of_mem_auxEdge he).antisymm ?_
  intro u hu
  rw [← range_emb h] at hu
  obtain ⟨x, rfl⟩ := hu
  exact ⟨_, mem_auxEdge h x, rfl⟩

lemma injOn_fst_auxEdge (L : Set V) : Set.InjOn Prod.fst (D.auxEdge L) := by
  classical
  unfold auxEdge
  split_ifs with h
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
    rw [(D.emb h).injective hxy]
  · exact Set.injOn_empty _

lemma ncard_auxEdge {L : Set V} (h : L ∈ E(D.copies)) : (D.auxEdge L).ncard = D.n - 1 := by
  classical
  unfold auxEdge
  simp only [h, ↓reduceDIte]
  rw [Set.ncard_range_of_injective fun x y hxy ↦ (D.emb h).injective
    (congrArg Prod.fst hxy), Nat.card_eq_fintype_card, Fintype.card_fin]

lemma ncard_of_mem_copies {L : Set V} (h : L ∈ E(D.copies)) : L.ncard = D.n - 1 := by
  rw [← range_emb h, Set.ncard_range_of_injective (D.emb h).injective, Nat.card_eq_fintype_card,
    Fintype.card_fin]

variable [Fintype V] [DecidableEq V] (D)

open scoped Classical in
/-- The vertices `u` with `(u, false) ∈ E`. -/
noncomputable def zeroPart (E : Set (V × Bool)) : Finset V := {u | (u, false) ∈ E}

open scoped Classical in
/-- The vertices `u` with `(u, true) ∈ E`. -/
noncomputable def onePart (E : Set (V × Bool)) : Finset V := {u | (u, true) ∈ E}

/-- The copies of `F⁻` in `U` of load at most `1 / 4`. -/
noncomputable def light : Hypergraph V where
  vertexSet := D.U
  edgeSet := {L | L ∈ E(D.copies) ∧ L ⊆ D.U ∧ load D.P D.μ (Set.toFinite L).toFinset ≤ 1 / 4}
  subset_vertexSet_of_mem_edgeSet' _ h := h.2.1

/-- The light copies `L` with `E_L⁽⁰⁾ ⊆ U \ N` and `E_L⁽¹⁾ ⊆ M`. -/
noncomputable def lightIn (N M : Finset V) : Hypergraph V where
  vertexSet := D.U
  edgeSet := {L | L ∈ E(D.light) ∧ zeroPart (D.auxEdge L) ⊆ D.U \ N ∧ onePart (D.auxEdge L) ⊆ M}
  subset_vertexSet_of_mem_edgeSet' _ h := h.1.2.1

/-- The hypergraph `L̂_{U'}` on `U' × Bool` of the edges `E_L` for the light copies `L ⊆ U'`. -/
noncomputable def auxHyp (U' : Finset V) : Hypergraph (V × Bool) where
  vertexSet := (U' : Set V) ×ˢ Set.univ
  edgeSet := {E | ∃ L ∈ E(D.light), L ⊆ U' ∧ D.auxEdge L = E}
  subset_vertexSet_of_mem_edgeSet' := by
    rintro _ ⟨L, hL, hLU, rfl⟩ ⟨u, b⟩ hub
    refine ⟨hLU ?_, Set.mem_univ _⟩
    exact_mod_cast fst_mem_of_mem_auxEdge hub

variable {D}

omit [DecidableEq V] in
lemma mem_zeroPart {E : Set (V × Bool)} {u : V} : u ∈ zeroPart E ↔ (u, false) ∈ E := by
  classical
  simp [zeroPart]

omit [DecidableEq V] in
lemma mem_onePart {E : Set (V × Bool)} {u : V} : u ∈ onePart E ↔ (u, true) ∈ E := by
  classical
  simp [onePart]

/-- The map `Fin n → V` that agrees with `ψ` on `Fin (n - 1)` and sends `n - 1` to `v`. -/
def _root_.InducedRamsey.extendMap {n : ℕ} (ψ : Fin (n - 1) → V) (v : V) (y : Fin n) : V :=
  if h : (y : ℕ) < n - 1 then ψ ⟨y, h⟩ else v

omit [Fintype V] [DecidableEq V] in
lemma _root_.InducedRamsey.extendMap_castLE {n : ℕ} (ψ : Fin (n - 1) → V) (v : V)
    (a : Fin (n - 1)) : extendMap ψ v (Fin.castLE (Nat.sub_le n 1) a) = ψ a := by
  simp [extendMap, a.isLt]

omit [Fintype V] [DecidableEq V] in
lemma _root_.InducedRamsey.extendMap_of_val_eq {n : ℕ} (ψ : Fin (n - 1) → V) (v : V) {y : Fin n}
    (hy : (y : ℕ) = n - 1) : extendMap ψ v y = v := by
  simp [extendMap, hy]

omit [Fintype V] [DecidableEq V] in
/-- A vertex of `Fin n` is either the image of a vertex of `Fin (n - 1)` or `w = n - 1`. -/
lemma exists_eq_castLE_or_eq_w (hw : (D.w : ℕ) = D.n - 1) (y : Fin D.n) :
    (∃ a : Fin (D.n - 1), y = Fin.castLE (Nat.sub_le D.n 1) a) ∨ y = D.w := by
  by_cases h : (y : ℕ) < D.n - 1
  · exact .inl ⟨⟨y, h⟩, Fin.ext rfl⟩
  · exact .inr (Fin.ext (by grind))

omit [Fintype V] [DecidableEq V] in
lemma emb_mem {L : Set V} (h : L ∈ E(D.copies)) (hLU : L ⊆ D.U) (a : Fin (D.n - 1)) :
    D.emb h a ∈ D.U := by
  exact_mod_cast hLU ((range_emb h).subset ⟨a, rfl⟩)

omit [DecidableEq V] in
open scoped Classical in
/-- If the one part of `E_L` lies in `M`, the neighbours of `w` in `F⁻` are sent into `M`. -/
lemma emb_mem_of_adj {L : Set V} (h : L ∈ E(D.copies)) {M : Finset V}
    (h₁ : onePart (D.auxEdge L) ⊆ M) {a : Fin (D.n - 1)}
    (hF : D.F.Adj (Fin.castLE (Nat.sub_le D.n 1) a) D.w) : D.emb h a ∈ M := by
  have h' := mem_auxEdge h a
  rw [decide_eq_true hF] at h'
  exact h₁ (mem_onePart.2 h')

open scoped Classical in
/-- If the zero part of `E_L` lies in `U \ N`, the non-neighbours of `w` in `F⁻` are sent outside
`N`. -/
lemma emb_notMem_of_not_adj {L : Set V} (h : L ∈ E(D.copies)) {N : Finset V}
    (h₀ : zeroPart (D.auxEdge L) ⊆ D.U \ N) {a : Fin (D.n - 1)}
    (hF : ¬ D.F.Adj (Fin.castLE (Nat.sub_le D.n 1) a) D.w) : D.emb h a ∉ N := by
  have h' := mem_auxEdge h a
  rw [decide_eq_false hF] at h'
  exact (mem_sdiff.1 (h₀ (mem_zeroPart.2 h'))).2

open scoped Classical in
/-- For a copy `L` in `D.lightIn N M`, where `M` is the neighbourhood of `v` in `G'`, the new vertex
`v` is adjacent in `G₀.withNeighbours U v N` to the image of `a` exactly when `a` is adjacent to `w`
in `F`. -/
lemma withNeighbours_adj_emb_iff {v : V} (hv : v ∉ D.U) {N : Finset V} {G' : SimpleGraph V}
    (hG' : G' ≤ D.G₀.withNeighbours D.U v N) {L : Set V} (h : L ∈ E(D.copies)) (hLU : L ⊆ D.U)
    (h₀ : zeroPart (D.auxEdge L) ⊆ D.U \ N) (h₁ : onePart (D.auxEdge L) ⊆ {u ∈ D.U | G'.Adj v u})
    (a : Fin (D.n - 1)) :
    (D.G₀.withNeighbours D.U v N).Adj v (D.emb h a) ↔
      D.F.Adj (Fin.castLE (Nat.sub_le D.n 1) a) D.w := by
  by_cases hF : D.F.Adj (Fin.castLE (Nat.sub_le D.n 1) a) D.w
  · exact iff_of_true (hG' (mem_filter.1 (emb_mem_of_adj h h₁ hF)).2) hF
  · refine iff_of_false ?_ hF
    rw [withNeighbours_adj_left (by exact_mod_cast hv) (by exact_mod_cast emb_mem h hLU a),
      mem_coe]
    exact emb_notMem_of_not_adj h h₀ hF

open scoped Classical in
/-- **Observation 3.2.** Let `G = G₀.withNeighbours U v N` and let `G' ≤ G` agree with `G₀'` on `U`.
If `M` is the neighbourhood of `v` in `G'`, then `v` extends every copy `L` of `F⁻` in
`D.lightIn N M` to a copy `L ∪ {v}` of `F` in `G'` that is induced in `G`. -/
lemma insert_mem_edgeSet (hw : (D.w : ℕ) = D.n - 1) {v : V} (hv : v ∉ D.U) {N : Finset V}
    {G' : SimpleGraph V} (hG' : G' ≤ D.G₀.withNeighbours D.U v N)
    (hagree : ∀ x ∈ D.U, ∀ y ∈ D.U, G'.Adj x y ↔ D.G₀'.Adj x y) {L : Set V}
    (hL : L ∈ E(D.lightIn N {u ∈ D.U | G'.Adj v u})) :
    insert v L ∈ E(inducedCopies D.F G' (D.G₀.withNeighbours D.U v N)) := by
  classical
  obtain ⟨⟨h𝒜, hLU, -⟩, h₀, h₁⟩ := hL
  set ψ := D.emb h𝒜
  have hv' : v ∉ (D.U : Set V) := by exact_mod_cast hv
  have hφw : extendMap ψ v D.w = v := extendMap_of_val_eq ψ v hw
  have hiff (y z : Fin D.n) :
      (D.G₀.withNeighbours D.U v N).Adj (extendMap ψ v y) (extendMap ψ v z) ↔ D.F.Adj y z := by
    rcases exists_eq_castLE_or_eq_w hw y with ⟨a, rfl⟩ | rfl <;>
      rcases exists_eq_castLE_or_eq_w hw z with ⟨b, rfl⟩ | rfl
    · rw [extendMap_castLE, extendMap_castLE, withNeighbours_adj_of_mem hv'
        (by exact_mod_cast emb_mem h𝒜 hLU a) (by exact_mod_cast emb_mem h𝒜 hLU b), ψ.map_adj_iff]
      rfl
    · rw [extendMap_castLE, hφw, adj_comm, withNeighbours_adj_emb_iff hv hG' h𝒜 hLU h₀ h₁]
    · rw [extendMap_castLE, hφw, withNeighbours_adj_emb_iff hv hG' h𝒜 hLU h₀ h₁, D.F.adj_comm]
    · exact iff_of_false ((D.G₀.withNeighbours D.U v N).loopless.irrefl _)
        (D.F.loopless.irrefl _)
  have hinj : Function.Injective (extendMap ψ v) := by
    intro y z hyz
    rcases exists_eq_castLE_or_eq_w hw y with ⟨a, rfl⟩ | rfl <;>
      rcases exists_eq_castLE_or_eq_w hw z with ⟨b, rfl⟩ | rfl
    · rw [extendMap_castLE, extendMap_castLE] at hyz
      rw [ψ.injective hyz]
    · rw [extendMap_castLE, hφw] at hyz
      exact absurd (hyz ▸ emb_mem h𝒜 hLU a) hv
    · rw [extendMap_castLE, hφw] at hyz
      exact absurd (hyz ▸ emb_mem h𝒜 hLU b) hv
    · rfl
  refine ⟨⟨⟨extendMap ψ v, hinj⟩, fun {y z} ↦ hiff y z⟩, ?_, ?_⟩
  · ext u
    simp only [RelEmbedding.coe_mk, Function.Embedding.coeFn_mk, Set.mem_range, Set.mem_insert_iff]
    constructor
    · rintro ⟨y, rfl⟩
      rcases exists_eq_castLE_or_eq_w hw y with ⟨a, rfl⟩ | rfl
      · rw [extendMap_castLE]
        exact .inr ((range_emb h𝒜).subset ⟨a, rfl⟩)
      · exact .inl hφw
    · rintro (rfl | hu)
      · exact ⟨D.w, hφw⟩
      · rw [← range_emb h𝒜] at hu
        obtain ⟨a, rfl⟩ := hu
        exact ⟨_, extendMap_castLE ψ v a⟩
  · intro y z hyz
    simp only [RelEmbedding.coe_mk, Function.Embedding.coeFn_mk]
    rcases exists_eq_castLE_or_eq_w hw y with ⟨a, rfl⟩ | rfl <;>
      rcases exists_eq_castLE_or_eq_w hw z with ⟨b, rfl⟩ | rfl
    · rw [extendMap_castLE, extendMap_castLE]
      exact (hagree _ (emb_mem h𝒜 hLU a) _ (emb_mem h𝒜 hLU b)).2 (emb_adj h𝒜 hyz)
    · rw [extendMap_castLE, hφw]
      exact (mem_filter.1 (emb_mem_of_adj h𝒜 h₁ hyz)).2.symm
    · rw [extendMap_castLE, hφw]
      exact (mem_filter.1 (emb_mem_of_adj h𝒜 h₁ hyz.symm)).2
    · exact absurd hyz (D.F.loopless.irrefl _)

omit [Fintype V] [DecidableEq V] in
/-- The copies of `F` inside `U` are also copies in the extended graphs. -/
lemma mem_edgeSet_of_mem_induce {v : V} (hv : v ∉ D.U) {N : Finset V} {G' : SimpleGraph V}
    (hagree : ∀ x ∈ D.U, ∀ y ∈ D.U, G'.Adj x y ↔ D.G₀'.Adj x y) {L : Set V}
    (hL : L ∈ E((inducedCopies D.F D.G₀' D.G₀).induce D.U)) :
    L ∈ E((inducedCopies D.F G' (D.G₀.withNeighbours D.U v N)).induce (insert v D.U)) := by
  obtain ⟨⟨φ, hφL, hφ⟩, hLU⟩ := hL
  have hφU (x : Fin D.n) : φ x ∈ D.U := by
    have : φ x ∈ L := hφL ▸ ⟨x, rfl⟩
    exact_mod_cast hLU this
  have hv' : v ∉ (D.U : Set V) := by exact_mod_cast hv
  refine ⟨⟨⟨φ.toEmbedding, ?_⟩, hφL, ?_⟩, hLU.trans (Set.subset_insert _ _)⟩
  · intro x y
    change (D.G₀.withNeighbours D.U v N).Adj (φ x) (φ y) ↔ _
    rw [withNeighbours_adj_of_mem hv' (by exact_mod_cast hφU x) (by exact_mod_cast hφU y),
      φ.map_adj_iff]
  · intro x y hxy
    exact (hagree _ (hφU x) _ (hφU y)).2 (hφ hxy)

end ExtensionSetup

end InducedRamsey
