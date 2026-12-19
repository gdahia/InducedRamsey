/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import HypergraphContainers.Hypergraph.Basic
public import InducedRamsey.InducedCopies

/-!
# Copies extended by a new vertex

The setting of Lemma 5.1 of Aragão, Campos, Dahia, Filipe and Marciano,
*An exponential upper bound for induced Ramsey numbers*. A graph `G₀` on a set `U` is extended by
a vertex `v ∉ U` with neighborhood `N ⊆ U`, which gives the graph `G₀.withNeighbors U v N`. A copy
`L` of `F⁻` extends to a copy `L ∪ {v}` of `F` when `v` is adjacent to the right vertices of `L`.

## Main definitions

* `SimpleGraph.withNeighbors`: the graph `G₀` on `U` with a new vertex `v` adjacent to `N`.
* `InducedRamsey.copyLabel`: the label of a vertex of a copy of `F⁻`, which records whether the
  corresponding vertex of `F⁻` is adjacent to the last vertex `w` of `F`.
* `InducedRamsey.compatible`: the edges of a hypergraph whose vertices labeled `false` avoid `N`
  and whose vertices labeled `true` lie in `M`.

## Main statements

* `InducedRamsey.insert_mem_edgeSet`: Observation 3.2, the vertex `v` extends the compatible copies
  of `F⁻` to copies of `F`.
-/

public section

open Finset
open scoped Hypergraph

namespace SimpleGraph

variable {V : Type*}

/-- The graph that agrees with `G` on `U` and in which `v` is adjacent exactly to the vertices of
`N` other than `v`; it has no other edges. -/
@[expose] def withNeighbors (G : SimpleGraph V) (U : Set V) (v : V) (N : Set V) :
    SimpleGraph V where
  Adj x y := (x ∈ U ∧ y ∈ U ∧ G.Adj x y) ∨ (x = v ∧ y ∈ N ∧ y ≠ v) ∨ (y = v ∧ x ∈ N ∧ x ≠ v)
  symm := ⟨fun x y h ↦ by have := @G.adj_symm; grind⟩
  loopless := ⟨fun x h ↦ by have := G.loopless.irrefl x; grind⟩

variable {G : SimpleGraph V} {U N : Set V} {v x y : V}

private lemma withNeighbors_adj_of_mem (hv : v ∉ U) (hx : x ∈ U) (hy : y ∈ U) :
    (G.withNeighbors U v N).Adj x y ↔ G.Adj x y := by
  simp only [withNeighbors]
  grind

lemma withNeighbors_adj_left (hv : v ∉ U) (hx : x ∈ U) :
    (G.withNeighbors U v N).Adj v x ↔ x ∈ N := by
  simp only [withNeighbors]
  grind

end SimpleGraph

namespace InducedRamsey

open SimpleGraph

variable {V : Type*} {n : ℕ} {F : SimpleGraph (Fin n)} {w : Fin n} {G₀' G₀ : SimpleGraph V}
  {L : Set V}

/-! ### The labels of a copy -/

/-- A chosen embedding of `F` with vertex set `L`, for a copy `L` of `F`. -/
private noncomputable def copyEmbedding {W : Type*} {F : SimpleGraph W} {G' G : SimpleGraph V}
    (h : L ∈ E(inducedCopies F G' G)) : F ↪g G :=
  Classical.choose h

private lemma range_copyEmbedding {W : Type*} {F : SimpleGraph W} {G' G : SimpleGraph V}
    (h : L ∈ E(inducedCopies F G' G)) : Set.range (copyEmbedding h) = L :=
  (Classical.choose_spec h).left

private lemma copyEmbedding_adj {W : Type*} {F : SimpleGraph W} {G' G : SimpleGraph V}
    (h : L ∈ E(inducedCopies F G' G)) {x y : W} (hxy : F.Adj x y) :
    G'.Adj (copyEmbedding h x) (copyEmbedding h y) :=
  (Classical.choose_spec h).right hxy

open scoped Classical in
/-- The label of the vertex `u` of a copy `L` of `F⁻`: whether the vertex of `F⁻` embedded at `u`
is adjacent to `w` in `F`. The pairs `(u, copyLabel F w G₀' G₀ L u)` for `u ∈ L` form the edge `E_L`
of Section 3. The label is `false` if `L` is not a copy. -/
noncomputable def copyLabel (F : SimpleGraph (Fin n)) (w : Fin n) (G₀' G₀ : SimpleGraph V)
    (L : Set V) (u : V) : Bool :=
  decide (∃ (h : L ∈ E(inducedCopies F.deleteLast G₀' G₀)) (x : Fin (n - 1)),
    copyEmbedding h x = u ∧ F.Adj (Fin.castLE (Nat.sub_le n 1) x) w)

open scoped Classical in
private lemma copyLabel_copyEmbedding (h : L ∈ E(inducedCopies F.deleteLast G₀' G₀))
    (x : Fin (n - 1)) : copyLabel F w G₀' G₀ L (copyEmbedding h x) = true ↔
      F.Adj (Fin.castLE (Nat.sub_le n 1) x) w := by
  rw [copyLabel, decide_eq_true_iff]
  constructor
  · rintro ⟨_, y, hy, hadj⟩
    rwa [← (copyEmbedding h).injective hy]
  · intro hadj
    exact ⟨h, x, rfl, hadj⟩

/-- The edges `L` of `K` whose vertices with label `false` lie outside `N` and whose vertices with
label `true` lie in `M`, where `χ L` is the labeling of the edge `L`. -/
@[expose] def compatible (K : Hypergraph V) (χ : Set V → V → Bool) (N M : Finset V) :
    Hypergraph V where
  vertexSet := V(K)
  edgeSet := {L | L ∈ E(K) ∧ ∀ u ∈ L, (χ L u = false → u ∉ N) ∧ (χ L u = true → u ∈ M)}
  subset_vertexSet_of_mem_edgeSet' := by
    rintro L ⟨hL, -⟩
    exact hL.subset_vertexSet

lemma isUniform_compatible {K : Hypergraph V} {χ : Set V → V → Bool} {N M : Finset V} {s : ℕ}
    (hK : K.IsUniform s) : (compatible K χ N M).IsUniform s := by
  rintro L ⟨hL, -⟩
  exact hK L hL

/-! ### Extending an embedding by a vertex -/

/-- The map `Fin n → V` that agrees with `ψ` on `Fin (n - 1)` and sends `n - 1` to `v`. -/
private def extendMap (ψ : Fin (n - 1) → V) (v : V) (y : Fin n) : V :=
  if h : (y : ℕ) < n - 1 then ψ ⟨y, h⟩ else v

private lemma extendMap_castLE (ψ : Fin (n - 1) → V) (v : V) (a : Fin (n - 1)) :
    extendMap ψ v (Fin.castLE (Nat.sub_le n 1) a) = ψ a := by
  simp [extendMap, a.isLt]

private lemma extendMap_last (hw : (w : ℕ) = n - 1) (ψ : Fin (n - 1) → V) (v : V) :
    extendMap ψ v w = v := by
  simp [extendMap, hw]

/-- A vertex of `Fin n` is either the image of a vertex of `Fin (n - 1)` or `w = n - 1`. -/
private lemma exists_eq_castLE_or_eq (hw : (w : ℕ) = n - 1) (y : Fin n) :
    (∃ a : Fin (n - 1), y = Fin.castLE (Nat.sub_le n 1) a) ∨ y = w := by
  by_cases h : (y : ℕ) < n - 1
  · exact .inl ⟨⟨y, h⟩, Fin.ext rfl⟩
  · exact .inr (Fin.ext (by grind))

private lemma injective_extendMap {ψ : Fin (n - 1) → V} {v : V} (hψ : Function.Injective ψ)
    (hv : ∀ a, ψ a ≠ v) : Function.Injective (extendMap ψ v) := by
  intro y z hyz
  unfold extendMap at hyz
  split_ifs at hyz
  · exact Fin.ext (Fin.mk.inj (hψ hyz))
  · exact absurd hyz (hv _)
  · exact absurd hyz.symm (hv _)
  · grind

private lemma range_extendMap (hw : (w : ℕ) = n - 1) (ψ : Fin (n - 1) → V) (v : V) :
    Set.range (extendMap ψ v) = insert v (Set.range ψ) := by
  ext u
  constructor
  · rintro ⟨y, rfl⟩
    rcases exists_eq_castLE_or_eq hw y with ⟨a, rfl⟩ | rfl
    · exact .inr ⟨a, (extendMap_castLE ψ v a).symm⟩
    · exact .inl (extendMap_last hw ψ v)
  · rintro (rfl | ⟨a, rfl⟩)
    · exact ⟨w, extendMap_last hw ψ _⟩
    · exact ⟨_, extendMap_castLE ψ v a⟩

/-- The map `extendMap ψ v` sends the edges of `F` to edges of `G` if `ψ` sends the edges of `F⁻` to
edges of `G` and the neighbors of `w` to neighbors of `v`. -/
private lemma extendMap_adj (hw : (w : ℕ) = n - 1) {G : SimpleGraph V} {ψ : Fin (n - 1) → V} {v : V}
    (hψ : ∀ a b, F.deleteLast.Adj a b → G.Adj (ψ a) (ψ b))
    (hv : ∀ a, F.Adj (Fin.castLE (Nat.sub_le n 1) a) w → G.Adj v (ψ a)) {y z : Fin n}
    (h : F.Adj y z) : G.Adj (extendMap ψ v y) (extendMap ψ v z) := by
  rcases exists_eq_castLE_or_eq hw y with ⟨a, rfl⟩ | rfl <;>
    rcases exists_eq_castLE_or_eq hw z with ⟨b, rfl⟩ | rfl
  · simpa only [extendMap_castLE] using hψ a b h
  · simpa only [extendMap_castLE, extendMap_last hw] using (hv a h).symm
  · simpa only [extendMap_castLE, extendMap_last hw] using hv b h.symm
  · exact absurd h (F.loopless.irrefl _)

/-- The map `extendMap ψ v` reflects adjacency if `ψ` does and `v` is adjacent only to the images of
neighbors of `w`. -/
private lemma adj_of_extendMap_adj (hw : (w : ℕ) = n - 1) {G : SimpleGraph V}
    {ψ : Fin (n - 1) → V} {v : V} (hψ : ∀ a b, G.Adj (ψ a) (ψ b) → F.deleteLast.Adj a b)
    (hv : ∀ a, G.Adj v (ψ a) → F.Adj (Fin.castLE (Nat.sub_le n 1) a) w) {y z : Fin n}
    (h : G.Adj (extendMap ψ v y) (extendMap ψ v z)) : F.Adj y z := by
  rcases exists_eq_castLE_or_eq hw y with ⟨a, rfl⟩ | rfl <;>
    rcases exists_eq_castLE_or_eq hw z with ⟨b, rfl⟩ | rfl <;>
    simp only [extendMap_castLE, extendMap_last hw] at h
  · exact hψ a b h
  · exact hv a h.symm
  · exact (hv b h).symm
  · exact absurd h (G.loopless.irrefl _)

/-! ### Copies in the extended graph -/

open scoped Classical in
/-- **Observation 3.2.** Let `G = G₀.withNeighbors U v N` and let `G' ≤ G` agree with `G₀'` on `U`.
If `M` is the neighborhood of `v` in `G'`, then `v` extends every copy `L ⊆ U` of `F⁻` compatible
with `N` and `M` to a copy `L ∪ {v}` of `F` in `G'` that is induced in `G`. -/
lemma insert_mem_edgeSet (hw : (w : ℕ) = n - 1) {U : Finset V} {v : V} (hv : v ∉ U) {N : Finset V}
    {G' : SimpleGraph V} (hG' : G' ≤ G₀.withNeighbors U v N)
    (hagree : ∀ x ∈ U, ∀ y ∈ U, G'.Adj x y ↔ G₀'.Adj x y)
    (hL : L ∈ E(inducedCopies F.deleteLast G₀' G₀)) (hLU : L ⊆ U)
    (hlabel : ∀ u ∈ L, (copyLabel F w G₀' G₀ L u = false → u ∉ N) ∧
      (copyLabel F w G₀' G₀ L u = true → u ∈ ({u ∈ U | G'.Adj v u} : Finset V))) :
    insert v L ∈ E(inducedCopies F G' (G₀.withNeighbors U v N)) := by
  have hψL (a : Fin (n - 1)) : copyEmbedding hL a ∈ L :=
    (range_copyEmbedding hL).subset ⟨a, rfl⟩
  have hψU (a : Fin (n - 1)) : copyEmbedding hL a ∈ U := by exact_mod_cast hLU (hψL a)
  have hadj (a : Fin (n - 1)) (ha : F.Adj (Fin.castLE (Nat.sub_le n 1) a) w) :
      G'.Adj v (copyEmbedding hL a) := by
    obtain ⟨-, h⟩ := hlabel _ (hψL a)
    simpa [hψU a] using h ((copyLabel_copyEmbedding hL a).2 ha)
  have hG₀ (a b : Fin (n - 1)) : (G₀.withNeighbors U v N).Adj (copyEmbedding hL a)
      (copyEmbedding hL b) ↔ F.deleteLast.Adj a b := by
    rw [withNeighbors_adj_of_mem (by exact_mod_cast hv) (by exact_mod_cast hψU a)
      (by exact_mod_cast hψU b), (copyEmbedding hL).map_adj_iff]
  refine ⟨⟨⟨extendMap (copyEmbedding hL) v, injective_extendMap (copyEmbedding hL).injective ?_⟩,
    ⟨adj_of_extendMap_adj hw (by simp [hG₀]) ?_,
      extendMap_adj hw (by simp [hG₀]) (by exact (hG' <| hadj · ·))⟩⟩, ?_, ?_⟩
  · rintro a rfl
    exact hv (hψU a)
  · intro a ha
    rw [withNeighbors_adj_left (by exact_mod_cast hv) (by exact_mod_cast hψU a)] at ha
    obtain ⟨h, -⟩ := hlabel _ (hψL a)
    by_contra hF
    rw [← copyLabel_copyEmbedding hL a, Bool.not_eq_true] at hF
    exact h hF (by exact_mod_cast ha)
  · exact (range_extendMap hw _ v).trans (by rw [range_copyEmbedding])
  · intro y z hyz
    refine extendMap_adj hw ?_ hadj hyz
    intro a b hab
    exact (hagree _ (hψU a) _ (hψU b)).2 (copyEmbedding_adj hL hab)

/-- The copies of `F` inside `U` are also copies in the extended graphs. -/
lemma mem_edgeSet_of_mem_induce {U : Finset V} {v : V} (hv : v ∉ U) {N : Finset V}
    {G' : SimpleGraph V} (hagree : ∀ x ∈ U, ∀ y ∈ U, G'.Adj x y ↔ G₀'.Adj x y)
    (hL : L ∈ E((inducedCopies F G₀' G₀).induce U)) :
    L ∈ E((inducedCopies F G' (G₀.withNeighbors U v N)).induce (insert v U)) := by
  obtain ⟨⟨φ, rfl, hφ⟩, hLU⟩ := hL
  have hφU (x : Fin n) : φ x ∈ U := by exact_mod_cast hLU ⟨x, rfl⟩
  refine ⟨⟨⟨φ.toEmbedding, ?_⟩, rfl, ?_⟩, hLU.trans (Set.subset_insert _ _)⟩
  · intro x y
    rw [← φ.map_adj_iff]
    exact withNeighbors_adj_of_mem (by exact_mod_cast hv) (by exact_mod_cast hφU x)
      (by exact_mod_cast hφU y)
  · intro x y hxy
    exact (hagree _ (hφU x) _ (hφU y)).2 (hφ hxy)

/-- The copies of `F` have as many vertices as `F`. -/
lemma isUniform_inducedCopies : (inducedCopies F G₀' G₀).IsUniform n := by
  rintro _ ⟨φ, rfl, -⟩
  rw [Set.ncard_range_of_injective φ.injective, Nat.card_eq_fintype_card, Fintype.card_fin]

end InducedRamsey
