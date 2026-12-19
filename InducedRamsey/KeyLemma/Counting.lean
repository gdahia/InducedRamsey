/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.TypeStar
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting graphs with prescribed neighborhoods

The probabilities over the uniform random graph `G(N, 1/2)` in Section 6 of Aragão, Campos, Dahia,
Filipe and Marciano, *An exponential upper bound for induced Ramsey numbers*, are counts of graphs
on the vertex type `V`.

For disjoint sets `A` and `U` of vertices, the neighborhoods in `U` of the vertices `v ∈ A` are
independent and uniformly distributed subsets of `U`, also after conditioning on any property of the
edges inside `U`. This is Claim 6.12 of the paper. The proof toggles the edges between `A` and `U`.

## Main definitions

* `SimpleGraph.restrict G U`: the graph of the edges of `G` inside `U`.
* `SimpleGraph.nbrIn G U v`: the neighbors of `v` in `U`.

## Main statements

* `SimpleGraph.card_filter_nbrIn_mem_le`: the upper bound that follows from Claim 6.12.
* `SimpleGraph.card_image_restrict_le`: the number of graphs on `U`.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*} {G G' : SimpleGraph V}

/-! ### The graph that `G` induces on a set -/

/-- The graph with the edges of `G` that lie inside `U`. -/
@[expose] def restrict (G : SimpleGraph V) (U : Set V) : SimpleGraph V where
  Adj x y := x ∈ U ∧ y ∈ U ∧ G.Adj x y
  symm := ⟨fun _ _ ⟨hx, hy, h⟩ ↦ ⟨hy, hx, h.symm⟩⟩
  loopless := ⟨fun x ⟨_, _, h⟩ ↦ G.loopless.irrefl x h⟩

lemma restrict_adj {U : Set V} {x y : V} :
    (G.restrict U).Adj x y ↔ x ∈ U ∧ y ∈ U ∧ G.Adj x y := .rfl

lemma restrict_adj_of_mem {U : Set V} {x y : V} (hx : x ∈ U) (hy : y ∈ U) :
    (G.restrict U).Adj x y ↔ G.Adj x y := by
  simp [restrict_adj, hx, hy]

lemma restrict_eq_restrict_iff {U : Set V} :
    G.restrict U = G'.restrict U ↔ ∀ x ∈ U, ∀ y ∈ U, G.Adj x y ↔ G'.Adj x y := by
  constructor
  · intro h x hx y hy
    rw [← restrict_adj_of_mem hx hy, h, restrict_adj_of_mem hx hy]
  · intro h
    ext x y
    simp only [restrict_adj]
    grind

/-! ### Toggling edges -/

/-- The graph obtained from `G` by toggling the edges `v u` with `v ∈ A`, `u ∈ U` and `u ∈ d v`. -/
private def toggle (G : SimpleGraph V) (A U : Set V) (d : V → Set V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ (G.Adj x y ↔ ¬ ((x ∈ A ∧ y ∈ U ∧ y ∈ d x) ∨ (y ∈ A ∧ x ∈ U ∧ x ∈ d y)))
  symm := ⟨fun x y ⟨hne, h⟩ ↦ ⟨hne.symm, by grind [G.adj_comm x y]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private lemma toggle_toggle (G : SimpleGraph V) (A U : Set V) (d : V → Set V) :
    (G.toggle A U d).toggle A U d = G := by
  ext x y
  have := G.loopless.irrefl x
  simp only [toggle]
  grind

private lemma toggle_adj_of_mem {A U : Set V} (hAU : Disjoint A U) {d : V → Set V} {x y : V}
    (hx : x ∈ U) (hy : y ∈ U) : (G.toggle A U d).Adj x y ↔ G.Adj x y := by
  have := G.loopless.irrefl x
  simp only [toggle]
  grind [Set.disjoint_left.1 hAU]

private lemma toggle_adj_of_mem_of_mem {A U : Set V} (hAU : Disjoint A U) {d : V → Set V} {v u : V}
    (hv : v ∈ A) (hu : u ∈ U) : (G.toggle A U d).Adj v u ↔ (G.Adj v u ↔ u ∉ d v) := by
  simp only [toggle]
  grind [Set.disjoint_left.1 hAU]

/-! ### Neighborhoods -/

open scoped Classical in
/-- The neighbors of `v` in `U`. -/
noncomputable def nbrIn (G : SimpleGraph V) (U : Finset V) (v : V) : Finset V :=
  {u ∈ U | G.Adj v u}

lemma mem_nbrIn {U : Finset V} {v u : V} : u ∈ G.nbrIn U v ↔ u ∈ U ∧ G.Adj v u := by
  simp [nbrIn]

lemma nbrIn_subset (G : SimpleGraph V) (U : Finset V) (v : V) : G.nbrIn U v ⊆ U := by
  intro u hu
  exact (mem_nbrIn.1 hu).1

variable [DecidableEq V] {A U : Finset V}

private lemma nbrIn_toggle (hAU : Disjoint A U) {d : V → Finset V} {v : V} (hv : v ∈ A)
    (hd : d v ⊆ U) : (G.toggle A U fun v ↦ d v).nbrIn U v = symmDiff (G.nbrIn U v) (d v) := by
  ext u
  have h := toggle_adj_of_mem_of_mem (G := G) (d := fun v ↦ d v) (disjoint_coe.2 hAU)
    (mem_coe.2 hv) (u := u)
  simp only [mem_nbrIn, mem_symmDiff, mem_coe] at h ⊢
  grind

/-- The neighborhoods in `U` of the vertices of `A`, and `∅` at the other vertices. -/
private noncomputable def nbrProfile (G : SimpleGraph V) (A U : Finset V) (v : V) : Finset V :=
  if v ∈ A then G.nbrIn U v else ∅

/-- Toggling the edges between `A` and `U` along `d v = symmDiff (g v) (g' v)` turns the
neighborhood profile `g` into `g'`, if `g v` and `g' v` are subsets of `U` and both profiles vanish
outside `A`. -/
private lemma nbrProfile_toggle (hAU : Disjoint A U) {g g' : V → Finset V} (hg : ∀ v ∈ A, g v ⊆ U)
    (hg' : ∀ v ∈ A, g' v ⊆ U) (hg'A : ∀ v ∉ A, g' v = ∅) (hG : G.nbrProfile A U = g) :
    (G.toggle A U fun v ↦ (symmDiff (g v) (g' v) : Finset V)).nbrProfile A U = g' := by
  ext1 v
  by_cases hv : v ∈ A
  · have hGv : G.nbrIn U v = g v := by simpa [nbrProfile, hv] using congrFun hG v
    rw [nbrProfile, ite_eq_left hv, nbrIn_toggle (d := fun v ↦ symmDiff (g v) (g' v)) hAU hv
      (symmDiff_le_sup.trans (union_subset (hg v hv) (hg' v hv))), hGv,
      symmDiff_symmDiff_cancel_left]
  · simp [nbrProfile, hv, hg'A v hv]

variable [Fintype V] {𝒩 : V → Finset (Finset V)} {P : SimpleGraph V → Prop}

/-- The profiles `g` with `g v ∈ 𝒩 v` for `v ∈ A` and `g v = ∅` for `v ∉ A`. -/
private noncomputable def profiles (A : Finset V) (𝒩 : V → Finset (Finset V)) :
    Finset (V → Finset V) :=
  Fintype.piFinset fun v ↦ if v ∈ A then 𝒩 v else {∅}

private lemma mem_profiles {g : V → Finset V} :
    g ∈ profiles A 𝒩 ↔ (∀ v ∈ A, g v ∈ 𝒩 v) ∧ ∀ v ∉ A, g v = ∅ := by
  simp only [profiles, Fintype.mem_piFinset]
  grind

private lemma card_profiles (A : Finset V) (𝒩 : V → Finset (Finset V)) :
    #(profiles A 𝒩) = ∏ v ∈ A, #(𝒩 v) := by
  simp [profiles, apply_ite card]

private lemma nbrProfile_mem_profiles_iff :
    G.nbrProfile A U ∈ profiles A 𝒩 ↔ ∀ v ∈ A, G.nbrIn U v ∈ 𝒩 v := by
  simp +contextual [mem_profiles, nbrProfile]

open scoped Classical in
/-- All the fibers of the neighborhood profile over the profiles of subsets of `U` have the same
size, also after restricting to a property `P` of the edges inside `U`: toggling edges between `A`
and `U` maps one fiber bijectively onto another. -/
private lemma card_filter_nbrProfile_eq (hAU : Disjoint A U)
    (hP : ∀ G G' : SimpleGraph V, (∀ x ∈ U, ∀ y ∈ U, G.Adj x y ↔ G'.Adj x y) → (P G ↔ P G'))
    {g g' : V → Finset V} (hg : g ∈ profiles A fun _ ↦ U.powerset)
    (hg' : g' ∈ profiles A fun _ ↦ U.powerset) :
    #{G : SimpleGraph V | P G ∧ G.nbrProfile A U = g} =
      #{G : SimpleGraph V | P G ∧ G.nbrProfile A U = g'} := by
  have hmap (h h' : V → Finset V) (hh : h ∈ profiles A fun _ ↦ U.powerset)
      (hh' : h' ∈ profiles A fun _ ↦ U.powerset) (G : SimpleGraph V)
      (hG : G ∈ ({G | P G ∧ G.nbrProfile A U = h} : Finset _)) :
      G.toggle A U (fun v ↦ (symmDiff (h v) (h' v) : Finset V)) ∈
        ({G | P G ∧ G.nbrProfile A U = h'} : Finset _) := by
    simp only [mem_filter_univ, mem_profiles, mem_powerset] at hG hh hh' ⊢
    obtain ⟨hPG, hG⟩ := hG
    obtain ⟨hhU, -⟩ := hh
    obtain ⟨hh'U, hh'A⟩ := hh'
    exact ⟨(hP _ _ fun x hx y hy ↦ toggle_adj_of_mem (disjoint_coe.2 hAU) hx hy).2 hPG,
      nbrProfile_toggle hAU hhU hh'U hh'A hG⟩
  refine card_nbij' _ _ (hmap g g' hg hg') ?_ (fun G _ ↦ toggle_toggle _ _ _ _)
    (fun G _ ↦ toggle_toggle _ _ _ _)
  intro G hG
  simpa only [symmDiff_comm (g' _)] using mem_coe.2 (hmap g' g hg' hg G (mem_coe.1 hG))

open scoped Classical in
/-- The number of graphs with `P` whose neighborhood profile lies in `profiles A 𝒩` is the number
of profiles times the size of one fiber. -/
private lemma card_filter_nbrProfile_mem (hAU : Disjoint A U)
    (hP : ∀ G G' : SimpleGraph V, (∀ x ∈ U, ∀ y ∈ U, G.Adj x y ↔ G'.Adj x y) → (P G ↔ P G'))
    (h𝒩 : ∀ v ∈ A, 𝒩 v ⊆ U.powerset) :
    #{G : SimpleGraph V | P G ∧ G.nbrProfile A U ∈ profiles A 𝒩} =
      #(profiles A 𝒩) * #{G : SimpleGraph V | P G ∧ G.nbrProfile A U = fun _ ↦ ∅} := by
  rw [card_eq_sum_card_fiberwise (f := (·.nbrProfile A U)) (t := profiles A 𝒩)
    (by intro G; simp), ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl ?_
  intro g hg
  have hg₀ : g ∈ profiles A fun _ ↦ U.powerset := by
    rw [mem_profiles] at hg ⊢
    grind
  rw [← card_filter_nbrProfile_eq hAU hP hg₀ (by simp [mem_profiles]), filter_filter]
  congr 1
  grind

open scoped Classical in
/-- **Claim 6.12.** Let `A` and `U` be disjoint sets of vertices and let `P` be a property of graphs
that depends only on the edges inside `U`. The number of graphs with `P` in which every `v ∈ A` has
its neighborhood in `U` in a family `𝒩 v` of subsets of `U`, multiplied by `2 ^ (#U * #A)`, is
`∏ v ∈ A, #(𝒩 v)` times the number of graphs with `P`. -/
private lemma card_filter_nbrIn_mem_mul (hAU : Disjoint A U)
    (hP : ∀ G G' : SimpleGraph V, (∀ x ∈ U, ∀ y ∈ U, G.Adj x y ↔ G'.Adj x y) → (P G ↔ P G'))
    (h𝒩 : ∀ v ∈ A, 𝒩 v ⊆ U.powerset) :
    #{G : SimpleGraph V | P G ∧ ∀ v ∈ A, G.nbrIn U v ∈ 𝒩 v} * 2 ^ (#U * #A) =
      (∏ v ∈ A, #(𝒩 v)) * #{G : SimpleGraph V | P G} := by
  have hX := card_filter_nbrProfile_mem hAU hP fun _ _ ↦ subset_rfl
  have hY := card_filter_nbrProfile_mem hAU hP h𝒩
  simp only [nbrProfile_mem_profiles_iff, card_profiles, mem_powerset, nbrIn_subset, implies_true,
    and_true, card_powerset, prod_const, ← pow_mul] at hX hY
  rw [hX, hY]
  ring

open scoped Classical in
/-- If every family `𝒩 v` has at most `b * 2 ^ #U` members, then at most a `b ^ #A` fraction of the
graphs with `P` give every `v ∈ A` a neighborhood in `U` from `𝒩 v`. -/
lemma card_filter_nbrIn_mem_le (hAU : Disjoint A U)
    (hP : ∀ G G' : SimpleGraph V, (∀ x ∈ U, ∀ y ∈ U, G.Adj x y ↔ G'.Adj x y) → (P G ↔ P G'))
    (h𝒩 : ∀ v ∈ A, 𝒩 v ⊆ U.powerset) {b : ℝ} (hb : ∀ v ∈ A, #(𝒩 v) ≤ b * 2 ^ #U) :
    #{G : SimpleGraph V | P G ∧ ∀ v ∈ A, G.nbrIn U v ∈ 𝒩 v} ≤
      b ^ #A * #{G : SimpleGraph V | P G} := by
  have h := congrArg (Nat.cast (R := ℝ)) (card_filter_nbrIn_mem_mul hAU hP h𝒩)
  push_cast at h
  have hprod : ∏ v ∈ A, (#(𝒩 v) : ℝ) ≤ b ^ #A * 2 ^ (#U * #A) := by
    rw [pow_mul, ← mul_pow, ← prod_const]
    gcongr with v hv
    exact hb v hv
  refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ (#U * #A))
  grw [h, hprod]
  exact le_of_eq (by ring)

open scoped Classical in
/-- At most `2 ^ (#U * #U)` graphs are of the form `G.restrict U`. -/
lemma card_image_restrict_le (U : Finset V) :
    #((univ : Finset (SimpleGraph V)).image fun G ↦ G.restrict U) ≤ 2 ^ (#U * #U) := by
  rw [← card_product, ← card_powerset]
  refine card_le_card_of_injOn (fun G ↦ (U ×ˢ U).filter fun (x, y) ↦ G.Adj x y)
    (fun G _ ↦ mem_coe.2 (mem_powerset.2 (filter_subset _ _))) ?_
  intro G₁ hG₁ G₂ hG₂ h
  obtain ⟨G₁, -, rfl⟩ := mem_image.1 hG₁
  obtain ⟨G₂, -, rfl⟩ := mem_image.1 hG₂
  rw [restrict_eq_restrict_iff]
  intro x hx y hy
  simpa [restrict_adj, mem_coe.1 hx, mem_coe.1 hy] using Finset.ext_iff.1 h (x, y)

end SimpleGraph
