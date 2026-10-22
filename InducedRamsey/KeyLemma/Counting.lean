/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset

/-!
# Counting graphs with prescribed neighbourhoods

The probabilities over the uniform random graph `G(N, 1/2)` in Section 6 of Aragão, Campos,
Dahia, Filipe and Marciano, *An exponential upper bound for induced Ramsey numbers*, are counts of
graphs on the vertex type `V`.

The main result is `SimpleGraph.card_filter_nbrIn_mem_mul`: for disjoint sets `A` and `U` of
vertices, the neighbourhoods `N_G(v) ∩ U` of the vertices `v ∈ A` are independent and uniformly
distributed subsets of `U`, also after conditioning on any property of the edges inside `U`. This is
Claim 6.12 of the paper. The proof toggles the edges between `A` and `U`.

We also bound the number of subsets of `U` with at most `|U| / 4` elements, which gives
Observation 6.6, and the number of graphs `G.restrict U` that `G` induces on `U`.
-/

@[expose] public section

open Finset

namespace SimpleGraph

variable {V : Type*}

/-- The graph with the edges of `G` that lie inside `U`. -/
def restrict (G : SimpleGraph V) (U : Set V) : SimpleGraph V where
  Adj x y := x ∈ U ∧ y ∈ U ∧ G.Adj x y
  symm := ⟨fun _ _ h ↦ ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  loopless := ⟨fun x h ↦ G.loopless.irrefl x h.2.2⟩

lemma restrict_adj {G : SimpleGraph V} {U : Set V} {x y : V} :
    (G.restrict U).Adj x y ↔ x ∈ U ∧ y ∈ U ∧ G.Adj x y := .rfl

lemma restrict_adj_of_mem {G : SimpleGraph V} {U : Set V} {x y : V} (hx : x ∈ U) (hy : y ∈ U) :
    (G.restrict U).Adj x y ↔ G.Adj x y := by
  simp [restrict_adj, hx, hy]

lemma restrict_le_restrict {G G' : SimpleGraph V} (h : G ≤ G') (U : Set V) :
    G.restrict U ≤ G'.restrict U :=
  fun _ _ hxy ↦ ⟨hxy.1, hxy.2.1, h hxy.2.2⟩

lemma restrict_eq_restrict_iff {G G' : SimpleGraph V} {U : Set V} :
    G.restrict U = G'.restrict U ↔ ∀ x ∈ U, ∀ y ∈ U, G.Adj x y ↔ G'.Adj x y := by
  constructor
  · intro h x hx y hy
    have := congrArg (fun G ↦ G.Adj x y) h
    simp only [restrict_adj, eq_iff_iff] at this
    tauto
  · intro h
    ext x y
    simp only [restrict_adj]
    constructor
    · rintro ⟨hx, hy, hxy⟩
      exact ⟨hx, hy, (h x hx y hy).1 hxy⟩
    · rintro ⟨hx, hy, hxy⟩
      exact ⟨hx, hy, (h x hx y hy).2 hxy⟩

/-- The graph obtained from `G` by toggling the edges `v u` with `v ∈ A`, `u ∈ U` and
`u ∈ d v`. -/
def toggle (G : SimpleGraph V) (A U : Set V) (d : V → Set V) : SimpleGraph V where
  Adj x y := x ≠ y ∧
    (G.Adj x y ↔ ¬ ((x ∈ A ∧ y ∈ U ∧ y ∈ d x) ∨ (y ∈ A ∧ x ∈ U ∧ x ∈ d y)))
  symm := ⟨fun x y h ↦ by
    have := @G.adj_symm
    obtain ⟨hne, h⟩ := h
    exact ⟨hne.symm, by grind⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma toggle_toggle (G : SimpleGraph V) (A U : Set V) (d : V → Set V) :
    (G.toggle A U d).toggle A U d = G := by
  ext x y
  have := G.loopless.irrefl x
  simp only [toggle]
  by_cases hxy : x = y
  · subst hxy
    tauto
  · tauto

lemma toggle_adj_of_mem {G : SimpleGraph V} {A U : Set V} (hAU : Disjoint A U) {d : V → Set V}
    {x y : V} (hx : x ∈ U) (hy : y ∈ U) : (G.toggle A U d).Adj x y ↔ G.Adj x y := by
  have hxA : x ∉ A := fun h ↦ Set.disjoint_left.1 hAU h hx
  have hyA : y ∉ A := fun h ↦ Set.disjoint_left.1 hAU h hy
  simp only [toggle, hxA, hyA, false_and, or_self, not_false_eq_true, iff_true]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨G.ne_of_adj h, h⟩⟩

lemma toggle_adj_of_mem_of_mem {G : SimpleGraph V} {A U : Set V} (hAU : Disjoint A U)
    {d : V → Set V} {v u : V} (hv : v ∈ A) (hu : u ∈ U) :
    (G.toggle A U d).Adj v u ↔ (G.Adj v u ↔ u ∉ d v) := by
  have hvU : v ∉ U := fun h ↦ Set.disjoint_left.1 hAU hv h
  have hne : v ≠ u := fun h ↦ hvU (h ▸ hu)
  simp [toggle, hne, hv, hu, hvU]

open scoped Classical in
/-- The neighbours of `v` in `U`. -/
noncomputable def nbrIn (G : SimpleGraph V) (U : Finset V) (v : V) : Finset V :=
  {u ∈ U | G.Adj v u}

open scoped Classical in
lemma mem_nbrIn {G : SimpleGraph V} {U : Finset V} {v u : V} :
    u ∈ G.nbrIn U v ↔ u ∈ U ∧ G.Adj v u := by
  simp [nbrIn]

lemma nbrIn_subset (G : SimpleGraph V) (U : Finset V) (v : V) : G.nbrIn U v ⊆ U :=
  fun _ hu ↦ (mem_nbrIn.1 hu).1

variable [DecidableEq V]

lemma nbrIn_toggle {G : SimpleGraph V} {A U : Finset V} (hAU : Disjoint A U) {d : V → Finset V}
    (hd : ∀ v ∈ A, d v ⊆ U) {v : V} (hv : v ∈ A) :
    (G.toggle A U fun v ↦ d v).nbrIn U v = symmDiff (G.nbrIn U v) (d v) := by
  ext u
  have hAU' : Disjoint (A : Set V) U := by exact_mod_cast hAU
  simp only [mem_nbrIn, mem_symmDiff]
  by_cases hu : u ∈ U
  · rw [toggle_adj_of_mem_of_mem hAU' hv (mem_coe.2 hu)]
    simp only [mem_coe, hu, true_and]
    tauto
  · have : u ∉ d v := fun h ↦ hu (hd v hv h)
    simp [hu, this]

/-- The neighbourhoods in `U` of the vertices of `A`, and `∅` at the other vertices. -/
noncomputable def nbrProfile (G : SimpleGraph V) (A U : Finset V) (v : V) : Finset V :=
  if v ∈ A then G.nbrIn U v else ∅

/-- Toggling the edges between `A` and `U` along `d v = g v ∆ g' v` turns the neighbourhood
profile `g` into `g'`, if `g v` and `g' v` are subsets of `U` and both profiles vanish outside
`A`. -/
lemma nbrProfile_toggle {G : SimpleGraph V} {A U : Finset V} (hAU : Disjoint A U)
    {g g' : V → Finset V} (hg : ∀ v ∈ A, g v ⊆ U) (hg' : ∀ v ∈ A, g' v ⊆ U)
    (hg'A : ∀ v ∉ A, g' v = ∅) (hG : G.nbrProfile A U = g) :
    (G.toggle A U fun v ↦ (symmDiff (g v) (g' v) : Finset V)).nbrProfile A U = g' := by
  funext v
  by_cases hv : v ∈ A
  · have : G.nbrIn U v = g v := by simpa [nbrProfile, hv] using congrFun hG v
    rw [nbrProfile, ite_eq_left hv, nbrIn_toggle (d := fun v ↦ symmDiff (g v) (g' v)) hAU
      (fun v hv ↦ symmDiff_le_sup.trans (union_subset (hg v hv) (hg' v hv))) hv, this,
      symmDiff_symmDiff_cancel_left]
  · simp [nbrProfile, hv, hg'A v hv]

variable [Fintype V]

/-- The profiles `g` with `g v ∈ 𝒩 v` for `v ∈ A` and `g v = ∅` for `v ∉ A`. -/
noncomputable def profiles (A : Finset V) (𝒩 : V → Finset (Finset V)) : Finset (V → Finset V) :=
  Fintype.piFinset fun v ↦ if v ∈ A then 𝒩 v else {∅}

lemma mem_profiles {A : Finset V} {𝒩 : V → Finset (Finset V)} {g : V → Finset V} :
    g ∈ profiles A 𝒩 ↔ (∀ v ∈ A, g v ∈ 𝒩 v) ∧ ∀ v ∉ A, g v = ∅ := by
  simp only [profiles, Fintype.mem_piFinset]
  refine ⟨fun h ↦ ⟨fun v hv ↦ by simpa [hv] using h v, fun v hv ↦ by simpa [hv] using h v⟩, ?_⟩
  rintro ⟨h₁, h₂⟩ v
  by_cases hv : v ∈ A <;> simp [hv, h₁, h₂]

lemma card_profiles (A : Finset V) (𝒩 : V → Finset (Finset V)) :
    #(profiles A 𝒩) = ∏ v ∈ A, #(𝒩 v) := by
  rw [profiles, Fintype.card_piFinset]
  simp only [apply_ite card, card_singleton]
  rw [prod_ite_mem univ A (fun v ↦ #(𝒩 v)), univ_inter]

lemma nbrProfile_mem_profiles_iff {G : SimpleGraph V} {A U : Finset V}
    {𝒩 : V → Finset (Finset V)} :
    G.nbrProfile A U ∈ profiles A 𝒩 ↔ ∀ v ∈ A, G.nbrIn U v ∈ 𝒩 v := by
  simp +contextual [mem_profiles, nbrProfile]

lemma subset_of_mem_profiles {A U : Finset V} {g : V → Finset V}
    (hg : g ∈ profiles A fun _ ↦ U.powerset) (v : V) (hv : v ∈ A) : g v ⊆ U :=
  mem_powerset.1 ((mem_profiles.1 hg).1 v hv)

open scoped Classical in
/-- All the fibres of the neighbourhood profile over the profiles of subsets of `U` have the same
size, also after restricting to a property `P` of the edges inside `U`: toggling edges between
`A` and `U` maps one fibre bijectively onto another. -/
lemma card_filter_nbrProfile_eq {A U : Finset V} (hAU : Disjoint A U)
    (P : SimpleGraph V → Prop)
    (hP : ∀ G G' : SimpleGraph V, (∀ x ∈ U, ∀ y ∈ U, G.Adj x y ↔ G'.Adj x y) → (P G ↔ P G'))
    {g g' : V → Finset V} (hg : g ∈ profiles A fun _ ↦ U.powerset)
    (hg' : g' ∈ profiles A fun _ ↦ U.powerset) :
    #{G : SimpleGraph V | P G ∧ G.nbrProfile A U = g} =
      #{G : SimpleGraph V | P G ∧ G.nbrProfile A U = g'} := by
  have hAU' : Disjoint (A : Set V) U := by exact_mod_cast hAU
  have hmap (h h' : V → Finset V) (hh : h ∈ profiles A fun _ ↦ U.powerset)
      (hh' : h' ∈ profiles A fun _ ↦ U.powerset) (G : SimpleGraph V)
      (hG : G ∈ ({G | P G ∧ G.nbrProfile A U = h} : Finset _)) :
      G.toggle A U (fun v ↦ (symmDiff (h v) (h' v) : Finset V)) ∈
        ({G | P G ∧ G.nbrProfile A U = h'} : Finset _) := by
    obtain ⟨hPG, hπG⟩ := (mem_filter.1 hG).2
    exact mem_filter.2 ⟨mem_univ _, (hP _ _ fun x hx y hy ↦ toggle_adj_of_mem hAU' hx hy).2 hPG,
      nbrProfile_toggle hAU (subset_of_mem_profiles hh) (subset_of_mem_profiles hh')
        (mem_profiles.1 hh').2 hπG⟩
  refine card_nbij' _ _ (hmap g g' hg hg') ?_ (fun G _ ↦ toggle_toggle _ _ _ _)
    (fun G _ ↦ toggle_toggle _ _ _ _)
  intro G hG
  exact mem_coe.2 (by simpa only [symmDiff_comm (g' _)] using hmap g' g hg' hg G (mem_coe.1 hG))

open scoped Classical in
/-- The number of graphs with `P` whose neighbourhood profile lies in `profiles A 𝒩` is the number
of profiles times the size of one fibre. -/
lemma card_filter_nbrProfile_mem {A U : Finset V} (hAU : Disjoint A U)
    (P : SimpleGraph V → Prop)
    (hP : ∀ G G' : SimpleGraph V, (∀ x ∈ U, ∀ y ∈ U, G.Adj x y ↔ G'.Adj x y) → (P G ↔ P G'))
    {𝒩 : V → Finset (Finset V)} (h𝒩 : ∀ v ∈ A, 𝒩 v ⊆ U.powerset) :
    #{G : SimpleGraph V | P G ∧ G.nbrProfile A U ∈ profiles A 𝒩} =
      #(profiles A 𝒩) * #{G : SimpleGraph V | P G ∧ G.nbrProfile A U = fun _ ↦ ∅} := by
  rw [card_eq_sum_card_fiberwise (f := (·.nbrProfile A U)) (t := profiles A 𝒩)
    fun G hG ↦ (mem_filter.1 hG).2.2, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl ?_
  intro g hg
  have hg₀ : g ∈ profiles A fun _ ↦ U.powerset :=
    mem_profiles.2 ⟨fun v hv ↦ h𝒩 v hv ((mem_profiles.1 hg).1 v hv), (mem_profiles.1 hg).2⟩
  rw [← card_filter_nbrProfile_eq hAU P hP hg₀ (mem_profiles.2 ⟨fun _ _ ↦ by simp, fun _ _ ↦ rfl⟩)]
  congr 1
  ext G
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨⟨hPG, -⟩, rfl⟩
    exact ⟨hPG, rfl⟩
  · rintro ⟨hPG, rfl⟩
    exact ⟨⟨hPG, hg⟩, rfl⟩

open scoped Classical in
/-- **Claim 6.12.** Let `A` and `U` be disjoint sets of vertices and let `P` be a property of
graphs that depends only on the edges inside `U`. The number of graphs with `P` in which every
`v ∈ A` has its neighbourhood in `U` in a family `𝒩 v` of subsets of `U`, multiplied by
`2 ^ (|U| |A|)`, is `∏_{v ∈ A} |𝒩 v|` times the number of graphs with `P`. -/
lemma card_filter_nbrIn_mem_mul {U A : Finset V} (hAU : Disjoint A U)
    (P : SimpleGraph V → Prop)
    (hP : ∀ G G' : SimpleGraph V, (∀ x ∈ U, ∀ y ∈ U, G.Adj x y ↔ G'.Adj x y) → (P G ↔ P G'))
    (𝒩 : V → Finset (Finset V)) (h𝒩 : ∀ v ∈ A, 𝒩 v ⊆ U.powerset) :
    #{G : SimpleGraph V | P G ∧ ∀ v ∈ A, G.nbrIn U v ∈ 𝒩 v} * 2 ^ (#U * #A) =
      (∏ v ∈ A, #(𝒩 v)) * #{G : SimpleGraph V | P G} := by
  have hX := card_filter_nbrProfile_mem hAU P hP fun _ _ ↦ subset_rfl
  have hY := card_filter_nbrProfile_mem hAU P hP h𝒩
  simp only [nbrProfile_mem_profiles_iff, card_profiles, mem_powerset, nbrIn_subset,
    implies_true, and_true, card_powerset, prod_const, ← pow_mul] at hX hY
  rw [hX, hY]
  ring

open scoped Classical in
/-- If every family `𝒩 v` has at most `b 2 ^ |U|` members, then at most a `b ^ |A|` fraction of the
graphs with `P` give every `v ∈ A` a neighbourhood in `U` from `𝒩 v`. -/
lemma card_filter_nbrIn_mem_le {U A : Finset V} (hAU : Disjoint A U)
    (P : SimpleGraph V → Prop)
    (hP : ∀ G G' : SimpleGraph V, (∀ x ∈ U, ∀ y ∈ U, G.Adj x y ↔ G'.Adj x y) → (P G ↔ P G'))
    (𝒩 : V → Finset (Finset V)) (h𝒩 : ∀ v ∈ A, 𝒩 v ⊆ U.powerset) {b : ℝ}
    (h𝒩b : ∀ v ∈ A, (#(𝒩 v) : ℝ) ≤ b * 2 ^ #U) :
    (#{G : SimpleGraph V | P G ∧ ∀ v ∈ A, G.nbrIn U v ∈ 𝒩 v} : ℝ) ≤
      b ^ #A * #{G : SimpleGraph V | P G} := by
  have h := congrArg (fun n : ℕ ↦ (n : ℝ)) (card_filter_nbrIn_mem_mul hAU P hP 𝒩 h𝒩)
  push_cast at h
  have hprod : ∏ v ∈ A, (#(𝒩 v) : ℝ) ≤ b ^ #A * 2 ^ (#U * #A) := by
    rw [pow_mul, ← mul_pow, ← prod_const]
    gcongr with v hv
    exact h𝒩b v hv
  have hpos : (0 : ℝ) < 2 ^ (#U * #A) := by positivity
  refine le_of_mul_le_mul_right ?_ hpos
  rw [h]
  have := Nat.cast_nonneg (α := ℝ) #{G : SimpleGraph V | P G}
  nlinarith

open scoped Classical in
/-- At most `2 ^ (|U| |U|)` graphs are of the form `G.restrict U`. -/
lemma card_image_restrict_le (U : Finset V) :
    #((univ : Finset (SimpleGraph V)).image fun G ↦ G.restrict U) ≤ 2 ^ (#U * #U) := by
  rw [← card_product, ← card_powerset]
  refine card_le_card_of_injOn (fun G' ↦ (U ×ˢ U).filter fun x ↦ G'.Adj x.1 x.2)
    (fun G' _ ↦ mem_coe.2 (mem_powerset.2 (filter_subset _ _))) ?_
  intro G₁ hG₁ G₂ hG₂ h
  obtain ⟨G₁, -, rfl⟩ := mem_image.1 (mem_coe.1 hG₁)
  obtain ⟨G₂, -, rfl⟩ := mem_image.1 (mem_coe.1 hG₂)
  rw [restrict_eq_restrict_iff]
  intro x hx y hy
  have := congrArg (fun s : Finset (V × V) ↦ (x, y) ∈ s) h
  simp only [mem_filter, mem_product, restrict_adj, eq_iff_iff] at this
  tauto

end SimpleGraph

namespace InducedRamsey

open Real

variable {V : Type*}

/-- At most `(2 ^ (-1 / 10)) ^ |U| 2 ^ |U|` subsets of `U` have at most `|U| / 4` elements. -/
lemma card_filter_four_mul_card_le (U : Finset V) :
    (#(U.powerset.filter fun N ↦ 4 * #N ≤ #U) : ℝ) ≤
      ((2 : ℝ) ^ (-(1 / 10 : ℝ))) ^ #U * 2 ^ #U := by
  set m := #U
  have hterm (N : Finset V) (hN : 4 * #N ≤ m) : (1 : ℝ) ≤ 3 ^ ((m : ℝ) / 4) * (1 / 3) ^ #N := by
    rw [one_div, inv_pow, ← rpow_natCast, ← rpow_neg (by norm_num), ← rpow_add (by norm_num)]
    refine one_le_rpow (by norm_num) ?_
    have : (4 * #N : ℝ) ≤ m := by exact_mod_cast hN
    linarith
  have hsum : (#(U.powerset.filter fun N ↦ 4 * #N ≤ m) : ℝ) ≤
      3 ^ ((m : ℝ) / 4) * (1 / 3 + 1) ^ m := by
    rw [← sum_pow_mul_eq_add_pow, mul_sum, card_eq_sum_ones, Nat.cast_sum]
    refine (sum_le_sum ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun N _ _ ↦ by positivity)
    intro N hN
    simpa using hterm N (mem_filter.1 hN).2
  refine hsum.trans ?_
  have h3 : (3 : ℝ) ^ ((m : ℝ) / 4) = ((3 : ℝ) ^ (1 / 4 : ℝ)) ^ m := by
    rw [← rpow_natCast, ← rpow_mul (by norm_num)]
    ring_nf
  rw [h3, ← mul_pow, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ m
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 20 ≠ 0), mul_pow,
    mul_pow, ← rpow_natCast, ← rpow_mul (by norm_num), ← rpow_natCast (2 ^ _),
    ← rpow_mul (by norm_num)]
  norm_num

end InducedRamsey
