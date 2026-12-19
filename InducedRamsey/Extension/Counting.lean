/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import InducedRamsey.Containers.NonJanson
public import InducedRamsey.Extension.Copies
import InducedRamsey.Extension.Image
import InducedRamsey.Extension.Numerics
import InducedRamsey.Hypergraph.Projection
import InducedRamsey.SmallSubsets
import InducedRamsey.UnionBound
import Mathlib.Data.Finset.Interval

/-!
# Few neighborhoods fail to extend the light copies

Claim 5.5 of Aragão, Campos, Dahia, Filipe and Marciano,
*An exponential upper bound for induced Ramsey numbers*, for an `s`-uniform hypergraph `K` and a
labeling `χ L` of every edge `L` by `Bool`. In the paper, the edges of `K` are the light copies of
`F⁻`, and `χ` is the labeling `InducedRamsey.copyLabel`.

Let `U` be a set of `m` vertices. For every `U' ⊆ U` with `(1 - β) * m ≤ #U'`, Theorem 4.1 applied
to the hypergraph `L̂_{U'}` of the edges `E_L = {(u, χ L u) : u ∈ L}` gives few containers. Suppose
that `N ⊆ U` contains a set `M` with about `m / (4 * r)` elements such that the edges of
`compatible K χ N M` in `U'` do not form a Janson hypergraph. Then `U' \ X⁽⁰⁾ ⊆ N` for one of these
containers `X`, and `U' \ X⁽⁰⁾` has at least `7 * m / (64 * r)` elements. A union bound over the
containers and the sets `U'` leaves at most `2 ^ m * 2 ^ (-m / (32 * r))` sets `N`.

## Main statements

* `InducedRamsey.card_exists_not_isJanson_compatible_le`: Claim 5.5.
-/

public section

open Finset
open scoped Hypergraph

namespace InducedRamsey

variable {V : Type*} {K : Hypergraph V} {χ : Set V → V → Bool} {b : V → Bool} {L : Set V}

/-! ### The edges `E_L` and the hypergraph `L̂_{U'}` -/

/-- The edge `E_L = {(u, b u) : u ∈ L}` of Section 3, for a labeling `b` of the vertices. -/
private def auxEdge (b : V → Bool) (L : Set V) : Set (V × Bool) := (fun u ↦ (u, b u)) '' L

private lemma mem_auxEdge {u : V} {i : Bool} : (u, i) ∈ auxEdge b L ↔ u ∈ L ∧ b u = i := by
  simp [auxEdge]

private lemma image_fst_auxEdge : Prod.fst '' auxEdge b L = L := by
  simp [auxEdge, Set.image_image]

private lemma injOn_fst_auxEdge : Set.InjOn Prod.fst (auxEdge b L) := by
  rintro _ ⟨u, -, rfl⟩ _ ⟨u', -, rfl⟩ (rfl : u = u')
  rfl

private lemma ncard_auxEdge : (auxEdge b L).ncard = L.ncard := by
  rw [← injOn_fst_auxEdge.ncard_image, image_fst_auxEdge]

/-- The hypergraph `L̂_{U'}` on `U' × Bool` of the edges `E_L` for the edges `L ⊆ U'` of `K`. -/
private def auxHyp (K : Hypergraph V) (χ : Set V → V → Bool) (U' : Finset V) :
    Hypergraph (V × Bool) where
  vertexSet := (U' : Set V) ×ˢ Set.univ
  edgeSet := {e | ∃ L ∈ E(K), L ⊆ U' ∧ auxEdge (χ L) L = e}
  subset_vertexSet_of_mem_edgeSet' := by
    rintro _ ⟨L, -, hL, rfl⟩ _ ⟨u, hu, rfl⟩
    exact ⟨hL hu, Set.mem_univ _⟩

variable {s : ℕ} {U U' N M : Finset V}

private lemma isUniform_auxHyp (hK : K.IsUniform s) : (auxHyp K χ U').IsUniform s := by
  rintro _ ⟨L, hL, -, rfl⟩
  rw [ncard_auxEdge, hK L hL]

private lemma ncard_vertexSet_auxHyp : V(auxHyp K χ U').ncard = 2 * #U' := by
  rw [auxHyp, Set.ncard_prod, Set.ncard_coe_finset, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_bool, mul_comm]

variable [Finite V] {X : Set (V × Bool)} {P R : ℝ} {m r : ℕ}

/-- The set `X⁽ⁱ⁾` of the vertices `u` with `(u, i) ∈ X`. -/
private noncomputable def fiber (X : Set (V × Bool)) (i : Bool) : Finset V :=
  (Set.toFinite {u | (u, i) ∈ X}).toFinset

private lemma mem_fiber {u : V} {i : Bool} : u ∈ fiber X i ↔ (u, i) ∈ X := by
  simp [fiber]

private lemma fiber_subset {i : Bool} (hX : X ⊆ V(auxHyp K χ U')) : fiber X i ⊆ U' := by
  intro u hu
  obtain ⟨huU', -⟩ := hX (mem_fiber.1 hu)
  exact_mod_cast huU'

variable [DecidableEq V]

/-! ### Containers -/

/-- If `L̂_{U'}[X]` is not `(P, R)`-Janson, then neither is `K[X⁽⁰⁾ ∩ X⁽¹⁾]`, by Lemma 3.5. -/
private lemma not_isJanson_induce_inter_fiber (hP : 0 < P) (hX : X ⊆ V(auxHyp K χ U'))
    (hXJ : ¬ ((auxHyp K χ U').induce X).IsJanson P R) :
    ¬ (K.induce (fiber X false ∩ fiber X true : Finset V)).IsJanson P R := by
  contrapose hXJ
  refine Hypergraph.IsJanson.of_image_fst (hXJ.mono ?_ ?_) (Set.toFinite _) hP ?_
  · intro u hu
    exact ⟨(u, false), mem_fiber.1 (mem_inter.1 hu).left, rfl⟩
  · rintro L ⟨hL, hLX⟩
    have hLX (u : V) (hu : u ∈ L) (i : Bool) : (u, i) ∈ X := by
      have := hLX hu
      cases i <;> simp_all [mem_fiber]
    refine ⟨auxEdge (χ L) L, ⟨⟨L, hL, ?_, rfl⟩, ?_⟩, image_fst_auxEdge⟩
    · intro u hu
      exact fiber_subset hX (mem_fiber.2 (hLX u hu true))
    · rintro _ ⟨u, hu, rfl⟩
      exact hLX u hu _
  · rintro _ ⟨⟨L, -, -, rfl⟩, -⟩
    exact injOn_fst_auxEdge

/-- If `L̂_{U'}[X]` is not `(P, R)`-Janson while `K[W]` is for every set `W ⊆ U` of at least
`m / (8 * r)` vertices, then `X⁽⁰⁾` misses more than `#X⁽¹⁾ - m / (8 * r)` vertices of `U'`. -/
private lemma card_fiber_sub_lt (hP : 0 < P)
    (hK : ∀ W ⊆ (U : Set V), (m / (8 * r) : ℝ) ≤ W.ncard → (K.induce W).IsJanson P R)
    (hU' : U' ⊆ U) (hX : X ⊆ V(auxHyp K χ U')) (hXJ : ¬ ((auxHyp K χ U').induce X).IsJanson P R) :
    (#(fiber X true) : ℝ) - m / (8 * r) < #(U' \ fiber X false) := by
  have hW : (#(fiber X false ∩ fiber X true) : ℝ) < m / (8 * r) := by
    by_contra! h
    refine not_isJanson_induce_inter_fiber hP hX hXJ (hK _ ?_ (by rwa [Set.ncard_coe_finset]))
    exact_mod_cast (inter_subset_right.trans (fiber_subset hX)).trans hU'
  have hcard : #(fiber X true) ≤ #(U' \ fiber X false) + #(fiber X false ∩ fiber X true) := by
    grw [← card_union_le, ← card_le_card]
    grind [fiber_subset (i := true) hX]
  have : (#(fiber X true) : ℝ) ≤ #(U' \ fiber X false) + #(fiber X false ∩ fiber X true) := by
    exact_mod_cast hcard
  linarith

/-- If `M ⊆ N` and the edges of `compatible K χ N M` in `U'` are not Janson, then some container
`X` of `L̂_{U'}` satisfies `M ∩ U' ⊆ X⁽¹⁾` and `U' \ X⁽⁰⁾ ⊆ N`. -/
private lemma exists_container (hMN : M ⊆ N) {𝒳 : Finset (Set (V × Bool))}
    (h𝒳 : ∀ L ⊆ V(auxHyp K χ U'), ¬ ((auxHyp K χ U').induce L).IsJanson P R → ∃ X ∈ 𝒳, L ⊆ X)
    (hJ : ¬ ((compatible K χ N M).induce U').IsJanson P R) :
    ∃ X ∈ 𝒳, M ∩ U' ⊆ fiber X true ∧ U' \ fiber X false ⊆ N := by
  set I : Set (V × Bool) := {(u, i) : V × Bool | u ∈ U' ∧ (i = false → u ∉ N) ∧ (i = true → u ∈ M)}
  have hI : ¬ ((auxHyp K χ U').induce I).IsJanson P R := by
    contrapose hJ
    refine (hJ.image_of_injOn (f := Prod.fst) ?_).mono ?_ ?_
    · rintro ⟨u, i⟩ ⟨-, hi₀, hi₁⟩ ⟨u', j⟩ ⟨-, hj₀, hj₁⟩ (rfl : u = u')
      cases i <;> cases j <;> grind
    · rintro _ ⟨⟨u, i⟩, ⟨hu, -⟩, rfl⟩
      exact hu
    · rintro _ ⟨_, ⟨⟨L, hL, hLU', rfl⟩, hLI⟩, rfl⟩
      rw [image_fst_auxEdge]
      refine ⟨⟨hL, ?_⟩, hLU'⟩
      intro u hu
      obtain ⟨-, h⟩ := hLI (mem_auxEdge.2 ⟨hu, rfl⟩)
      exact h
  obtain ⟨X, hX, hIX⟩ := h𝒳 I (fun _ ⟨hu, _⟩ ↦ ⟨hu, Set.mem_univ _⟩) hI
  refine ⟨X, hX, ?_, ?_⟩
  · intro u hu
    exact mem_fiber.2 (hIX (by simp_all [I]))
  · intro u hu
    by_contra huN
    exact (mem_sdiff.1 hu).right (mem_fiber.2 (hIX (by simp_all [I])))

omit [DecidableEq V] in
/-- **Theorem 4.1** for `L̂_{U'}` with `t = 2 ^ 9 * r` and `q = 1 / (2 ^ 13 * r ^ 2)`, when
`m ≤ 2 * #U'` and `#U' ≤ m`. By (5.7) there are at most `2 ^ (m / (64 * r))` containers. -/
private lemma exists_auxHyp_containers (hK : K.IsUniform s) (hr : 2 ≤ r) (hP : 0 < P) (hsm : s ≤ m)
    (hPq : P ≤ 1 / (2 ^ 13 * r ^ 2) / (16 * (2 ^ 9 * r) * s ^ 2))
    (hR : 2 * m * P / (2 ^ 9 * r) ≤ R) (hU'₁ : m ≤ 2 * #U') (hU'₂ : #U' ≤ m) :
    ∃ 𝒳 : Finset (Set (V × Bool)), #𝒳 ≤ (2 : ℝ) ^ (m / (64 * r) : ℝ) ∧
      (∀ X ∈ 𝒳, X ⊆ V(auxHyp K χ U') ∧ ¬ ((auxHyp K χ U').induce X).IsJanson P R) ∧
      ∀ L ⊆ V(auxHyp K χ U'), ¬ ((auxHyp K χ U').induce L).IsJanson P
        (Hypergraph.containerFactor s (2 ^ 9 * r) (1 / (2 ^ 13 * r ^ 2)) * R) →
        ∃ X ∈ 𝒳, L ⊆ X := by
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hU' : (#U' : ℝ) ≤ m := by exact_mod_cast hU'₂
  have hq : 1 / (2 ^ 13 * (r : ℝ) ^ 2) ≤ 1 / 16 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hR' : V(auxHyp K χ U').ncard * P / (2 ^ 9 * r) ≤ R := by
    grw [← hR, ncard_vertexSet_auxHyp]
    push_cast
    gcongr
  obtain ⟨𝒳, hcard, h𝒳⟩ := Hypergraph.exists_containers_not_isJanson_of_le (Set.toFinite _)
    (isUniform_auxHyp hK) (by grind [ncard_vertexSet_auxHyp]) (by nlinarith) (by positivity) hq hP
    hPq hR'
  refine ⟨(Set.toFinite 𝒳).toFinset, ?_, by simpa using h𝒳⟩
  rw [← Set.ncard_eq_toFinset_card]
  refine hcard.trans (two_div_rpow_le hr (by positivity) ?_)
  rw [ncard_vertexSet_auxHyp]
  push_cast
  linarith

/-! ### The union bound -/

/-- The arithmetic of the gap (5.8):
`m / (4 * r) - 1 - β * m - m / (8 * r) ≥ 7 * m / (64 * r)` for `β = 1 / (2 ^ 7 * r ^ 2)`, `r ≥ 2`
and `3 * m ≥ 256 * r`. -/
private lemma gap_arith {m r : ℝ} (hr : 2 ≤ r) (hm : 256 * r ≤ 3 * m) :
    7 * m / (64 * r) ≤ m / (4 * r) - 1 - 1 / (2 ^ 7 * r ^ 2) * m - m / (8 * r) := by
  have hr₀ : 0 < r := by linarith
  have key : m / (4 * r) - 1 - 1 / (2 ^ 7 * r ^ 2) * m - m / (8 * r) - 7 * m / (64 * r) =
      (m * (2 * r - 1) - 128 * r ^ 2) / (128 * r ^ 2) := by
    field_simp
    ring
  have : 0 ≤ (m * (2 * r - 1) - 128 * r ^ 2) / (128 * r ^ 2) :=
    div_nonneg (by nlinarith) (by positivity)
  linarith

/-- For a container `X` such that `X⁽¹⁾` has at least `m / (4 * r) - 1 - β * m` vertices, at most
`2 ^ (m - 7 * m / (64 * r))` sets `N ⊆ U` contain `U' \ X⁽⁰⁾`. -/
private lemma card_sdiff_fiber_subset_le (hr : 2 ≤ r) (hU : #U = m) (hm : (256 * r : ℝ) ≤ 3 * m)
    (hP : 0 < P)
    (hK : ∀ W ⊆ (U : Set V), (m / (8 * r) : ℝ) ≤ W.ncard → (K.induce W).IsJanson P R)
    (hU' : U' ⊆ U) (hXV : X ⊆ V(auxHyp K χ U'))
    (hXJ : ¬ ((auxHyp K χ U').induce X).IsJanson P R)
    (hX : (m / (4 * r) : ℝ) - 1 - 1 / (2 ^ 7 * r ^ 2) * m ≤ #(fiber X true)) :
    #{N ∈ U.powerset | U' \ fiber X false ⊆ N} ≤ (2 : ℝ) ^ ((m : ℝ) - 7 * m / (64 * r)) := by
  have hsub : U' \ fiber X false ⊆ U := sdiff_subset.trans hU'
  rw [(by ext; simp [and_comm] : {N ∈ U.powerset | U' \ fiber X false ⊆ N} =
    Icc (U' \ fiber X false) U), card_Icc_finset hsub, hU, Nat.cast_pow, Nat.cast_ofNat,
    ← Real.rpow_natCast, Nat.cast_sub (hU ▸ card_le_card hsub)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  linarith [gap_arith (by exact_mod_cast hr : (2 : ℝ) ≤ r) hm, card_fiber_sub_lt hP hK hU' hXV hXJ]

omit [DecidableEq V] in
open scoped Classical in
/-- A single set `U'` with `(1 - β) * m ≤ #U'` excludes at most
`2 ^ (m / (64 * r)) * 2 ^ (m - 7 * m / (64 * r))` sets `N ⊆ U`, by the union bound over the
containers of `L̂_{U'}`. -/
private lemma card_not_isJanson_compatible_le (hK : K.IsUniform s) (hr : 2 ≤ r) (hU : #U = m)
    (hm : (256 * r : ℝ) ≤ 3 * m) (hP : 0 < P) (hsm : s ≤ m)
    (hPq : P ≤ 1 / (2 ^ 13 * r ^ 2) / (16 * (2 ^ 9 * r) * s ^ 2))
    (hR : 2 * m * P / (2 ^ 9 * r) ≤ R)
    (hKU : ∀ W ⊆ (U : Set V), (m / (8 * r) : ℝ) ≤ W.ncard → (K.induce W).IsJanson P R)
    (hU' : U' ⊆ U) (hU'm : (1 - 1 / (2 ^ 7 * r ^ 2)) * m ≤ (#U' : ℝ)) :
    #{N ∈ U.powerset | ∃ M ⊆ N, (m / (4 * r) : ℝ) - 1 ≤ #M ∧
      ¬ ((compatible K χ N M).induce U').IsJanson P
        (Hypergraph.containerFactor s (2 ^ 9 * r) (1 / (2 ^ 13 * r ^ 2)) * R)} ≤
      (2 : ℝ) ^ (m / (64 * r) : ℝ) * 2 ^ ((m : ℝ) - 7 * m / (64 * r)) := by
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hβ : 1 / (2 ^ 7 * (r : ℝ) ^ 2) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hmU' : (m : ℝ) ≤ 2 * #U' := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
  obtain ⟨𝒳, h𝒳card, h𝒳J, h𝒳⟩ := exists_auxHyp_containers (χ := χ) hK hr hP hsm hPq hR
    (by exact_mod_cast hmU') (hU ▸ card_le_card hU')
  refine card_le_mul_of_subset_biUnion (by positivity)
    (s := {X ∈ 𝒳 | (m / (4 * r) : ℝ) - 1 - 1 / (2 ^ 7 * r ^ 2) * m ≤ #(fiber X true)})
    (f := fun X ↦ {N ∈ U.powerset | U' \ fiber X false ⊆ N}) ?_ ?_ ?_
  · intro N hN
    obtain ⟨hNU, M, hMN, hM, hJ⟩ := mem_filter.1 hN
    obtain ⟨X, hX, hX₁, hX₀⟩ := exists_container hMN h𝒳 hJ
    refine mem_biUnion.2 ⟨X, mem_filter.2 ⟨hX, ?_⟩, mem_filter.2 ⟨hNU, hX₀⟩⟩
    have hMU' : #M ≤ #(fiber X true) + #(U \ U') := by
      grw [← hX₁, ← card_union_le, ← card_le_card]
      grind
    have hMU' : (#M : ℝ) ≤ #(fiber X true) + #(U \ U') := by exact_mod_cast hMU'
    rw [card_sdiff_of_subset hU', Nat.cast_sub (card_le_card hU'), hU] at hMU'
    linarith
  · grw [card_filter_le, h𝒳card]
  · intro X hX
    obtain ⟨hX𝒳, hX₁⟩ := mem_filter.1 hX
    obtain ⟨hXV, hXJ⟩ := h𝒳J X hX𝒳
    exact card_sdiff_fiber_subset_le hr hU hm hP hKU hU' hXV hXJ hX₁

omit [Finite V] [DecidableEq V] in
/-- **(5.9).** At most `2 ^ (3 * m / (64 * r))` subsets of a set of `m` elements have at least
`(1 - β) * m` elements, for `β = 1 / (2 ^ 7 * r ^ 2)`. -/
private lemma card_one_sub_mul_le (hr : 2 ≤ r) (hU : #U = m) :
    #{U' ∈ U.powerset | (1 - 1 / (2 ^ 7 * r ^ 2)) * m ≤ (#U' : ℝ)} ≤
      (2 : ℝ) ^ (3 * m / (64 * r) : ℝ) := by
  classical
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hcard := U.card_filter_card_le_le_rpow_mul_pow (x := 1 / (2 ^ 7 * r ^ 2)) (by positivity)
    ((div_le_one (by positivity)).2 (by nlinarith)) (1 / (2 ^ 7 * r ^ 2) * m)
  rw [hU] at hcard
  grw [← one_div_rpow_neg_mul_one_add_pow_le hr m, ← hcard]
  norm_cast
  refine card_le_card_of_injOn (U \ ·) ?_ ?_
  · intro U' hU'
    obtain ⟨hU'U, hU'm⟩ := mem_filter.1 hU'
    have hU'U := mem_powerset.1 hU'U
    refine mem_filter.2 ⟨mem_powerset.2 sdiff_subset, ?_⟩
    rw [card_sdiff_of_subset hU'U, Nat.cast_sub (card_le_card hU'U), hU]
    linarith
  · intro U' hU' U'' hU'' h
    obtain ⟨hU', -⟩ := mem_filter.1 hU'
    obtain ⟨hU'', -⟩ := mem_filter.1 hU''
    rw [← Finset.sdiff_sdiff_eq_self (mem_powerset.1 hU'),
      ← Finset.sdiff_sdiff_eq_self (mem_powerset.1 hU'')]
    exact congrArg (U \ ·) h

/-- The final exponent of Claim 5.5. For `x = m / (64 * r)`,
`2 ^ (3 * x) * (2 ^ x * 2 ^ (m - 7 * x)) ≤ 2 ^ m * 2 ^ (-2 * x)`. -/
private lemma rpow_mul_rpow_mul_rpow_le {r : ℝ} (hr : 0 < r) :
    (2 : ℝ) ^ (3 * m / (64 * r) : ℝ) *
        ((2 : ℝ) ^ (m / (64 * r) : ℝ) * (2 : ℝ) ^ ((m : ℝ) - 7 * m / (64 * r))) ≤
      2 ^ m * 2 ^ (-(m / (32 * r) : ℝ)) := by
  rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num), ← Real.rpow_natCast,
    ← Real.rpow_add (by norm_num)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_of_sub_nonneg ?_)
  rw [(by field_simp; ring : (m : ℝ) + -(m / (32 * r)) -
    (3 * m / (64 * r) + (m / (64 * r) + (m - 7 * m / (64 * r)))) = m / (64 * r))]
  positivity

omit [DecidableEq V] in
open scoped Classical in
/-- **Claim 5.5.** Let `K` be an `s`-uniform hypergraph, `χ` a labeling of its edges and `U` a set
of `m` vertices. Let `β = 1 / (2 ^ 7 * r ^ 2)`, `q = 1 / (2 ^ 13 * r ^ 2)`, `t = 2 ^ 9 * r` and let
`η` be the factor of Theorem 4.1. If `K[W]` is `(P, R)`-Janson for every set `W ⊆ U` of at least
`m / (8 * r)` vertices and `2 * m * P / t ≤ R`, then at most `2 ^ m * 2 ^ (-m / (32 * r))` sets
`N ⊆ U` admit `U' ⊆ U` with `(1 - β) * m ≤ #U'` and `M ⊆ N` with `m / (4 * r) - 1 ≤ #M` such that
the edges of `compatible K χ N M` in `U'` do not form a `(P, η * R)`-Janson hypergraph. -/
lemma card_exists_not_isJanson_compatible_le (hK : K.IsUniform s) (hr : 2 ≤ r) (hU : #U = m)
    (hm : (256 * r : ℝ) ≤ 3 * m) (hP : 0 < P) (hsm : s ≤ m)
    (hPq : P ≤ 1 / (2 ^ 13 * r ^ 2) / (16 * (2 ^ 9 * r) * s ^ 2))
    (hR : 2 * m * P / (2 ^ 9 * r) ≤ R)
    (hKU : ∀ W ⊆ (U : Set V), (m / (8 * r) : ℝ) ≤ W.ncard → (K.induce W).IsJanson P R) :
    #{N ∈ U.powerset | ∃ U' ⊆ U, (1 - 1 / (2 ^ 7 * r ^ 2)) * m ≤ (#U' : ℝ) ∧
      ∃ M ⊆ N, (m / (4 * r) : ℝ) - 1 ≤ #M ∧ ¬ ((compatible K χ N M).induce U').IsJanson P
        (Hypergraph.containerFactor s (2 ^ 9 * r) (1 / (2 ^ 13 * r ^ 2)) * R)} ≤
      (2 : ℝ) ^ m * 2 ^ (-(m / (32 * r) : ℝ)) := by
  refine (card_le_mul_of_subset_biUnion (by positivity)
    (s := {U' ∈ U.powerset | (1 - 1 / (2 ^ 7 * r ^ 2)) * m ≤ (#U' : ℝ)})
    (f := fun U' ↦ {N ∈ U.powerset | ∃ M ⊆ N, (m / (4 * r) : ℝ) - 1 ≤ #M ∧
      ¬ ((compatible K χ N M).induce U').IsJanson P
        (Hypergraph.containerFactor s (2 ^ 9 * r) (1 / (2 ^ 13 * r ^ 2)) * R)})
    ?_ (card_one_sub_mul_le hr hU) ?_).trans
    (rpow_mul_rpow_mul_rpow_le (by exact_mod_cast (by grind : 0 < r)))
  · intro N hN
    obtain ⟨hNU, U', hU', hU'm, hM⟩ := mem_filter.1 hN
    exact mem_biUnion.2 ⟨U', mem_filter.2 ⟨mem_powerset.2 hU', hU'm⟩, mem_filter.2 ⟨hNU, hM⟩⟩
  · intro U' hU'
    obtain ⟨hU', hU'm⟩ := mem_filter.1 hU'
    exact card_not_isJanson_compatible_le hK hr hU hm hP hsm hPq hR hKU (mem_powerset.1 hU') hU'm

end InducedRamsey
