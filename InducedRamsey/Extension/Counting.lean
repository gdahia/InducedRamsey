/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import InducedRamsey.Containers.NonJanson
public import InducedRamsey.Extension.Image
public import InducedRamsey.Extension.Light
public import InducedRamsey.Extension.Numerics
public import InducedRamsey.Hypergraph.Projection

/-!
# Few neighbourhoods fail to extend the light copies

Claim 5.5 of Aragão, Campos, Dahia, Filipe and Marciano,
*An exponential upper bound for induced Ramsey numbers*. For every set `U' ⊆ U` with
`|U'| ≥ (1 - β) m`, Theorem 4.1 applied to the hypergraph `L̂_{U'}` of the edges `E_L` gives few
containers. A neighbourhood `N` for which some `M ⊆ N` with `|M| ≥ m / (4 r)` leaves the light
copies of `D.lightIn N M` in `U'` not Janson forces `U' \ X⁽⁰⁾ ⊆ N` for one of these containers
`X`, and each container misses at least `7 m / (64 r)` vertices of `U'` in its zero part. A union
bound over the containers and the sets `U'` leaves at most `2 ^ m * 2 ^ (-m / (32 r))` sets `N`.
-/

@[expose] public section

open Finset
open scoped Hypergraph

namespace InducedRamsey

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- At most `2 ^ (|U| - |D|)` subsets of `U` contain `D`. -/
lemma card_filter_superset_le {U D : Finset V} (h : D ⊆ U) :
    #(U.powerset.filter fun N ↦ D ⊆ N) ≤ 2 ^ (#U - #D) := by
  rw [← card_sdiff_of_subset h, ← card_powerset]
  refine card_le_card_of_injOn (· \ D) ?_ ?_
  · intro N hN
    exact mem_powerset.2 (sdiff_subset_sdiff (mem_powerset.1 (mem_filter.1 hN).1) le_rfl)
  · intro N hN N' hN' hNN'
    have hN := (mem_filter.1 (mem_coe.1 hN)).2
    have hN' := (mem_filter.1 (mem_coe.1 hN')).2
    simp only at hNN'
    rw [← sdiff_union_of_subset hN, ← sdiff_union_of_subset hN', hNN']

namespace ExtensionSetup

variable {D : ExtensionSetup V}

lemma isUniform_auxHyp (U' : Finset V) : (D.auxHyp U').IsUniform (D.n - 1) := by
  rintro _ ⟨L, hL, -, rfl⟩
  exact ncard_auxEdge hL.1

lemma ncard_vertexSet_auxHyp (U' : Finset V) : V(D.auxHyp U').ncard = 2 * #U' := by
  rw [auxHyp, Set.ncard_prod, Set.ncard_coe_finset, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_bool, mul_comm]

lemma onePart_subset {U' : Finset V} {X : Set (V × Bool)} (hX : X ⊆ V(D.auxHyp U')) :
    onePart X ⊆ U' := fun u hu ↦ by
  exact_mod_cast (hX (mem_onePart.1 hu)).1

/-- If `L̂_{U'}[X]` is not `(P, R)`-Janson while the light copies in every set of at least
`m / (8r)` vertices are, then the zero part of `X` misses more than `|X⁽¹⁾| - m / (8 r)` vertices
of `U'`. -/
lemma card_onePart_sub_lt (hP : 0 < D.P) {R : ℝ} {m r : ℕ}
    (hlight : ∀ W ⊆ (D.U : Set V), (m / (8 * r) : ℝ) ≤ W.ncard →
      (D.light.induce W).IsJanson D.P R)
    {U' : Finset V} (hU' : U' ⊆ D.U) {X : Set (V × Bool)} (hX : X ⊆ V(D.auxHyp U'))
    (hXJ : ¬ ((D.auxHyp U').induce X).IsJanson D.P R) :
    (#(onePart X) : ℝ) - m / (8 * r) < #(U' \ zeroPart X) := by
  classical
  set W := zeroPart X ∩ onePart X
  have hone := onePart_subset hX
  have hW : (#W : ℝ) < m / (8 * r) := by
    by_contra h
    rw [not_lt] at h
    refine hXJ (Hypergraph.IsJanson.of_image_fst ?_ (Set.toFinite _) hP ?_)
    · refine (hlight W (by exact_mod_cast (inter_subset_right.trans hone).trans hU')
        (by rwa [Set.ncard_coe_finset])).mono ?_ ?_
      · intro u hu
        exact ⟨(u, false), mem_zeroPart.1 (mem_inter.1 hu).1, rfl⟩
      · rintro L ⟨hL, hLW⟩
        refine ⟨D.auxEdge L, ⟨⟨L, hL, hLW.trans (by exact_mod_cast inter_subset_right.trans hone),
          rfl⟩, ?_⟩, image_fst_auxEdge hL.1⟩
        rintro ⟨u, b⟩ hub
        have hu := mem_inter.1 (mem_coe.1 (hLW (fst_mem_of_mem_auxEdge hub)))
        cases b
        exacts [mem_zeroPart.1 hu.1, mem_onePart.1 hu.2]
    · rintro _ ⟨⟨L, -, -, rfl⟩, -⟩
      exact injOn_fst_auxEdge L
  have hcard := card_sdiff_add_card_inter (onePart X) (zeroPart X)
  have hsub : #(onePart X \ zeroPart X) ≤ #(U' \ zeroPart X) :=
    card_le_card (sdiff_subset_sdiff hone le_rfl)
  rw [inter_comm] at hcard
  have : (#(onePart X) : ℝ) = #(onePart X \ zeroPart X) + #W := by exact_mod_cast hcard.symm
  have : (#(onePart X \ zeroPart X) : ℝ) ≤ #(U' \ zeroPart X) := by exact_mod_cast hsub
  linarith

/-- If `M ⊆ N` and the light copies of `D.lightIn N M` in `U'` are not Janson, then some container
of `L̂_{U'}` contains `M ∩ U'` in its one part and `U' \ N` in its zero part. -/
lemma exists_container {U' : Finset V} (hU' : U' ⊆ D.U) {N M : Finset V} (hMN : M ⊆ N) {R : ℝ}
    {𝒳 : Set (Set (V × Bool))}
    (h𝒳 : ∀ L ⊆ V(D.auxHyp U'), ¬ ((D.auxHyp U').induce L).IsJanson D.P R → ∃ X ∈ 𝒳, L ⊆ X)
    (hJ : ¬ ((D.lightIn N M).induce U').IsJanson D.P R) :
    ∃ X ∈ 𝒳, M ∩ U' ⊆ onePart X ∧ U' \ zeroPart X ⊆ N := by
  set I : Set (V × Bool) := {e | e.1 ∈ U' ∧ (e.2 = false ∧ e.1 ∉ N ∨ e.2 = true ∧ e.1 ∈ M)}
  have hI : I ⊆ V(D.auxHyp U') := fun e he ↦ ⟨he.1, Set.mem_univ _⟩
  have hIJ : ¬ ((D.auxHyp U').induce I).IsJanson D.P R := by
    intro hJI
    refine hJ ((hJI.image_of_injOn (f := Prod.fst) ?_).mono ?_ ?_)
    · rintro ⟨u, b⟩ hub ⟨u', b'⟩ hub' (rfl : u = u')
      obtain ⟨-, h | h⟩ := hub <;> obtain ⟨-, h' | h'⟩ := hub'
      · exact Prod.ext rfl (h.1.trans h'.1.symm)
      · exact absurd (hMN h'.2) h.2
      · exact absurd (hMN h.2) h'.2
      · exact Prod.ext rfl (h.1.trans h'.1.symm)
    · rintro _ ⟨e, he, rfl⟩
      exact he.1
    · rintro _ ⟨E, ⟨⟨L, hL, hLU', rfl⟩, hEI⟩, rfl⟩
      rw [image_fst_auxEdge hL.1]
      refine ⟨⟨hL, ?_, ?_⟩, hLU'⟩
      · intro u hu
        obtain ⟨huU', ⟨-, h⟩ | ⟨h, -⟩⟩ := hEI (mem_zeroPart.1 hu)
        · exact mem_sdiff.2 ⟨hU' huU', h⟩
        · exact absurd h (by simp)
      · intro u hu
        obtain ⟨-, ⟨h, -⟩ | ⟨-, h⟩⟩ := hEI (mem_onePart.1 hu)
        · exact absurd h (by simp)
        · exact h
  obtain ⟨X, hX𝒳, hIX⟩ := h𝒳 I hI hIJ
  refine ⟨X, hX𝒳, ?_, ?_⟩
  · intro u hu
    obtain ⟨huM, huU'⟩ := mem_inter.1 hu
    exact mem_onePart.2 (hIX ⟨huU', .inr ⟨rfl, huM⟩⟩)
  · intro u hu
    obtain ⟨huU', hu0⟩ := mem_sdiff.1 hu
    by_contra huN
    exact hu0 (mem_zeroPart.2 (hIX ⟨huU', .inl ⟨rfl, huN⟩⟩))

/-- The arithmetic of the gap (5.8): `m / (4r) - 1 - β m - m / (8 r) ≥ 7 m / (64 r)` for
`β = 1 / (2⁷ r²)`, `r ≥ 2` and `3 m ≥ 256 r`. -/
lemma gap_arith {m r : ℝ} (hr : 2 ≤ r) (hm : 256 * r ≤ 3 * m) :
    7 * m / (64 * r) ≤ m / (4 * r) - 1 - 1 / (2 ^ 7 * r ^ 2) * m - m / (8 * r) := by
  have hr₀ : 0 < r := by linarith
  have key : 7 * m / (64 * r) - (m / (4 * r) - 1 - 1 / (2 ^ 7 * r ^ 2) * m - m / (8 * r)) =
      -(m * (2 * r - 1) - 128 * r ^ 2) / (128 * r ^ 2) := by
    field_simp
    ring
  have : 0 ≤ m * (2 * r - 1) - 128 * r ^ 2 := by nlinarith
  have : -(m * (2 * r - 1) - 128 * r ^ 2) / (128 * r ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  linarith

/-- `m ≤ 2 x` when `(1 - β) m ≤ x` for `β = 1 / (2⁷ r²)` and `r ≥ 2`. -/
lemma le_two_mul_of_one_sub_mul_le {r : ℕ} {m x : ℝ} (hr : 2 ≤ r) (hm : 0 ≤ m)
    (h : (1 - 1 / (2 ^ 7 * r ^ 2)) * m ≤ x) : m ≤ 2 * x := by
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have : 1 / (2 ^ 7 * (r : ℝ) ^ 2) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  nlinarith

omit [Fintype V] [DecidableEq V] in
/-- **(5.9).** At most `2 ^ (3 m / (64 r))` subsets of a set of `m` elements have at least
`(1 - β) m` elements, for `β = 1 / (2⁷ r²)`. -/
lemma card_filter_one_sub_mul_le {U : Finset V} {m r : ℕ} (hr : 2 ≤ r) (hU : #U = m) :
    (#(U.powerset.filter fun U' ↦ (1 - 1 / (2 ^ 7 * r ^ 2)) * m ≤ (#U' : ℝ)) : ℝ) ≤
      2 ^ (3 * m / (64 * r) : ℝ) := by
  classical
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hc := card_filter_card_le U (β := 1 / (2 ^ 7 * r ^ 2)) (by positivity)
    ((div_le_one (by positivity)).2 (by nlinarith))
  rw [hU] at hc
  refine le_trans (Nat.cast_le.2 (card_le_card_of_injOn (fun U' ↦ U \ U') ?_ ?_))
    (hc.trans (large_subsets_bound hr m))
  · intro U' hU'
    obtain ⟨hU'U, hU'b⟩ := mem_filter.1 hU'
    refine mem_filter.2 ⟨mem_powerset.2 sdiff_subset, ?_⟩
    rw [card_sdiff_of_subset (mem_powerset.1 hU'U),
      Nat.cast_sub (card_le_card (mem_powerset.1 hU'U)), hU]
    linarith
  · intro U' hU' U'' hU'' h
    simp only at h
    rw [← Finset.sdiff_sdiff_eq_self (mem_powerset.1 (mem_filter.1 hU').1),
      ← Finset.sdiff_sdiff_eq_self (mem_powerset.1 (mem_filter.1 hU'').1), h]

/-- **Theorem 4.1** for `L̂_{U'}` with `t = 2⁹ r` and `q = 1 / (2¹³ r²)`, when `m ≤ 2 |U'|` and
`|U'| ≤ m`. -/
lemma exists_auxHyp_containers {m r : ℕ} (hr : 2 ≤ r) (hP : 0 < D.P) (hsm : D.n - 1 ≤ m)
    (hPq : D.P ≤ 1 / (2 ^ 13 * r ^ 2) / (16 * (2 ^ 9 * r) * (D.n - 1 : ℕ) ^ 2)) {R : ℝ}
    (hR : 2 * m * D.P / (2 ^ 9 * r) ≤ R) {U' : Finset V} (hU'₁ : (m : ℝ) ≤ 2 * #U')
    (hU'₂ : (#U' : ℝ) ≤ m) :
    ∃ 𝒳 : Set (Set (V × Bool)),
      (𝒳.ncard : ℝ) ≤ (2 / (1 / (2 ^ 13 * r ^ 2))) ^
        (8 * (1 / (2 ^ 13 * r ^ 2)) * V(D.auxHyp U').ncard : ℝ) ∧
      (∀ X ∈ 𝒳, X ⊆ V(D.auxHyp U') ∧ ¬ ((D.auxHyp U').induce X).IsJanson D.P R) ∧
      ∀ L ⊆ V(D.auxHyp U'), ¬ ((D.auxHyp U').induce L).IsJanson D.P
        (Hypergraph.containerFactor (D.n - 1) (2 ^ 9 * r) (1 / (2 ^ 13 * r ^ 2)) * R) →
        ∃ X ∈ 𝒳, L ⊆ X := by
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  refine Hypergraph.exists_containers_not_isJanson_of_le (Set.toFinite _) (isUniform_auxHyp U')
    ?_ (by nlinarith) (by positivity) ?_ hP hPq ?_
  · rw [ncard_vertexSet_auxHyp]
    have : ((D.n - 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hsm
    exact_mod_cast (by linarith : ((D.n - 1 : ℕ) : ℝ) ≤ 2 * #U')
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  · rw [ncard_vertexSet_auxHyp]
    refine le_trans ?_ hR
    push_cast
    gcongr

/-- At most `2 ^ (m / (64 r))` members of a family of containers of `L̂_{U'}` given by
`exists_auxHyp_containers`, when `|U'| ≤ m`. -/
lemma card_filter_toFinset_le {m r : ℕ} (hr : 2 ≤ r) {U' : Finset V} (hU' : (#U' : ℝ) ≤ m)
    {𝒳 : Set (Set (V × Bool))}
    (h𝒳 : (𝒳.ncard : ℝ) ≤ (2 / (1 / (2 ^ 13 * r ^ 2))) ^
      (8 * (1 / (2 ^ 13 * r ^ 2)) * V(D.auxHyp U').ncard : ℝ))
    (p : Set (V × Bool) → Prop) [DecidablePred p] :
    (#((Set.toFinite 𝒳).toFinset.filter p) : ℝ) ≤ 2 ^ (m / (64 * r) : ℝ) := by
  refine (Nat.cast_le.2 (card_filter_le _ _)).trans ?_
  rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  refine h𝒳.trans (container_count_bound hr (by positivity) ?_)
  rw [ncard_vertexSet_auxHyp]
  push_cast
  linarith

/-- For a container `X` whose one part has at least `m / (4r) - 1 - β m` vertices, at most
`2 ^ (m - 7 m / (64 r))` sets `N ⊆ U` contain `U' \ X⁽⁰⁾`. -/
lemma card_filter_sdiff_zeroPart_subset_le {m r : ℕ} (hr : 2 ≤ r) (hU : #D.U = m)
    (hm : (256 * r : ℝ) ≤ 3 * m) (hP : 0 < D.P) {R : ℝ}
    (hlight : ∀ W ⊆ (D.U : Set V), (m / (8 * r) : ℝ) ≤ W.ncard →
      (D.light.induce W).IsJanson D.P R)
    {U' : Finset V} (hU'U : U' ⊆ D.U) {X : Set (V × Bool)} (hXV : X ⊆ V(D.auxHyp U'))
    (hXJ : ¬ ((D.auxHyp U').induce X).IsJanson D.P R)
    (hX : (m / (4 * r) : ℝ) - 1 - 1 / (2 ^ 7 * r ^ 2) * m ≤ #(onePart X)) :
    (#(D.U.powerset.filter fun N ↦ U' \ zeroPart X ⊆ N) : ℝ) ≤
      2 ^ ((m : ℝ) - 7 * m / (64 * r)) := by
  have hgap := card_onePart_sub_lt hP hlight hU'U hXV hXJ
  have hDU : U' \ zeroPart X ⊆ D.U := sdiff_subset.trans hU'U
  refine (Nat.cast_le.2 (card_filter_superset_le hDU)).trans ?_
  rw [hU, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
    Nat.cast_sub (hU ▸ card_le_card hDU)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  linarith [gap_arith (by exact_mod_cast hr : (2 : ℝ) ≤ r) hm]

omit [Fintype V] in
/-- A set `M ⊆ U` has at most `|M ∩ U'| + |U \ U'|` elements. -/
lemma card_le_card_inter_add_card_sdiff {U U' M : Finset V} (hM : M ⊆ U) :
    #M ≤ #(M ∩ U') + #(U \ U') := by
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro u hu
  by_cases huU' : u ∈ U'
  · exact mem_union_left _ (mem_inter.2 ⟨hu, huU'⟩)
  · exact mem_union_right _ (mem_sdiff.2 ⟨hM hu, huU'⟩)

/-- If the light copies of `D.lightIn N M` in `U'` are not Janson, with `|U'| ≥ (1 - β) m` and
`|M| ≥ m / (4r) - 1`, then a container `X` of `L̂_{U'}` has a one part of at least
`m / (4r) - 1 - β m` vertices and a zero part containing `U' \ N`. -/
lemma exists_container_card_onePart {m r : ℕ} (hU : #D.U = m) {R : ℝ}
    {𝒳 : Set (Set (V × Bool))} {N U' M : Finset V} (hNU : N ⊆ D.U) (hU'U : U' ⊆ D.U)
    (hU'b : (1 - 1 / (2 ^ 7 * r ^ 2)) * m ≤ (#U' : ℝ)) (hMN : M ⊆ N)
    (hM : (m / (4 * r) : ℝ) - 1 ≤ #M)
    (h𝒳 : ∀ L ⊆ V(D.auxHyp U'), ¬ ((D.auxHyp U').induce L).IsJanson D.P R → ∃ X ∈ 𝒳, L ⊆ X)
    (hJ : ¬ ((D.lightIn N M).induce U').IsJanson D.P R) :
    ∃ X ∈ 𝒳, (m / (4 * r) : ℝ) - 1 - 1 / (2 ^ 7 * r ^ 2) * m ≤ #(onePart X) ∧
      U' \ zeroPart X ⊆ N := by
  obtain ⟨X, hX, h₁, h₀⟩ := exists_container hU'U hMN h𝒳 hJ
  refine ⟨X, hX, ?_, h₀⟩
  have hMcard : (#M : ℝ) ≤ #(M ∩ U') + #(D.U \ U') :=
    by exact_mod_cast card_le_card_inter_add_card_sdiff (hMN.trans hNU)
  have hinter : (#(M ∩ U') : ℝ) ≤ #(onePart X) := by exact_mod_cast card_le_card h₁
  rw [card_sdiff_of_subset hU'U, Nat.cast_sub (card_le_card hU'U), hU] at hMcard
  linarith

/-- The final exponent of Claim 5.5: `2 ^ (3x) 2 ^ x 2 ^ (m - 7x) ≤ 2 ^ m 2 ^ (-2x)` for
`x = m / (64 r)`. -/
lemma rpow_mul_rpow_mul_rpow_le {m : ℕ} {r : ℝ} (hr : 0 < r) :
    (2 : ℝ) ^ (3 * m / (64 * r) : ℝ) *
        ((2 : ℝ) ^ (m / (64 * r) : ℝ) * (2 : ℝ) ^ ((m : ℝ) - 7 * m / (64 * r))) ≤
      2 ^ m * 2 ^ (-(m / (32 * r) : ℝ)) := by
  rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num), ← Real.rpow_natCast,
    ← Real.rpow_add (by norm_num)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have hx : 0 ≤ (m : ℝ) / (64 * r) := by positivity
  rw [show 3 * (m : ℝ) / (64 * r) = 3 * (m / (64 * r)) by ring,
    show 7 * (m : ℝ) / (64 * r) = 7 * (m / (64 * r)) by ring,
    show (m : ℝ) / (32 * r) = 2 * (m / (64 * r)) by field_simp; ring]
  linarith

open scoped Classical in
/-- **Claim 5.5.** Let `β = 1 / (2⁷ r²)`, `q = 1 / (2¹³ r²)`, `t = 2⁹ r` and `η` the factor of
Theorem 4.1. If the light copies are `(P, R)`-Janson on every set of at least `m / (8 r)` vertices
of `U` and `2 m P / t ≤ R`, then at most `2 ^ m * 2 ^ (-m / (32 r))` sets `N ⊆ U` admit `U' ⊆ U`
with `|U'| ≥ (1 - β) m` and `M ⊆ N` with `|M| ≥ m / (4r) - 1` such that the light copies of
`D.lightIn N M` in `U'` are not `(P, η R)`-Janson. -/
lemma card_bad_le {m r : ℕ} (hr : 2 ≤ r) (hU : #D.U = m) (hm : (256 * r : ℝ) ≤ 3 * m)
    (hP : 0 < D.P) (hsm : D.n - 1 ≤ m)
    (hPq : D.P ≤ 1 / (2 ^ 13 * r ^ 2) / (16 * (2 ^ 9 * r) * (D.n - 1 : ℕ) ^ 2)) {R : ℝ}
    (hR : 2 * m * D.P / (2 ^ 9 * r) ≤ R)
    (hlight : ∀ W ⊆ (D.U : Set V), (m / (8 * r) : ℝ) ≤ W.ncard →
      (D.light.induce W).IsJanson D.P R) :
    (#(D.U.powerset.filter fun N ↦ ∃ U' ⊆ D.U, (1 - 1 / (2 ^ 7 * r ^ 2)) * m ≤ (#U' : ℝ) ∧
      ∃ M ⊆ N, (m / (4 * r) : ℝ) - 1 ≤ #M ∧
        ¬ ((D.lightIn N M).induce U').IsJanson D.P
          (Hypergraph.containerFactor (D.n - 1) (2 ^ 9 * r) (1 / (2 ^ 13 * r ^ 2)) * R)) : ℝ) ≤
      2 ^ m * 2 ^ (-(m / (32 * r) : ℝ)) := by
  have hr₀ : (0 : ℝ) < r := by exact_mod_cast (by grind : 0 < r)
  set bigs := D.U.powerset.filter fun U' : Finset V ↦ (1 - 1 / (2 ^ 7 * r ^ 2)) * m ≤ (#U' : ℝ)
  have hbigU (U' : Finset V) (hU' : U' ∈ bigs) : (#U' : ℝ) ≤ m := by
    rw [← hU]
    exact_mod_cast card_le_card (mem_powerset.1 (mem_filter.1 hU').1)
  choose! 𝒳 h𝒳 using fun U' (hU' : U' ∈ bigs) ↦ exists_auxHyp_containers hr hP hsm hPq hR
    (le_two_mul_of_one_sub_mul_le hr (Nat.cast_nonneg m) (mem_filter.1 hU').2) (hbigU U' hU')
  set Xs : Finset V → Finset (Set (V × Bool)) := fun U' ↦
    (Set.toFinite (𝒳 U')).toFinset.filter fun X ↦
      (m / (4 * r) : ℝ) - 1 - 1 / (2 ^ 7 * r ^ 2) * m ≤ #(onePart X)
  have hsub : (D.U.powerset.filter fun N ↦ ∃ U' ⊆ D.U, (1 - 1 / (2 ^ 7 * r ^ 2)) * m ≤ (#U' : ℝ) ∧
      ∃ M ⊆ N, (m / (4 * r) : ℝ) - 1 ≤ #M ∧ ¬ ((D.lightIn N M).induce U').IsJanson D.P
        (Hypergraph.containerFactor (D.n - 1) (2 ^ 9 * r) (1 / (2 ^ 13 * r ^ 2)) * R)) ⊆
      bigs.biUnion fun U' ↦ (Xs U').biUnion fun X ↦
        D.U.powerset.filter fun N ↦ U' \ zeroPart X ⊆ N := by
    intro N hN
    obtain ⟨hNU, U', hU'U, hU'b, M, hMN, hM, hJ⟩ := mem_filter.1 hN
    have hU'mem : U' ∈ bigs := mem_filter.2 ⟨mem_powerset.2 hU'U, hU'b⟩
    obtain ⟨X, hX, h₁, h₀⟩ := exists_container_card_onePart hU (mem_powerset.1 hNU) hU'U hU'b
      hMN hM (h𝒳 U' hU'mem).2.2 hJ
    exact mem_biUnion.2 ⟨U', hU'mem, mem_biUnion.2 ⟨X, mem_filter.2
      ⟨(Set.toFinite _).mem_toFinset.2 hX, h₁⟩, mem_filter.2 ⟨hNU, h₀⟩⟩⟩
  calc _ ≤ (#(bigs.biUnion fun U' ↦ (Xs U').biUnion fun X ↦
          D.U.powerset.filter fun N ↦ U' \ zeroPart X ⊆ N) : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ ∑ U' ∈ bigs, ∑ X ∈ Xs U',
          (#(D.U.powerset.filter fun N ↦ U' \ zeroPart X ⊆ N) : ℝ) := by
        refine (Nat.cast_le.2 card_biUnion_le).trans ?_
        push_cast
        exact sum_le_sum fun U' _ ↦ by exact_mod_cast card_biUnion_le
    _ ≤ ∑ U' ∈ bigs, ∑ X ∈ Xs U', (2 : ℝ) ^ ((m : ℝ) - 7 * m / (64 * r)) := by
        apply sum_le_sum
        intro U' hU'
        apply sum_le_sum
        intro X hX
        obtain ⟨hX𝒳, hX1⟩ := mem_filter.1 hX
        obtain ⟨hXV, hXJ⟩ := (h𝒳 U' hU').2.1 X ((Set.toFinite _).mem_toFinset.1 hX𝒳)
        exact card_filter_sdiff_zeroPart_subset_le hr hU hm hP hlight
          (mem_powerset.1 (mem_filter.1 hU').1) hXV hXJ hX1
    _ ≤ ∑ U' ∈ bigs, (2 : ℝ) ^ (m / (64 * r) : ℝ) * 2 ^ ((m : ℝ) - 7 * m / (64 * r)) := by
        apply sum_le_sum
        intro U' hU'
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (card_filter_toFinset_le hr (hbigU U' hU') (h𝒳 U' hU').1 _) (by positivity)
    _ ≤ 2 ^ (3 * m / (64 * r) : ℝ) *
          ((2 : ℝ) ^ (m / (64 * r) : ℝ) * 2 ^ ((m : ℝ) - 7 * m / (64 * r))) := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (card_filter_one_sub_mul_le hr hU) (by positivity)
    _ ≤ 2 ^ m * 2 ^ (-(m / (32 * r) : ℝ)) := rpow_mul_rpow_mul_rpow_le hr₀

end ExtensionSetup

end InducedRamsey
