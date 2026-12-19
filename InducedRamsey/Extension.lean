/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import InducedRamsey.Extension.Copies
public import InducedRamsey.Hypergraph.Janson
public import InducedRamsey.Parameters
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import InducedRamsey.Extension.Counting
import InducedRamsey.Extension.Lift
import InducedRamsey.Extension.Light
import InducedRamsey.Extension.Numerics
import InducedRamsey.Hypergraph.DegreeControl
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# Extending collections of copies

Lemma 5.1 of Aragão, Campos, Dahia, Filipe and Marciano,
*An exponential upper bound for induced Ramsey numbers*, with the light-copy argument of
Nenadov. A graph `G₀` on a set `U` of `m` vertices, written `G̃` in the paper, is extended by a
vertex `v ∉ U` whose neighborhood `N ⊆ U` is uniformly random. The extended graph is
`G₀.withNeighbors U v N`. Suppose that the copies of `F` in `G₀' ≤ G₀` induced in `G₀` form a
`(p, R')`-Janson hypergraph and that the copies of `F⁻` are `(p, R)`-Janson on every set of at least
`m / (8 * r)` vertices. Then, except for at most `2 ^ m * 2 ^ (-m / (32 * r))` choices of `N`, every
subgraph `G'` that agrees with `G₀'` on `U` and gives `v` at least `m / (4 * r)` neighbors has
`(p, R' + 1)`-Janson copies of `F`.

The proof takes a witness `μ` of mass `R' / 2` for the copies of `F` in `U`. By Claim 5.4, the
copies of `F⁻` that are light with respect to `μ` are still Janson on large sets. By Claim 5.5,
except for few neighborhoods `N`, for every `G'` the light copies that `v` extends are Janson on
every set of `(1 - β) * m` vertices, and Lemma 5.3 gives a witness `ν` of mass `1` with small vertex
degrees. Then `μ + ν⁺`, where `ν⁺(L ∪ {v}) = ν(L)`, witnesses that the copies of `F` in `U ∪ {v}`
are `(p, R' + 1)`-Janson.

## Main statements

* `InducedRamsey.card_not_isJanson_extension_le`: Lemma 5.1.
-/

public section

open Finset
open scoped Hypergraph

namespace InducedRamsey

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {H : Hypergraph V} {U N : Finset V} {v : V}
  {μ ν : Finset V → ℝ} {P R' a c : ℝ}

/-! ### Measures on finite sets -/

/-- A witness of mass `R' / 2` for a `(P, R')`-Janson hypergraph with `R' ≥ 0`, as a function of
finite sets. -/
private lemma exists_finWitness_half (hR' : 0 ≤ R') (h : H.IsJanson P R') :
    ∃ μ : Finset V → ℝ, 0 ≤ μ ∧ (∀ e, μ e ≠ 0 → (e : Set V) ∈ E(H)) ∧ finMass μ = R' / 2 ∧
      finLambda P μ ≤ R' / 4 := by
  rcases hR'.lt_or_eq with hR'pos | rfl
  · obtain ⟨μ, hμ, hsupp, hmass, hlt⟩ := h.exists_fin hR'pos (half_pos hR'pos)
    exact ⟨μ, hμ, hsupp, hmass, by nlinarith⟩
  · exact ⟨0, le_rfl, by simp, by simp [finMass], by simp [finLambda, finDegree]⟩

omit [Fintype V] [DecidableEq V] in
/-- A measure that charges only subsets of `U` vanishes on the sets containing `v ∉ U`. -/
private lemma eq_zero_of_mem_of_subset (hv : v ∉ U) (hμ : ∀ e, μ e ≠ 0 → e ⊆ U) (e : Finset V)
    (he : v ∈ e) : μ e = 0 := by
  by_contra h
  exact hv (hμ e h he)

/-- Rescaling a witness of mass `√a` to mass `1`. -/
private lemma finWitness_rescale (ha : 0 < a) (hmass : finMass ν = √a) (hΛ : finLambda P ν < 1)
    (hsum : ∑ u, finDegree ν {u} ^ 2 ≤ c * a) :
    finMass (fun e ↦ 1 / √a * ν e) = 1 ∧ finLambda P (fun e ↦ 1 / √a * ν e) < 1 / a ∧
      ∑ u, finDegree (fun e ↦ 1 / √a * ν e) {u} ^ 2 ≤ c := by
  have hsa : 0 < √a := Real.sqrt_pos.2 ha
  refine ⟨?_, ?_, ?_⟩
  · rw [finMass_const_mul, hmass]
    field_simp
  · rw [finLambda_const_mul, div_pow, one_pow, Real.sq_sqrt ha.le, one_div_mul_eq_div]
    exact div_lt_div_of_pos_right hΛ ha
  · simp only [finDegree_const_mul, mul_pow, div_pow, one_pow, Real.sq_sqrt ha.le, ← mul_sum]
    rwa [one_div_mul_eq_div, div_le_iff₀ ha]

/-- If `μ` does not charge the sets containing `v`, then pairing `d_μ` with the degrees of `ν⁺` is
pairing it with the degrees of `ν`. -/
private lemma finDegree_mul_finDegree_lift (hμv : ∀ e, v ∈ e → μ e = 0)
    (hνv : ∀ e, v ∈ e → ν e = 0) (T : Finset V) :
    finDegree μ T * finDegree (lift v ν) T = finDegree μ T * finDegree ν T := by
  rw [finDegree_lift hνv]
  by_cases hvT : v ∈ T
  · rw [finDegree_eq_zero_of_mem hμv hvT, zero_mul, zero_mul]
  · rw [erase_eq_of_notMem hvT]

/-- The mixed term of `Λ_P(μ + ν⁺)` is at most `1 / 4` when `ν` has mass `1` and charges only
sets of load at most `1 / 4` with respect to `μ`. -/
private lemma sum_finDegree_mul_finDegree_lift_le (hμv : ∀ e, v ∈ e → μ e = 0)
    (hνv : ∀ e, v ∈ e → ν e = 0) (hν : 0 ≤ ν) (hload : ∀ e, ν e ≠ 0 → load P μ e ≤ 1 / 4)
    (hmass : finMass ν = 1) :
    ∑ T with 2 ≤ #T, finDegree μ T * finDegree (lift v ν) T / P ^ #T ≤ 1 / 4 := by
  simp only [finDegree_mul_finDegree_lift hμv hνv, ← sum_mul_load]
  calc ∑ L, ν L * load P μ L ≤ ∑ L, ν L * (1 / 4) := by
        apply sum_le_sum
        intro L _
        by_cases hL : ν L = 0
        · simp [hL]
        · exact mul_le_mul_of_nonneg_left (hload L hL) (hν L)
    _ = 1 / 4 := by rw [← sum_mul, ← finMass, hmass, one_mul]

/-- **(5.6).** `Λ_P(ν⁺) < 1 / 4` when `Λ_P(ν) < 1 / a`, `∑ u, d_ν(u) ^ 2 ≤ c` and both terms of
`finLambda_lift` are at most `1 / 8`. -/
private lemma finLambda_lift_lt (hP : 0 < P) (hνv : ∀ e, v ∈ e → ν e = 0)
    (hΛ : finLambda P ν < 1 / a) (hsum : ∑ u, finDegree ν {u} ^ 2 ≤ c)
    (h₁ : (1 + 1 / P) * (1 / a) ≤ 1 / 8) (h₂ : c / P ^ 2 ≤ 1 / 8) :
    finLambda P (lift v ν) < 1 / 4 := by
  rw [finLambda_lift hνv hP.ne']
  linarith [mul_lt_mul_of_pos_left hΛ (by positivity : 0 < 1 + 1 / P),
    div_le_div_of_nonneg_right hsum (by positivity : (0 : ℝ) ≤ P ^ 2)]

/-- The final estimate of Lemma 5.1: if `μ` has mass `R' / 2` and `Λ_P(μ) ≤ R' / 4`, `ν` has
mass `1`, `Λ_P(ν⁺) < 1 / 4` and the mixed term is at most `1 / 4`, then `μ + ν⁺` witnesses the
Janson property with parameter `R' + 1`. -/
private lemma mul_finLambda_add_lift_lt (hR' : 0 ≤ R') (hνv : ∀ e, v ∈ e → ν e = 0)
    (hμmass : finMass μ = R' / 2) (hμΛ : finLambda P μ ≤ R' / 4) (hνmass : finMass ν = 1)
    (hΛ : finLambda P (lift v ν) < 1 / 4)
    (hcross : ∑ T with 2 ≤ #T, finDegree μ T * finDegree (lift v ν) T / P ^ #T ≤ 1 / 4) :
    (R' + 1) * finLambda P (μ + lift v ν) < finMass (μ + lift v ν) ^ 2 := by
  rw [finMass_add, finMass_lift hνv, hνmass, hμmass, finLambda_add]
  nlinarith

/-- **Lemma 5.3** for measures on finite sets: if an `s`-uniform hypergraph `H` on `U` is
`(P, a)`-Janson on every set of at least `(1 - β) * m` vertices, then it has a witness of mass `√a`
with `Λ_P < 1` and `∑ u, d(u) ^ 2 ≤ 3 * s ^ 2 / (β * m) * a`. -/
private lemma exists_finWitness_sum_sq_finDegree_le {s m : ℕ} (hH : H.IsUniform s) (hV : V(H) = U)
    (hU : #U = m) (hP : 0 < P) {β : ℝ} (ha : 0 < a) (hβ : 0 < β)
    (h : ∀ U' ⊆ U, (1 - β) * m ≤ (#U' : ℝ) → (H.induce U').IsJanson P a) :
    ∃ ν : Finset V → ℝ, 0 ≤ ν ∧ (∀ e, ν e ≠ 0 → (e : Set V) ∈ E(H)) ∧ finMass ν = √a ∧
      finLambda P ν < 1 ∧ ∑ u, finDegree ν {u} ^ 2 ≤ 3 * s ^ 2 / (β * m) * a := by
  have hJ (W : Set V) (hW : W ⊆ V(H)) (hWcard : (1 - β) * V(H).ncard ≤ W.ncard) :
      (H.induce W).IsJanson P a := by
    obtain ⟨U', rfl⟩ := (Set.toFinite W).exists_finset_coe
    rw [hV, Set.ncard_coe_finset, Set.ncard_coe_finset, hU] at hWcard
    exact h U' (by simpa [hV] using hW) hWcard
  obtain ⟨μ, hμ, hmass, hlt, hsum⟩ := Hypergraph.exists_isJanson_witness_sum_sq_weightedDegree_le
    (Set.toFinite _) hH hP ha hβ hJ
  refine ⟨toFin _ μ, toFin_nonneg hμ, fun _ ↦ mem_edgeSet_of_toFin_ne_zero,
    by rw [← mass_eq_finMass, hmass], ?_, ?_⟩
  · rw [← lambda_eq_finLambda, ← mul_lt_iff_lt_one_right ha]
    rwa [hmass, Real.sq_sqrt ha.le] at hlt
  · rw [hV, finsum_mem_coe_finset, hmass, Real.sq_sqrt ha.le, Set.ncard_coe_finset, hU] at hsum
    simp only [← coe_singleton, weightedDegree_coe] at hsum
    rw [← sum_subset (subset_univ U)]
    · exact hsum.trans_eq (by ring)
    intro u _ hu
    rw [finDegree_toFin_eq_zero (by simpa [hV] using hu), zero_pow two_ne_zero]

/-! ### Arithmetic -/

/-- `256 * r ≤ 3 * m` when `r ^ (300 * k) ≤ m` with `r ≥ 2` and `k ≥ 1`. -/
private lemma mul_le_three_mul_of_pow_le {k r : ℕ} {m : ℝ} (hr : 2 ≤ r) (hk : 1 ≤ k)
    (hm : (r : ℝ) ^ (300 * k) ≤ m) : 256 * r ≤ 3 * m := by
  have : 256 * r ≤ r ^ (300 * k) :=
    calc 256 * r = 2 ^ 8 * r := by norm_num
      _ ≤ r ^ 8 * r := by gcongr
      _ = r ^ 9 := by ring
      _ ≤ r ^ (300 * k) := Nat.pow_le_pow_right (by grind) (by grind)
  have : (256 * r : ℝ) ≤ (r : ℝ) ^ (300 * k) := by exact_mod_cast this
  linarith

/-- `m / (4 * r) - 1 ≤ c` in the reals when `m / (4 * r) ≤ c` in the natural numbers. -/
private lemma div_sub_one_le_of_natDiv_le {m r c : ℕ} (h : m / (4 * r) ≤ c) :
    (m / (4 * r) : ℝ) - 1 ≤ c := by
  have h' := Nat.sub_one_lt_floor (m / (4 * r : ℕ) : ℝ)
  rw [Nat.floor_div_eq_div] at h'
  grw [← h, ← h']
  push_cast
  rfl

/-! ### The light copies -/

omit [Fintype V] [DecidableEq V] in
open scoped Classical in
/-- The neighbors in `U` of `v` in a subgraph `G'` of `G₀.withNeighbors U v N` lie in `N`. -/
private lemma filter_adj_subset_of_le_withNeighbors (hv : v ∉ U) {G₀ G' : SimpleGraph V}
    (hG' : G' ≤ G₀.withNeighbors U v N) : {u ∈ U | G'.Adj v u} ⊆ N := by
  intro u hu
  obtain ⟨huU, hadj⟩ := mem_filter.1 hu
  have := hG' hadj
  rw [withNeighbors_adj_left (by exact_mod_cast hv) (by exact_mod_cast huU)] at this
  exact_mod_cast this

/-- **Claim 5.4** in the setting of Lemma 5.1: if `Λ_P(μ) ≤ R' / 4` with
`R' ≤ P * m / (2 ^ 10 * r)` and `H` is `(P, P * m / (2 ^ 6 * r))`-Janson on large sets, then its
light edges are `(P, P * m / (2 ^ 8 * r))`-Janson on every set of at least `m / (8 * r)` vertices
of `U`. -/
private lemma isJanson_light_of_le {m r : ℕ} (hr : 0 < r) (hm : 0 < m) (hP : 0 < P) (hμ : 0 ≤ μ)
    (hμΛ : finLambda P μ ≤ R' / 4) (hR' : R' ≤ P * m / (2 ^ 10 * r))
    (hH : ∀ W ⊆ (U : Set V), m / (8 * r) ≤ W.ncard →
      (H.induce W).IsJanson P (P * m / (2 ^ 6 * r)))
    {W : Set V} (hWU : W ⊆ U) (hW : (m / (8 * r) : ℝ) ≤ W.ncard) :
    ((light H U P μ).induce W).IsJanson P (P * m / (2 ^ 8 * r)) := by
  have hr₀ : (0 : ℝ) < r := by exact_mod_cast hr
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast hm
  have hWm : m / (8 * r) ≤ W.ncard := by
    have h := Nat.cast_div_le (α := ℝ) (m := m) (n := 8 * r)
    push_cast at h
    exact_mod_cast h.trans hW
  rw [(by field_simp; ring : P * m / (2 ^ 8 * r) = P * m / (2 ^ 6 * r) / 4)]
  refine isJanson_light_induce hP hμ (by positivity) (hμΛ.trans ?_) hWU (hH W hWU hWm)
  linarith [(by field_simp; ring : P * m / (2 ^ 6 * r) / 64 = P * m / (2 ^ 10 * r) / 4)]

variable {n : ℕ} {F : SimpleGraph (Fin n)} {w : Fin n} {G₀' G₀ G' : SimpleGraph V}

open scoped Classical in
/-- The measure `μ + ν⁺` charges only copies of `F` in `G'` that are induced in
`G₀.withNeighbors U v N` and lie in `U ∪ {v}`. -/
private lemma mem_edgeSet_of_add_lift_ne_zero (hw : (w : ℕ) = n - 1) (hv : v ∉ U)
    (hG' : G' ≤ G₀.withNeighbors U v N) (hagree : ∀ x ∈ U, ∀ y ∈ U, G'.Adj x y ↔ G₀'.Adj x y)
    (hμ : ∀ e, μ e ≠ 0 → (e : Set V) ∈ E((inducedCopies F G₀' G₀).induce U))
    (hν : ∀ e, ν e ≠ 0 → (e : Set V) ∈ E(compatible
      (light (inducedCopies F.deleteLast G₀' G₀) U P μ) (copyLabel F w G₀' G₀) N
      {u ∈ U | G'.Adj v u})) {e : Finset V} (he : (μ + lift v ν) e ≠ 0) :
    (e : Set V) ∈ E((inducedCopies F G' (G₀.withNeighbors U v N)).induce (insert v U)) := by
  by_cases hμe : μ e = 0
  · obtain ⟨hve, hνe⟩ : v ∈ e ∧ ν (e.erase v) ≠ 0 := by simpa [lift, hμe] using he
    obtain ⟨hL, hlabel⟩ := hν _ hνe
    obtain ⟨hLF, hLU, -⟩ := coe_mem_edgeSet_light.1 hL
    rw [← insert_erase hve, coe_insert]
    exact ⟨insert_mem_edgeSet hw hv hG' hagree hLF (by exact_mod_cast hLU) hlabel,
      Set.insert_subset_insert (by exact_mod_cast hLU)⟩
  · exact mem_edgeSet_of_mem_induce hv hagree (hμ e hμe)

/-! ### Lemma 5.1 -/

open scoped Classical in
/-- The extension step of Lemma 5.1 for a fixed neighborhood `N` and a fixed subgraph `G'`. Let `μ`
be a witness of mass `R' / 2` for the copies of `F` in `U`. If the light copies of `F⁻` that `v`
extends are `(P, a)`-Janson on every set of at least `(1 - β) * m` vertices, and the two error terms
of (5.8) are at most `1 / 8`, then the copies of `F` in `U ∪ {v}` are `(P, R' + 1)`-Janson. -/
private lemma isJanson_induce_insert {m : ℕ} (hw : (w : ℕ) = n - 1) (hv : v ∉ U) (hU : #U = m)
    (hP : 0 < P) (hR' : 0 ≤ R') (hG' : G' ≤ G₀.withNeighbors U v N)
    (hagree : ∀ x ∈ U, ∀ y ∈ U, G'.Adj x y ↔ G₀'.Adj x y) (hμ : 0 ≤ μ)
    (hμsupp : ∀ e, μ e ≠ 0 → (e : Set V) ∈ E((inducedCopies F G₀' G₀).induce U))
    (hμmass : finMass μ = R' / 2) (hμΛ : finLambda P μ ≤ R' / 4) {β : ℝ} (ha : 0 < a) (hβ : 0 < β)
    (h₁ : (1 + 1 / P) * (1 / a) ≤ 1 / 8) (h₂ : 3 * (n - 1 : ℕ) ^ 2 / (β * m) / P ^ 2 ≤ 1 / 8)
    (h : ∀ U' ⊆ U, (1 - β) * m ≤ (#U' : ℝ) → ((compatible
      (light (inducedCopies F.deleteLast G₀' G₀) U P μ) (copyLabel F w G₀' G₀) N
      {u ∈ U | G'.Adj v u}).induce U').IsJanson P a) :
    ((inducedCopies F G' (G₀.withNeighbors U v N)).induce (insert v U)).IsJanson P (R' + 1) := by
  obtain ⟨ν₁, hν₁, hsupp, hmass₁, hΛ₁, hsum₁⟩ := exists_finWitness_sum_sq_finDegree_le
    (isUniform_compatible (isUniform_light isUniform_inducedCopies)) vertexSet_light hU hP ha hβ h
  obtain ⟨hνmass, hνΛ, hνsum⟩ := finWitness_rescale ha hmass₁ hΛ₁ hsum₁
  set ν : Finset V → ℝ := fun e ↦ 1 / √a * ν₁ e
  have hν : 0 ≤ ν := fun e ↦ mul_nonneg (by positivity) (hν₁ e)
  have hνsupp (e : Finset V) (he : ν e ≠ 0) := hsupp e (right_ne_zero_of_mul he)
  have hνlight (e : Finset V) (he : ν e ≠ 0) : e ⊆ U ∧ load P μ e ≤ 1 / 4 := by
    obtain ⟨hL, -⟩ := hνsupp e he
    exact (coe_mem_edgeSet_light.1 hL).right
  have hνv := eq_zero_of_mem_of_subset hv fun e he ↦ (hνlight e he).left
  have hμv := eq_zero_of_mem_of_subset hv fun e he ↦ by exact_mod_cast (hμsupp e he).right
  exact isJanson_of_fin (add_nonneg hμ (lift_nonneg hν))
    (fun e ↦ mem_edgeSet_of_add_lift_ne_zero hw hv hG' hagree hμsupp hνsupp)
    (mul_finLambda_add_lift_lt hR' hνv hμmass hμΛ hνmass
      (finLambda_lift_lt hP hνv hνΛ hνsum h₁ h₂)
      (sum_finDegree_mul_finDegree_lift_le hμv hνv hν (fun e he ↦ (hνlight e he).right) hνmass))

open scoped Classical in
/-- **Lemma 5.1.** Let `r ≥ 2`, `2 ≤ n ≤ k ≤ m` with `r ^ (300 * k) ≤ m`, and let `F` be a graph on
`Fin n`. Let `U` be a set of `m` vertices, `v ∉ U`, `G₀'` and `G₀` graphs, and
`0 ≤ R' ≤ R / 16` where `R = p * m / (2 ^ 6 * r)`. If `𝔍_{F, G₀', G₀}[U]` is `(p, R')`-Janson and
`𝔍_{F⁻, G₀', G₀}[W]` is `(p, R)`-Janson for every `W ⊆ U` with at least `m / (8 * r)` elements, then
at most `2 ^ m * 2 ^ (-m / (32 * r))` sets `N ⊆ U` admit a subgraph `G'` of
`G₀.withNeighbors U v N` that agrees with `G₀'` on `U`, gives `v` at least `m / (4 * r)` neighbors,
and whose copies `𝔍_{F, G', G}[U ∪ {v}]` are not `(p, R' + 1)`-Janson. The divisions `m / (8 * r)`
and `m / (4 * r)` are of natural numbers. -/
lemma card_not_isJanson_extension_le {U : Finset V} {v : V} (hv : v ∉ U) {m k r n : ℕ}
    (hr : 2 ≤ r) (hn : 2 ≤ n) (hnk : n ≤ k) (hkm : k ≤ m) (hU : #U = m)
    (hm : (r : ℝ) ^ (300 * k) ≤ m) {R' : ℝ} (hR'₀ : 0 ≤ R')
    (hR' : R' ≤ p k r * m / (2 ^ 10 * r)) (F : SimpleGraph (Fin n)) {G₀' G₀ : SimpleGraph V}
    (hB : ((inducedCopies F G₀' G₀).induce U).IsJanson (p k r) R')
    (hA : ∀ W ⊆ (U : Set V), m / (8 * r) ≤ W.ncard →
      ((inducedCopies F.deleteLast G₀' G₀).induce W).IsJanson (p k r) (p k r * m / (2 ^ 6 * r))) :
    #(U.powerset.filter fun N : Finset V ↦ ∃ G' ≤ G₀.withNeighbors U v N,
        (∀ x ∈ U, ∀ y ∈ U, G'.Adj x y ↔ G₀'.Adj x y) ∧ m / (4 * r) ≤ #{u ∈ U | G'.Adj v u} ∧
        ¬ ((inducedCopies F G' (G₀.withNeighbors U v N)).induce
          (insert v U)).IsJanson (p k r) (R' + 1)) ≤
      (2 : ℝ) ^ m * 2 ^ (-(m / (32 * r) : ℝ)) := by
  have hr₀ : (0 : ℝ) < r := by exact_mod_cast (by grind : 0 < r)
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast (by grind : 0 < m)
  have hP : 0 < p k r := p_pos (by grind) (by grind)
  obtain ⟨μ, hμ, hμsupp, hμmass, hμΛ⟩ := exists_finWitness_half hR'₀ hB
  set η := Hypergraph.containerFactor (n - 1) (2 ^ 9 * r) (1 / (2 ^ 13 * r ^ 2))
  have hη : η * (2 ^ (18 * (n - 1)) * r ^ (3 * (n - 1))) = 16 * r ^ 2 :=
    containerFactor_mul (n - 1) hr₀.ne'
  have hη₀ : 0 < η := pos_of_mul_pos_left (by rw [hη]; positivity) (by positivity)
  refine le_trans (Nat.cast_le.2 (card_le_card ?_)) (card_exists_not_isJanson_compatible_le
    (K := light (inducedCopies F.deleteLast G₀' G₀) U (p k r) μ)
    (χ := copyLabel F ⟨n - 1, by grind⟩ G₀' G₀) (R := p k r * m / (2 ^ 8 * r))
    (isUniform_light isUniform_inducedCopies) hr hU (mul_le_three_mul_of_pow_le hr (by grind) hm) hP
    (by grind) (p_le_div hr (by grind) (by grind)) (le_of_eq (by field_simp))
    fun W ↦ isJanson_light_of_le (by grind) (by grind) hP hμ hμΛ hR' hA)
  intro N hN
  obtain ⟨hNU, G', hG', hagree, hdeg, hnot⟩ := mem_filter.1 hN
  refine mem_filter.2 ⟨hNU, ?_⟩
  by_contra! hgood
  exact hnot (isJanson_induce_insert rfl hv hU hP hR'₀ hG' hagree hμ hμsupp hμmass hμΛ
    (by positivity) (by positivity) (one_add_one_div_p_mul_le hr (by grind) hη hm)
    (div_p_sq_le hr (by grind) hm) fun U' hU' hU'm ↦ hgood U' hU' hU'm _
      (filter_adj_subset_of_le_withNeighbors hv hG') (div_sub_one_le_of_natDiv_le hdeg))

end InducedRamsey
