/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import InducedRamsey.Extension.Counting
public import InducedRamsey.Hypergraph.DegreeControl

/-!
# Extending collections of copies

Lemma 5.1 of Aragão, Campos, Dahia, Filipe and Marciano,
*An exponential upper bound for induced Ramsey numbers*, with the light-copy argument of
Nenadov. A graph `G₀` on a set `U` of `m` vertices, written `G̃` in the paper, is extended by a
vertex `v ∉ U` whose neighbourhood `N ⊆ U` is uniformly random. If the copies of `F` in `G₀' ≤ G₀`
induced in `G₀` form a `(p, R')`-Janson hypergraph and the copies of `F⁻` are `(p, R)`-Janson on
every set of at least `m / (8r)` vertices, then, except for at most `2 ^ m * 2 ^ (-m / (32 r))`
choices of `N`, every subgraph `G'` that agrees with `G₀'` on `U` and gives `v` at least
`m / (4r)` neighbours has `(p, R' + 1)`-Janson copies of `F`.

The extended graph is `G₀.withNeighbours U v N` of `InducedRamsey.Extension.Copies`: it agrees with
`G₀` on `U`, and `v` is adjacent exactly to the vertices of `N`.

The proof takes a witness `μ` of mass `R' / 2` for the copies of `F` in `U`
(`exists_finWitness_half`). The copies of `F⁻` of load at most `1 / 4` with respect to `μ` are
still Janson on large sets (Claim 5.4, `ExtensionSetup.isJanson_light_of_le`). Except for few
neighbourhoods `N` (Claim 5.5), for every `G'` the light copies that `v` extends are Janson on
every set of `(1 - β) m` vertices, and Lemma 5.3 gives a witness `ν` of mass `1` with small vertex
degrees (`ExtensionSetup.exists_lightIn_witness`, `finWitness_rescale`). Then `μ + ν⁺`, where
`ν⁺(L ∪ {v}) = ν(L)`, witnesses that the copies of `F` in `U ∪ {v}` are `(p, R' + 1)`-Janson
(`mul_finLambda_add_lift_lt`).
-/

@[expose] public section

open Finset
open scoped Hypergraph

namespace InducedRamsey

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Measures on finite sets -/

/-- A witness of mass `R' / 2` for a `(P, R')`-Janson hypergraph with `R' ≥ 0`, as a function of
finite sets. -/
lemma exists_finWitness_half {H : Hypergraph V} {P R' : ℝ} (hR' : 0 ≤ R') (h : H.IsJanson P R') :
    ∃ μ : Finset V → ℝ, 0 ≤ μ ∧ (∀ e, μ e ≠ 0 → (e : Set V) ∈ E(H)) ∧ finMass μ = R' / 2 ∧
      finLambda P μ ≤ R' / 4 := by
  rcases hR'.lt_or_eq with hR'pos | rfl
  · obtain ⟨μ, hμ, hsupp, hmass, hlt⟩ := h.exists_fin hR'pos (half_pos hR'pos)
    exact ⟨μ, hμ, hsupp, hmass, by nlinarith⟩
  · exact ⟨0, le_rfl, fun e h ↦ absurd rfl h, by simp [finMass], by simp [finLambda, finDegree]⟩

omit [Fintype V] [DecidableEq V] in
/-- A measure that charges only subsets of `U` vanishes on the sets containing `v ∉ U`. -/
lemma eq_zero_of_mem_of_subset {μ : Finset V → ℝ} {U : Finset V} {v : V} (hv : v ∉ U)
    (hμ : ∀ e, μ e ≠ 0 → e ⊆ U) (e : Finset V) (he : v ∈ e) : μ e = 0 := by
  by_contra h
  exact hv (hμ e h he)

/-- Rescaling a witness of mass `√a` to mass `1`. -/
lemma finWitness_rescale {ν : Finset V → ℝ} {P a c : ℝ} (ha : 0 < a) (hmass : finMass ν = √a)
    (hΛ : finLambda P ν < 1) (hsum : ∑ u, finDegree ν {u} ^ 2 ≤ c * a) :
    finMass (fun e ↦ 1 / √a * ν e) = 1 ∧ finLambda P (fun e ↦ 1 / √a * ν e) < 1 / a ∧
      ∑ u, finDegree (fun e ↦ 1 / √a * ν e) {u} ^ 2 ≤ c := by
  have hsa : 0 < √a := Real.sqrt_pos.2 ha
  refine ⟨?_, ?_, ?_⟩
  · rw [finMass_const_mul, hmass]
    field_simp
  · rw [finLambda_const_mul, div_pow, one_pow, Real.sq_sqrt ha.le, one_div_mul_eq_div]
    exact div_lt_div_of_pos_right hΛ ha
  · simp only [finDegree_const_mul, mul_pow, div_pow, one_pow, Real.sq_sqrt ha.le, ← mul_sum]
    rw [one_div_mul_eq_div, div_le_iff₀ ha]
    exact hsum

/-- If `μ` does not charge the sets containing `v`, then pairing `d_μ` with the degrees of `ν⁺` is
pairing it with the degrees of `ν`. -/
lemma finDegree_mul_finDegree_lift {μ ν : Finset V → ℝ} {v : V} (hμv : ∀ e, v ∈ e → μ e = 0)
    (hνv : ∀ e, v ∈ e → ν e = 0) (T : Finset V) :
    finDegree μ T * finDegree (lift v ν) T = finDegree μ T * finDegree ν T := by
  rw [finDegree_lift hνv]
  by_cases hvT : v ∈ T
  · rw [finDegree_eq_zero_of_mem hμv hvT, zero_mul, zero_mul]
  · rw [erase_eq_of_notMem hvT]

/-- The mixed term of `Λ_P(μ + ν⁺)` is at most `1 / 4` when `ν` has mass `1` and charges only
sets of load at most `1 / 4` with respect to `μ`. -/
lemma sum_finDegree_mul_finDegree_lift_le {μ ν : Finset V → ℝ} {P : ℝ} {v : V}
    (hμv : ∀ e, v ∈ e → μ e = 0) (hνv : ∀ e, v ∈ e → ν e = 0) (hν : 0 ≤ ν)
    (hload : ∀ e, ν e ≠ 0 → load P μ e ≤ 1 / 4) (hmass : finMass ν = 1) :
    ∑ T with 2 ≤ #T, finDegree μ T * finDegree (lift v ν) T / P ^ #T ≤ 1 / 4 := by
  rw [sum_congr rfl fun T _ ↦ by rw [finDegree_mul_finDegree_lift hμv hνv T], ← sum_mul_load]
  calc ∑ L, ν L * load P μ L ≤ ∑ L, ν L * (1 / 4) := by
        apply sum_le_sum
        intro L _
        by_cases hL : ν L = 0
        · simp [hL]
        · exact mul_le_mul_of_nonneg_left (hload L hL) (hν L)
    _ = 1 / 4 := by rw [← sum_mul, ← finMass, hmass, one_mul]

/-- **(5.6).** `Λ_P(ν⁺) < 1 / 4` when `Λ_P(ν) < 1 / a`, `∑_u d_ν(u) ^ 2 ≤ c` and both terms of
`finLambda_lift` are at most `1 / 8`. -/
lemma finLambda_lift_lt {ν : Finset V → ℝ} {P a c : ℝ} {v : V} (hP : 0 < P)
    (hνv : ∀ e, v ∈ e → ν e = 0) (hΛ : finLambda P ν < 1 / a)
    (hsum : ∑ u, finDegree ν {u} ^ 2 ≤ c) (h₁ : (1 + 1 / P) * (1 / a) ≤ 1 / 8)
    (h₂ : c / P ^ 2 ≤ 1 / 8) : finLambda P (lift v ν) < 1 / 4 := by
  rw [finLambda_lift hνv hP.ne']
  linarith [mul_lt_mul_of_pos_left hΛ (by positivity : 0 < 1 + 1 / P),
    div_le_div_of_nonneg_right hsum (by positivity : (0 : ℝ) ≤ P ^ 2)]

/-- The final estimate of Lemma 5.1: if `μ` has mass `R' / 2` and `Λ_P(μ) ≤ R' / 4`, `ν` has
mass `1`, `Λ_P(ν⁺) < 1 / 4` and the mixed term is at most `1 / 4`, then `μ + ν⁺` witnesses the
Janson property with parameter `R' + 1`. -/
lemma mul_finLambda_add_lift_lt {μ ν : Finset V → ℝ} {P R' : ℝ} {v : V}
    (hR' : 0 ≤ R') (hνv : ∀ e, v ∈ e → ν e = 0) (hμmass : finMass μ = R' / 2)
    (hμΛ : finLambda P μ ≤ R' / 4) (hνmass : finMass ν = 1) (hΛ : finLambda P (lift v ν) < 1 / 4)
    (hcross : ∑ T with 2 ≤ #T, finDegree μ T * finDegree (lift v ν) T / P ^ #T ≤ 1 / 4) :
    (R' + 1) * finLambda P (μ + lift v ν) < finMass (μ + lift v ν) ^ 2 := by
  rw [finMass_add, finMass_lift hνv, hνmass, hμmass, finLambda_add]
  nlinarith

/-! ### Arithmetic -/

/-- `256 r ≤ 3 m` when `m ≥ r ^ (300 k)` with `r ≥ 2` and `k ≥ 1`. -/
lemma mul_le_three_mul_of_pow_le {k r : ℕ} {m : ℝ} (hr : 2 ≤ r) (hk : 1 ≤ k)
    (hm : (r : ℝ) ^ (300 * k) ≤ m) : (256 * r : ℝ) ≤ 3 * m := by
  have : 256 * r ≤ r ^ (300 * k) :=
    calc 256 * r = 2 ^ 8 * r := by norm_num
      _ ≤ r ^ 8 * r := by gcongr
      _ = r ^ 9 := by ring
      _ ≤ r ^ (300 * k) := Nat.pow_le_pow_right (by grind) (by grind)
  have : (256 * r : ℝ) ≤ (r : ℝ) ^ (300 * k) := by exact_mod_cast this
  linarith

/-- `m / (4 r) - 1 ≤ c` in the reals when `⌊m / (4 r)⌋ ≤ c`. -/
lemma div_sub_one_le_of_natDiv_le {m r c : ℕ} (hr : 0 < r) (h : m / (4 * r) ≤ c) :
    (m / (4 * r) : ℝ) - 1 ≤ c := by
  have h' := sub_one_le_natCast_div m (4 * r) (by grind)
  push_cast at h'
  exact h'.trans (by exact_mod_cast h)

omit [Fintype V] [DecidableEq V] in
open scoped Classical in
/-- The neighbours in `U` of `v` in a subgraph `G'` of `G₀.withNeighbours U v N` lie in `N`. -/
lemma filter_adj_subset_of_le_withNeighbours {U N : Finset V} {v : V} (hv : v ∉ U)
    {G₀ G' : SimpleGraph V} (hG' : G' ≤ G₀.withNeighbours U v N) :
    {u ∈ U | G'.Adj v u} ⊆ N := by
  intro u hu
  obtain ⟨huU, hadj⟩ := mem_filter.1 hu
  have := hG' hadj
  rw [withNeighbours_adj_left (by exact_mod_cast hv) (by exact_mod_cast huU)] at this
  exact_mod_cast this

/-! ### The light copies -/

namespace ExtensionSetup

variable {D : ExtensionSetup V}

lemma subset_of_mem_lightIn {N M e : Finset V} (he : (e : Set V) ∈ E(D.lightIn N M)) : e ⊆ D.U := by
  exact_mod_cast he.1.2.1

lemma load_le_of_mem_lightIn {N M e : Finset V} (he : (e : Set V) ∈ E(D.lightIn N M)) :
    load D.P D.μ e ≤ 1 / 4 := by
  have := he.1.2.2
  rwa [finite_toSet_toFinset] at this

/-- **Claim 5.4** in the setting of Lemma 5.1: if `Λ_P(μ) ≤ R' / 4` with `R' ≤ P m / (2¹⁰ r)` and
the copies of `F⁻` are `(P, P m / (2⁶ r))`-Janson on large sets, then the light copies are
`(P, P m / (2⁸ r))`-Janson on every set of at least `m / (8 r)` vertices of `U`. -/
lemma isJanson_light_of_le {m r : ℕ} (hr : 0 < r) (hm : 0 < m) (hP : 0 < D.P) (hμ : 0 ≤ D.μ)
    {R' : ℝ} (hμΛ : finLambda D.P D.μ ≤ R' / 4) (hR' : R' ≤ D.P * m / (2 ^ 10 * r))
    (hA : ∀ W ⊆ (D.U : Set V), m / (8 * r) ≤ W.ncard →
      (D.copies.induce W).IsJanson D.P (D.P * m / (2 ^ 6 * r)))
    {W : Set V} (hWU : W ⊆ D.U) (hW : (m / (8 * r) : ℝ) ≤ W.ncard) :
    (D.light.induce W).IsJanson D.P (D.P * m / (2 ^ 8 * r)) := by
  have hr₀ : (0 : ℝ) < r := by exact_mod_cast hr
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast hm
  have h := D.isJanson_light_induce hP hμ (R := D.P * m / (2 ^ 6 * r)) (by positivity) ?_ hWU
    (hA W hWU ?_)
  · rwa [show D.P * m / (2 ^ 6 * r) / 4 = D.P * m / (2 ^ 8 * r) by field_simp; ring] at h
  · linarith [show D.P * m / (2 ^ 6 * r) / 64 = D.P * m / (2 ^ 10 * r) / 4 by field_simp; ring]
  · have h := Nat.cast_div_le (α := ℝ) (m := m) (n := 8 * r)
    push_cast at h
    exact_mod_cast h.trans hW

/-- **Lemma 5.3** for the light copies that `v` extends: if they are `(P, a)`-Janson on every set of
at least `(1 - β) m` vertices of `U`, they have a witness of mass `√a`, as a function of finite
sets, with `Λ_P < 1` and `∑_u d(u) ^ 2 ≤ 3 (n - 1)² a / (β m)`. -/
lemma exists_lightIn_witness (hP : 0 < D.P) {m : ℕ} (hU : #D.U = m) {a β : ℝ} (ha : 0 < a)
    (hβ : 0 < β) {N M : Finset V}
    (h : ∀ U' ⊆ D.U, (1 - β) * m ≤ (#U' : ℝ) → ((D.lightIn N M).induce U').IsJanson D.P a) :
    ∃ ν : Finset V → ℝ, 0 ≤ ν ∧ (∀ e, ν e ≠ 0 → (e : Set V) ∈ E(D.lightIn N M)) ∧
      finMass ν = √a ∧ finLambda D.P ν < 1 ∧
      ∑ u, finDegree ν {u} ^ 2 ≤ 3 * ((D.n - 1 : ℕ) : ℝ) ^ 2 / (β * m) * a := by
  have hVH : V(D.lightIn N M) = ((D.U : Finset V) : Set V) := rfl
  obtain ⟨μ, hμ, hmass, hlt, hsum⟩ :=
    Hypergraph.exists_isJanson_witness_sum_sq_weightedDegree_le (H := D.lightIn N M)
      (Set.toFinite _)
      (fun L hL ↦ ncard_of_mem_copies hL.1.1) hP ha hβ fun W hW hWcard ↦ by
        obtain ⟨U', rfl⟩ := (Set.toFinite W).exists_finset_coe
        rw [hVH, Set.ncard_coe_finset, Set.ncard_coe_finset, hU] at hWcard
        exact h U' (by exact_mod_cast hW) hWcard
  refine ⟨toFin _ μ, toFin_nonneg hμ, fun e ↦ mem_edgeSet_of_toFin_ne_zero,
    by rw [← mass_eq_finMass, hmass], ?_, ?_⟩
  · rw [← lambda_eq_finLambda, ← mul_lt_iff_lt_one_right ha]
    rwa [hmass, Real.sq_sqrt ha.le] at hlt
  · rw [hVH, finsum_mem_coe_finset, hmass, Real.sq_sqrt ha.le, Set.ncard_coe_finset, hU] at hsum
    simp only [← coe_singleton, weightedDegree_coe] at hsum
    refine le_of_eq_of_le (sum_subset (subset_univ D.U) ?_).symm (hsum.trans_eq (by ring))
    intro u _ hu
    rw [finDegree, sum_eq_zero, zero_pow two_ne_zero]
    intro e he
    by_contra hne
    exact hu (subset_of_mem_lightIn (mem_edgeSet_of_toFin_ne_zero hne)
      (singleton_subset_iff.1 (mem_filter.1 he).2))

open scoped Classical in
/-- The measure `μ + ν⁺` charges only copies of `F` in `G'` that are induced in
`G₀.withNeighbours U v N` and lie in `U ∪ {v}`. -/
lemma mem_edgeSet_of_add_lift_ne_zero (hw : (D.w : ℕ) = D.n - 1) {v : V} (hv : v ∉ D.U)
    {N : Finset V} {G' : SimpleGraph V} (hG' : G' ≤ D.G₀.withNeighbours D.U v N)
    (hagree : ∀ x ∈ D.U, ∀ y ∈ D.U, G'.Adj x y ↔ D.G₀'.Adj x y)
    (hμ : ∀ e, D.μ e ≠ 0 → (e : Set V) ∈ E((inducedCopies D.F D.G₀' D.G₀).induce D.U))
    {ν : Finset V → ℝ} (hν : ∀ e, ν e ≠ 0 → (e : Set V) ∈ E(D.lightIn N {u ∈ D.U | G'.Adj v u}))
    {e : Finset V} (he : (D.μ + lift v ν) e ≠ 0) :
    (e : Set V) ∈
      E((inducedCopies D.F G' (D.G₀.withNeighbours D.U v N)).induce (insert v D.U)) := by
  by_cases hμe : D.μ e = 0
  · have hlift : lift v ν e ≠ 0 := by simpa [hμe] using he
    have hve : v ∈ e := by
      by_contra hve
      exact hlift (by simp [lift, hve])
    have hL := hν (e.erase v) (by simpa [lift, hve] using hlift)
    refine ⟨?_, ?_⟩
    · have hins := D.insert_mem_edgeSet hw hv hG' hagree hL
      rwa [← coe_insert, insert_erase hve] at hins
    · rw [← insert_erase hve, coe_insert]
      exact Set.insert_subset_insert (by exact_mod_cast subset_of_mem_lightIn hL)
  · exact D.mem_edgeSet_of_mem_induce hv hagree (hμ e hμe)

end ExtensionSetup

open scoped Classical in
/-- **Lemma 5.1.** Let `r ≥ 2`, `2 ≤ n ≤ k ≤ m` with `m ≥ r ^ (300 k)`, and let `F` be a graph on
`Fin n`. Let `U` be a set of `m` vertices, `v ∉ U`, `G₀'` and `G₀` graphs, and
`0 ≤ R' ≤ R / 16` where `R = p m / (2⁶ r)`. If `𝔍_{F, G₀', G₀}[U]` is `(p, R')`-Janson and
`𝔍_{F⁻, G₀', G₀}[W]` is `(p, R)`-Janson for every `W ⊆ U` with `|W| ≥ m / (8r)`, then at most
`2 ^ m * 2 ^ (-m / (32 r))` sets `N ⊆ U` admit a subgraph `G'` of `G₀.withNeighbours U v N`
that agrees with `G₀'` on `U`, gives `v` at least `m / (4r)` neighbours, and whose copies
`𝔍_{F, G', G}[U ∪ {v}]` are not `(p, R' + 1)`-Janson. The divisions `m / (8 r)` and `m / (4 r)`
are of natural numbers. -/
theorem card_not_isJanson_extension_le {U : Finset V} {v : V} (hv : v ∉ U) {m k r n : ℕ}
    (hr : 2 ≤ r) (hn : 2 ≤ n) (hnk : n ≤ k) (hkm : k ≤ m) (hU : #U = m)
    (hm : (r : ℝ) ^ (300 * k) ≤ m) {R' : ℝ} (hR'₀ : 0 ≤ R')
    (hR' : R' ≤ p k r * m / (2 ^ 10 * r)) (F : SimpleGraph (Fin n)) {G₀' G₀ : SimpleGraph V}
    (hB : ((inducedCopies F G₀' G₀).induce U).IsJanson (p k r) R')
    (hA : ∀ W ⊆ (U : Set V), m / (8 * r) ≤ W.ncard →
      ((inducedCopies F.deleteLast G₀' G₀).induce W).IsJanson (p k r) (p k r * m / (2 ^ 6 * r))) :
    (#(U.powerset.filter fun N : Finset V ↦ ∃ G' ≤ G₀.withNeighbours U v (N : Set V),
        (∀ x ∈ U, ∀ y ∈ U, G'.Adj x y ↔ G₀'.Adj x y) ∧ m / (4 * r) ≤ #{u ∈ U | G'.Adj v u} ∧
        ¬ ((inducedCopies F G' (G₀.withNeighbours U v (N : Set V))).induce
          (insert v U)).IsJanson (p k r) (R' + 1)) : ℝ) ≤
      2 ^ m * 2 ^ (-(m / (32 * r) : ℝ)) := by
  have hr₀ : (0 : ℝ) < r := by exact_mod_cast (by grind : 0 < r)
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast (by grind : 0 < m)
  have hP : 0 < p k r := p_pos (by grind) (by grind)
  obtain ⟨μ, hμ, hμsupp, hμmass, hμΛ⟩ := exists_finWitness_half hR'₀ hB
  set D : ExtensionSetup V := ⟨n, F, ⟨n - 1, by grind⟩, G₀', G₀, U, p k r, μ⟩
  set η := Hypergraph.containerFactor (n - 1) (2 ^ 9 * r) (1 / (2 ^ 13 * r ^ 2))
  have hη : η * (2 ^ (18 * (n - 1)) * r ^ (3 * (n - 1))) = 16 * r ^ 2 :=
    containerFactor_mul (n - 1) hr₀.ne'
  have hη₀ : 0 < η := pos_of_mul_pos_left (by rw [hη]; positivity) (by positivity)
  obtain ⟨hterm₁, hterm₂⟩ := lift_terms_le hr (by grind : n - 1 < k) hη hm
  refine le_trans (Nat.cast_le.2 (card_le_card ?_)) (D.card_bad_le (R := p k r * m / (2 ^ 8 * r))
    hr hU (mul_le_three_mul_of_pow_le hr (by grind) hm) hP (by grind)
    (p_le_div hr (by grind) (by grind)) (le_of_eq (by field_simp; ring))
    fun W hWU hW ↦ D.isJanson_light_of_le (by grind) (by grind) hP hμ hμΛ hR' hA hWU hW)
  intro N hN
  obtain ⟨hNU, G', hG'le, hagree, hdeg, hnot⟩ := mem_filter.1 hN
  refine mem_filter.2 ⟨hNU, ?_⟩
  by_contra hgood
  apply hnot
  obtain ⟨ν₁, hν₁, hsupp, hmass₁, hΛ₁, hsum₁⟩ := D.exists_lightIn_witness hP hU
    (a := η * (p k r * m / (2 ^ 8 * r))) (β := 1 / (2 ^ 7 * r ^ 2)) (by positivity)
    (by positivity) (N := N) (M := {u ∈ U | G'.Adj v u}) fun U' hU'U hU' ↦ by
      by_contra hJ
      exact hgood ⟨U', hU'U, hU', _, filter_adj_subset_of_le_withNeighbours hv hG'le,
        div_sub_one_le_of_natDiv_le (by grind) hdeg, hJ⟩
  obtain ⟨hνmass, hνΛ, hνsum⟩ := finWitness_rescale (by positivity) hmass₁ hΛ₁ hsum₁
  have hνsupp (e : Finset V) (he : 1 / √(η * (p k r * m / (2 ^ 8 * r))) * ν₁ e ≠ 0) :=
    hsupp e (right_ne_zero_of_mul he)
  have hνv := eq_zero_of_mem_of_subset hv fun e he ↦
    ExtensionSetup.subset_of_mem_lightIn (hνsupp e he)
  refine isJanson_of_fin
    (fun e ↦ add_nonneg (hμ e) (lift_nonneg (fun e ↦ mul_nonneg (by positivity) (hν₁ e)) e))
    (fun e he ↦ D.mem_edgeSet_of_add_lift_ne_zero rfl hv hG'le hagree hμsupp hνsupp he)
    (mul_finLambda_add_lift_lt hR'₀ hνv hμmass hμΛ hνmass
      (finLambda_lift_lt hP hνv hνΛ hνsum hterm₁ hterm₂)
      (sum_finDegree_mul_finDegree_lift_le
        (eq_zero_of_mem_of_subset hv fun e he ↦ by exact_mod_cast (hμsupp e he).2) hνv
        (fun e ↦ mul_nonneg (by positivity) (hν₁ e))
        (fun e he ↦ ExtensionSetup.load_le_of_mem_lightIn (hνsupp e he)) hνmass))

end InducedRamsey
