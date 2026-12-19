/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import InducedRamsey.Extension.Copies
public import InducedRamsey.KeyLemma.Counting
public import InducedRamsey.KeyLemma.Events
import InducedRamsey.KeyLemma.BadPair
import InducedRamsey.KeyLemma.Copies
import InducedRamsey.KeyLemma.MaximalSet
import InducedRamsey.KeyLemma.Numerics
import InducedRamsey.Pigeonhole
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# The witnesses of the bad event

The deterministic part of the proof of the key lemma, Lemma 2.6 of Aragão, Campos, Dahia, Filipe and
Marciano, *An exponential upper bound for induced Ramsey numbers*. A graph `G` with
`G[W] ∈ 𝓑(H) ∩ 𝓔(s)` has sets `S`, `U` and `A` such that either every vertex of `A` has few
neighbors in `U`, which is the event of Observation 6.6, or there is a color `ℓ` such that every
vertex of `A` is a bad extension of `U` in the sense of Lemma 5.1.

## Main definitions

* `InducedRamsey.badNbrs k r F U v R' G₀' G₀`: the family of neighborhoods `N ⊆ U` of `v` that
  Lemma 5.1 counts.
* `InducedRamsey.ExtensionHyp k r F U R' G₀' G₀`: the hypotheses of Lemma 5.1.
* `InducedRamsey.extensionSet k r F U A R' G₀' G₀`: the set of graphs that agree with `G₀` on `U`
  and give every vertex of `A` a neighborhood in `badNbrs`.

## Main statements

* `InducedRamsey.exists_witness`: Claims 6.8 and 6.10, the existence of `S`, `U` and `A`.
-/

public section

open Finset SimpleGraph
open scoped Hypergraph

namespace InducedRamsey

variable {V : Type*} [Fintype V] [DecidableEq V]

open scoped Classical in
/-- The neighborhoods `N ⊆ U` of `v` for which some subgraph `G'` of `G₀.withNeighbors U v N` that
agrees with `G₀'` on `U` gives `v` at least `#U / (4 * r)` neighbors and has copies of `F` in
`U ∪ {v}` that are not `(p, R' + 1)`-Janson. -/
@[expose] noncomputable def badNbrs (k r : ℕ) {n : ℕ} (F : SimpleGraph (Fin n)) (U : Finset V)
    (v : V) (R' : ℝ) (G₀' G₀ : SimpleGraph V) : Finset (Finset V) :=
  U.powerset.filter fun N : Finset V ↦ ∃ G' ≤ G₀.withNeighbors U v N,
    (∀ x ∈ U, ∀ y ∈ U, G'.Adj x y ↔ G₀'.Adj x y) ∧ #U / (4 * r) ≤ #{u ∈ U | G'.Adj v u} ∧
    ¬ ((inducedCopies F G' (G₀.withNeighbors U v N)).induce (insert v U)).IsJanson (p k r) (R' + 1)

/-- The hypotheses of Lemma 5.1 on `G₀'` and `G₀`: the copies of `F` in `U` are `(p, R')`-Janson and
the copies of `F⁻` in every `W ⊆ U` with at least `#U / (8 * r)` elements are
`(p, p * #U / (2 ^ 6 * r))`-Janson. -/
@[expose] def ExtensionHyp (k r : ℕ) {n : ℕ} (F : SimpleGraph (Fin n)) (U : Finset V) (R' : ℝ)
    (G₀' G₀ : SimpleGraph V) : Prop :=
  ((inducedCopies F G₀' G₀).induce U).IsJanson (p k r) R' ∧
    ∀ W ⊆ (U : Set V), #U / (8 * r) ≤ W.ncard →
      ((inducedCopies F.deleteLast G₀' G₀).induce W).IsJanson (p k r) (p k r * #U / (2 ^ 6 * r))

open scoped Classical in
/-- The graphs that agree with `G₀` on `U` and in which every vertex of `A` has its neighborhood in
`U` in `badNbrs k r F U v R' G₀' G₀`. -/
@[expose] noncomputable def extensionSet (k r : ℕ) {n : ℕ} (F : SimpleGraph (Fin n))
    (U A : Finset V) (R' : ℝ) (G₀' G₀ : SimpleGraph V) : Finset (SimpleGraph V) :=
  {G | G.restrict U = G₀ ∧ ∀ v ∈ A, G.nbrIn U v ∈ badNbrs k r F U v R' G₀' G₀}

variable {k r : ℕ} {s : Fin r → ℕ} {H : ∀ i, SimpleGraph (Fin (s i))} {G : SimpleGraph V}
  {W S U : Finset V} {c : Sym2 V → Fin r} {v : V} {R : Fin r → ℕ}

/-! ### Neighbors of one color -/

omit [Fintype V] [DecidableEq V] in
/-- The neighbors of `v` in `U` are the union of its neighbors of each color. -/
private lemma card_nbrIn_le_sum_colorClass (G : SimpleGraph V) (c : Sym2 V → Fin r) (U : Finset V)
    (v : V) : #(G.nbrIn U v) ≤ ∑ j, #((G.colorClass c j).nbrIn U v) := by
  classical
  grw [← card_biUnion_le, ← card_le_card]
  intro u hu
  obtain ⟨huU, hvu⟩ := mem_nbrIn.1 hu
  exact mem_biUnion.2 ⟨c s(v, u), mem_univ _, mem_nbrIn.2 ⟨huU, hvu, rfl⟩⟩

omit [Fintype V] [DecidableEq V] in
/-- A vertex with more than `#U / 4` neighbors in `U` has more than `#U / (4 * r)` neighbors in `U`
of some color. -/
private lemma exists_lt_card_nbrIn_colorClass (hr : 1 ≤ r) (c : Sym2 V → Fin r)
    (hv : #U < 4 * #(G.nbrIn U v)) : ∃ j, #U < 4 * r * #((G.colorClass c j).nbrIn U v) := by
  by_contra! h
  have hsum : 4 * r * ∑ j, #((G.colorClass c j).nbrIn U v) ≤ r * #U := by
    simpa [mul_sum, mul_comm] using sum_le_sum fun j (_ : j ∈ univ) ↦ h j
  nlinarith [Nat.mul_le_mul_left (4 * r) (card_nbrIn_le_sum_colorClass G c U v)]

/-! ### The hypotheses of Lemma 5.1 -/

omit [Fintype V] [DecidableEq V] in
/-- The copies of `F` inside `X ⊆ U` do not change when `G` is replaced by `G.restrict U`. -/
private lemma induce_inducedCopies_restrict {W' : Type*} {F : SimpleGraph W'} {G' G : SimpleGraph V}
    {U X : Set V} (hXU : X ⊆ U) :
    (inducedCopies F (G'.restrict U) (G.restrict U)).induce X = (inducedCopies F G' G).induce X :=
  induce_inducedCopies_congr (fun _ hx _ hy ↦ restrict_adj_of_mem (hXU hx) (hXU hy))
    fun _ hx _ hy ↦ restrict_adj_of_mem (hXU hx) (hXU hy)

/-- If `u / (8 * r) ≤ w` in the natural numbers and `64 * r ≤ u`, then `u ≤ 16 * r * w`. -/
private lemma le_sixteen_mul_of_div_le {u w r : ℕ} (hr : 1 ≤ r) (h : u / (8 * r) ≤ w)
    (hu : 64 * r ≤ u) : u ≤ 16 * r * w := by
  have := (Nat.div_lt_iff_lt_mul (by grind)).1 (Nat.lt_succ_of_le h)
  nlinarith

omit [Fintype V] [DecidableEq V] in
/-- **Claim 6.10**, the hypotheses of Lemma 5.1: if `U ⊆ S` has `δ * #W ≤ #U` and `64 * r ≤ #U`, and
the copies of `H ℓ` of color `ℓ` in `U` are `(p, R')`-Janson, then the edges of color `ℓ` in `U` and
`G[U]` satisfy the hypotheses of Lemma 5.1. The second hypothesis comes from Lemma 6.4. -/
private lemma extensionHyp_colorClass (hr : 1 ≤ r) (hind : IsInductive r k s G W)
    (hSc : IsBadPair r k H G W S c) (hp : 0 < p k r) (hUS : U ⊆ S) (hUδ : δ r * #W ≤ #U)
    (hU64 : 64 * r ≤ #U) {ℓ : Fin r} (hsℓ : 1 ≤ s ℓ) {R' : ℕ}
    (hJ : ((inducedCopies (H ℓ) (G.colorClass c ℓ) G).induce U).IsJanson (p k r) R') :
    ExtensionHyp k r (H ℓ) U R' ((G.colorClass c ℓ).restrict U) (G.restrict U) := by
  refine ⟨by rwa [induce_inducedCopies_restrict subset_rfl], ?_⟩
  intro W' hW'U hsize
  obtain ⟨W', rfl⟩ := (U.finite_toSet.subset hW'U).exists_finset_coe
  rw [induce_inducedCopies_restrict hW'U]
  rw [Set.ncard_coe_finset] at hsize
  have hr₀ : (0 : ℝ) < r := by exact_mod_cast hr
  have hw : (#U : ℝ) ≤ 16 * r * #W' := by exact_mod_cast le_sixteen_mul_of_div_le hr hsize hU64
  refine (isJanson_deleteLast hr hind hSc hp ℓ hsℓ ((coe_subset.1 hW'U).trans hUS) ?_).mono_param
    W'.finite_toSet hp le_rfl ?_
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hp.le (by positivity : (0 : ℝ) ≤ r * #W')]

/-! ### Bad extensions -/

omit [Fintype V] [DecidableEq V] in
/-- The graph obtained from `G[U]` by joining `v` to its neighbors in `U` agrees with `G` on
`U ∪ {v}`. -/
private lemma withNeighbors_restrict_nbrIn_adj {x y : V}
    (hx : x ∈ insert v (U : Set V)) (hy : y ∈ insert v (U : Set V)) :
    ((G.restrict U).withNeighbors U v (G.nbrIn U v)).Adj x y ↔ G.Adj x y := by
  have := @G.adj_symm
  have := G.loopless.irrefl v
  simp only [withNeighbors, restrict_adj, mem_coe, mem_nbrIn]
  simp only [Set.mem_insert_iff, mem_coe] at hx hy
  grind

open scoped Classical in
/-- **Claim 6.10**, a bad extension: if `v` has more than `#U / (4 * r)` neighbors in `U` in a
subgraph `G₁ ≤ G`, and the copies of `F` in `G₁` inside `U ∪ {v}` are not `(p, R' + 1)`-Janson, then
the neighborhood of `v` in `U` is bad for Lemma 5.1. -/
private lemma nbrIn_mem_badNbrs {n : ℕ} {F : SimpleGraph (Fin n)} {G₁ : SimpleGraph V}
    (hG₁ : G₁ ≤ G) {R' : ℝ} (hdeg : #U < 4 * r * #(G₁.nbrIn U v))
    (hnot : ¬ ((inducedCopies F G₁ G).induce (insert v (U : Set V))).IsJanson (p k r) (R' + 1)) :
    G.nbrIn U v ∈ badNbrs k r F U v R' (G₁.restrict U) (G.restrict U) := by
  refine mem_filter.2 ⟨mem_powerset.2 (nbrIn_subset _ _ _), G₁.restrict (insert v (U : Set V)),
    ?_, ?_, ?_, ?_⟩
  · rintro x y ⟨hx, hy, hxy⟩
    exact (withNeighbors_restrict_nbrIn_adj hx hy).2 (hG₁ hxy)
  · intro x hx y hy
    simp [restrict_adj, hx, hy]
  · grw [Nat.div_le_of_le_mul hdeg.le, card_le_card]
    intro u hu
    obtain ⟨huU, hvu⟩ := mem_nbrIn.1 hu
    simp [restrict_adj, huU, hvu]
  · rwa [induce_inducedCopies_congr (H := G) (H' := G₁)
      (fun x hx y hy ↦ withNeighbors_restrict_nbrIn_adj hx hy)
      fun x hx y hy ↦ restrict_adj_of_mem hx hy]

/-! ### The sets `S` and `U` -/

omit [Fintype V] [DecidableEq V] in
/-- `#U ≤ 4 * δ * N` when `#U = ⌈δ * N⌉ + ∑ i, R i`, `1 ≤ δ * N` and
`R i ≤ p * #U / (2 ^ 10 * r)`. -/
private lemma card_le_four_mul_δ_mul (hr : 1 ≤ r) (hk : 1 ≤ k) {N : ℝ} (hδN : 1 ≤ δ r * N)
    (hcard : #U = ⌈δ r * N⌉₊ + ∑ i, R i) (hR : ∀ i, R i ≤ p k r * #U / (2 ^ 10 * r)) :
    #U ≤ 4 * (δ r * N) := by
  have hr₀ : (0 : ℝ) < r := by exact_mod_cast hr
  have hsum : ∑ i, (R i : ℝ) ≤ #U / 2 := by
    grw [sum_le_card_nsmul _ _ _ fun i _ ↦ hR i, p_le_one hk hr]
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc', div_le_div_iff₀ (by positivity)
      two_pos]
    nlinarith [mul_nonneg hr₀.le (Nat.cast_nonneg (α := ℝ) #U)]
  have hc : (#U : ℝ) = ⌈δ r * N⌉₊ + ∑ i, (R i : ℝ) := by exact_mod_cast hcard
  linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ δ r * N)]

omit [Fintype V] in
/-- Lemmas 6.2 and 6.5 combined. A graph with `G[W] ∈ 𝓑(H)` has a witness `(S, c)` of `𝓑'(H)` and a
set `U ⊆ S` with `δ * #W ≤ #U ≤ 4 * δ * #W` that satisfies the conclusion of Lemma 6.5. -/
private lemma exists_isBadPair_and_maximal (hr : 2 ≤ r) (hk : 1 ≤ k)
    (hW : r ^ (300 * k + 50) ≤ (#W : ℝ)) (hbad : IsBad r k H G W) :
    ∃ S c, IsBadPair r k H G W S c ∧ ∃ U ⊆ S, ∃ R : Fin r → ℕ, 4 * #U ≤ #S ∧
      δ r * #W ≤ #U ∧ #U ≤ 4 * (δ r * #W) ∧ (∀ i, R i ≤ #U) ∧
      (∀ i, R i ≤ p k r * #U / (2 ^ 10 * r)) ∧
      (∀ i, ((inducedCopies (H i) (G.colorClass c i) G).induce U).IsJanson (p k r) (R i)) ∧
      ∀ i, ∀ v ∈ S \ U, ¬ ((inducedCopies (H i) (G.colorClass c i) G).induce
        (insert v (U : Set V))).IsJanson (p k r) (R i + 1) := by
  have hr₂ : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hδ := sixtyFour_mul_le_δ_mul hr hk hW
  have hδ' := sixteen_mul_δ_mul_le_div hr (Nat.cast_nonneg #W)
  obtain ⟨S, c, hSc⟩ := exists_isBadPair hr hk
    ((pow_le_pow_right₀ (by linarith) (by grind)).trans hW) hbad
  have ⟨_, hS, _⟩ := hSc
  obtain ⟨U, hUS, R, hcard, hR, hJ, hnot⟩ := exists_isJanson_forall_not_isJanson_insert hSc
    (p_pos hk (by grind)) (u₀ := ⌈δ r * #W⌉₊) (Nat.ceil_le.2 (by linarith)) (Nat.le_ceil _)
  have hU := card_le_four_mul_δ_mul (by grind) hk (by linarith) hcard hR
  refine ⟨S, c, hSc, U, hUS, R, ?_, ?_, hU, ?_, hR, hJ, hnot⟩
  · exact_mod_cast (by linarith : (4 * #U : ℝ) ≤ #S)
  · exact (Nat.le_ceil _).trans (by exact_mod_cast (by grind : ⌈δ r * #W⌉₊ ≤ #U))
  · intro i
    grind [single_le_sum (f := R) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)]

/-! ### The two kinds of witnesses -/

/-- The second kind of witness: if at least a quarter of the vertices of `S` lie in `S \ U` and have
more than `#U / 4` neighbors in `U`, then for some color `ℓ` at least `#S / (4 * r)` of them are bad
extensions of `U`. -/
private lemma exists_mem_extensionSet (hr : 1 ≤ r) (hs : ∀ i, 1 ≤ s i)
    (hind : IsInductive r k s G W) (hSc : IsBadPair r k H G W S c) (hp : 0 < p k r) (hUS : U ⊆ S)
    (hUδ : δ r * #W ≤ #U) (hU64 : 64 * r ≤ #U)
    (hJ : ∀ i, ((inducedCopies (H i) (G.colorClass c i) G).induce U).IsJanson (p k r) (R i))
    (hnot : ∀ i, ∀ v ∈ S \ U, ¬ ((inducedCopies (H i) (G.colorClass c i) G).induce
      (insert v (U : Set V))).IsJanson (p k r) (R i + 1))
    (hS : #S ≤ 4 * #{v ∈ S \ U | #U < 4 * #(G.nbrIn U v)}) :
    ∃ A ⊆ S \ U, (#S : ℝ) / (4 * r) ≤ #A ∧ ∃ ℓ, ∃ G₁ : SimpleGraph V,
      ExtensionHyp k r (H ℓ) U (R ℓ) (G₁.restrict U) (G.restrict U) ∧
        G ∈ extensionSet k r (H ℓ) U A (R ℓ) (G₁.restrict U) (G.restrict U) := by
  classical
  have hcolor : ∀ v ∈ {v ∈ S \ U | #U < 4 * #(G.nbrIn U v)},
      ∃ j, #U < 4 * r * #((G.colorClass c j).nbrIn U v) := by
    intro v hv
    exact exists_lt_card_nbrIn_colorClass hr c (mem_filter.1 hv).2
  obtain ⟨ℓ, hℓ⟩ := exists_card_div_le_card_filter hr hcolor
  refine ⟨_, ?_, (?_ : _ ≤ _).trans hℓ, ℓ, G.colorClass c ℓ,
    extensionHyp_colorClass hr hind hSc hp hUS hUδ hU64 (hs ℓ) (hJ ℓ),
    mem_filter.2 ⟨mem_univ _, rfl, ?_⟩⟩
  · exact (filter_subset _ _).trans (filter_subset _ _)
  · grw [(by exact_mod_cast hS : (#S : ℝ) ≤ 4 * #{v ∈ S \ U | #U < 4 * #(G.nbrIn U v)})]
    exact le_of_eq (by field_simp)
  · intro v hv
    obtain ⟨hv, hdeg⟩ := mem_filter.1 hv
    obtain ⟨hvSU, -⟩ := mem_filter.1 hv
    exact nbrIn_mem_badNbrs (colorClass_le G c ℓ) hdeg (hnot ℓ v hvSU)

omit [Fintype V] in
/-- If fewer than a quarter of the vertices of `S` lie in `S \ U` and have `#U < 4 * f v`, and
`4 * #U ≤ #S`, then at least half of the vertices of `S` lie in `S \ U` and have `4 * f v ≤ #U`. -/
private lemma card_le_two_mul_card_filter (hUS : U ⊆ S) (hUS4 : 4 * #U ≤ #S) (f : V → ℕ)
    (h : 4 * #{v ∈ S \ U | #U < 4 * f v} < #S) : #S ≤ 2 * #{v ∈ S \ U | 4 * f v ≤ #U} := by
  have := card_filter_add_card_filter_not (s := S \ U) fun v ↦ #U < 4 * f v
  simp only [not_lt, card_sdiff_of_subset hUS] at this
  grind

/-- **Claims 6.8 and 6.10**, deterministic part. Let `G[W] ∈ 𝓑(H) ∩ 𝓔(s)` with every `H i` on
`s i ≥ 2` vertices and `r ^ (300 * k + 50) ≤ #W`. There are `S ⊆ W`, `U ⊆ S` and `A ⊆ S \ U` with
`#W / r ^ 33 ≤ #S` and `δ * #W ≤ #U ≤ 4 * δ * #W` such that either `#S / 2 ≤ #A` and every `v ∈ A`
has at most `#U / 4` neighbors in `U`, or `#S / (4 * r) ≤ #A` and, for a color `ℓ`, a number `R'`
and a graph `G₁`, the hypotheses of Lemma 5.1 hold and every `v ∈ A` is a bad extension of
`G[U]`. -/
lemma exists_witness (hr : 2 ≤ r) (hk : 1 ≤ k) (hs : ∀ i, 1 ≤ s i)
    (hW : r ^ (300 * k + 50) ≤ (#W : ℝ)) (hbad : IsBad r k H G W) (hind : IsInductive r k s G W) :
    ∃ S ⊆ W, ∃ U ⊆ S, ∃ A ⊆ S \ U, (#W : ℝ) / r ^ 33 ≤ #S ∧ δ r * #W ≤ #U ∧
      #U ≤ 4 * (δ r * #W) ∧
      (((#S : ℝ) / 2 ≤ #A ∧ ∀ v ∈ A, 4 * #(G.nbrIn U v) ≤ #U) ∨
       ((#S : ℝ) / (4 * r) ≤ #A ∧ ∃ ℓ : Fin r, ∃ R' ≤ #W, R' ≤ p k r * #U / (2 ^ 10 * r) ∧
         ∃ G₁ : SimpleGraph V, ExtensionHyp k r (H ℓ) U R' (G₁.restrict U) (G.restrict U) ∧
           G ∈ extensionSet k r (H ℓ) U A R' (G₁.restrict U) (G.restrict U))) := by
  obtain ⟨S, c, hSc, U, hUS, R, hUS4, hUδ, hU, hRU, hR, hJ, hnot⟩ :=
    exists_isBadPair_and_maximal hr hk hW hbad
  have ⟨hSW, hS, _⟩ := hSc
  by_cases hS' : #S ≤ 4 * #{v ∈ S \ U | #U < 4 * #(G.nbrIn U v)}
  · have hU64 : 64 * r ≤ #U := by exact_mod_cast (sixtyFour_mul_le_δ_mul hr hk hW).trans hUδ
    obtain ⟨A, hA, hSA, ℓ, G₁, hhyp, hmem⟩ := exists_mem_extensionSet (by grind) hs hind hSc
      (p_pos hk (by grind)) hUS hUδ hU64 hJ hnot hS'
    exact ⟨S, hSW, U, hUS, A, hA, hS, hUδ, hU, .inr ⟨hSA, ℓ, R ℓ,
      (hRU ℓ).trans (card_le_card (hUS.trans hSW)), hR ℓ, G₁, hhyp, hmem⟩⟩
  · refine ⟨S, hSW, U, hUS, {v ∈ S \ U | 4 * #(G.nbrIn U v) ≤ #U}, filter_subset _ _, hS, hUδ, hU,
      .inl ⟨?_, fun v hv ↦ (mem_filter.1 hv).2⟩⟩
    rw [div_le_iff₀' two_pos]
    exact_mod_cast card_le_two_mul_card_filter hUS hUS4 _ (not_le.1 hS')

end InducedRamsey
