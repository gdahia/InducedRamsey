/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import InducedRamsey.Extension.Copies
public import InducedRamsey.KeyLemma.BadPair
public import InducedRamsey.KeyLemma.Counting
public import InducedRamsey.KeyLemma.MaximalSet
public import InducedRamsey.KeyLemma.Numerics

/-!
# The witnesses of the bad event

The deterministic part of the proof of the key lemma (Lemma 2.6) of Aragão, Campos, Dahia,
Filipe and Marciano, *An exponential upper bound for induced Ramsey numbers*. For a graph `G` with
`G[W] ∈ 𝓑(H) ∩ 𝓔(s)`, `InducedRamsey.exists_witness` finds sets `S`, `U` and `A` such that either
every vertex of `A` has few neighbours in `U` (the event of Observation 6.6), or there is a colour
`ℓ` such that every vertex of `A` is a bad extension of `U` in the sense of Lemma 5.1
(Claims 6.8 and 6.10).

* `InducedRamsey.badNbrs k r F U v R' G₀' G₀` is the family of neighbourhoods `N ⊆ U` of `v` that
  Lemma 5.1 counts.
* `InducedRamsey.ExtensionHyp k r F U R' G₀' G₀` collects the hypotheses of Lemma 5.1.
* `InducedRamsey.extensionSet k r F U A R' G₀' G₀` is the set of graphs that agree with `G₀` on `U`
  and give every vertex of `A` a neighbourhood in `badNbrs`.
-/

@[expose] public section

open Finset SimpleGraph
open scoped Hypergraph

namespace InducedRamsey

variable {V : Type*} [Fintype V] [DecidableEq V]

open scoped Classical in
/-- The neighbourhoods `N ⊆ U` of `v` for which some subgraph `G'` of `G₀.withNeighbours U v N`
that agrees with `G₀'` on `U` gives `v` at least `|U| / (4r)` neighbours and has copies of `F` in
`U ∪ {v}` that are not `(p, R' + 1)`-Janson. -/
noncomputable def badNbrs (k r : ℕ) {n : ℕ} (F : SimpleGraph (Fin n)) (U : Finset V) (v : V)
    (R' : ℝ) (G₀' G₀ : SimpleGraph V) : Finset (Finset V) :=
  U.powerset.filter fun N : Finset V ↦ ∃ G' ≤ G₀.withNeighbours U v (N : Set V),
    (∀ x ∈ U, ∀ y ∈ U, G'.Adj x y ↔ G₀'.Adj x y) ∧ #U / (4 * r) ≤ #{u ∈ U | G'.Adj v u} ∧
    ¬ ((inducedCopies F G' (G₀.withNeighbours U v (N : Set V))).induce
      (insert v U)).IsJanson (p k r) (R' + 1)

/-- The hypotheses of Lemma 5.1 on `G₀'` and `G₀`: the copies of `F` in `U` are `(p, R')`-Janson
and the copies of `F⁻` in every `W ⊆ U` with `|W| ≥ |U| / (8r)` are `(p, p |U| / (2⁶ r))`-Janson. -/
def ExtensionHyp (k r : ℕ) {n : ℕ} (F : SimpleGraph (Fin n)) (U : Finset V) (R' : ℝ)
    (G₀' G₀ : SimpleGraph V) : Prop :=
  ((inducedCopies F G₀' G₀).induce U).IsJanson (p k r) R' ∧
    ∀ W ⊆ (U : Set V), #U / (8 * r) ≤ W.ncard →
      ((inducedCopies F.deleteLast G₀' G₀).induce W).IsJanson (p k r) (p k r * #U / (2 ^ 6 * r))

open scoped Classical in
/-- The graphs that agree with `G₀` on `U` and in which every vertex of `A` has its neighbourhood
in `U` in `badNbrs k r F U v R' G₀' G₀`. -/
noncomputable def extensionSet (k r : ℕ) {n : ℕ} (F : SimpleGraph (Fin n)) (U A : Finset V)
    (R' : ℝ) (G₀' G₀ : SimpleGraph V) : Finset (SimpleGraph V) :=
  {G | G.restrict U = G₀ ∧ ∀ v ∈ A, G.nbrIn U v ∈ badNbrs k r F U v R' G₀' G₀}

omit [Fintype V] [DecidableEq V] in
/-- The graph `G[U].withNeighbours U v N_G(v)` agrees with `G` on `U ∪ {v}`. -/
lemma withNeighbours_restrict_nbrIn_adj {G : SimpleGraph V} {U : Finset V} {v : V} (hv : v ∉ U)
    {x y : V} (hx : x ∈ insert v (U : Set V)) (hy : y ∈ insert v (U : Set V)) :
    ((G.restrict U).withNeighbours U v (G.nbrIn U v : Set V)).Adj x y ↔ G.Adj x y := by
  have := @G.adj_symm
  have := G.loopless.irrefl v
  simp only [withNeighbours, restrict_adj, mem_coe, mem_nbrIn]
  simp only [Set.mem_insert_iff, mem_coe] at hx hy
  rcases hx with rfl | hx <;> rcases hy with rfl | hy <;> grind

omit [Fintype V] [DecidableEq V] in
/-- The neighbours of `v` in `U` are the union of its neighbours of each colour. -/
lemma card_nbrIn_le_sum_colourClass {r : ℕ} (G : SimpleGraph V) (c : Sym2 V → Fin r)
    (U : Finset V) (v : V) :
    #(G.nbrIn U v) ≤ ∑ j, #((G.colourClass c j).nbrIn U v) := by
  classical
  refine (card_le_card ?_).trans card_biUnion_le
  intro u hu
  obtain ⟨huU, hvu⟩ := mem_nbrIn.1 hu
  exact mem_biUnion.2 ⟨c s(v, u), mem_univ _, mem_nbrIn.2 ⟨huU, hvu, rfl⟩⟩

omit [Fintype V] [DecidableEq V] in
/-- A vertex with more than `|U| / 4` neighbours in `U` has more than `|U| / (4r)` neighbours in
`U` of some colour. -/
lemma exists_lt_card_nbrIn_colourClass {r : ℕ} (hr : 1 ≤ r) {G : SimpleGraph V}
    (c : Sym2 V → Fin r) {U : Finset V} {v : V} (hv : #U < 4 * #(G.nbrIn U v)) :
    ∃ j, #U < 4 * r * #((G.colourClass c j).nbrIn U v) := by
  by_contra h
  push Not at h
  have hsum : 4 * r * ∑ j, #((G.colourClass c j).nbrIn U v) ≤ r * #U := by
    simpa [mul_sum, mul_comm] using sum_le_sum fun j (_ : j ∈ univ) ↦ h j
  nlinarith [Nat.mul_le_mul_left (4 * r) (card_nbrIn_le_sum_colourClass G c U v)]

omit [Fintype V] [DecidableEq V] in
/-- The copies of `F` inside `X` do not change when `G` is replaced by `G.restrict U ⊇ X`. -/
lemma induce_inducedCopies_restrict {W' : Type*} {F : SimpleGraph W'} {G' G : SimpleGraph V}
    {U X : Set V} (hXU : X ⊆ U) :
    (inducedCopies F (G'.restrict U) (G.restrict U)).induce X =
      (inducedCopies F G' G).induce X :=
  induce_inducedCopies_congr (fun _ hx _ hy ↦ restrict_adj_of_mem (hXU hx) (hXU hy))
    (fun _ hx _ hy ↦ restrict_adj_of_mem (hXU hx) (hXU hy))

/-! ### The set `U` and its size -/

omit [Fintype V] [DecidableEq V] in
/-- `|U| ≤ 4 δ N` when `|U| = ⌈δ N⌉ + ∑ R i`, `δ N ≥ 1` and every `R i ≤ p |U| / (2¹⁰ r)`. -/
lemma card_le_four_mul_δ_mul {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) {N : ℝ} (hδN : 1 ≤ δ r * N)
    {U : Finset V} {R : Fin r → ℕ} (hcard : #U = ⌈δ r * N⌉₊ + ∑ i, R i)
    (hR : ∀ i, (R i : ℝ) ≤ p k r * #U / (2 ^ 10 * r)) : (#U : ℝ) ≤ 4 * (δ r * N) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hsum : (∑ i, R i : ℝ) ≤ p k r * #U / 2 ^ 10 := by
    refine (sum_le_sum fun i (_ : i ∈ univ) ↦ hR i).trans (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hpU : p k r * #U / 2 ^ 10 ≤ #U / 2 := by
    have := p_le_one hk hr
    have := p_pos hk hr
    have : (0 : ℝ) ≤ #U := Nat.cast_nonneg _
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    nlinarith
  have hc : (#U : ℝ) = ⌈δ r * N⌉₊ + ∑ i, (R i : ℝ) := by exact_mod_cast hcard
  linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ δ r * N)]

/-- If `u / (8r) ≤ w` (natural division) and `64 r ≤ u`, then `u ≤ 16 r w`. -/
lemma le_sixteen_mul_of_div_le {u w r : ℕ} (hr : 1 ≤ r) (h : u / (8 * r) ≤ w)
    (hu : 64 * (r : ℝ) ≤ u) : (u : ℝ) ≤ 16 * r * w := by
  have hlt : (u : ℝ) < (w + 1) * (8 * r) := by
    exact_mod_cast (Nat.div_lt_iff_lt_mul (by grind)).1 (Nat.lt_succ_of_le h)
  nlinarith

/-! ### The two kinds of witnesses -/

omit [Fintype V] [DecidableEq V] in
/-- **Claim 6.10**, the hypotheses of Lemma 5.1: if `U ⊆ S` has `δ |W| ≤ |U|` and `64 r ≤ |U|`,
and the copies of `H ℓ` in `U` are `(p, R')`-Janson, then `G_ℓ[U]` and `G[U]` satisfy the
hypotheses of Lemma 5.1. The second hypothesis comes from Lemma 6.4. -/
lemma extensionHyp_colourClass {r k : ℕ} {s : Fin r → ℕ} {H : ∀ i, SimpleGraph (Fin (s i))}
    {G : SimpleGraph V} {W S U : Finset V} {c : Sym2 V → Fin r} (hr : 1 ≤ r)
    (hind : IsInductive r k s G W) (hSc : IsBadPair r k H G W S c) (hp : 0 < p k r)
    (hUS : U ⊆ S) (hUδ : δ r * #W ≤ #U) (hU64 : 64 * (r : ℝ) ≤ #U) {ℓ : Fin r}
    (hsℓ : 1 ≤ s ℓ) {R' : ℕ}
    (hJ : ((inducedCopies (H ℓ) (G.colourClass c ℓ) G).induce U).IsJanson (p k r) R') :
    ExtensionHyp k r (H ℓ) U R' ((G.colourClass c ℓ).restrict U) (G.restrict U) := by
  refine ⟨by rwa [induce_inducedCopies_restrict subset_rfl], ?_⟩
  intro W'' hW''U hsize
  obtain ⟨W₂, rfl⟩ := (U.finite_toSet.subset hW''U).exists_finset_coe
  rw [induce_inducedCopies_restrict hW''U]
  rw [Set.ncard_coe_finset] at hsize
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hw := le_sixteen_mul_of_div_le hr hsize hU64
  refine (isJanson_deleteLast hr hind hSc hp ℓ hsℓ ((coe_subset.1 hW''U).trans hUS) ?_).mono_param
    W₂.finite_toSet hp le_rfl ?_
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  · rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hp.le
    rw [div_le_iff₀ (by positivity)]
    nlinarith

open scoped Classical in
/-- **Claim 6.10**, a bad extension: if `v ∉ U` has more than `|U| / (4r)` neighbours in `U` in a
subgraph `G₁ ≤ G`, and the copies of `F` in `G₁` inside `U ∪ {v}` are not `(p, R' + 1)`-Janson,
then the neighbourhood of `v` in `U` is bad for Lemma 5.1. -/
lemma nbrIn_mem_badNbrs {k r n : ℕ} {F : SimpleGraph (Fin n)} {G G₁ : SimpleGraph V}
    (hG₁ : G₁ ≤ G) {U : Finset V} {v : V} (hv : v ∉ U) {R' : ℝ}
    (hdeg : #U < 4 * r * #(G₁.nbrIn U v))
    (hnot : ¬ ((inducedCopies F G₁ G).induce (insert v (U : Set V))).IsJanson (p k r) (R' + 1)) :
    G.nbrIn U v ∈ badNbrs k r F U v R' (G₁.restrict U) (G.restrict U) := by
  refine mem_filter.2 ⟨mem_powerset.2 (nbrIn_subset _ _ _), G₁.restrict (insert v (U : Set V)),
    fun x y ⟨hx, hy, hxy⟩ ↦ (withNeighbours_restrict_nbrIn_adj hv hx hy).2 (hG₁ hxy), ?_, ?_, ?_⟩
  · intro x hx y hy
    rw [restrict_adj_of_mem (Set.mem_insert_of_mem _ (mem_coe.2 hx))
      (Set.mem_insert_of_mem _ (mem_coe.2 hy)), restrict_adj_of_mem (mem_coe.2 hx) (mem_coe.2 hy)]
  · refine (Nat.div_le_of_le_mul hdeg.le).trans (card_le_card ?_)
    intro u hu
    obtain ⟨huU, hvu⟩ := mem_nbrIn.1 hu
    exact mem_filter.2 ⟨huU, Set.mem_insert _ _, Set.mem_insert_of_mem _ (mem_coe.2 huU), hvu⟩
  · rwa [induce_inducedCopies_congr (H := G) (H' := G₁)
      (fun x hx y hy ↦ withNeighbours_restrict_nbrIn_adj hv hx hy)
      (fun x hx y hy ↦ restrict_adj_of_mem hx hy)]

omit [Fintype V] [DecidableEq V] in
/-- Pigeonhole over the colours: if every vertex of `S'` has more than `|U| / 4` neighbours in `U`,
then for some colour `ℓ` at least `|S'| / r` of them have more than `|U| / (4r)` neighbours of
colour `ℓ` in `U`. -/
lemma exists_le_card_filter_colourClass {r : ℕ} (hr : 1 ≤ r) (G : SimpleGraph V)
    (c : Sym2 V → Fin r) {S' U : Finset V} (h : ∀ v ∈ S', #U < 4 * #(G.nbrIn U v)) :
    ∃ ℓ : Fin r, (#S' : ℝ) / r ≤
      #(S'.filter fun v ↦ #U < 4 * r * #((G.colourClass c ℓ).nbrIn U v)) := by
  classical
  have : Nonempty (Fin r) := ⟨⟨0, by grind⟩⟩
  choose! j hj using fun v hv ↦ exists_lt_card_nbrIn_colourClass hr c (h v hv)
  obtain ⟨ℓ, -, hℓ⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to (s := S') (t := univ)
    (f := j) (fun _ _ ↦ mem_univ _) univ_nonempty (b := (#S' : ℝ) / r)
    (by rw [card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)])
  refine ⟨ℓ, hℓ.trans (Nat.cast_le.2 (card_le_card ?_))⟩
  intro v hv
  obtain ⟨hvS', rfl⟩ := mem_filter.1 hv
  exact mem_filter.2 ⟨hvS', hj v hvS'⟩

omit [Fintype V] in
/-- If fewer than a quarter of the vertices of `S` lie in `S \ U` and have more than `|U| / 4`
neighbours in `U`, and `4 |U| ≤ |S|`, then at least half of the vertices of `S` lie in `S \ U` and
have at most `|U| / 4` neighbours in `U`. -/
lemma card_le_two_mul_card_filter {S U : Finset V} (hUS : U ⊆ S) (hUS4 : 4 * #U ≤ #S)
    (f : V → ℕ) (h : ¬ #S ≤ 4 * #((S \ U).filter fun v ↦ #U < 4 * f v)) :
    #S ≤ 2 * #((S \ U).filter fun v ↦ 4 * f v ≤ #U) := by
  have := card_filter_add_card_filter_not (s := S \ U) fun v ↦ #U < 4 * f v
  simp only [not_lt, card_sdiff_of_subset hUS] at this
  grind

/-- **Claims 6.8 and 6.10**, deterministic part. Let `G[W] ∈ 𝓑(H) ∩ 𝓔(s)` with every `H i` on
`s i ≥ 2` vertices and `|W| ≥ r ^ (300 (k + ∑ s i))`. There are `S, U, A ⊆ W` with `A` and `U`
disjoint, `|S| ≥ |W| / r ^ 33` and `δ |W| ≤ |U| ≤ 4 δ |W|` such that either `|A| ≥ |S| / 2` and
every `v ∈ A` has at most `|U| / 4` neighbours in `U`, or `|A| ≥ |S| / (4r)` and, for a colour
`ℓ`, a number `R'` and the graph `G₁ = G_ℓ`, the hypotheses of Lemma 5.1 hold and every `v ∈ A`
is a bad extension of `G[U]`. -/
lemma exists_witness {r k : ℕ} (hr : 2 ≤ r) {s : Fin r → ℕ} (hs : ∀ i, s i ≤ k)
    (hs2 : ∀ i, 2 ≤ s i) (H : ∀ i, SimpleGraph (Fin (s i))) (W : Finset V)
    (hW : (r : ℝ) ^ (300 * (k + ∑ i, s i)) ≤ #W) {G : SimpleGraph V}
    (hbad : IsBad r k H G W) (hind : IsInductive r k s G W) :
    ∃ S U A : Finset V, S ⊆ W ∧ U ⊆ W ∧ A ⊆ W ∧ Disjoint A U ∧ (#W : ℝ) / r ^ 33 ≤ #S ∧
      δ r * #W ≤ #U ∧ (#U : ℝ) ≤ 4 * (δ r * #W) ∧
      (((#S : ℝ) / 2 ≤ #A ∧ ∀ v ∈ A, G.nbrIn U v ∈ U.powerset.filter fun N ↦ 4 * #N ≤ #U) ∨
       ((#S : ℝ) / (4 * r) ≤ #A ∧ ∃ ℓ : Fin r, ∃ R' ≤ #W, (R' : ℝ) ≤ p k r * #U / (2 ^ 10 * r) ∧
         ∃ G₁ : SimpleGraph V, ExtensionHyp k r (H ℓ) U R' (G₁.restrict U) (G.restrict U) ∧
           G ∈ extensionSet k r (H ℓ) U A R' (G₁.restrict U) (G.restrict U))) := by
  classical
  have hk : 2 ≤ k := (hs2 ⟨0, by grind⟩).trans (hs ⟨0, by grind⟩)
  have hN := pow_mul_add_fifty_le (by grind) ((by grind : 1 ≤ 2 * r).trans (two_mul_le_sum hs2)) hW
  have hδN64 := sixtyFour_mul_le_δ_mul hr (by grind) hN
  have hx : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hp := p_pos (k := k) (r := r) (by grind) (by grind)
  obtain ⟨S, c, hSc⟩ := exists_isBadPair hr (by grind)
    ((pow_le_pow_right₀ (by linarith) (by grind)).trans hN) hbad
  have ⟨hSW, hSsize, _⟩ := hSc
  obtain ⟨U, hUS, R, hcard, hRle, hJU, hnot⟩ := exists_maximal hSc hp (u₀ := ⌈δ r * #W⌉₊)
    (Nat.ceil_le.2 (by linarith [sixteen_mul_δ_mul_le_div hr (Nat.cast_nonneg #W)]))
    (Nat.le_ceil _)
  have hUδ : δ r * #W ≤ #U :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by grind : ⌈δ r * #W⌉₊ ≤ #U))
  have hU4 := card_le_four_mul_δ_mul (by grind) (by grind) (by linarith) hcard hRle
  have hUS4 : 4 * #U ≤ #S := by
    exact_mod_cast (by linarith [sixteen_mul_δ_mul_le_div hr (Nat.cast_nonneg #W)] :
      (4 * #U : ℝ) ≤ #S)
  set S' := (S \ U).filter fun v ↦ #U < 4 * #(G.nbrIn U v)
  by_cases hS' : #S ≤ 4 * #S'
  · obtain ⟨ℓ, hℓ⟩ := exists_le_card_filter_colourClass (by grind) G c (S' := S')
      fun v hv ↦ (mem_filter.1 hv).2
    set A := S'.filter fun v ↦ #U < 4 * r * #((G.colourClass c ℓ).nbrIn U v)
    have hAsub : A ⊆ S \ U := (filter_subset _ _).trans (filter_subset _ _)
    refine ⟨S, U, A, hSW, hUS.trans hSW, hAsub.trans (sdiff_subset.trans hSW),
      disjoint_left.2 fun v hv ↦ (mem_sdiff.1 (hAsub hv)).2, hSsize, hUδ, hU4,
      .inr ⟨?_, ℓ, R ℓ, ?_, hRle ℓ, G.colourClass c ℓ, extensionHyp_colourClass (by grind) hind hSc
        hp hUS hUδ (hδN64.trans hUδ) (by grind [hs2 ℓ]) (hJU ℓ),
        mem_filter.2 ⟨mem_univ _, rfl, fun v hv ↦ nbrIn_mem_badNbrs (colourClass_le G c ℓ)
          (mem_sdiff.1 (hAsub hv)).2 (mem_filter.1 hv).2 (hnot ℓ v (hAsub hv))⟩⟩⟩
    · calc (#S : ℝ) / (4 * r) ≤ 4 * #S' / (4 * r) := by gcongr; exact_mod_cast hS'
        _ = #S' / r := by field_simp
        _ ≤ #A := hℓ
    · grind [single_le_sum (f := R) (fun _ _ ↦ Nat.zero_le _) (mem_univ ℓ), card_le_card hSW]
  · set A := (S \ U).filter fun v ↦ 4 * #(G.nbrIn U v) ≤ #U
    have hAsub : A ⊆ S \ U := filter_subset _ _
    refine ⟨S, U, A, hSW, hUS.trans hSW, hAsub.trans (sdiff_subset.trans hSW),
      disjoint_left.2 fun v hv ↦ (mem_sdiff.1 (hAsub hv)).2, hSsize, hUδ, hU4,
      .inl ⟨?_, fun v hv ↦ mem_filter.2 ⟨mem_powerset.2 (nbrIn_subset _ _ _), (mem_filter.1 hv).2⟩⟩⟩
    have : (#S : ℝ) ≤ 2 * #A := by exact_mod_cast card_le_two_mul_card_filter hUS hUS4 _ hS'
    linarith

end InducedRamsey
