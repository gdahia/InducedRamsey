/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import InducedRamsey.Hypergraph.Janson
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Measures as functions of finite sets

On a finite vertex type `V`, a measure on a hypergraph `H` is determined by its values on the
edges of `H`, which are finite sets. This file computes with measures `ν : Finset V → ℝ` that
vanish outside the edges, through

* `InducedRamsey.finDegree ν T`, the sum of `ν e` over the sets `e ⊇ T`;
* `InducedRamsey.finMass ν`, the sum of all values of `ν`;
* `InducedRamsey.finLambda P ν`, the sum of `finDegree ν T ^ 2 / P ^ |T|` over the sets `T` with
  at least two elements.

`InducedRamsey.toFin H ν` restricts a measure `ν : Set V → ℝ` to the edges of `H`, and the
lemmas `mass_eq_finMass`, `weightedDegree_coe` and `lambda_eq_finLambda` identify the notions of
`InducedRamsey.Hypergraph.Janson` with these sums.

We also define the load `InducedRamsey.load P μ L` of Definition 5.2 of Aragão, Campos, Dahia,
Filipe and Marciano, *An exponential upper bound for induced Ramsey numbers*, and the measure
`InducedRamsey.lift v ν` on the sets `L ∪ {v}`, with the identities used in the proof of their
Lemma 5.1.
-/

@[expose] public section

open Finset
open scoped Hypergraph

namespace InducedRamsey

variable {V : Type*} [Fintype V] [DecidableEq V] {μ ν ν' : Finset V → ℝ} {P R : ℝ} {v : V}

/-- The degree `d_ν(T)`: the sum of `ν e` over the sets `e ⊇ T`. -/
def finDegree (ν : Finset V → ℝ) (T : Finset V) : ℝ := ∑ e with T ⊆ e, ν e

/-- The total mass `e(ν)`: the sum of all values of `ν`. -/
def finMass (ν : Finset V → ℝ) : ℝ := ∑ e, ν e

/-- The sum `Λ_P(ν)` of `d_ν(T) ^ 2 / P ^ |T|` over the sets `T` with `|T| ≥ 2`. -/
noncomputable def finLambda (P : ℝ) (ν : Finset V → ℝ) : ℝ :=
  ∑ T with 2 ≤ #T, finDegree ν T ^ 2 / P ^ #T

lemma finMass_eq_finDegree_empty (ν : Finset V → ℝ) : finMass ν = finDegree ν ∅ := by
  simp [finMass, finDegree]

lemma finDegree_nonneg (hν : 0 ≤ ν) (T : Finset V) : 0 ≤ finDegree ν T :=
  sum_nonneg fun e _ ↦ hν e

omit [DecidableEq V] in
lemma finMass_nonneg (hν : 0 ≤ ν) : 0 ≤ finMass ν := sum_nonneg fun e _ ↦ hν e

lemma finLambda_nonneg (hP : 0 < P) : 0 ≤ finLambda P ν :=
  sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) (pow_nonneg hP.le _)

lemma finDegree_mono (h : ν' ≤ ν) (T : Finset V) : finDegree ν' T ≤ finDegree ν T :=
  sum_le_sum fun e _ ↦ h e

lemma finLambda_mono (hP : 0 < P) (hν' : 0 ≤ ν') (h : ν' ≤ ν) :
    finLambda P ν' ≤ finLambda P ν := by
  apply sum_le_sum
  intro T _
  have := finDegree_nonneg hν' T
  have := pow_pos hP #T
  gcongr
  exact finDegree_mono h T

lemma finDegree_add (T : Finset V) : finDegree (μ + ν) T = finDegree μ T + finDegree ν T :=
  sum_add_distrib

omit [DecidableEq V] in
lemma finMass_add : finMass (μ + ν) = finMass μ + finMass ν := sum_add_distrib

lemma finLambda_add : finLambda P (μ + ν) = finLambda P μ + finLambda P ν +
    2 * ∑ T with 2 ≤ #T, finDegree μ T * finDegree ν T / P ^ #T := by
  rw [finLambda, finLambda, finLambda, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  congr 1 with T
  rw [finDegree_add]
  ring

lemma finDegree_const_mul (c : ℝ) (T : Finset V) :
    finDegree (fun e ↦ c * ν e) T = c * finDegree ν T :=
  (mul_sum ..).symm

omit [DecidableEq V] in
lemma finMass_const_mul (c : ℝ) : finMass (fun e ↦ c * ν e) = c * finMass ν :=
  (mul_sum ..).symm

lemma finLambda_const_mul (c : ℝ) : finLambda P (fun e ↦ c * ν e) = c ^ 2 * finLambda P ν := by
  rw [finLambda, finLambda, mul_sum]
  congr 1 with T
  rw [finDegree_const_mul]
  ring

/-- **Cauchy–Schwarz** for the mixed term of `Λ_P`. -/
lemma sq_sum_finDegree_mul_le (hP : 0 < P) :
    (∑ T with 2 ≤ #T, finDegree μ T * finDegree ν T / P ^ #T) ^ 2 ≤
      finLambda P μ * finLambda P ν := by
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun T _ ↦ by have := pow_pos hP #T; positivity)
    (fun T _ ↦ by have := pow_pos hP #T; positivity) ?_
  intro T _
  apply le_of_eq
  have := (pow_pos hP #T).ne'
  field_simp

/-! ### Measures on the edges of a hypergraph -/

open scoped Classical in
/-- The measure `ν` restricted to the edges of `H`, as a function of finite sets. -/
noncomputable def toFin (H : Hypergraph V) (ν : Set V → ℝ) (e : Finset V) : ℝ :=
  if (e : Set V) ∈ E(H) then ν e else 0

omit [Fintype V] [DecidableEq V] in
lemma toFin_nonneg {H : Hypergraph V} {ν : Set V → ℝ} (hν : 0 ≤ ν) : 0 ≤ toFin H ν := by
  intro e
  unfold toFin
  split_ifs
  exacts [hν _, le_rfl]

omit [Fintype V] [DecidableEq V] in
lemma mem_edgeSet_of_toFin_ne_zero {H : Hypergraph V} {ν : Set V → ℝ} {e : Finset V}
    (h : toFin H ν e ≠ 0) : (e : Set V) ∈ E(H) := by
  by_contra he
  simp [toFin, he] at h

omit [DecidableEq V] in
open scoped Classical in
/-- A finite sum over a family of subsets of a finite type, as a sum over finite sets. -/
lemma finsum_mem_eq_sum_coe (S : Set (Set V)) (f : Set V → ℝ) :
    ∑ᶠ e ∈ S, f e = ∑ e ∈ univ.filter fun e : Finset V ↦ (e : Set V) ∈ S, f e := by
  have hS : S = (fun e : Finset V ↦ (e : Set V)) ''
      ↑(univ.filter fun e : Finset V ↦ (e : Set V) ∈ S) := by
    ext s
    simp only [coe_filter, mem_univ, true_and, Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨fun h ↦ ⟨(Set.toFinite s).toFinset, by simpa using h, by simp⟩, ?_⟩
    rintro ⟨e, he, rfl⟩
    exact he
  conv_lhs => rw [hS]
  rw [finsum_mem_image coe_injective.injOn, finsum_mem_coe_finset]

omit [DecidableEq V] in
lemma mass_eq_finMass (H : Hypergraph V) (ν : Set V → ℝ) : H.mass ν = finMass (toFin H ν) := by
  classical
  rw [Hypergraph.mass, finsum_mem_eq_sum_coe, finMass, sum_filter]
  rfl

lemma weightedDegree_coe (H : Hypergraph V) (ν : Set V → ℝ) (T : Finset V) :
    H.weightedDegree ν T = finDegree (toFin H ν) T := by
  classical
  rw [Hypergraph.weightedDegree, finsum_mem_eq_sum_coe, finDegree, sum_filter, sum_filter]
  congr 1 with e
  by_cases he : (e : Set V) ∈ E(H) <;> by_cases hT : T ⊆ e <;> simp [toFin, he, hT]

lemma finDegree_toFin_eq_zero {H : Hypergraph V} {ν : Set V → ℝ} {T : Finset V}
    (hT : ¬ (T : Set V) ⊆ V(H)) : finDegree (toFin H ν) T = 0 := by
  refine sum_eq_zero ?_
  intro e he
  by_contra hne
  exact hT ((coe_subset.2 (mem_filter.1 he).2).trans
    (mem_edgeSet_of_toFin_ne_zero hne).subset_vertexSet)

lemma lambda_eq_finLambda (H : Hypergraph V) (ν : Set V → ℝ) (P : ℝ) :
    H.lambda P ν = finLambda P (toFin H ν) := by
  classical
  rw [Hypergraph.lambda, finsum_mem_eq_sum_coe, finLambda]
  simp only [Set.mem_ofPred_eq, Set.ncard_coe_finset, weightedDegree_coe]
  refine sum_subset (fun L hL ↦ mem_filter.2 ⟨mem_univ _, (mem_filter.1 hL).2.2⟩) ?_
  intro L hL hL'
  have : ¬ (L : Set V) ⊆ V(H) := fun h ↦ hL' (mem_filter.2 ⟨mem_univ _, h, (mem_filter.1 hL).2⟩)
  simp [finDegree_toFin_eq_zero this]

/-- A witness for a Janson hypergraph of prescribed mass, as a function of finite sets that
vanishes outside the edges. -/
lemma _root_.Hypergraph.IsJanson.exists_fin {H : Hypergraph V} (h : H.IsJanson P R) (hR : 0 < R)
    {y : ℝ} (hy : 0 < y) :
    ∃ ν : Finset V → ℝ, 0 ≤ ν ∧ (∀ e, ν e ≠ 0 → (e : Set V) ∈ E(H)) ∧ finMass ν = y ∧
      R * finLambda P ν < y ^ 2 := by
  obtain ⟨ν, hν, hmass, hlt⟩ := h.exists_mass_eq (Set.toFinite _) hR hy
  refine ⟨toFin H ν, toFin_nonneg hν, fun e ↦ mem_edgeSet_of_toFin_ne_zero, ?_, ?_⟩
  · rw [← mass_eq_finMass, hmass]
  · rwa [← lambda_eq_finLambda]

/-- A measure on finite sets that vanishes outside the edges of `H` witnesses that `H` is
Janson. -/
lemma isJanson_of_fin {H : Hypergraph V} (hν : 0 ≤ ν) (hsupp : ∀ e, ν e ≠ 0 → (e : Set V) ∈ E(H))
    (hlt : R * finLambda P ν < finMass ν ^ 2) : H.IsJanson P R := by
  rcases le_or_gt R 0 with hR | hR
  · exact .inl hR
  refine .inr ⟨fun s ↦ ν (Set.toFinite s).toFinset, fun s ↦ hν _, ?_⟩
  have : toFin H (fun s ↦ ν (Set.toFinite s).toFinset) = ν := by
    funext e
    have he : (Set.toFinite (e : Set V)).toFinset = e := by ext; simp
    unfold toFin
    split_ifs with h
    · exact congrArg ν he
    · by_contra hne
      exact h (hsupp e (Ne.symm hne))
  rwa [mass_eq_finMass, lambda_eq_finLambda, this]

/-! ### The load -/

/-- The load `ℓ_P(L)` of `L` with respect to `μ`: the sum of `d_μ(T) / P ^ |T|` over the sets
`T ⊆ L` with at least two elements. -/
noncomputable def load (P : ℝ) (μ : Finset V → ℝ) (L : Finset V) : ℝ :=
  ∑ T ∈ L.powerset with 2 ≤ #T, finDegree μ T / P ^ #T

lemma load_nonneg (hP : 0 < P) (hμ : 0 ≤ μ) (L : Finset V) : 0 ≤ load P μ L :=
  sum_nonneg fun T _ ↦ div_nonneg (finDegree_nonneg hμ T) (pow_nonneg hP.le _)

/-- The mixed term of `Λ_P(μ + ν)` is the average load of `ν` with respect to `μ`. -/
lemma sum_mul_load (P : ℝ) (μ ν : Finset V → ℝ) :
    ∑ L, ν L * load P μ L = ∑ T with 2 ≤ #T, finDegree μ T * finDegree ν T / P ^ #T := by
  simp only [load, mul_sum]
  rw [sum_comm' (t' := univ.filter fun T : Finset V ↦ 2 ≤ #T)
    (s' := fun T ↦ univ.filter fun L ↦ T ⊆ L) (fun L T ↦ by simp [mem_powerset])]
  congr 1 with T
  rw [finDegree, finDegree, ← sum_mul]
  ring

/-! ### Adding a vertex to every set -/

/-- The measure `ν⁺` with `ν⁺(L ∪ {v}) = ν(L)`: it gives `e` the value `ν (e \ {v})` if `v ∈ e`,
and zero otherwise. -/
def lift (v : V) (ν : Finset V → ℝ) (e : Finset V) : ℝ := if v ∈ e then ν (e.erase v) else 0

omit [Fintype V] in
lemma lift_nonneg (hν : 0 ≤ ν) : 0 ≤ lift v ν := by
  intro e
  unfold lift
  split_ifs
  · simpa using hν (e.erase v)
  · exact le_rfl

lemma finDegree_eq_zero_of_mem (hν : ∀ e, v ∈ e → ν e = 0) {T : Finset V} (hT : v ∈ T) :
    finDegree ν T = 0 :=
  sum_eq_zero fun e he ↦ hν e ((mem_filter.1 he).2 hT)

lemma finDegree_lift (hν : ∀ e, v ∈ e → ν e = 0) (T : Finset V) :
    finDegree (lift v ν) T = finDegree ν (T.erase v) := by
  rw [finDegree, finDegree, ← sum_filter_of_ne (p := fun L ↦ v ∉ L)
    fun L _ hL hvL ↦ hL (hν L hvL), filter_filter]
  simp only [lift]
  rw [← sum_filter, filter_filter]
  refine sum_nbij' (fun e ↦ e.erase v) (fun L ↦ insert v L) ?_ ?_ ?_ ?_ ?_
  · intro e he
    simp only [mem_filter, mem_univ, true_and] at he ⊢
    exact ⟨erase_subset_erase v he.1, notMem_erase v e⟩
  · intro L hL
    simp only [mem_filter, mem_univ, true_and] at hL ⊢
    exact ⟨(insert_erase_subset v T).trans (insert_subset_insert v hL.1), mem_insert_self v L⟩
  · intro e he
    exact insert_erase (mem_filter.1 he).2.2
  · intro L hL
    exact erase_insert (mem_filter.1 hL).2.2
  · intro e _
    rfl

lemma finMass_lift (hν : ∀ e, v ∈ e → ν e = 0) : finMass (lift v ν) = finMass ν := by
  rw [finMass_eq_finDegree_empty, finDegree_lift hν, erase_empty, finMass_eq_finDegree_empty]

/-- Splitting a sum over the sets `T` with `p T` according to whether `v ∈ T`. -/
lemma sum_filter_eq_add (v : V) (f : Finset V → ℝ) (p : Finset V → Prop) [DecidablePred p] :
    ∑ T with p T, f T = ∑ T with p T ∧ v ∉ T, f T + ∑ T with p T ∧ v ∈ T, f T := by
  rw [← filter_filter, ← filter_filter, sum_filter_not_add_sum_filter]

/-- The sets containing `v` contribute nothing to a sum of `d_ν(T) ^ 2` weights when `ν` does not
charge them. -/
lemma sum_filter_mem_finDegree_sq_div_eq_zero (hν : ∀ e, v ∈ e → ν e = 0) (p : Finset V → Prop)
    [DecidablePred p] (P : ℝ) : ∑ T with p T ∧ v ∈ T, finDegree ν T ^ 2 / P ^ #T = 0 :=
  sum_eq_zero fun T hT ↦ by rw [finDegree_eq_zero_of_mem hν (mem_filter.1 hT).2.2]; ring

/-- Removing `v` from the sets with at least two elements that contain it. -/
lemma sum_finDegree_erase_sq_div_eq (P : ℝ) :
    ∑ T with 2 ≤ #T ∧ v ∈ T, finDegree ν (T.erase v) ^ 2 / P ^ #T =
      ∑ T with 1 ≤ #T ∧ v ∉ T, finDegree ν T ^ 2 / P ^ (#T + 1) := by
  refine sum_nbij' (fun T ↦ T.erase v) (fun T ↦ insert v T) ?_ ?_ ?_ ?_ ?_
  · intro T hT
    simp only [mem_filter, mem_univ, true_and] at hT ⊢
    rw [card_erase_of_mem hT.2]
    exact ⟨by grind, notMem_erase v T⟩
  · intro T hT
    simp only [mem_filter, mem_univ, true_and] at hT ⊢
    rw [card_insert_of_notMem hT.2]
    exact ⟨by grind, mem_insert_self v T⟩
  · intro T hT
    exact insert_erase (mem_filter.1 hT).2.2
  · intro T hT
    exact erase_insert (mem_filter.1 hT).2.2
  · intro T hT
    rw [card_erase_of_mem (mem_filter.1 hT).2.2,
      Nat.sub_add_cancel (by grind [(mem_filter.1 hT).2.1])]

/-- The sum of `d_ν(T) ^ 2 / P ^ |T|` over the nonempty sets `T` is
`∑_u d_ν(u) ^ 2 / P + Λ_P(ν)`. -/
lemma sum_one_le_card_finDegree_sq_div (P : ℝ) :
    ∑ T with 1 ≤ #T, finDegree ν T ^ 2 / P ^ #T =
      (∑ u, finDegree ν {u} ^ 2) / P + finLambda P ν := by
  rw [show (univ.filter fun T : Finset V ↦ 1 ≤ #T) =
      (univ.filter fun T : Finset V ↦ #T = 1) ∪ univ.filter fun T : Finset V ↦ 2 ≤ #T by
    ext T
    simp only [mem_filter, mem_univ, true_and, mem_union]
    grind, sum_union (disjoint_filter.2 fun T _ h₁ h₂ ↦ by grind), finLambda, sum_div]
  congr 1
  rw [← powerset_univ, ← powersetCard_eq_filter, powersetCard_one, sum_map]
  simp

/-- `Λ_P(ν⁺) = (1 + 1 / P) Λ_P(ν) + P⁻² ∑_u d_ν(u) ^ 2`. -/
lemma finLambda_lift (hν : ∀ e, v ∈ e → ν e = 0) (hP : P ≠ 0) :
    finLambda P (lift v ν) =
      (1 + 1 / P) * finLambda P ν + (∑ u, finDegree ν {u} ^ 2) / P ^ 2 := by
  calc finLambda P (lift v ν)
      = ∑ T with 2 ≤ #T, finDegree ν (T.erase v) ^ 2 / P ^ #T := by
        simp only [finLambda, finDegree_lift hν]
    _ = ∑ T with 2 ≤ #T ∧ v ∉ T, finDegree ν T ^ 2 / P ^ #T +
          ∑ T with 1 ≤ #T ∧ v ∉ T, finDegree ν T ^ 2 / P ^ (#T + 1) := by
        rw [sum_filter_eq_add v, sum_finDegree_erase_sq_div_eq]
        congr 1
        exact sum_congr rfl fun T hT ↦ by rw [erase_eq_of_notMem (mem_filter.1 hT).2.2]
    _ = finLambda P ν + (1 / P) * ∑ T with 1 ≤ #T, finDegree ν T ^ 2 / P ^ #T := by
        rw [finLambda, sum_filter_eq_add v (p := fun T ↦ 2 ≤ #T),
          sum_filter_mem_finDegree_sq_div_eq_zero hν, add_zero,
          sum_filter_eq_add v (p := fun T ↦ 1 ≤ #T), sum_filter_mem_finDegree_sq_div_eq_zero hν,
          add_zero, mul_sum]
        congr 1
        refine sum_congr rfl ?_
        intro T _
        rw [pow_succ]
        field_simp
        ring
    _ = (1 + 1 / P) * finLambda P ν + (∑ u, finDegree ν {u} ^ 2) / P ^ 2 := by
        rw [sum_one_le_card_finDegree_sq_div]
        field_simp
        ring

end InducedRamsey
