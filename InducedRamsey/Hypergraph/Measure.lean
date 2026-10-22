/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import InducedRamsey.Hypergraph.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.Order.Group.Indicator
public import Mathlib.Tactic.Linarith

/-!
# Measures on the edges of a hypergraph

A measure on a hypergraph `H` is a function `ν : Set α → ℝ` with nonnegative values; only its
values on the edges of `H` matter. Following Definition 2.2 of Aragão, Campos, Dahia, Filipe and
Marciano, *An exponential upper bound for induced Ramsey numbers*, we define

* `H.mass ν`, the total mass `e(ν)` of the edges of `H`;
* `H.weightedDegree ν L`, the degree `d_ν(L)` of `L`, the mass of the edges containing `L`;
* `H.lambda p ν`, the sum `Λ_p(ν)` of `d_ν(L) ^ 2 / p ^ |L|` over the sets `L ⊆ V(H)` with at least
  two elements.

On a finite vertex set these are finite sums: `mass_eq_sum`, `weightedDegree_eq_sum`,
`lambda_eq_sum` and `lambda_eq_sum_sum` write them over `Finset`s, and the lemmas with
`of_support` write them over a `Finset` containing the support of the measure. Mass and degrees
are linear in the measure, `Λ_p` is convex, and extending a measure by zero to a larger hypergraph
changes none of them (`mass_indicator`, `weightedDegree_indicator`, `lambda_indicator`).
-/

@[expose] public section

open Finset
open scoped Hypergraph

namespace Hypergraph

variable {α ι : Type*} {H H' : Hypergraph α} {ν ν' μ : Set α → ℝ} {p p' τ : ℝ} {L : Set α}
  {s : ℕ}

/-- The total mass `e(ν)` of the edges of `H`. -/
noncomputable def mass (H : Hypergraph α) (ν : Set α → ℝ) : ℝ := ∑ᶠ e ∈ E(H), ν e

/-- The degree `d_ν(L)` of `L`: the mass of the edges of `H` that contain `L`. -/
noncomputable def weightedDegree (H : Hypergraph α) (ν : Set α → ℝ) (L : Set α) : ℝ :=
  ∑ᶠ e ∈ {e ∈ E(H) | L ⊆ e}, ν e

/-- The sum `Λ_p(ν)` of `d_ν(L) ^ 2 / p ^ |L|` over the sets `L ⊆ V(H)` with `|L| ≥ 2`. -/
noncomputable def lambda (H : Hypergraph α) (p : ℝ) (ν : Set α → ℝ) : ℝ :=
  ∑ᶠ L ∈ {L | L ⊆ V(H) ∧ 2 ≤ L.ncard}, H.weightedDegree ν L ^ 2 / p ^ L.ncard

lemma mass_nonneg (hν : 0 ≤ ν) : 0 ≤ H.mass ν := finsum_nonneg fun e ↦ finsum_nonneg fun _ ↦ hν e

lemma weightedDegree_nonneg (hν : 0 ≤ ν) (L : Set α) : 0 ≤ H.weightedDegree ν L :=
  finsum_nonneg fun e ↦ finsum_nonneg fun _ ↦ hν e

lemma lambda_nonneg (hp : 0 < p) : 0 ≤ H.lambda p ν :=
  finsum_nonneg fun _ ↦ finsum_nonneg fun _ ↦ div_nonneg (sq_nonneg _) (pow_nonneg hp.le _)

lemma mass_eq_weightedDegree_empty : H.mass ν = H.weightedDegree ν ∅ := by
  simp [mass, weightedDegree]

/-! ### Finite sums -/

private lemma finsum_mem_le_finsum_mem {β : Type*} {t : Set β} (ht : t.Finite)
    {f g : β → ℝ} (h : ∀ x ∈ t, f x ≤ g x) : ∑ᶠ x ∈ t, f x ≤ ∑ᶠ x ∈ t, g x := by
  rw [finsum_mem_eq_finite_toFinset_sum _ ht, finsum_mem_eq_finite_toFinset_sum _ ht]
  exact sum_le_sum fun x hx ↦ h x (ht.mem_toFinset.1 hx)

/-- On a finite vertex set, finitely many edges contain a given set. -/
lemma finite_setOf_subset_mem_edgeSet (hV : V(H).Finite) (L : Set α) :
    {e ∈ E(H) | L ⊆ e}.Finite :=
  (finite_edgeSet hV).subset fun _ he ↦ he.1

/-- On a finite vertex set, the sum defining `Λ_p` is finite. -/
lemma finite_setOf_two_le_ncard (hV : V(H).Finite) :
    {L | L ⊆ V(H) ∧ 2 ≤ L.ncard}.Finite :=
  hV.finite_subsets.subset fun _ hL ↦ hL.1

lemma mass_eq_sum (hV : V(H).Finite) : H.mass ν = ∑ e ∈ (finite_edgeSet hV).toFinset, ν e :=
  finsum_mem_eq_finite_toFinset_sum _ _

lemma weightedDegree_eq_sum (hV : V(H).Finite) (ν : Set α → ℝ) (L : Set α)
    [DecidablePred (L ⊆ ·)] :
    H.weightedDegree ν L = ∑ e ∈ (finite_edgeSet hV).toFinset with L ⊆ e, ν e := by
  rw [weightedDegree, finsum_mem_eq_finite_toFinset_sum _ (finite_setOf_subset_mem_edgeSet hV L)]
  congr 1
  ext
  simp

lemma lambda_eq_sum (hV : V(H).Finite) :
    H.lambda p ν = ∑ L ∈ (finite_setOf_two_le_ncard hV).toFinset,
      H.weightedDegree ν L ^ 2 / p ^ L.ncard :=
  finsum_mem_eq_finite_toFinset_sum _ _

/-- `Λ_p(ν)` as a sum over pairs of edges: the pair `(e, f)` contributes `ν e ν f` times the sum
of `p ^ (-|L|)` over the sets `L ⊆ e ∩ f` with at least two elements. -/
lemma lambda_eq_sum_sum (hV : V(H).Finite) [∀ L : Set α, DecidablePred (L ⊆ ·)] :
    H.lambda p ν = ∑ e ∈ (finite_edgeSet hV).toFinset, ∑ f ∈ (finite_edgeSet hV).toFinset,
      ν e * ν f * ∑ L ∈ (finite_setOf_two_le_ncard hV).toFinset with L ⊆ e ∩ f,
        (p ^ L.ncard)⁻¹ := by
  simp_rw [lambda_eq_sum hV, weightedDegree_eq_sum hV, sum_filter, sq, sum_mul_sum, div_eq_mul_inv,
    sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro e _
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro f _
  refine sum_congr rfl ?_
  intro L _
  by_cases he : L ⊆ e <;> by_cases hf : L ⊆ f <;> simp [he, hf]

/-- If the support of `ν` meets the edges of `H` exactly in `𝒟`, then `e(ν)` is a sum over `𝒟`. -/
lemma mass_eq_sum_of_support (𝒟 : Finset (Set α)) (h𝒟 : ∀ e, ν e ≠ 0 → (e ∈ E(H) ↔ e ∈ 𝒟)) :
    H.mass ν = ∑ e ∈ 𝒟, ν e := by
  rw [mass, ← finsum_mem_coe_finset]
  exact finsum_mem_inter_support_eq' _ _ _ h𝒟

open scoped Classical in
lemma weightedDegree_eq_sum_of_support (𝒟 : Finset (Set α))
    (h𝒟 : ∀ e, ν e ≠ 0 → (e ∈ E(H) ↔ e ∈ 𝒟)) (L : Set α) :
    H.weightedDegree ν L = ∑ e ∈ 𝒟 with L ⊆ e, ν e := by
  rw [weightedDegree, ← finsum_mem_coe_finset]
  refine finsum_mem_inter_support_eq' _ _ _ ?_
  intro e he
  simp [h𝒟 e he]

open scoped Classical in
lemma lambda_eq_sum_of_support (𝒟 : Finset (Set α)) {U : Set α} (hU : U.Finite)
    (hVU : V(H) ⊆ U) (h𝒟 : ∀ e, ν e ≠ 0 → (e ∈ E(H) ↔ e ∈ 𝒟)) (p : ℝ) :
    H.lambda p ν = ∑ L ∈ hU.finite_subsets.toFinset with 2 ≤ L.ncard,
      (∑ e ∈ 𝒟 with L ⊆ e, ν e) ^ 2 / p ^ L.ncard := by
  rw [lambda, ← finsum_mem_coe_finset]
  refine (finsum_mem_congr rfl fun L _ ↦ by rw [weightedDegree_eq_sum_of_support 𝒟 h𝒟]).trans
    (finsum_mem_inter_support_eq' _ _ _ ?_)
  intro L hL
  have hLV : L ⊆ V(H) := by
    by_contra hLV
    refine hL (div_eq_zero_iff.2 (.inl ((pow_eq_zero_iff two_ne_zero).2 (sum_eq_zero ?_))))
    intro e he
    by_contra he₀
    exact hLV ((mem_filter.1 he).2.trans ((h𝒟 e he₀).2 (mem_filter.1 he).1).subset_vertexSet)
  simp [hLV, hLV.trans hVU]

/-! ### Linearity and monotonicity -/

lemma mass_const_mul (c : ℝ) : H.mass (fun e ↦ c * ν e) = c * H.mass ν :=
  (mul_finsum_mem _ _).symm

lemma weightedDegree_const_mul (c : ℝ) (L : Set α) :
    H.weightedDegree (fun e ↦ c * ν e) L = c * H.weightedDegree ν L :=
  (mul_finsum_mem _ _).symm

lemma lambda_const_mul (c : ℝ) : H.lambda p (fun e ↦ c * ν e) = c ^ 2 * H.lambda p ν := by
  rw [lambda, lambda, mul_finsum_mem]
  simp [weightedDegree_const_mul, mul_pow, mul_div_assoc]

lemma weightedDegree_mul_add_mul (hV : V(H).Finite) (a b : ℝ) (L : Set α) :
    H.weightedDegree (fun e ↦ a * μ e + b * ν e) L =
      a * H.weightedDegree μ L + b * H.weightedDegree ν L := by
  simp only [weightedDegree, finsum_mem_eq_finite_toFinset_sum _
    (finite_setOf_subset_mem_edgeSet hV L), sum_add_distrib, mul_sum]

lemma mass_mul_add_mul (hV : V(H).Finite) (a b : ℝ) :
    H.mass (fun e ↦ a * μ e + b * ν e) = a * H.mass μ + b * H.mass ν := by
  simp only [mass_eq_weightedDegree_empty, weightedDegree_mul_add_mul hV]

lemma mass_sum (hV : V(H).Finite) (𝒱 : Finset ι) (f : ι → Set α → ℝ) :
    H.mass (fun e ↦ ∑ i ∈ 𝒱, f i e) = ∑ i ∈ 𝒱, H.mass (f i) := by
  simp only [mass_eq_sum hV]
  exact sum_comm

lemma weightedDegree_sum (hV : V(H).Finite) (𝒱 : Finset ι) (f : ι → Set α → ℝ) (L : Set α) :
    H.weightedDegree (fun e ↦ ∑ i ∈ 𝒱, f i e) L = ∑ i ∈ 𝒱, H.weightedDegree (f i) L := by
  simp only [weightedDegree,
    finsum_mem_eq_finite_toFinset_sum _ (finite_setOf_subset_mem_edgeSet hV L)]
  exact sum_comm

/-- A set that is not contained in `V(H)` lies in no edge of `H`. -/
lemma weightedDegree_eq_zero_of_not_subset (hL : ¬ L ⊆ V(H)) : H.weightedDegree ν L = 0 := by
  rw [weightedDegree, Set.sep_eq_empty_iff_mem_false.2 fun e he hLe ↦
    hL (hLe.trans (subset_vertexSet_of_mem_edgeSet he)), finsum_mem_empty]

lemma weightedDegree_mono (hV : V(H).Finite) (h : ν' ≤ ν) (L : Set α) :
    H.weightedDegree ν' L ≤ H.weightedDegree ν L :=
  finsum_mem_le_finsum_mem (finite_setOf_subset_mem_edgeSet hV L) fun e _ ↦ h e

lemma weightedDegree_le_mass (hV : V(H).Finite) (hν : 0 ≤ ν) (L : Set α) :
    H.weightedDegree ν L ≤ H.mass ν := by
  rw [weightedDegree, mass,
    finsum_mem_eq_finite_toFinset_sum _ (finite_setOf_subset_mem_edgeSet hV L),
    finsum_mem_eq_finite_toFinset_sum _ (finite_edgeSet hV)]
  exact sum_le_sum_of_subset_of_nonneg
    (Set.Finite.toFinset_subset_toFinset.2 (Set.sep_subset _ _)) fun e _ _ ↦ hν e

/-- `Λ_p` is monotone in the measure. -/
lemma lambda_mono (hV : V(H).Finite) (hp : 0 < p) (hν' : 0 ≤ ν') (h : ν' ≤ ν) :
    H.lambda p ν' ≤ H.lambda p ν := by
  apply finsum_mem_le_finsum_mem (finite_setOf_two_le_ncard hV)
  intro L _
  have := weightedDegree_nonneg (H := H) hν' L
  have := pow_pos hp L.ncard
  gcongr
  exact weightedDegree_mono hV h L

/-- `Λ_p` is antitone in `p`. -/
lemma lambda_anti (hV : V(H).Finite) (hp : 0 < p) (hpp' : p ≤ p') :
    H.lambda p' ν ≤ H.lambda p ν := by
  apply finsum_mem_le_finsum_mem (finite_setOf_two_le_ncard hV)
  intro L _
  have := pow_pos hp L.ncard
  gcongr

/-- `Λ_p` is convex. -/
lemma lambda_convex_le (hV : V(H).Finite) (hp : 0 < p) (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1) :
    H.lambda p (fun e ↦ (1 - τ) * μ e + τ * ν e) ≤
      (1 - τ) * H.lambda p μ + τ * H.lambda p ν := by
  rw [lambda_eq_sum hV, lambda_eq_sum hV, lambda_eq_sum hV, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro L _
  rw [weightedDegree_mul_add_mul hV, mul_div_assoc', mul_div_assoc', ← add_div,
    div_le_div_iff_of_pos_right (pow_pos hp _)]
  nlinarith [mul_nonneg hτ₀ (sub_nonneg.2 hτ₁),
    sq_nonneg (H.weightedDegree μ L - H.weightedDegree ν L)]

/-- A measure of mass zero has `Λ_p = 0`. -/
lemma lambda_eq_zero_of_mass_eq_zero (hV : V(H).Finite) (hν : 0 ≤ ν) (h : H.mass ν = 0) :
    H.lambda p ν = 0 := by
  refine finsum_mem_eq_zero_of_forall_eq_zero ?_
  intro L _
  rw [le_antisymm ((weightedDegree_le_mass hV hν L).trans h.le) (weightedDegree_nonneg hν L)]
  simp

/-- The degrees of the vertices of an `s`-uniform hypergraph sum to `s e(μ)`. -/
lemma sum_weightedDegree_singleton (hV : V(H).Finite) (hH : H.IsUniform s) :
    ∑ᶠ v ∈ V(H), H.weightedDegree μ {v} = s * H.mass μ := by
  classical
  simp_rw [finsum_mem_eq_finite_toFinset_sum _ hV, weightedDegree_eq_sum hV, mass_eq_sum hV,
    mul_sum, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro e he
  rw [Set.Finite.mem_toFinset] at he
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← hH e he,
    Set.ncard_eq_toFinset_card e (hV.subset he.subset_vertexSet)]
  congr 3
  ext v
  simpa using fun hv ↦ he.subset_vertexSet hv

/-! ### Extending a measure by zero -/

lemma mass_indicator (hE : E(H') ⊆ E(H)) : H.mass (E(H').indicator ν) = H'.mass ν := by
  rw [mass, mass, finsum_mem_def, finsum_mem_def, Set.indicator_indicator,
    Set.inter_eq_right.2 hE]

lemma weightedDegree_indicator (hE : E(H') ⊆ E(H)) (L : Set α) :
    H.weightedDegree (E(H').indicator ν) L = H'.weightedDegree ν L := by
  have : {e ∈ E(H) | L ⊆ e} ∩ E(H') = {e ∈ E(H') | L ⊆ e} :=
    Set.ext fun e ↦ ⟨fun ⟨⟨_, hLe⟩, he⟩ ↦ ⟨he, hLe⟩, fun ⟨he, hLe⟩ ↦ ⟨⟨hE he, hLe⟩, he⟩⟩
  rw [weightedDegree, weightedDegree, finsum_mem_def, finsum_mem_def, Set.indicator_indicator,
    this]

/-- Extending a measure on `H'` by zero to a hypergraph `H` with more vertices and edges does
not change `Λ_p`. -/
lemma lambda_indicator (hVV : V(H') ⊆ V(H)) (hE : E(H') ⊆ E(H)) :
    H.lambda p (E(H').indicator ν) = H'.lambda p ν := by
  rw [lambda, lambda, finsum_mem_def, finsum_mem_def]
  congr 1 with L
  by_cases hL : L ⊆ V(H')
  · simp [Set.indicator, weightedDegree_indicator hE, hL, hL.trans hVV]
  · simp [Set.indicator, weightedDegree_indicator hE, weightedDegree_eq_zero_of_not_subset hL]

end Hypergraph
