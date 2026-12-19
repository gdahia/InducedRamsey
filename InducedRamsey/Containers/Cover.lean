/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import InducedRamsey.Hypergraph.Janson
import HypergraphContainers.CoverFromInterpolating
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Containers whose hypergraphs are not Janson

Theorem 3.7 of Aragão, Campos, Dahia, Filipe and Marciano,
*An exponential upper bound for induced Ramsey numbers*, deduced as in its Appendix B from the cover
container lemma, Theorem A of Campos and Samotij, *Towards an optimal hypergraph container lemma*,
Combinatorica 46 (2026), article 24. That theorem is `Hypergraph.exists_containers_cover_two_le` of
<https://github.com/gdahia/HypergraphContainers>.

The paper does not exclude empty containers, but every hypergraph is `(p, 0)`-Janson.

## Main statements

* `Hypergraph.exists_containers_not_isJanson`: Theorem 3.7, containers for the independent sets of a
  uniform hypergraph such that no nonempty container induces a Janson hypergraph.
-/

public section

open Finset
open scoped Hypergraph

namespace Hypergraph

variable {α : Type*} {H K G : Hypergraph α} {ν : Set α → ℝ} {s : ℕ} {p ζ R : ℝ}

/-- If `G` covers `K`, the mass of `K` is at most the sum of the degrees of the edges of `G`. -/
private lemma mass_le_sum_weightedDegree_of_covers (hV : V(K).Finite) (hG : E(G).Finite)
    (hcov : G.Covers K) (hν : 0 ≤ ν) : K.mass ν ≤ ∑ L ∈ hG.toFinset, K.weightedDegree ν L := by
  classical
  simp_rw [weightedDegree_eq_sum hV, mass_eq_sum hV, sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro e he
  obtain ⟨L, hL, hLe⟩ := hcov e ((finite_edgeSet hV).mem_toFinset.1 he)
  have he₀ : 0 ≤ ν e := hν e
  have := single_le_sum (f := fun L ↦ if L ⊆ e then ν e else 0) (by grind)
    (hG.mem_toFinset.2 hL)
  simpa [hLe] using this

/-- The terms of `Λ_p` indexed by the edges of `G`, which lie in `V(K)` and have at least two
elements, add up to at most `Λ_p`. -/
private lemma sum_weightedDegree_sq_div_le_lambda (hV : V(K).Finite) (hG : E(G).Finite)
    (hGV : V(G) ⊆ V(K)) (hG2 : ∀ e ∈ E(G), 2 ≤ e.ncard) (hp : 0 < p) :
    ∑ L ∈ hG.toFinset, K.weightedDegree ν L ^ 2 / p ^ L.ncard ≤ K.lambda p ν := by
  rw [lambda_eq_sum hV]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun L _ _ ↦ by positivity
  intro L hL
  rw [Set.Finite.mem_toFinset] at hL ⊢
  exact ⟨hL.subset_vertexSet.trans hGV, hG2 L hL⟩

/-- A cover by edges with at least two vertices and of `p`-weight at most `R` shows that a
hypergraph is not `(p, R)`-Janson: by the Cauchy–Schwarz inequality,
`e(ν) ^ 2 ≤ (∑ L ∈ E(G), d_ν(L)) ^ 2 ≤ w_p(G) * Λ_p(ν)`. -/
private lemma not_isJanson_of_covers (hV : V(K).Finite) (hGV : V(G) = V(K))
    (hG2 : ∀ e ∈ E(G), 2 ≤ e.ncard) (hcov : G.Covers K) (hp : 0 < p) (hR : 0 < R)
    (hw : G.weight p ≤ R) : ¬ K.IsJanson p R := by
  rw [not_isJanson_iff hR]
  intro ν hν
  have hG := finite_edgeSet (hGV ▸ hV)
  rw [weight, finsum_mem_eq_finite_toFinset_sum _ hG] at hw
  have hcs := sum_sq_le_sum_mul_sum_of_sq_le_mul hG.toFinset (r := fun L ↦ K.weightedDegree ν L)
    (f := fun L ↦ p ^ L.ncard) (g := fun L ↦ K.weightedDegree ν L ^ 2 / p ^ L.ncard)
    (fun _ _ ↦ by positivity) (fun _ _ ↦ by positivity)
    fun L _ ↦ (mul_div_cancel₀ _ (pow_pos hp _).ne').ge
  have := mass_nonneg (H := K) hν
  grw [mass_le_sum_weightedDegree_of_covers hV hG hcov hν, hcs,
    sum_weightedDegree_sq_div_le_lambda hV hG hGV.le hG2 hp, hw]
  exact lambda_nonneg hp

/-- For `0 < ζ ≤ 1` and edges with at least two vertices, `w_p(G) ≤ ζ ^ 2 * w_{p / ζ}(G)`. -/
private lemma weight_le_sq_mul_weight_div (hG : E(G).Finite) (hG2 : ∀ e ∈ E(G), 2 ≤ e.ncard)
    (hζ₀ : 0 < ζ) (hζ : ζ ≤ 1) (hp : 0 ≤ p) : G.weight p ≤ ζ ^ 2 * G.weight (p / ζ) := by
  simp_rw [weight, finsum_mem_eq_finite_toFinset_sum _ hG, mul_sum]
  apply sum_le_sum
  intro e he
  rw [div_pow, mul_div_assoc', le_div_iff₀ (pow_pos hζ₀ _), mul_comm (ζ ^ 2)]
  grw [pow_le_pow_of_le_one hζ₀.le hζ (hG2 e (hG.mem_toFinset.1 he))]

/-- **Theorem 3.7.** Let `H` be an `s`-uniform hypergraph on a finite vertex set, `0 < ζ ≤ 1` and
`0 < p ≤ ζ / (8 * s ^ 2)`. There are fingerprints `𝒮` and maps `g` and `f` such that
`g I ⊆ I ⊆ f (g I)` for every independent set `I`, every fingerprint has at most
`8 * s ^ 2 * p * V(H).ncard / ζ` elements, and for every fingerprint `S` with a nonempty container
the hypergraph `H[f S]` is not `(p, ζ * p * (f S).ncard)`-Janson. -/
lemma exists_containers_not_isJanson (hV : V(H).Finite) (hH : H.IsUniform s) (hζ₀ : 0 < ζ)
    (hζ : ζ ≤ 1) (hp₀ : 0 < p) (hp : p ≤ ζ / (8 * s ^ 2)) :
    ∃ (𝒮 : Set (Set α)) (g f : Set α → Set α),
      (∀ I, H.IsIndep I → g I ∈ 𝒮 ∧ g I ⊆ I ∧ I ⊆ f (g I)) ∧
      ∀ S ∈ 𝒮, S.ncard ≤ 8 * s ^ 2 * p * V(H).ncard / ζ ∧ f S ⊆ V(H) ∧
        ((f S).Nonempty → ¬ (H.induce (f S)).IsJanson p (ζ * p * (f S).ncard)) := by
  have hp' : p / ζ ≤ 1 / (8 * s ^ 2) := by rwa [div_le_iff₀ hζ₀, one_div_mul_eq_div]
  obtain ⟨F, hF⟩ := exists_containers_cover_two_le hV hH (by positivity) hp'
  refine ⟨F.fingerprints, F.fingerprint, F.container,
    fun I hI ↦ ⟨F.fingerprint_mem I hI, F.sandwich hI⟩, ?_⟩
  intro S hS
  obtain ⟨hcard, G, hGV, hG2, hcov, hw⟩ := hF S hS
  have hfV := F.container_subset_vertexSet S hS
  refine ⟨hcard.trans_eq (by ring), hfV, ?_⟩
  intro hne
  have hX : (F.container S).Finite := hV.subset hfV
  have := (Set.ncard_pos hX).2 hne
  refine not_isJanson_of_covers hX hGV hG2 hcov hp₀ (by positivity) ?_
  grw [weight_le_sq_mul_weight_div (finite_edgeSet (hGV ▸ hX)) hG2 hζ₀ hζ hp₀.le, hw]
  exact le_of_eq (by field_simp)

end Hypergraph
