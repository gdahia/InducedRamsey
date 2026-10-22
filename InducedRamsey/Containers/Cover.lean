/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import HypergraphContainers.CoverFromInterpolating
public import InducedRamsey.Hypergraph.Janson
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr

/-!
# Containers whose hypergraphs are not Janson

The cover container lemma, Theorem A of Campos and Samotij, *Towards an optimal hypergraph
container lemma*, Combinatorica 46 (2026), article 24, is cited by Aragão, Campos, Dahia, Filipe
and Marciano, *An exponential upper bound for induced Ramsey numbers*. It is
`Hypergraph.exists_containers_cover_two_le` of <https://github.com/gdahia/HypergraphContainers>,
derived there from Theorem E of Campos and Samotij.

`Hypergraph.exists_containers_not_isJanson` is Theorem 3.7 of the paper, deduced from Theorem A
in its Appendix B: the hypergraph induced by each nonempty container `X` is not
`(p, ζ p |X|)`-Janson. The paper does not exclude empty containers, but every hypergraph is
`(p, 0)`-Janson.
-/

@[expose] public section

open Finset
open scoped Hypergraph

namespace Hypergraph

variable {α : Type*} {H : Hypergraph α} {s : ℕ} {p ζ : ℝ}

/-- If `G` covers `K`, the mass of `K` is at most the sum of the degrees of the edges of `G`. -/
lemma mass_le_sum_weightedDegree_of_covers {K G : Hypergraph α} {ν : Set α → ℝ}
    (hV : V(K).Finite) (hG : E(G).Finite) (hcov : G.Covers K) (hν : 0 ≤ ν) :
    K.mass ν ≤ ∑ L ∈ hG.toFinset, K.weightedDegree ν L := by
  classical
  simp_rw [weightedDegree_eq_sum hV, mass_eq_sum hV, sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro e he
  obtain ⟨L, hL, hLe⟩ := hcov e ((finite_edgeSet hV).mem_toFinset.1 he)
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine le_mul_of_one_le_left (hν e) ?_
  exact_mod_cast card_pos.2 ⟨L, mem_filter.2 ⟨hG.mem_toFinset.2 hL, hLe⟩⟩

/-- The terms of `Λ_p` indexed by the edges of `G`, which lie in `V(K)` and have at least two
elements, add up to at most `Λ_p`. -/
lemma sum_weightedDegree_sq_div_le_lambda {K G : Hypergraph α} {ν : Set α → ℝ}
    (hV : V(K).Finite) (hG : E(G).Finite) (hGV : V(G) ⊆ V(K)) (hG2 : ∀ e ∈ E(G), 2 ≤ e.ncard)
    (hp : 0 < p) : ∑ L ∈ hG.toFinset, K.weightedDegree ν L ^ 2 / p ^ L.ncard ≤ K.lambda p ν := by
  rw [lambda_eq_sum hV]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun L _ _ ↦ div_nonneg (sq_nonneg _) (by positivity)
  intro L hL
  rw [Set.Finite.mem_toFinset] at hL ⊢
  exact ⟨hL.subset_vertexSet.trans hGV, hG2 L hL⟩

/-- A cover by edges with at least two vertices and of `p`-weight at most `R` shows that a
hypergraph is not `(p, R)`-Janson: by the Cauchy–Schwarz inequality,
`e(ν) ^ 2 ≤ (∑_{L ∈ G} d_ν(L)) ^ 2 ≤ w_p(G) Λ_p(ν)`. -/
lemma not_isJanson_of_covers {K G : Hypergraph α} (hV : V(K).Finite) (hGV : V(G) = V(K))
    (hG2 : ∀ e ∈ E(G), 2 ≤ e.ncard) (hcov : G.Covers K) (hp : 0 < p) {R : ℝ} (hR : 0 < R)
    (hw : G.weight p ≤ R) : ¬ K.IsJanson p R := by
  rw [not_isJanson_iff hR]
  intro ν hν
  have hG := finite_edgeSet (hGV ▸ hV : V(G).Finite)
  rw [weight, finsum_mem_eq_finite_toFinset_sum _ hG] at hw
  calc K.mass ν ^ 2 ≤ (∑ L ∈ hG.toFinset, K.weightedDegree ν L) ^ 2 := by
        gcongr
        · exact mass_nonneg hν
        · exact mass_le_sum_weightedDegree_of_covers hV hG hcov hν
    _ ≤ K.lambda p ν * R := by
      refine (sum_sq_le_sum_mul_sum_of_sq_le_mul _ (r := fun L ↦ K.weightedDegree ν L)
        (f := fun L ↦ K.weightedDegree ν L ^ 2 / p ^ L.ncard) (g := fun L ↦ p ^ L.ncard)
        (fun L _ ↦ div_nonneg (sq_nonneg _) (pow_pos hp _).le) (fun L _ ↦ (pow_pos hp _).le)
        fun L _ ↦ (div_mul_cancel₀ _ (pow_pos hp _).ne').ge).trans ?_
      exact mul_le_mul (sum_weightedDegree_sq_div_le_lambda hV hG hGV.le hG2 hp) hw
        (sum_nonneg fun _ _ ↦ by positivity) (lambda_nonneg hp)
    _ = R * K.lambda p ν := mul_comm _ _

/-- **Theorem 3.7.** Let `H` be an `s`-uniform hypergraph on a finite vertex set, `0 < ζ ≤ 1` and
`0 < p ≤ ζ / (8 s²)`. There are fingerprints `𝒮` and maps `g` and `f` such that
`g I ⊆ I ⊆ f (g I)` for every independent set `I`, every fingerprint has at most
`8 s² p |V(H)| / ζ` elements, and for every fingerprint `S` with a nonempty container the
hypergraph `H[f S]` is not `(p, ζ p |f S|)`-Janson. -/
theorem exists_containers_not_isJanson (hV : V(H).Finite) (hH : H.IsUniform s) (hζ₀ : 0 < ζ)
    (hζ : ζ ≤ 1) (hp₀ : 0 < p) (hp : p ≤ ζ / (8 * s ^ 2)) :
    ∃ (𝒮 : Set (Set α)) (g f : Set α → Set α),
      (∀ I, H.IsIndep I → g I ∈ 𝒮 ∧ g I ⊆ I ∧ I ⊆ f (g I)) ∧
      ∀ S ∈ 𝒮, S.ncard ≤ 8 * s ^ 2 * p * V(H).ncard / ζ ∧ f S ⊆ V(H) ∧
        ((f S).Nonempty → ¬ (H.induce (f S)).IsJanson p (ζ * p * (f S).ncard)) := by
  classical
  have hp' : p / ζ ≤ 1 / (8 * s ^ 2) := by
    rwa [div_le_iff₀ hζ₀, one_div_mul_eq_div]
  obtain ⟨F, hF⟩ := exists_containers_cover_two_le hV hH (by positivity) hp'
  set f := F.container
  refine ⟨F.fingerprints, F.fingerprint, f, fun I hI ↦ ⟨F.fingerprint_mem I hI, F.sandwich hI⟩,
    ?_⟩
  intro S hS
  obtain ⟨hcard, G, hGV, hG2, hcov, hw⟩ := hF S hS
  have hfV := F.container_subset_vertexSet S hS
  refine ⟨hcard.trans_eq (by ring), hfV, ?_⟩
  intro hne
  have hX : (f S).Finite := hV.subset hfV
  refine not_isJanson_of_covers hX hGV hG2 hcov hp₀
    (by have := (Set.ncard_pos hX).2 hne; positivity) ?_
  have hEG := finite_edgeSet (hGV ▸ hX : V(G).Finite)
  rw [weight, finsum_mem_eq_finite_toFinset_sum _ hEG] at hw ⊢
  calc ∑ e ∈ hEG.toFinset, p ^ e.ncard ≤ ∑ e ∈ hEG.toFinset, ζ ^ 2 * (p / ζ) ^ e.ncard := by
        apply sum_le_sum
        intro e he
        rw [div_pow, mul_div_assoc', le_div_iff₀ (pow_pos hζ₀ _), mul_comm (ζ ^ 2)]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hζ₀.le hζ (hG2 e (hEG.mem_toFinset.1 he))) (pow_nonneg hp₀.le _)
    _ = ζ ^ 2 * ∑ e ∈ hEG.toFinset, (p / ζ) ^ e.ncard := (mul_sum ..).symm
    _ ≤ ζ ^ 2 * (p / ζ * (f S).ncard) := by gcongr
    _ = ζ * p * (f S).ncard := by field_simp

end Hypergraph
