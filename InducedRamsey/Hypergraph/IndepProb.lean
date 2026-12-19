/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import InducedRamsey.Hypergraph.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Finite.Powerset
import HypergraphContainers.Hypergraph.Image
import HypergraphContainers.Probability.Distributions.SetBernoulli
import HypergraphContainers.Probability.Distributions.SetBernoulli.Harris

/-!
# The probability that a random set contains `L` and is independent

Let `H` be a hypergraph with finitely many vertices and let `V_q` be the random subset of `V(H)`
that contains each vertex independently with probability `q`. The probability
`ℙ(L ⊆ V_q ∈ ℐ(H))` appears in Section 4 and Appendix A of Aragão, Campos, Dahia, Filipe and
Marciano, *An exponential upper bound for induced Ramsey numbers*. It is defined as a finite sum, so
that it makes sense for hypergraphs on any type. Its properties come from those of the random set
`setBer(V(H), q)` of Mathlib, applied to the hypergraph `H.comap (↑)` on the finite type `V(H)`.

## Main definitions

* `Hypergraph.indepProb H q L`: the probability `ℙ(L ⊆ V_q ∈ ℐ(H))`.

## Main statements

* `Hypergraph.indepProb_eq_pow_mul`: the identity
  `ℙ(L ⊆ V_q ∈ ℐ(H)) = q ^ #L * ℙ(V_q ∈ ℐ(∂_L H))`.
* `Hypergraph.indepProb_le_pow_mul`: Harris' inequality
  `ℙ(L ⊆ V_q ∈ ℐ(H)) ≤ q ^ #L * ℙ(V_q ∈ ℐ(H))`.
-/

public section

open MeasureTheory ProbabilityTheory unitInterval
open scoped Hypergraph

namespace ProbabilityTheory

variable {ι : Type*} [Countable ι] {u L : Set ι} {v : ι} {𝓐 : Set (Set ι)}

/-- If `𝓐` does not depend on whether `v` is selected, then `v` may be removed from the ground
set. -/
private lemma setBernoulli_real_sdiff_singleton (hu : u.Finite) (hv : v ∈ u) (p : I)
    (h𝓐 : ∀ J, J ∪ {v} ∈ 𝓐 ↔ J \ {v} ∈ 𝓐) :
    setBer(u \ {v}, p).real 𝓐 = setBer(u, p).real 𝓐 := by
  have hmem := setBernoulli_real_sep_subset_eq_pow_mul hu (Set.singleton_subset_iff.2 hv) p 𝓐
  have hnotMem : setBer(u, p).real (𝓐 \ {J | {v} ⊆ J}) =
      (1 - p) * setBer(u \ {v}, p).real 𝓐 := by
    rw [setBernoulli_real_congr (𝓑 := {J ∈ 𝓐 | J ⊆ u \ {v}}) (by grind),
      setBernoulli_real_eq_pow_mul (w := u \ {v}) hu Set.sdiff_subset (by grind),
      Set.sdiff_sdiff_cancel_left (Set.singleton_subset_iff.2 hv), Set.ncard_singleton, pow_one,
      setBernoulli_real_congr (𝓑 := 𝓐) (by grind)]
  rw [setBernoulli_real_congr (u := u \ {v}) (𝓑 := 𝓐) fun J hJ ↦ by
    rw [Set.mem_ofPred_eq, h𝓐, (by grind : J \ {v} = J)], Set.ncard_singleton, pow_one] at hmem
  have hsplit : setBer(u, p).real {J ∈ 𝓐 | {v} ⊆ J} + setBer(u, p).real (𝓐 \ {J | {v} ⊆ J}) =
      setBer(u, p).real 𝓐 := setBernoulli_real_inter_add_sdiff hu p 𝓐 {J | ({v} : Set ι) ⊆ J}
  rw [hmem, hnotMem] at hsplit
  linarith

/-- If membership in `𝓐` depends only on `J \ L`, then `L` may be removed from the ground set. -/
private lemma setBernoulli_real_sdiff (hu : u.Finite) (hL : L ⊆ u) (p : I)
    (h𝓐 : ∀ J, J ∈ 𝓐 ↔ J \ L ∈ 𝓐) :
    setBer(u \ L, p).real 𝓐 = setBer(u, p).real 𝓐 := by
  have hfin := hu.subset hL
  induction L, hfin using Set.Finite.induction_on with
  | empty => simp
  | @insert v K hv _ ih =>
    obtain ⟨hvu, hKu⟩ := Set.insert_subset_iff.1 hL
    rw [← ih hKu fun J ↦ by rw [h𝓐, h𝓐 (J \ K), (by grind : (J \ K) \ insert v K = J \ insert v K)],
      ← Set.union_singleton, ← Set.sdiff_sdiff]
    refine setBernoulli_real_sdiff_singleton hu.sdiff ⟨hvu, hv⟩ p ?_
    intro J
    rw [h𝓐, h𝓐 (J \ {v}), Set.union_sdiff_distrib, Set.sdiff_sdiff, Set.singleton_union,
      Set.insert_idem, Set.sdiff_eq_empty.2 (by simp : {v} ⊆ insert v K), Set.union_empty]

end ProbabilityTheory

namespace Hypergraph

variable {α : Type*} {H : Hypergraph α} {q : ℝ} {L T : Set α}

/-- The probability `ℙ(L ⊆ V_q ∈ ℐ(H))` that the random subset `V_q` of `V(H)`, which contains each
vertex of `H` independently with probability `q`, contains `L` and is independent in `H`.

The quotient `H.indepProb q L / H.indepProb q ∅` is the conditional probability
`ℙ(L ⊆ V_q | V_q ∈ ℐ(H))`. -/
noncomputable def indepProb (H : Hypergraph α) (q : ℝ) (L : Set α) : ℝ :=
  ∑ᶠ J ∈ {J | H.IsIndep J ∧ L ⊆ J}, q ^ J.ncard * (1 - q) ^ (V(H) \ J).ncard

open scoped Classical in
/-- The probability `ℙ(L ⊆ V_q ∈ ℐ(H))` as a sum over the independent subsets of `V(H) = U`. -/
lemma indepProb_eq_sum {U : Set α} (hU : U.Finite) (hV : V(H) = U) (q : ℝ) (L : Set α) :
    H.indepProb q L = ∑ J ∈ hU.finite_subsets.toFinset with H.IsIndep J,
      if L ⊆ J then q ^ J.ncard * (1 - q) ^ (U \ J).ncard else 0 := by
  subst hV
  rw [indepProb, finsum_mem_eq_finite_toFinset_sum _ (hU.finite_subsets.subset
    (t := {J | H.IsIndep J ∧ L ⊆ J}) fun J ⟨hJ, _⟩ ↦ hJ.subset_vertexSet), ← Finset.sum_filter,
    Finset.filter_filter]
  congr 1
  ext J
  simp only [Set.Finite.mem_toFinset, Finset.mem_filter, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ ⟨h.1.subset_vertexSet, h⟩, And.right⟩

/-! ### The random set on the vertices -/

/-- The probability `ℙ(L ⊆ V_q ∈ ℐ(H))` as a probability under `setBer(V(H), q)`, on a countable
type. -/
private lemma indepProb_eq_setBernoulli_real [Countable α] (hV : V(H).Finite) (q : I)
    (L : Set α) : H.indepProb q L = setBer(V(H), q).real {J ∈ H.indepSets | L ⊆ J} :=
  (setBernoulli_real_eq_finsum_pow_of_subset (𝓐 := {J ∈ H.indepSets | L ⊆ J}) hV
    (fun _ ⟨hJ, _⟩ ↦ IsIndep.subset_vertexSet hJ) q).symm

/-- The probability `ℙ(L ⊆ V_q ∈ ℐ(H))` does not change when `H` is seen as a hypergraph on the type
`V(H)`. -/
private lemma indepProb_comap_val (H : Hypergraph α) (q : ℝ) (L : Set V(H)) :
    (H.comap ((↑) : V(H) → α)).indepProb q L = H.indepProb q ((↑) '' L) := by
  have h := finsum_mem_isIndep_image (G := H.comap ((↑) : V(H) → α)) Subtype.val_injective L
    fun a b ↦ q ^ a * (1 - q) ^ b
  rw [image_comap_val] at h
  exact h.symm

/-! ### Non-strict links -/

/-- The non-strict link of a non-strict link is a non-strict link. -/
private lemma weakLink_weakLink (H : Hypergraph α) (T L : Set α) :
    (H.weakLink T).weakLink L = H.weakLink (T ∪ L) :=
  Hypergraph.ext rfl (by simp only [weakLink_edgeSet, Set.image_image, sdiff_sdiff_left])

/-- A set `J` is independent in `∂_L H` if and only if `J ∪ L` is independent in `H`. -/
lemma isIndep_weakLink_iff (hL : L ⊆ V(H)) {J : Set α} :
    (H.weakLink L).IsIndep J ↔ H.IsIndep (J ∪ L) := by
  simp only [IsIndep, weakLink_vertexSet, weakLink_edgeSet, Set.forall_mem_image,
    Set.sdiff_subset_iff, Set.union_subset_iff, Set.union_comm L J, hL, and_true]

private lemma weakLink_comap_val (H : Hypergraph α) (L : Set V(H)) :
    (H.comap ((↑) : V(H) → α)).weakLink L =
      (H.weakLink ((↑) '' L)).comap ((↑) : V(H) → α) := by
  refine Hypergraph.ext rfl ?_
  ext e
  simp only [weakLink_edgeSet, comap_edgeSet, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨_, hf, (Set.image_sdiff Subtype.val_injective f L).symm⟩
  · rintro ⟨f, hf, hfe⟩
    obtain ⟨f, rfl⟩ := Set.subset_range_iff_exists_image_eq.1
      (hf.subset_vertexSet.trans Subtype.range_val.superset)
    rw [← Set.image_sdiff Subtype.val_injective] at hfe
    exact ⟨f, hf, Subtype.val_injective.image_injective hfe⟩

/-! ### The properties of the probability -/

private lemma indepProb_eq_pow_mul_of_countable [Countable α] (hV : V(H).Finite) (hL : L ⊆ V(H))
    (q : I) : H.indepProb q L = q ^ L.ncard * (H.weakLink L).indepProb q ∅ := by
  rw [indepProb_eq_setBernoulli_real hV, setBernoulli_real_sep_subset_eq_pow_mul hV hL,
    indepProb_eq_setBernoulli_real (H := H.weakLink L) hV]
  simp only [Set.empty_subset, and_true, mem_indepSets, ← isIndep_weakLink_iff hL]
  congr 1
  refine setBernoulli_real_sdiff hV hL q ?_
  intro J
  simp only [Set.mem_ofPred_eq, isIndep_weakLink_iff hL, Set.sdiff_union_self]

/-- **Conditioning on `L ⊆ V_q`.** For `L ⊆ V(H)`, the identity
`ℙ(L ⊆ V_q ∈ ℐ(H)) = q ^ #L * ℙ(V_q ∈ ℐ(∂_L H))` holds. -/
lemma indepProb_eq_pow_mul (hV : V(H).Finite) (hL : L ⊆ V(H)) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    H.indepProb q L = q ^ L.ncard * (H.weakLink L).indepProb q ∅ := by
  have := hV.to_subtype
  obtain ⟨L, rfl⟩ := Set.subset_range_iff_exists_image_eq.1 (hL.trans Subtype.range_val.superset)
  have h := indepProb_eq_pow_mul_of_countable (H := H.comap ((↑) : V(H) → α)) (L := L)
    (Set.toFinite _) (fun ⟨_, hv⟩ _ ↦ hv) ⟨q, hq₀, hq₁⟩
  rw [weakLink_comap_val, indepProb_comap_val] at h
  have hempty := indepProb_comap_val (H.weakLink ((↑) '' L)) q ∅
  rw [Set.image_empty] at hempty
  rw [h, Set.ncard_image_of_injective _ Subtype.val_injective, ← hempty]
  rfl

private lemma indepProb_le_pow_mul_of_countable [Countable α] (hV : V(H).Finite) (hL : L ⊆ V(H))
    (q : I) : H.indepProb q L ≤ q ^ L.ncard * H.indepProb q ∅ := by
  have hpow : setBer(V(H), q).real {J | L ⊆ J} = q ^ L.ncard := by
    simpa using setBernoulli_real_sep_subset_eq_pow_mul hV hL q Set.univ
  have h := setBernoulli_real_inter_le_mul hV (𝓐 := {J | L ⊆ J}) (fun _ _ h hL ↦ hL.trans h)
    H.isLowerSet_indepSets q
  rw [Set.inter_comm, hpow] at h
  simp only [indepProb_eq_setBernoulli_real hV, Set.empty_subset, and_true]
  exact h

/-- **Harris' inequality**: `ℙ(L ⊆ V_q ∈ ℐ(H)) ≤ q ^ #L * ℙ(V_q ∈ ℐ(H))`, that is,
`ℙ(L ⊆ V_q | V_q ∈ ℐ(H)) ≤ q ^ #L`. -/
lemma indepProb_le_pow_mul (hV : V(H).Finite) (hL : L ⊆ V(H)) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    H.indepProb q L ≤ q ^ L.ncard * H.indepProb q ∅ := by
  have := hV.to_subtype
  obtain ⟨L, rfl⟩ := Set.subset_range_iff_exists_image_eq.1 (hL.trans Subtype.range_val.superset)
  have h := indepProb_le_pow_mul_of_countable (H := H.comap ((↑) : V(H) → α)) (L := L)
    (Set.toFinite _) (fun ⟨_, hv⟩ _ ↦ hv) ⟨q, hq₀, hq₁⟩
  simpa [indepProb_comap_val, Set.ncard_image_of_injective _ Subtype.val_injective] using h

lemma indepProb_nonneg (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (H : Hypergraph α) (L : Set α) :
    0 ≤ H.indepProb q L :=
  finsum_nonneg fun _ ↦ finsum_nonneg fun _ ↦
    mul_nonneg (pow_nonneg hq₀ _) (pow_nonneg (sub_nonneg.2 hq₁) _)

lemma indepProb_empty_le_one (hV : V(H).Finite) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    H.indepProb q ∅ ≤ 1 := by
  have := hV.to_subtype
  have h := indepProb_eq_setBernoulli_real (H := H.comap ((↑) : V(H) → α)) (Set.toFinite _)
    ⟨q, hq₀, hq₁⟩ ∅
  rw [indepProb_comap_val, Set.image_empty] at h
  exact h.trans_le measureReal_le_one

/-- The term of `J = T` bounds `ℙ(L ⊆ V_q ∈ ℐ(H))` from below when `L ⊆ T` and `T` is
independent. -/
lemma pow_mul_pow_le_indepProb (hV : V(H).Finite) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hT : H.IsIndep T)
    (hLT : L ⊆ T) : q ^ T.ncard * (1 - q) ^ (V(H) \ T).ncard ≤ H.indepProb q L := by
  have hS : {J | H.IsIndep J ∧ L ⊆ J}.Finite :=
    hV.finite_subsets.subset fun J ⟨hJ, _⟩ ↦ hJ.subset_vertexSet
  rw [indepProb, finsum_mem_eq_finite_toFinset_sum _ hS]
  exact Finset.single_le_sum (f := fun J ↦ q ^ J.ncard * (1 - q) ^ (V(H) \ J).ncard)
    (fun J _ ↦ mul_nonneg (pow_nonneg hq₀ _) (pow_nonneg (sub_nonneg.2 hq₁) _))
    (hS.mem_toFinset.2 ⟨hT, hLT⟩)

/-- The equality `ℙ(L ⊆ V_q ∈ ℐ(H)) = 0` holds if `L` contains an edge of `H`. -/
lemma indepProb_eq_zero {f : Set α} (hf : f ∈ E(H)) (hfL : f ⊆ L) : H.indepProb q L = 0 :=
  finsum_mem_eq_zero_of_forall_eq_zero fun _ ⟨hJ, hLJ⟩ ↦
    absurd (hfL.trans hLJ) (hJ.not_subset hf)

/-- If `T` is independent in `H` and `q < 1`, then `V_q` is independent in `∂_T H` with positive
probability. -/
lemma indepProb_weakLink_empty_pos (hV : V(H).Finite) (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (hT : H.IsIndep T) : 0 < (H.weakLink T).indepProb q ∅ := by
  grw [← pow_mul_pow_le_indepProb (H := H.weakLink T) hV hq₀ hq₁.le
    ((isIndep_weakLink_iff hT.subset_vertexSet).2 (by simpa)) subset_rfl]
  simpa using pow_pos (sub_pos.2 hq₁) _

/-- Conditioned on `V_q ∈ ℐ(∂_T H)`, the sets `L ⊆ T` behave as in `V_q`:
`ℙ(L ⊆ V_q ∈ ℐ(∂_T H)) = q ^ #L * ℙ(V_q ∈ ℐ(∂_T H))`. -/
lemma indepProb_weakLink_of_subset (hV : V(H).Finite) (hLT : L ⊆ T) (hTV : T ⊆ V(H)) (hq₀ : 0 ≤ q)
    (hq₁ : q ≤ 1) : (H.weakLink T).indepProb q L = q ^ L.ncard * (H.weakLink T).indepProb q ∅ := by
  rw [indepProb_eq_pow_mul (H := H.weakLink T) hV (hLT.trans hTV) hq₀ hq₁, weakLink_weakLink,
    Set.union_eq_left.2 hLT]

/-- The identity `ℙ(L ⊆ V_q ∈ ℐ(∂_T H)) = q ^ #L * ℙ(V_q ∈ ℐ(∂_{T ∪ L} H))`. -/
lemma indepProb_weakLink_eq_pow_mul (hV : V(H).Finite) (hL : L ⊆ V(H)) (T : Set α) (hq₀ : 0 ≤ q)
    (hq₁ : q ≤ 1) :
    (H.weakLink T).indepProb q L = q ^ L.ncard * (H.weakLink (T ∪ L)).indepProb q ∅ := by
  rw [indepProb_eq_pow_mul (H := H.weakLink T) hV hL hq₀ hq₁, weakLink_weakLink]

end Hypergraph
