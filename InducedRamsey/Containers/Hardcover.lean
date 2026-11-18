/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import InducedRamsey.Hypergraph.Basic
public import InducedRamsey.Containers.Probability

/-!
# Fingerprints with covers of large conditional probability

Theorem 4.2 of Aragão, Campos, Dahia, Filipe and Marciano,
*An exponential upper bound for induced Ramsey numbers*, a modified form of Theorem E of Campos
and Samotij, *Towards an optimal hypergraph container lemma*, proved in Appendix A of the paper.

For every independent set `I` of `H` there is a fingerprint `T ⊆ I` of at most `q |V(H)| / a`
vertices and a cover `C_T` of `H` such that `I` is independent in `C_T` and every nonempty set
`L ⊆ V(H)` that is not an edge of `C_T` satisfies
`ℙ(L ⊆ V_q | V_q ∈ ℐ(∂_T H)) > (1 - a) ^ |L| q ^ |L|`.

The fingerprint of `I` is a largest `T ⊆ I` with `ℙ(T ⊆ V_q | V_q ∈ ℐ(H)) ≤ ((1 - a) q) ^ |T|`.
The probabilities are computed through `HypergraphContainers.prob` of
`InducedRamsey.Containers.Probability`: `indepProb_eq_prob` expresses
`Hypergraph.indepProb` as a finite sum, from which we derive the identity
`ℙ(L ⊆ V_q ∈ ℐ(H)) = q ^ |L| ℙ(V_q ∈ ℐ(∂_L H))` (`indepProb_eq_pow_mul`) and Harris' inequality
`ℙ(L ⊆ V_q ∈ ℐ(H)) ≤ q ^ |L| ℙ(V_q ∈ ℐ(H))` (`indepProb_le_pow_mul`).
-/

@[expose] public section

open Finset HypergraphContainers
open scoped Hypergraph

namespace Hypergraph

variable {α : Type*} {H G : Hypergraph α} {q a : ℝ} {L T : Set α}

/-! ### The probabilities as finite sums -/

open scoped Classical in
/-- `ℙ(L ⊆ V_q ∈ ℐ(G))` as a sum over the subsets of a finite vertex set. -/
lemma indepProb_eq_sum {U : Set α} (hU : U.Finite) (hGU : V(G) = U) (q : ℝ) (L : Set α) :
    G.indepProb q L = ∑ J ∈ hU.finite_subsets.toFinset with G.IsIndep J,
      if L ⊆ J then q ^ J.ncard * (1 - q) ^ (U \ J).ncard else 0 := by
  subst hGU
  rw [indepProb, finsum_mem_eq_finite_toFinset_sum _
      (hU.finite_subsets.subset (t := {J | G.IsIndep J ∧ L ⊆ J}) fun J hJ ↦ hJ.1.1),
    ← sum_filter, filter_filter]
  congr 1
  ext J
  simp only [Set.Finite.mem_toFinset, mem_filter, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ ⟨h.1.1, h⟩, fun h ↦ h.2⟩

/-- `G.indepProb q L` as a finite sum, given finite representations `Vf` of the vertices and `𝓖`
of the edges of `G`. -/
lemma indepProb_eq_prob [DecidableEq α] {Vf : Finset α} {𝓖 : Finset (Finset α)}
    (hV : (Vf : Set α) = V(G)) (hE : ∀ e, e ∈ E(G) ↔ ∃ E ∈ 𝓖, (E : Set α) = e) (q : ℝ)
    (Lf : Finset α) : G.indepProb q Lf = prob q Vf {J ∈ indep Vf 𝓖 | Lf ⊆ J} := by
  have hset : {J : Set α | G.IsIndep J ∧ ↑Lf ⊆ J} =
      (fun J : Finset α ↦ (J : Set α)) '' ↑{J ∈ indep Vf 𝓖 | Lf ⊆ J} := by
    ext J
    constructor
    · rintro ⟨⟨hJV, hJ⟩, hLJ⟩
      obtain ⟨Jf, rfl⟩ := (Vf.finite_toSet.subset (hV ▸ hJV)).exists_finset_coe
      refine ⟨Jf, ?_, rfl⟩
      rw [coe_filter, Set.mem_ofPred_eq, mem_indep, ← coe_subset, hV, ← coe_subset]
      exact ⟨⟨hJV, fun E hE𝓖 hEJ ↦ hJ _ ((hE E).2 ⟨E, hE𝓖, rfl⟩) (coe_subset.2 hEJ)⟩, hLJ⟩
    · rintro ⟨Jf, hJf, rfl⟩
      rw [coe_filter, Set.mem_ofPred_eq, mem_indep] at hJf
      obtain ⟨⟨hJV, hJ⟩, hLJ⟩ := hJf
      refine ⟨⟨by rw [← hV]; exact coe_subset.2 hJV, ?_⟩, coe_subset.2 hLJ⟩
      intro e he hsub
      obtain ⟨E, hE, rfl⟩ := (hE e).1 he
      exact hJ E hE (coe_subset.1 hsub)
  rw [indepProb, hset, finsum_mem_image coe_injective.injOn, finsum_mem_coe_finset, prob_def]
  congr 1 with J
  rw [Set.ncard_coe_finset, ← hV, ← coe_sdiff, Set.ncard_coe_finset]

/-- A hypergraph on finitely many vertices has finite representations of its vertices and edges. -/
lemma exists_finset_repr (hV : V(G).Finite) :
    ∃ (Vf : Finset α) (𝓖 : Finset (Finset α)), (Vf : Set α) = V(G) ∧
      ∀ e, e ∈ E(G) ↔ ∃ E ∈ 𝓖, (E : Set α) = e := by
  classical
  obtain ⟨Vf, hVf⟩ := hV.exists_finset_coe
  refine ⟨Vf, Vf.powerset.filter fun E ↦ (E : Set α) ∈ E(G), hVf, fun e ↦ ⟨?_, ?_⟩⟩
  · intro he
    have heV : e ⊆ Vf := hVf ▸ he.subset_vertexSet
    obtain ⟨Ef, rfl⟩ := (Vf.finite_toSet.subset heV).exists_finset_coe
    exact ⟨Ef, mem_filter.2 ⟨mem_powerset.2 (coe_subset.1 heV), he⟩, rfl⟩
  · rintro ⟨E, hE, rfl⟩
    exact (mem_filter.1 hE).2

/-- Finite representations of the edges of `H` give finite representations of the edges of the
non-strict link `∂_L H`. -/
lemma mem_edgeSet_link_iff [DecidableEq α] {𝓖 : Finset (Finset α)}
    (hE : ∀ e, e ∈ E(H) ↔ ∃ E ∈ 𝓖, (E : Set α) = e) (Lf : Finset α) (e : Set α) :
    e ∈ E(H.weakLink Lf) ↔ ∃ E ∈ sdiffEdges Lf 𝓖, (E : Set α) = e := by
  rw [weakLink_edgeSet]
  constructor
  · rintro ⟨e', he', rfl⟩
    obtain ⟨E, hE, rfl⟩ := (hE e').1 he'
    exact ⟨E \ Lf, mem_sdiffEdges.2 ⟨E, hE, rfl⟩, coe_sdiff ..⟩
  · rintro ⟨F, hF, rfl⟩
    obtain ⟨E, hE𝓖, rfl⟩ := mem_sdiffEdges.1 hF
    exact ⟨E, (hE E).2 ⟨E, hE𝓖, rfl⟩, (coe_sdiff ..).symm⟩

/-- The non-strict link of a non-strict link is a non-strict link. -/
lemma link_link (H : Hypergraph α) (T L : Set α) : (H.weakLink T).weakLink L = H.weakLink (T ∪ L) :=
  Hypergraph.ext rfl (by simp only [weakLink_edgeSet, Set.image_image, sdiff_sdiff_left])

/-- `ℙ(L ⊆ V_q ∈ ℐ(H)) = q ^ |L| ℙ(V_q ∈ ℐ(∂_L H))`. -/
lemma indepProb_eq_pow_mul (hV : V(H).Finite) (hL : L ⊆ V(H)) (q : ℝ) :
    H.indepProb q L = q ^ L.ncard * (H.weakLink L).indepProb q ∅ := by
  classical
  obtain ⟨Vf, 𝓗, hVf, hE⟩ := exists_finset_repr hV
  obtain ⟨Lf, rfl⟩ := (hV.subset hL).exists_finset_coe
  rw [indepProb_eq_prob hVf hE, ← coe_empty,
    indepProb_eq_prob (G := H.weakLink Lf) hVf (mem_edgeSet_link_iff hE Lf),
    prob_indep_sdiffEdges (by rw [← coe_subset, hVf]; exact hL),
    filter_true_of_mem fun _ _ ↦ empty_subset _, Set.ncard_coe_finset]

lemma indepProb_nonneg (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (G : Hypergraph α) (L : Set α) :
    0 ≤ G.indepProb q L :=
  finsum_nonneg fun _ ↦ finsum_nonneg fun _ ↦
    mul_nonneg (pow_nonneg hq₀ _) (pow_nonneg (sub_nonneg.2 hq₁) _)

lemma indepProb_le_one (hV : V(G).Finite) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (L : Set α) :
    G.indepProb q L ≤ 1 := by
  classical
  obtain ⟨Vf, 𝓖, hVf, hE⟩ := exists_finset_repr hV
  by_cases hL : L ⊆ V(G)
  · obtain ⟨Lf, rfl⟩ := (hV.subset hL).exists_finset_coe
    rw [indepProb_eq_prob hVf hE, ← prob_powerset q Vf]
    exact prob_mono hq₀ hq₁ ((filter_subset _ _).trans indep_subset_powerset)
  · rw [indepProb, finsum_mem_eq_zero_of_forall_eq_zero (s := {J | G.IsIndep J ∧ L ⊆ J})
      fun J hJ ↦ absurd (hJ.2.trans hJ.1.1) hL]
    exact zero_le_one

/-- The term of `J = T` bounds `ℙ(L ⊆ V_q ∈ ℐ(G))` from below when `L ⊆ T` and `T` is
independent. -/
lemma pow_mul_pow_le_indepProb (hV : V(G).Finite) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hT : G.IsIndep T)
    (hLT : L ⊆ T) : q ^ T.ncard * (1 - q) ^ (V(G) \ T).ncard ≤ G.indepProb q L := by
  have hS : {J | G.IsIndep J ∧ L ⊆ J}.Finite := hV.finite_subsets.subset fun J hJ ↦ hJ.1.1
  rw [indepProb, finsum_mem_eq_finite_toFinset_sum _ hS]
  exact single_le_sum (f := fun J ↦ q ^ J.ncard * (1 - q) ^ (V(G) \ J).ncard)
    (fun J _ ↦ mul_nonneg (pow_nonneg hq₀ _) (pow_nonneg (sub_nonneg.2 hq₁) _))
    (hS.mem_toFinset.2 ⟨hT, hLT⟩)

/-- `ℙ(L ⊆ V_q ∈ ℐ(G)) = 0` if `L` contains an edge of `G`. -/
lemma indepProb_eq_zero {f : Set α} (hf : f ∈ E(G)) (hfL : f ⊆ L) : G.indepProb q L = 0 :=
  finsum_mem_eq_zero_of_forall_eq_zero fun _ hJ ↦ absurd (hfL.trans hJ.2) (hJ.1.2 f hf)

/-- If `T` is independent in `H`, the random subset is independent in `∂_T H` with positive
probability. -/
lemma indepProb_link_empty_pos (hV : V(H).Finite) (hq₀ : 0 ≤ q) (hq₁ : q < 1) (hT : H.IsIndep T) :
    0 < (H.weakLink T).indepProb q ∅ := by
  have hind : (H.weakLink T).IsIndep ∅ := by
    refine ⟨Set.empty_subset _, ?_⟩
    rintro _ ⟨e, he, rfl⟩ hsub
    exact hT.2 e he (Set.sdiff_subset_iff.1 hsub |>.trans (Set.union_empty T).subset)
  refine lt_of_lt_of_le ?_
    (pow_mul_pow_le_indepProb (G := H.weakLink T) hV hq₀ hq₁.le hind subset_rfl)
  simpa using pow_pos (sub_pos.2 hq₁) _

/-- **Harris' inequality** for `indepProb`: `ℙ(L ⊆ V_q ∈ ℐ(G)) ≤ q ^ |L| ℙ(V_q ∈ ℐ(G))`, that is,
`ℙ(L ⊆ V_q | V_q ∈ ℐ(G)) ≤ q ^ |L|`. -/
lemma indepProb_le_pow_mul (hV : V(G).Finite) (hL : L ⊆ V(G)) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    G.indepProb q L ≤ q ^ L.ncard * G.indepProb q ∅ := by
  classical
  obtain ⟨Vf, 𝓖, hVf, hE⟩ := exists_finset_repr hV
  obtain ⟨Lf, rfl⟩ := (hV.subset hL).exists_finset_coe
  have hLV : Lf ⊆ Vf := by rw [← coe_subset, hVf]; exact hL
  rw [indepProb_eq_prob hVf hE, ← coe_empty, indepProb_eq_prob hVf hE,
    filter_true_of_mem fun _ _ ↦ empty_subset _, Set.ncard_coe_finset]
  have hup : prob q Vf {J ∈ Vf.powerset | Lf ⊆ J} = q ^ #Lf := by
    have h := prob_indep_sdiffEdges hLV q (∅ : Finset (Finset α))
    have hind : indep Vf (∅ : Finset (Finset α)) = Vf.powerset := by ext; simp
    rwa [sdiffEdges, image_empty, hind,
      prob_powerset, mul_one] at h
  have hinter : {J ∈ indep Vf 𝓖 | Lf ⊆ J} = {J ∈ Vf.powerset | Lf ⊆ J} ∩ indep Vf 𝓖 := by
    ext J
    simp only [mem_filter, mem_inter, mem_indep, mem_powerset]
    tauto
  rw [hinter, ← hup]
  refine prob_inter_le_mul hq₀ hq₁ (filter_subset _ _) indep_subset_powerset ?_ ?_
  · intro J hJ K hKV hJK
    exact mem_filter.2 ⟨mem_powerset.2 hKV, (mem_filter.1 hJ).2.trans hJK⟩
  · intro J hJ K hKJ
    obtain ⟨hJV, hJ⟩ := mem_indep.1 hJ
    exact mem_indep.2 ⟨hKJ.trans hJV, fun E hE hEK ↦ hJ E hE (hEK.trans hKJ)⟩

/-- Conditioning on `V_q ∈ ℐ(∂_T H)`, the sets `L ⊆ T` behave as in the unconditioned random
subset: `ℙ(L ⊆ V_q ∈ ℐ(∂_T H)) = q ^ |L| ℙ(V_q ∈ ℐ(∂_T H))`. -/
lemma indepProb_link_of_subset (hV : V(H).Finite) (hLT : L ⊆ T) (hTV : T ⊆ V(H)) (q : ℝ) :
    (H.weakLink T).indepProb q L = q ^ L.ncard * (H.weakLink T).indepProb q ∅ := by
  rw [indepProb_eq_pow_mul (H := H.weakLink T) hV (hLT.trans hTV), link_link,
    Set.union_eq_left.2 hLT]

/-! ### Theorem 4.2 -/

/-- **Theorem 4.2.** Let `H` be a hypergraph on a finite vertex set and `0 < q ≤ a < 1`. There are
fingerprints `𝒯` and a map `φ` with `φ I ∈ 𝒯` and `φ I ⊆ I` for every independent set `I`, such
that every `T ∈ 𝒯` has at most `q |V(H)| / a` elements and there is a cover `C` of `H` on `V(H)`
in which every `I` with `φ I = T` is independent and every nonempty `L ⊆ V(H)` that is not an edge
of `C` satisfies `ℙ(L ⊆ V_q | V_q ∈ ℐ(∂_T H)) > ((1 - a) q) ^ |L|`. -/
theorem exists_fingerprints_covers (hV : V(H).Finite) (hq : 0 < q) (hqa : q ≤ a) (ha : a < 1) :
    ∃ (𝒯 : Set (Set α)) (φ : Set α → Set α), (∀ I, H.IsIndep I → φ I ∈ 𝒯 ∧ φ I ⊆ I) ∧
      ∀ T ∈ 𝒯, T.ncard ≤ q * V(H).ncard / a ∧
        ∃ C : Hypergraph α, V(C) = V(H) ∧ C.Covers H ∧
          (∀ L ⊆ V(H), L.Nonempty → L ∉ E(C) →
            ((1 - a) * q) ^ L.ncard * (H.weakLink T).indepProb q ∅ < (H.weakLink T).indepProb q L) ∧
          ∀ I, H.IsIndep I → φ I = T → C.IsIndep I := by
  have ha₀ : 0 < a := hq.trans_le hqa
  have hq₁ : q < 1 := hqa.trans_lt ha
  have ha₁ : 0 ≤ 1 - a := by linarith
  have hex : ∀ I, H.IsIndep I → ∃ T ⊆ I,
      H.indepProb q T ≤ ((1 - a) * q) ^ T.ncard * H.indepProb q ∅ ∧
      ∀ T' ⊆ I, H.indepProb q T' ≤ ((1 - a) * q) ^ T'.ncard * H.indepProb q ∅ →
        T'.ncard ≤ T.ncard := by
    intro I hI
    have hfin : {T | T ⊆ I ∧ H.indepProb q T ≤ ((1 - a) * q) ^ T.ncard * H.indepProb q ∅}.Finite :=
      (hV.subset hI.1).finite_subsets.subset fun T hT ↦ hT.1
    obtain ⟨T, ⟨hTI, hT⟩, hmax⟩ :=
      Set.exists_max_image _ Set.ncard hfin ⟨∅, Set.empty_subset _, by simp⟩
    exact ⟨T, hTI, hT, fun T' hT'I hT' ↦ hmax T' ⟨hT'I, hT'⟩⟩
  choose! φ hφI hφ hφmax using hex
  refine ⟨φ '' {I | H.IsIndep I}, φ, fun I hI ↦ ⟨⟨I, hI, rfl⟩, hφI I hI⟩, ?_⟩
  rintro _ ⟨I₀, hI₀, rfl⟩
  have hTind : H.IsIndep (φ I₀) := hI₀.mono (hφI I₀ hI₀)
  have hTV : φ I₀ ⊆ V(H) := hTind.1
  have hZ := indepProb_link_empty_pos hV hq.le hq₁ hTind
  have hZH := indepProb_nonneg hq.le hq₁.le H ∅
  refine ⟨?_, ⟨V(H), {L | L ⊆ V(H) ∧ L.Nonempty ∧
      (H.weakLink (φ I₀)).indepProb q L ≤
        ((1 - a) * q) ^ L.ncard * (H.weakLink (φ I₀)).indepProb q ∅},
      fun _ hL ↦ hL.1⟩, rfl, ?_, ?_, ?_⟩
  · have hlow := pow_mul_pow_le_indepProb hV hq.le hq₁.le hTind subset_rfl
    have hpow : (1 - q) ^ (V(H) \ φ I₀).ncard ≤ (1 - a) ^ (φ I₀).ncard := by
      have := (hlow.trans (hφ I₀ hI₀)).trans
        (mul_le_mul_of_nonneg_left (indepProb_le_one hV hq.le hq₁.le ∅)
          (pow_nonneg (mul_nonneg ha₁ hq.le) _))
      rw [mul_one, mul_pow, mul_comm ((1 - a) ^ _)] at this
      exact le_of_mul_le_mul_left this (pow_pos hq _)
    have hn : (1 - q) ^ V(H).ncard ≤ (1 - q) ^ (V(H) \ φ I₀).ncard :=
      pow_le_pow_of_le_one (by linarith) (by linarith) (Set.ncard_le_ncard Set.sdiff_subset hV)
    rw [le_div_iff₀ ha₀, mul_comm]
    exact le_of_pow_le_pow hq hqa ha (hn.trans hpow)
  · intro e he
    refine ⟨e, ⟨he.subset_vertexSet, Set.nonempty_iff_ne_empty.2 fun he₀ ↦
      hI₀.2 e he (he₀ ▸ Set.empty_subset _), ?_⟩, subset_rfl⟩
    rw [indepProb_eq_zero (⟨e, he, rfl⟩ : e \ φ I₀ ∈ E(H.weakLink (φ I₀))) Set.sdiff_subset]
    exact mul_nonneg (pow_nonneg (mul_nonneg ha₁ hq.le) _) hZ.le
  · intro L hL hne hLC
    exact lt_of_not_ge fun h ↦ hLC ⟨hL, hne, h⟩
  · intro I hI hIT
    refine ⟨hI.1, ?_⟩
    rintro L ⟨hLV, hne, hLC⟩ hLI
    have hTI : φ I₀ ⊆ I := hIT ▸ hφI I hI
    by_cases hLT : L ⊆ φ I₀
    · rw [indepProb_link_of_subset hV hLT hTV, mul_pow, mul_assoc] at hLC
      have hpos : 0 < q ^ L.ncard * (H.weakLink (φ I₀)).indepProb q ∅ := mul_pos (pow_pos hq _) hZ
      have hlt : (1 - a) ^ L.ncard < 1 :=
        pow_lt_one₀ ha₁ (by linarith) ((Set.ncard_pos (hV.subset hLV)).2 hne).ne'
      linarith [mul_lt_of_lt_one_left hpos hlt]
    · have hTLV : φ I₀ ∪ L ⊆ V(H) := Set.union_subset hTV hLV
      have hY := indepProb_nonneg hq.le hq₁.le (H.weakLink (φ I₀ ∪ L)) ∅
      have hYZ : (H.weakLink (φ I₀ ∪ L)).indepProb q ∅ ≤
          (1 - a) ^ L.ncard * (H.weakLink (φ I₀)).indepProb q ∅ := by
        rw [indepProb_eq_pow_mul (H := H.weakLink (φ I₀)) hV hLV, link_link, mul_pow,
          mul_assoc] at hLC
        exact le_of_mul_le_mul_left (by linarith) (pow_pos hq _)
      have hZZ : (H.weakLink (φ I₀)).indepProb q ∅ ≤ (1 - a) ^ (φ I₀).ncard * H.indepProb q ∅ := by
        have := hIT ▸ hφ I hI
        rw [indepProb_eq_pow_mul hV hTV, mul_pow, mul_assoc] at this
        exact le_of_mul_le_mul_left (by linarith) (pow_pos hq _)
      have hcond : H.indepProb q (φ I₀ ∪ L) ≤
          ((1 - a) * q) ^ (φ I₀ ∪ L).ncard * H.indepProb q ∅ := by
        rw [indepProb_eq_pow_mul hV hTLV, mul_pow, mul_comm ((1 - a) ^ _), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hq.le _)
        calc (H.weakLink (φ I₀ ∪ L)).indepProb q ∅
            ≤ (1 - a) ^ L.ncard * ((1 - a) ^ (φ I₀).ncard * H.indepProb q ∅) :=
              hYZ.trans (mul_le_mul_of_nonneg_left hZZ (pow_nonneg ha₁ _))
          _ = (1 - a) ^ ((φ I₀).ncard + L.ncard) * H.indepProb q ∅ := by ring
          _ ≤ (1 - a) ^ (φ I₀ ∪ L).ncard * H.indepProb q ∅ :=
              mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ha₁ (by linarith)
                (Set.ncard_union_le _ _)) hZH
      have hle := hIT ▸ hφmax I hI _ (Set.union_subset hTI hLI) hcond
      exact hle.not_gt (Set.ncard_lt_ncard (Set.subset_union_left.ssubset_of_not_subset
        fun h ↦ hLT (Set.subset_union_right.trans h)) (hV.subset hTLV))

end Hypergraph
