/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import InducedRamsey.InducedArrows
public import InducedRamsey.KeyLemma.Events
import InducedRamsey.BadGraphs

/-!
# An exponential upper bound for induced Ramsey numbers

Theorems 1.1 and 1.2 of Aragão, Campos, Dahia, Filipe and Marciano,
*An exponential upper bound for induced Ramsey numbers*,
[arXiv:2509.22629](https://arxiv.org/abs/2509.22629), with the constant `5 * 300 = 1500` of their
proof. For every `2 ≤ r` and every graph `H` on `k` vertices, some graph on `r ^ (1500 * r * k)`
vertices has a monochromatic induced copy of `H` in every coloring of its edges with `r` colors.

By `InducedRamsey.exists_forall_not_isBad`, some graph `G` on this many vertices lies in no `𝓑(H)`,
and such a graph has the required copies in every coloring.

## Main statements

* `SimpleGraph.exists_inducedArrows`: Theorem 1.2, for `r` colors.
* `SimpleGraph.exists_inducedArrows_two`: Theorem 1.1, for two colors.
-/

public section

open Finset SimpleGraph

namespace InducedRamsey

variable {V : Type*} [Fintype V] [Nonempty V] {r k : ℕ} {G : SimpleGraph V}

/-- If a coloring of the edges of `G` with `r` colors has, for every color `i`, no induced copy of
`H i` in color `i`, then `G ∈ 𝓑(H)`. -/
lemma isBad_of_forall_not_exists_embedding (hr : 1 ≤ r) (hk : 1 ≤ k) {s : Fin r → ℕ}
    {H : ∀ i, SimpleGraph (Fin (s i))} (C : G.EdgeLabeling (Fin r))
    (h : ∀ i, ¬ ∃ f : H i ↪g G, ∀ ⦃x y⦄, (H i).Adj x y → (C.labelGraph i).Adj (f x) (f y)) :
    IsBad r k H G univ := by
  classical
  refine ⟨fun e ↦ if he : e ∈ G.edgeSet then C ⟨e, he⟩ else ⟨0, by grind⟩, ?_⟩
  intro i hi
  obtain ⟨L, ⟨φ, -, hφ⟩, -⟩ := hi.nonempty (mul_pos (p_pos hk hr)
    (Nat.cast_pos.2 (card_pos.2 univ_nonempty)))
  refine h i ⟨φ, ?_⟩
  intro x y hxy
  obtain ⟨hadj, hc⟩ := hφ hxy
  rw [EdgeLabeling.labelGraph_adj]
  exact ⟨hadj, by simpa [hadj] using hc⟩

/-- A graph that is not in `𝓑(H)`, where every `H i` is the graph `H`, has a monochromatic induced
copy of `H` in every coloring of its edges with `r` colors. -/
lemma inducedArrows_of_not_isBad (hr : 1 ≤ r) (hk : 1 ≤ k) {H : SimpleGraph (Fin k)}
    (h : ¬ IsBad r k (fun _ : Fin r ↦ H) G univ) : G →ind[Fin r] H := by
  intro C
  by_contra hC
  refine h (isBad_of_forall_not_exists_embedding hr hk C ?_)
  rintro i ⟨f, hf⟩
  exact hC ⟨f, i, hf⟩

end InducedRamsey

namespace SimpleGraph

/-- Every coloring of every graph has a monochromatic induced copy of the empty graph. -/
lemma inducedArrows_of_isEmpty {V W κ : Type*} [IsEmpty V] [Nonempty κ] (G : SimpleGraph W)
    (H : SimpleGraph V) : G →ind[κ] H :=
  fun _ ↦ ⟨⟨Function.Embedding.ofIsEmpty, fun {a} ↦ isEmptyElim a⟩, Classical.arbitrary κ,
    fun x ↦ isEmptyElim x⟩

/-- **Theorem 1.2.** For every `2 ≤ r` and every graph `H` on `k` vertices, some graph on
`r ^ (1500 * r * k)` vertices has a monochromatic induced copy of `H` in every coloring of its edges
with `r` colors. -/
theorem exists_inducedArrows {r : ℕ} (hr : 2 ≤ r) {k : ℕ} (H : SimpleGraph (Fin k)) :
    ∃ G : SimpleGraph (Fin (r ^ (1500 * r * k))), G →ind[Fin r] H := by
  obtain rfl | hk := k.eq_zero_or_pos
  · have : Nonempty (Fin r) := ⟨⟨0, by grind⟩⟩
    exact ⟨⊥, inducedArrows_of_isEmpty _ H⟩
  · have : Nonempty (Fin (r ^ (1500 * r * k))) := ⟨⟨0, pow_pos (by grind) _⟩⟩
    obtain ⟨G, hG⟩ := InducedRamsey.exists_forall_not_isBad hr hk
    exact ⟨G, InducedRamsey.inducedArrows_of_not_isBad (by grind) hk (hG _ (fun _ ↦ le_rfl) _)⟩

/-- **Theorem 1.1.** For every graph `H` on `k` vertices, some graph on `2 ^ (3000 * k)` vertices
has a monochromatic induced copy of `H` in every coloring of its edges with two colors. -/
theorem exists_inducedArrows_two {k : ℕ} (H : SimpleGraph (Fin k)) :
    ∃ G : SimpleGraph (Fin (2 ^ (3000 * k))), G →ind[Fin 2] H := by
  simpa [← mul_assoc] using exists_inducedArrows le_rfl H

end SimpleGraph
