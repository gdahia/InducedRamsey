/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import InducedRamsey.InducedArrows
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Powerset
import InducedRamsey.BadGraphs
import InducedRamsey.UpperBound

/-!
# One graph for all graphs on `k` vertices

Remark 2.10 of Aragão, Campos, Dahia, Filipe and Marciano,
*An exponential upper bound for induced Ramsey numbers*: almost every graph on
`N = r ^ (1500 * r * k)` vertices has a monochromatic induced copy of every graph on `k` vertices in
every coloring of its edges with `r` colors. A graph without this property lies in some `𝓑(H)`, and
`InducedRamsey.card_exists_isBad_mul_le` bounds the number of such graphs.

## Main statements

* `SimpleGraph.card_exists_not_inducedArrows_mul_le`: at most a `2 ^ (-N)` fraction of the graphs on
  `Fin N` fail to arrow some graph on `Fin k`.
* `SimpleGraph.exists_forall_inducedArrows`: some graph on `Fin N` arrows every graph on `Fin k`.
-/

public section

open Finset

namespace SimpleGraph

open scoped Classical in
/-- **Remark 2.10.** For `2 ≤ r` and `N = r ^ (1500 * r * k)`, at most a `2 ^ (-N)` fraction of the
graphs on `Fin N` fail to have a monochromatic induced copy of some graph on `Fin k` in some
coloring of their edges with `r` colors. -/
theorem card_exists_not_inducedArrows_mul_le {r : ℕ} (hr : 2 ≤ r) (k : ℕ) :
    #{G : SimpleGraph (Fin (r ^ (1500 * r * k))) |
        ∃ H : SimpleGraph (Fin k), ¬ G →ind[Fin r] H} * 2 ^ r ^ (1500 * r * k) ≤
      Fintype.card (SimpleGraph (Fin (r ^ (1500 * r * k)))) := by
  have : Nonempty (Fin r) := ⟨⟨0, by grind⟩⟩
  obtain rfl | hk := k.eq_zero_or_pos
  · simp [inducedArrows_of_isEmpty]
  · have : Nonempty (Fin (r ^ (1500 * r * k))) := ⟨⟨0, pow_pos (by grind) _⟩⟩
    grw [← InducedRamsey.card_exists_isBad_mul_le hr hk le_rfl]
    gcongr with G
    rintro ⟨H, hH⟩
    refine ⟨fun _ ↦ k, fun _ ↦ le_rfl, fun _ ↦ H, ?_⟩
    by_contra h
    exact hH (InducedRamsey.inducedArrows_of_not_isBad (by grind) hk h)

/-- **Universality.** For `2 ≤ r`, some graph on `r ^ (1500 * r * k)` vertices has, for every graph
`H` on `k` vertices, a monochromatic induced copy of `H` in every coloring of its edges with `r`
colors. -/
theorem exists_forall_inducedArrows {r : ℕ} (hr : 2 ≤ r) (k : ℕ) :
    ∃ G : SimpleGraph (Fin (r ^ (1500 * r * k))),
      ∀ H : SimpleGraph (Fin k), G →ind[Fin r] H := by
  have : Nonempty (Fin r) := ⟨⟨0, by grind⟩⟩
  obtain rfl | hk := k.eq_zero_or_pos
  · exact ⟨⊥, inducedArrows_of_isEmpty _⟩
  · have : Nonempty (Fin (r ^ (1500 * r * k))) := ⟨⟨0, pow_pos (by grind) _⟩⟩
    obtain ⟨G, hG⟩ := InducedRamsey.exists_forall_not_isBad hr hk
    exact ⟨G, fun H ↦ InducedRamsey.inducedArrows_of_not_isBad (by grind) hk
      (hG _ (fun _ ↦ le_rfl) _)⟩

end SimpleGraph
