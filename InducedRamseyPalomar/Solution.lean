/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import InducedRamsey.InducedArrows
import InducedRamsey.UpperBound
import InducedRamsey.UpperBound.OneColour
import InducedRamsey.UpperBound.Universal

/-!
# An exponential upper bound for induced Ramsey numbers

The statements of `Challenge.lean`, which are the results of the library with the same names
without the prime. The definitions `SimpleGraph.InducedArrows` and
`SimpleGraph.InducedArrowsUniversal` are those of the library.
-/

public section

namespace SimpleGraph

/-- **Theorem 1.2.** For every `r ≥ 2` and every graph `H` on `k` vertices, some graph on
`r ^ (1500 r k)` vertices has a monochromatic induced copy of `H` in every coloring of its edges
with `r` colors. -/
theorem exists_inducedArrows' {r : ℕ} (hr : 2 ≤ r) {k : ℕ} (H : SimpleGraph (Fin k)) :
    ∃ G : SimpleGraph (Fin (r ^ (1500 * r * k))), G →ind[Fin r] H :=
  exists_inducedArrows hr H

/-- **Theorem 1.1.** For every graph `H` on `k` vertices, some graph on `2 ^ (3000 k)` vertices
has a monochromatic induced copy of `H` in every coloring of its edges with two colors. -/
theorem exists_inducedArrows_two' {k : ℕ} (H : SimpleGraph (Fin k)) :
    ∃ G : SimpleGraph (Fin (2 ^ (3000 * k))), G →ind[Fin 2] H :=
  exists_inducedArrows_two H

open Finset in
open scoped Classical in
/-- **Remark 2.10.** For `r ≥ 2` and `N = r ^ (1500 r k)`, at most a `2 ^ (-N)` fraction of the
graphs on `Fin N` fail to have a monochromatic induced copy of some graph on `Fin k` in some
coloring of their edges with `r` colors. -/
theorem card_exists_not_inducedArrows_mul_le' {r : ℕ} (hr : 2 ≤ r) (k : ℕ) :
    #{G : SimpleGraph (Fin (r ^ (1500 * r * k))) |
        ∃ H : SimpleGraph (Fin k), ¬ G →ind[Fin r] H} * 2 ^ r ^ (1500 * r * k) ≤
      Fintype.card (SimpleGraph (Fin (r ^ (1500 * r * k)))) :=
  card_exists_not_inducedArrows_mul_le hr k

/-- **Remark 2.10.** For `r ≥ 2`, some graph on `r ^ (1500 r k)` vertices has, for every graph
`H` on `k` vertices, a monochromatic induced copy of `H` in every coloring of its edges with `r`
colors. -/
theorem exists_forall_inducedArrows' {r : ℕ} (hr : 2 ≤ r) (k : ℕ) :
    ∃ G : SimpleGraph (Fin (r ^ (1500 * r * k))),
      ∀ H : SimpleGraph (Fin k), G →ind[Fin r] H :=
  exists_forall_inducedArrows hr k

open Finset in
open scoped Classical in
/-- **Theorem 1.2** of *Induced Ramsey graphs that are universal in one colour*. For `r ≥ 2` and
`n ≥ r ^ (1500 r k)`, at most a `2 ^ (-n)` fraction of the graphs on `Fin n` have a coloring of
their edges with `r` colors in which no single color contains a monochromatic induced copy of
every graph on at most `k` vertices. -/
theorem card_not_inducedArrowsUniversal_mul_le' {r : ℕ} (hr : 2 ≤ r) {k n : ℕ}
    (hn : r ^ (1500 * r * k) ≤ n) :
    #{G : SimpleGraph (Fin n) | ¬ G.InducedArrowsUniversal k (Fin r)} * 2 ^ n ≤
      Fintype.card (SimpleGraph (Fin n)) :=
  card_not_inducedArrowsUniversal_mul_le hr hn

/-- For `r ≥ 2`, some graph on `r ^ (1500 r k)` vertices has, in every coloring of its edges with
`r` colors, a single color that contains a monochromatic induced copy of every graph on at most
`k` vertices. -/
theorem exists_inducedArrowsUniversal' {r : ℕ} (hr : 2 ≤ r) (k : ℕ) :
    ∃ G : SimpleGraph (Fin (r ^ (1500 * r * k))), G.InducedArrowsUniversal k (Fin r) :=
  exists_inducedArrowsUniversal hr k

end SimpleGraph
