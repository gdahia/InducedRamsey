/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import InducedRamsey.InducedArrows
import InducedRamsey.UpperBound
import InducedRamsey.UpperBound.OneColour

/-!
# Proof of the exponential upper bound for induced Ramsey numbers

This module proves the declarations stated in `Challenge.lean`, Theorems 1.1 and 1.2 of
Aragão, Campos, Dahia, Filipe and Marciano,
*An exponential upper bound for induced Ramsey numbers*,
[arXiv:2509.22629](https://arxiv.org/abs/2509.22629), and Theorem 1.2 of
*Induced Ramsey graphs that are universal in one colour*. They are the theorems
`SimpleGraph.exists_inducedArrows` and `SimpleGraph.exists_inducedArrows_two` of
`InducedRamsey.UpperBound` and `SimpleGraph.card_not_inducedArrowsUniversal_mul_le` of
`InducedRamsey.UpperBound.OneColour`. The relations `SimpleGraph.InducedArrows` and
`SimpleGraph.InducedArrowsUniversal` are defined in `InducedRamsey.InducedArrows`.
-/

@[expose] public section

namespace SimpleGraph

/-- **Theorem 1.2.** For every `r ≥ 2` and every graph `H` on `k` vertices, some graph on
`r ^ (1500 r k)` vertices has a monochromatic induced copy of `H` in every colouring of its edges
with `r` colours. -/
theorem exists_inducedArrows' {r : ℕ} (hr : 2 ≤ r) {k : ℕ} (H : SimpleGraph (Fin k)) :
    ∃ G : SimpleGraph (Fin (r ^ (1500 * r * k))), G →ind[Fin r] H :=
  exists_inducedArrows hr H

/-- **Theorem 1.1.** For every graph `H` on `k` vertices, some graph on `2 ^ (3000 k)` vertices
has a monochromatic induced copy of `H` in every colouring of its edges with two colours. -/
theorem exists_inducedArrows_two' {k : ℕ} (H : SimpleGraph (Fin k)) :
    ∃ G : SimpleGraph (Fin (2 ^ (3000 * k))), G →ind[Fin 2] H :=
  exists_inducedArrows_two H

open Finset in
open scoped Classical in
/-- **Theorem 1.2** of *Induced Ramsey graphs that are universal in one colour*. For `r ≥ 2` and
`n ≥ r ^ (1500 r k)`, at most a `2 ^ (-n)` fraction of the graphs on `Fin n` have a colouring of
their edges with `r` colours in which no single colour contains a monochromatic induced copy of
every graph on at most `k` vertices. -/
theorem card_not_inducedArrowsUniversal_mul_le' {r : ℕ} (hr : 2 ≤ r) {k n : ℕ}
    (hn : r ^ (1500 * r * k) ≤ n) :
    #{G : SimpleGraph (Fin n) | ¬ G.InducedArrowsUniversal k (Fin r)} * 2 ^ n ≤
      Fintype.card (SimpleGraph (Fin n)) :=
  card_not_inducedArrowsUniversal_mul_le hr hn

end SimpleGraph
