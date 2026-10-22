/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import InducedRamsey.Hypergraph.Janson
public import InducedRamsey.InducedCopies
public import InducedRamsey.Parameters

/-!
# The events of the key lemma

Definitions 2.7 and 2.8 of Aragão, Campos, Dahia, Filipe and Marciano,
*An exponential upper bound for induced Ramsey numbers*. The events are relative to a set `W` of
vertices of a graph `G`, which plays the role of the graph `G[W]` of the paper; the copies of a
graph in `G[W]` are the copies in `G` contained in `W`. A colouring is a function
`c : Sym2 V → Fin r`; only its values on the edges of `G[W]` matter.

* `InducedRamsey.IsInductive r k s G W` is the event `G[W] ∈ 𝓔(s)`, the induction hypothesis.
* `InducedRamsey.IsBad r k H G W` is the event `G[W] ∈ 𝓑(H)`: some colouring has, in every colour
  `i`, copies of `H i` that are not `(p, p |W|)`-Janson.
* `InducedRamsey.IsBadPair r k H G W S c` says that `(S, c)` witnesses the event `𝓑'(H)` of
  Definition 6.1: `S ⊆ W` is large and no colour class of `c` has
  `(p, p δ |W| / (2¹⁰ r))`-Janson copies of `H i` in `S`.
-/

@[expose] public section

open Finset SimpleGraph
open scoped Hypergraph

namespace InducedRamsey

variable {V : Type*}

/-- The event `G[W] ∈ 𝓔(s)`: for all graphs `F i` on `t i ≤ s i` vertices with
`∑ t i = ∑ s i - 1`, every `W' ⊆ W` with `|W'| ≥ δ |W| / (16 r)` and every colouring `c`, some
colour `i` has `(p, p |W'|)`-Janson copies of `F i` in `G[W']`. -/
def IsInductive (r k : ℕ) (s : Fin r → ℕ) (G : SimpleGraph V) (W : Finset V) : Prop :=
  ∀ (t : Fin r → ℕ) (F : ∀ i, SimpleGraph (Fin (t i))), ∑ i, t i + 1 = ∑ i, s i →
    (∀ i, t i ≤ s i) → ∀ W' ⊆ W, δ r / (16 * r) * #W ≤ #W' → ∀ c : Sym2 V → Fin r,
      ∃ i, ((inducedCopies (F i) (G.colourClass c i) G).induce W').IsJanson (p k r) (p k r * #W')

/-- The event `G[W] ∈ 𝓑(H)`: some colouring `c` has, in every colour `i`, copies of `H i` in
`G[W]` that are not `(p, p |W|)`-Janson. -/
def IsBad (r k : ℕ) {s : Fin r → ℕ} (H : ∀ i, SimpleGraph (Fin (s i))) (G : SimpleGraph V)
    (W : Finset V) : Prop :=
  ∃ c : Sym2 V → Fin r,
    ∀ i, ¬ ((inducedCopies (H i) (G.colourClass c i) G).induce W).IsJanson (p k r) (p k r * #W)

/-- `(S, c)` witnesses the event `𝓑'(H)` of Definition 6.1 for `G[W]`: `S ⊆ W` has at least
`|W| / r ^ 33` vertices and in no colour `i` are the copies of `H i` in `S`
`(p, p δ |W| / (2¹⁰ r))`-Janson. The paper asks for `|S| ≥ δ ^ (2 / 3) |W|`; any power of `r`
between `r ^ (-35)` and `r ^ (-26)` works in the proof. -/
def IsBadPair (r k : ℕ) {s : Fin r → ℕ} (H : ∀ i, SimpleGraph (Fin (s i))) (G : SimpleGraph V)
    (W S : Finset V) (c : Sym2 V → Fin r) : Prop :=
  S ⊆ W ∧ (#W : ℝ) / r ^ 33 ≤ #S ∧ ∀ i,
    ¬ ((inducedCopies (H i) (G.colourClass c i) G).induce S).IsJanson (p k r)
      (p k r * δ r * #W / (2 ^ 10 * r))

end InducedRamsey
