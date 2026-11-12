# Vizing's adjacency lemma, multifans and Kierstead paths (Lean 4)

A thin wrapper exposing, with Mathlib definitions only, the basic recolouring lemmas of
edge-colouring theory proved in
[overfull-critical-graphs](https://github.com/jtraverso/overfull-critical-graphs)
(PALOMAR-2026-11-04-000009, pinned at `b85da9a`, required as a lake dependency; no code is copied).

## Statements (`VizingAdjChallenge.lean`)

* `VizingAdj.vizing_adjacency_lemma`: **Vizing's adjacency lemma** (1965). If `G` is of class two
  and `G − xy` is `Δ(G)`-edge-colourable, then `x` has at least `Δ − d(y) + 1` neighbours of
  degree `Δ` other than `y`.
* `VizingAdj.critical_two_maxDegree_neighbours`: every vertex of a `Δ`-critical graph has at least
  two neighbours of degree `Δ`.
* `VizingAdj.multifan_lemma`: **the multifan lemma** (Stiebitz–Scheide–Toft–Favrholdt, Thm 2.1).
  Multifans are elementary and `x` is Kempe-linked to every fan vertex.
* `VizingAdj.kierstead_lemma`: **Kierstead's lemma** (1984). Kierstead paths whose interior
  vertices have degree below `Δ` are elementary.

Definitions: `IsPartialEdgeColouring`, `ColoursAllBut`, `IsFree`, `IsMultifan`, `IsKiersteadPath`
(partial edge colourings as symmetric functions `V → V → Option (Fin k)`).

## Build

Lean `v4.35.0-rc3`, Mathlib `v4.35.0-rc3`: `lake build`. Axioms: `propext`, `Classical.choice`,
`Quot.sound`.

## License

Apache 2.0. Author: Juan Pablo Traverso Gianini.
