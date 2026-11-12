/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Overfull.VAL
public import Overfull.Kierstead

/-!
# Proofs of the statements in `VizingAdjChallenge.lean`

Thin wrapper over PALOMAR-2026-11-04-000009 (`Overfull.val`, `Overfull.multifan_elementary`,
`Overfull.kierstead_elementary`); the colourings below are turned into the partial edge colourings
`LeanPool.Vizing.PEC` of the Vizing entry by `toPEC`.

## Statements

The basic recolouring lemmas of edge-colouring theory, proved in PALOMAR-2026-11-04-000009
(`jtraverso/overfull-critical-graphs`), restated with Mathlib definitions only.

A colouring of `G − ab` with `k` colours is a symmetric function `col : V → V → Option (Fin k)`
(`none` = uncoloured) that colours only edges of `G`, is proper at every vertex, and colours every
edge except `ab`. A colour `γ` is *free* at `v` if no edge at `v` has colour `γ`.

* `vizing_adjacency_lemma` (Vizing 1965): if `G` is of class two and `G − xy` is
  `Δ(G)`-edge-colourable, then `x` has at least `Δ − d(y) + 1` neighbours of degree `Δ` other
  than `y`.
* `critical_two_maxDegree_neighbours`: every vertex of a `Δ`-critical graph has at least two
  neighbours of degree `Δ`.
* `multifan_lemma` (Stiebitz–Scheide–Toft–Favrholdt, Theorem 2.1): for a colouring of `G − x y₀`
  with `Δ(G)` colours of a class-two graph `G`, a multifan at `x` is elementary, and `x` is linked
  to each fan vertex by every Kempe chain of a colour free at `x` and a colour free there.
* `kierstead_lemma` (Kierstead 1984): the vertex set of a Kierstead path whose interior vertices
  `y₂, …, y_{L−2}` have degree below `Δ` is elementary.
-/

@[expose] public section

namespace VizingAdj

open SimpleGraph Finset

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- `col` is a proper partial edge colouring of `G`: symmetric, colours only edges of `G`, and no
two edges at a vertex get the same colour. -/
structure IsPartialEdgeColouring (G : SimpleGraph V) {k : ℕ} (col : V → V → Option (Fin k)) :
    Prop where
  symm : ∀ u v, col u v = col v u
  adj : ∀ u v γ, col u v = some γ → G.Adj u v
  proper : ∀ u v w γ, col u v = some γ → col u w = some γ → v = w

/-- `col` colours every edge of `G` except the edge `ab`. -/
structure ColoursAllBut (G : SimpleGraph V) {k : ℕ} (col : V → V → Option (Fin k)) (a b : V) :
    Prop where
  adj : G.Adj a b
  uncol : col a b = none
  total : ∀ u v, G.Adj u v → s(u, v) ≠ s(a, b) → col u v ≠ none

/-- The colour `γ` is free (missing) at `v`. -/
def IsFree {k : ℕ} (col : V → V → Option (Fin k)) (v : V) (γ : Fin k) : Prop :=
  ∀ u, col v u ≠ some γ

/-- A multifan at `x` with respect to the uncoloured edge `x (y 0)`, with vertices
`y 0, …, y (L − 1)`: each edge `x (y i)`, `i ≥ 1`, has a colour free at an earlier fan vertex. -/
structure IsMultifan (G : SimpleGraph V) {k : ℕ} (col : V → V → Option (Fin k)) (x : V) (L : ℕ)
    (y : ℕ → V) : Prop where
  pos : 0 < L
  uncol : col x (y 0) = none
  adj : ∀ i < L, G.Adj x (y i)
  inj : ∀ i < L, ∀ j < L, y i = y j → i = j
  step : ∀ i, 0 < i → i < L → ∃ j < i, ∃ γ, col x (y i) = some γ ∧ IsFree col (y j) γ

/-- A Kierstead path `y 0, …, y (L − 1)` for the uncoloured edge `(y 0) (y 1)`: each edge
`(y i) (y (i + 1))`, `i ≥ 1`, has a colour free at an earlier vertex of the path. -/
structure IsKiersteadPath (G : SimpleGraph V) {k : ℕ} (col : V → V → Option (Fin k)) (L : ℕ)
    (y : ℕ → V) : Prop where
  two : 2 ≤ L
  uncol : col (y 0) (y 1) = none
  adj : ∀ i, i + 1 < L → G.Adj (y i) (y (i + 1))
  inj : ∀ i < L, ∀ j < L, y i = y j → i = j
  step : ∀ i, 1 ≤ i → i + 1 < L →
    ∃ j < i, ∃ γ, col (y i) (y (i + 1)) = some γ ∧ IsFree col (y j) γ

/-- The partial edge colouring of the Vizing entry given by `col`. -/
def toPEC {G : SimpleGraph V} {k : ℕ} {col : V → V → Option (Fin k)}
    (hc : IsPartialEdgeColouring G col) : LeanPool.Vizing.PEC G (Fin k) :=
  ⟨col, hc.symm, fun h => hc.adj _ _ _ h, fun h1 h2 => hc.proper _ _ _ _ h1 h2⟩

/-- **Vizing's Adjacency Lemma** (Vizing 1965). If `G` is of class two and `G − xy` is
`Δ(G)`-edge-colourable, then `x` has at least `Δ − d(y) + 1` neighbours of degree `Δ` other
than `y`. -/
theorem vizing_adjacency_lemma (G : SimpleGraph V) [DecidableRel G.Adj] {x y : V}
    (hxy : G.Adj x y) (hclass : ¬ G.lineGraph.Colorable G.maxDegree)
    (hcol : (G.deleteEdges {s(x, y)}).lineGraph.Colorable G.maxDegree) :
    G.maxDegree + 1 ≤ G.degree y +
      #((G.neighborFinset x).filter fun z => z ≠ y ∧ G.degree z = G.maxDegree) := by
  obtain ⟨c, hcm⟩ := Overfull.exists_colMinus_of_colorable hxy hcol
  exact Overfull.val hclass hcm

/-- Every vertex of a `Δ`-critical graph (connected, of class two, every edge-deleted subgraph
`Δ(G)`-edge-colourable) has at least two neighbours of degree `Δ`. -/
theorem critical_two_maxDegree_neighbours (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hclass : ¬ G.lineGraph.Colorable G.maxDegree)
    (hcrit : ∀ e ∈ G.edgeSet, (G.deleteEdges {e}).lineGraph.Colorable G.maxDegree) (x : V) :
    2 ≤ #((G.neighborFinset x).filter fun z => G.degree z = G.maxDegree) := by
  classical
  -- `G` has an edge, since an edgeless graph is of class one
  have hedge : ∃ a b, G.Adj a b := by
    by_contra h
    push Not at h
    apply hclass
    have : IsEmpty G.edgeSet := ⟨fun ⟨e, he⟩ => by
      induction e using Sym2.ind with
      | _ a b => exact h a b he⟩
    exact Colorable.of_isEmpty _
  obtain ⟨a, b, hab⟩ := hedge
  -- `x` has a neighbour
  have hw : ∃ w, w ≠ x := by
    by_cases hax : a = x
    · exact ⟨b, fun h => hab.ne (hax.trans h.symm)⟩
    · exact ⟨a, hax⟩
  obtain ⟨w, hwx⟩ := hw
  obtain ⟨p⟩ := hconn.preconnected x w
  have hnb : ∃ y, G.Adj x y := by
    cases p with
    | nil => exact absurd rfl hwx
    | cons h _ => exact ⟨_, h⟩
  obtain ⟨y, hxy⟩ := hnb
  have hval := Overfull.val hclass
    (Overfull.exists_colMinus_of_colorable hxy (hcrit _ (G.mem_edgeSet.2 hxy))).choose_spec
  have hdy := G.degree_le_maxDegree y
  set A := (G.neighborFinset x).filter fun z => z ≠ y ∧ G.degree z = G.maxDegree
  set B := (G.neighborFinset x).filter fun z => G.degree z = G.maxDegree
  have hAB : A ⊆ B := fun z hz => by
    simp only [A, B, mem_filter] at hz ⊢
    exact ⟨hz.1, hz.2.2⟩
  by_cases hyd : G.degree y = G.maxDegree
  · have hyB : y ∈ B := by
      simp only [B, mem_filter, mem_neighborFinset]
      exact ⟨hxy, hyd⟩
    have hyA : y ∉ A := by simp [A]
    have hsub : insert y A ⊆ B := insert_subset hyB hAB
    have := card_le_card hsub
    rw [card_insert_of_notMem hyA] at this
    omega
  · have := card_le_card hAB
    omega

/-- **The multifan lemma** (Stiebitz–Scheide–Toft–Favrholdt, Theorem 2.1). Let `G` be of class
two and `col` a colouring of `G − x (y 0)` with `Δ(G)` colours. For a multifan `y` at `x`:
no colour is free both at `x` and at a fan vertex; no colour is free at two distinct fan
vertices; and for `α` free at `x` and `β` free at `y i`, `x` and `y i` are joined by a path whose
edges are coloured `α` or `β`. -/
theorem multifan_lemma (G : SimpleGraph V) [DecidableRel G.Adj]
    (hclass : ¬ G.lineGraph.Colorable G.maxDegree) {col : V → V → Option (Fin G.maxDegree)}
    (hc : IsPartialEdgeColouring G col) {x : V} {L : ℕ} {y : ℕ → V}
    (hall : ColoursAllBut G col x (y 0)) (hF : IsMultifan G col x L y) :
    (∀ i < L, ∀ γ, IsFree col x γ → ¬ IsFree col (y i) γ) ∧
    (∀ i < L, ∀ j < L, i ≠ j → ∀ γ, IsFree col (y i) γ → ¬ IsFree col (y j) γ) ∧
    (∀ i < L, ∀ α β, IsFree col x α → IsFree col (y i) β →
      Relation.ReflTransGen (fun u v => u ≠ v ∧ (col u v = some α ∨ col u v = some β))
        x (y i)) := by
  have h := Overfull.multifan_elementary hclass L (toPEC hc) x y
    ⟨hall.adj, hall.uncol, hall.total⟩ ⟨hF.pos, hF.uncol, hF.adj, hF.inj, hF.step⟩
  refine ⟨h.1, h.2.1, fun i hi α β hα hβ => ?_⟩
  exact (SimpleGraph.reachable_iff_reflTransGen _ _).1 (h.2.2 i hi α β hα hβ)

/-- **Kierstead's lemma** (Kierstead 1984). Let `G` be of class two and `col` a colouring of
`G − (y 0) (y 1)` with `Δ(G)` colours. If the interior vertices `y 2, …, y (L − 2)` of a
Kierstead path `y` have degree less than `Δ`, then no colour is free at two distinct vertices of
the path. -/
theorem kierstead_lemma (G : SimpleGraph V) [DecidableRel G.Adj]
    (hclass : ¬ G.lineGraph.Colorable G.maxDegree) {col : V → V → Option (Fin G.maxDegree)}
    (hc : IsPartialEdgeColouring G col) {L : ℕ} {y : ℕ → V}
    (hall : ColoursAllBut G col (y 0) (y 1)) (hK : IsKiersteadPath G col L y)
    (hdeg : ∀ m, 2 ≤ m → m + 1 < L → G.degree (y m) < G.maxDegree) :
    ∀ i j, i < j → j < L → ∀ θ, IsFree col (y i) θ → ¬ IsFree col (y j) θ := by
  exact Overfull.kierstead_elementary hclass L (toPEC hc) y
    ⟨hall.adj, hall.uncol, hall.total⟩ ⟨hK.two, hK.uncol, hK.adj, hK.inj, hK.step⟩ hdeg

end VizingAdj
