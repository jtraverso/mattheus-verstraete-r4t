/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# The random block graph of a partial linear space (Section 3 of Mattheus–Verstraëte)

`inc : P → L → Prop` is an incidence relation between points and lines. For a colouring
`χ : P → Finset L` (at each point `p`, the side `A_p` of a bipartition of the lines through `p`),
`colGraph inc χ` joins two distinct lines when they meet at a point `p` and lie on different sides
of the bipartition at `p`: it is the union over the points of complete bipartite graphs.

* `colGraph_cliqueFree`: if two lines meet in at most one point and there is no O'Nan
  configuration, the graph is `K₄`-free for every `χ` (Proposition 2.iv plus the bipartite
  replacement).
* `wsum_le_adjCount`: the number of ordered adjacent pairs inside `X` is at least the sum over the
  points of `2 |A_p ∩ X_p| |X_p \ A_p|`, where `X_p` are the lines of `X` through `p`.
-/

@[expose] public section

namespace MVR4t

open Finset SimpleGraph
open scoped Classical

variable {P L : Type*} [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]
variable (inc : P → L → Prop)

/-- Two distinct lines meet in at most one point. -/
def UniqueInter : Prop :=
  ∀ ⦃p p' : P⦄ ⦃l l' : L⦄, inc p l → inc p' l → inc p l' → inc p' l' → p = p' ∨ l = l'

/-- No O'Nan configuration: no four lines pairwise meeting with no point on three of them. -/
def NoONan : Prop :=
  ∀ (l : Fin 4 → L) (p : Fin 4 → Fin 4 → P), Function.Injective l →
    (∀ i j, i ≠ j → inc (p i j) (l i) ∧ inc (p i j) (l j)) →
    (∀ i j k, i ≠ j → i ≠ k → j ≠ k → p i j ≠ p i k) → False

/-- The union over the points `p` of the complete bipartite graphs with sides `χ p` and its
complement on the lines through `p`. -/
def colGraph (χ : P → Finset L) : SimpleGraph L where
  Adj l m := l ≠ m ∧ ∃ p, inc p l ∧ inc p m ∧ (l ∈ χ p ↔ m ∉ χ p)
  symm := ⟨fun l m ⟨hne, p, h1, h2, h3⟩ => ⟨hne.symm, p, h2, h1, by tauto⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {inc}

/-- **The random block graph is `K₄`-free.** -/
theorem colGraph_cliqueFree (hU : UniqueInter inc) (hO : NoONan inc) (χ : P → Finset L) :
    (colGraph inc χ).CliqueFree 4 := by
  rw [cliqueFree_iff_isEmpty_copy_top_fin]
  refine ⟨fun f => ?_⟩
  have hadj : ∀ i j : Fin 4, i ≠ j → (colGraph inc χ).Adj (f i) (f j) :=
    fun i j h => f.toHom.map_adj (by simpa using h)
  have hex : ∀ i j : Fin 4, ∃ p, i ≠ j →
      inc p (f i) ∧ inc p (f j) ∧ (f i ∈ χ p ↔ f j ∉ χ p) := by
    intro i j
    by_cases h : i = j
    · obtain ⟨-, p, -⟩ := hadj 0 1 (by decide)
      exact ⟨p, fun h' => absurd h h'⟩
    · obtain ⟨-, p, hp⟩ := hadj i j h
      exact ⟨p, fun _ => hp⟩
  choose p hp using hex
  apply hO (fun i => f i) p f.injective (fun i j h => ⟨(hp i j h).1, (hp i j h).2.1⟩)
  intro i j k hij hik hjk heq
  have h1 := hp i j hij
  have h2 := hp i k hik
  have h3 := hp j k hjk
  rw [heq] at h1
  rcases hU h1.2.1 h3.1 h2.2.1 h3.2.1 with h | h
  · rw [h] at h1 h2
    tauto
  · exact hjk (f.injective h)

/-- Ordered adjacent pairs inside `X` (twice the number of edges of `G[X]`). -/
noncomputable def adjCnt {V : Type*} (G : SimpleGraph V) (X : Finset V) : ℕ :=
  ∑ l ∈ X, ∑ m ∈ X, if G.Adj l m then 1 else 0

variable (inc) in
/-- The lines of `X` through `p`. -/
noncomputable def lineSet (X : Finset L) (p : P) : Finset L := X.filter (fun l => inc p l)

variable (inc) in
/-- Ordered pairs of lines through `p` in `X` separated by the bipartition `A` at `p`. -/
noncomputable def wpt (X : Finset L) (p : P) (A : Finset L) : ℕ :=
  2 * #(lineSet inc X p ∩ A) * #(lineSet inc X p \ A)

lemma wpt_eq_sum (X : Finset L) (p : P) (A : Finset L) :
    wpt inc X p A = ∑ l ∈ X, ∑ m ∈ X,
      if inc p l ∧ inc p m ∧ (l ∈ A ↔ m ∉ A) then 1 else 0 := by
  set Y := lineSet inc X p with hY
  have hinner : ∀ l ∈ X, (∑ m ∈ X, if inc p l ∧ inc p m ∧ (l ∈ A ↔ m ∉ A) then 1 else 0) =
      if inc p l then (if l ∈ A then #(Y \ A) else #(Y ∩ A)) else 0 := by
    intro l _
    by_cases hl : inc p l
    · rw [if_pos hl]
      rw [← card_filter]
      by_cases hA : l ∈ A
      · rw [if_pos hA]; congr 1; ext m
        simp [hY, lineSet, hl, hA] <;> tauto
      · rw [if_neg hA]; congr 1; ext m
        simp [hY, lineSet, hl, hA] <;> tauto
    · rw [if_neg hl]
      apply sum_eq_zero; intro m _; rw [if_neg (by tauto)]
  rw [sum_congr rfl hinner, ← sum_filter]
  change _ = ∑ l ∈ Y, _
  rw [sum_ite, sum_const, sum_const, smul_eq_mul, smul_eq_mul, filter_mem_eq_inter]
  have : Y.filter (fun l => l ∉ A) = Y \ A := by ext; simp
  rw [this, inter_comm A Y, wpt, ← hY]
  ring

/-- **Edges inside `X` dominate the clique contributions.** -/
theorem wsum_le_adjCount (hU : UniqueInter inc) (χ : P → Finset L) (X : Finset L)
    (U : Finset P) : ∑ p ∈ U, wpt inc X p (χ p) ≤ adjCnt (colGraph inc χ) X := by
  calc ∑ p ∈ U, wpt inc X p (χ p) ≤ ∑ p, wpt inc X p (χ p) :=
        sum_le_sum_of_subset (subset_univ U)
    _ = ∑ l ∈ X, ∑ m ∈ X, ∑ p,
          if inc p l ∧ inc p m ∧ (l ∈ χ p ↔ m ∉ χ p) then 1 else 0 := by
        simp_rw [wpt_eq_sum]
        rw [sum_comm]; apply sum_congr rfl; intro l _; rw [sum_comm]
    _ ≤ adjCnt (colGraph inc χ) X := by
        unfold adjCnt
        apply sum_le_sum; intro l _; apply sum_le_sum; intro m _
        rw [← card_filter]
        by_cases hadj : (colGraph inc χ).Adj l m
        · rw [if_pos hadj, card_le_one]
          intro a ha b hb
          simp only [mem_filter, mem_univ, true_and] at ha hb
          rcases hU ha.1 hb.1 ha.2.1 hb.2.1 with h | h
          · exact h
          · exact absurd h hadj.1
        · rw [if_neg hadj, Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
          intro a _ ha
          apply hadj
          refine ⟨?_, a, ha⟩
          rintro rfl
          tauto

end MVR4t
