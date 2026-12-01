/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import MVR4t.Containers
public import Mathlib.Data.Nat.Choose.Mul

/-!
# Random sampling of vertices (Section 4.2 of Mattheus–Verstraëte)

Instead of sampling every vertex with probability `p`, we average over the `k`-subsets `W` of the
vertex set: the average number of independent `t`-sets inside `W` is
`#indep · C(k,t) / C(n,t) ≤ #indep · (k/n)^t`. If this is `< 2`, some `W` contains at most one
independent `t`-set; deleting one of its vertices leaves at least `k - 1` vertices and no
independent `t`-set (`exists_sample`).
-/

@[expose] public section

namespace MVR4t

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma card_supersets (X I : Finset V) (hI : I ⊆ X) (k : ℕ) (hk : #I ≤ k) :
    #((powersetCard k X).filter (fun W => I ⊆ W)) = (#X - #I).choose (k - #I) := by
  rw [← card_sdiff_of_subset hI, ← card_powersetCard]
  apply card_nbij' (fun W => W \ I) (fun Z => Z ∪ I)
  · intro W hW
    rw [mem_coe, mem_filter, mem_powersetCard] at hW
    rw [mem_coe, mem_powersetCard]
    exact ⟨sdiff_subset_sdiff hW.1.1 le_rfl, by rw [card_sdiff_of_subset hW.2, hW.1.2]⟩
  · intro Z hZ
    rw [mem_coe, mem_powersetCard] at hZ
    rw [mem_coe, mem_filter, mem_powersetCard]
    refine ⟨⟨union_subset (hZ.1.trans sdiff_subset) hI, ?_⟩, subset_union_right⟩
    rw [card_union_of_disjoint (disjoint_of_subset_left hZ.1 sdiff_disjoint), hZ.2]
    omega
  · intro W hW
    rw [mem_coe, mem_filter] at hW
    simp only
    exact sdiff_union_of_subset hW.2
  · intro Z hZ
    rw [mem_coe, mem_powersetCard] at hZ
    simp only
    rw [union_sdiff_right, sdiff_eq_self_of_disjoint]
    exact disjoint_of_subset_left hZ.1 sdiff_disjoint

lemma descFactorial_mul_pow_le (k n t : ℕ) (hkn : k ≤ n) :
    k.descFactorial t * n ^ t ≤ n.descFactorial t * k ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    have h1 : (k - t) * n ≤ (n - t) * k := by
      rcases le_or_gt t k with h | h
      · have : (k - t) * n + t * n = (n - t) * k + t * k := by
          rw [← add_mul, Nat.sub_add_cancel h]
          rcases le_or_gt t n with h' | h'
          · rw [← add_mul, Nat.sub_add_cancel h', mul_comm]
          · omega
        have : t * k ≤ t * n := Nat.mul_le_mul_left _ hkn
        omega
      · rw [Nat.sub_eq_zero_of_le h.le, zero_mul]; exact Nat.zero_le _
    calc (k - t) * k.descFactorial t * (n ^ t * n)
        = ((k - t) * n) * (k.descFactorial t * n ^ t) := by ring
      _ ≤ ((n - t) * k) * (n.descFactorial t * k ^ t) := Nat.mul_le_mul h1 ih
      _ = (n - t) * n.descFactorial t * (k ^ t * k) := by ring

lemma choose_mul_pow_le (k n t : ℕ) (hkn : k ≤ n) :
    k.choose t * n ^ t ≤ n.choose t * k ^ t := by
  have h := descFactorial_mul_pow_le k n t hkn
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at h
  have hpos := Nat.factorial_pos t
  have : t.factorial * (k.choose t * n ^ t) ≤ t.factorial * (n.choose t * k ^ t) := by
    calc t.factorial * (k.choose t * n ^ t) = t.factorial * k.choose t * n ^ t := by ring
      _ ≤ t.factorial * n.choose t * k ^ t := h
      _ = t.factorial * (n.choose t * k ^ t) := by ring
  exact Nat.le_of_mul_le_mul_left this hpos

/-- **Sampling.** -/
theorem exists_sample (G : SimpleGraph V) (k t : ℕ) (ht : 1 ≤ t) (htk : t ≤ k)
    (hkn : k ≤ Fintype.card V)
    (hcount : (#(indepSets G t) : ℝ) * ((k : ℝ) / Fintype.card V) ^ t < 2) :
    ∃ W : Finset V, k - 1 ≤ #W ∧ ∀ I ⊆ W, #I = t → ∃ a ∈ I, ∃ b ∈ I, G.Adj a b := by
  set n := Fintype.card V with hn
  set c := #(indepSets G t) with hc
  have hnpos : 0 < n := lt_of_lt_of_le (lt_of_lt_of_le ht htk) hkn
  -- some `k`-set contains at most one independent `t`-set
  have hexW : ∃ W ∈ powersetCard k (univ : Finset V),
      #((indepSets G t).filter (fun I => I ⊆ W)) ≤ 1 := by
    by_contra hcon
    push_neg at hcon
    have hsum : ∑ W ∈ powersetCard k (univ : Finset V), #((indepSets G t).filter (fun I => I ⊆ W))
        = c * (n - t).choose (k - t) := by
      simp_rw [card_filter]
      rw [sum_comm]
      rw [hc, card_eq_sum_ones, sum_mul, one_mul]
      apply sum_congr rfl; intro I hI
      rw [← card_filter]
      have hIt : #I = t := (mem_filter.mp hI).2.1
      rw [← hIt, ← card_univ]
      exact card_supersets univ I (subset_univ _) k (hIt ▸ htk)
    have hlow : 2 * n.choose k ≤ c * (n - t).choose (k - t) := by
      rw [← hsum, ← card_univ, ← card_powersetCard, mul_comm, ← smul_eq_mul, ← sum_const]
      apply sum_le_sum; intro W hW; exact hcon W hW
    have hid := Nat.choose_mul (n := n) (k := k) (s := t) hkn htk
    have hpos : 0 < (n - t).choose (k - t) := Nat.choose_pos (by omega)
    have h2 : 2 * n.choose t ≤ c * k.choose t := by
      have : (n - t).choose (k - t) * (2 * n.choose t) ≤ (n - t).choose (k - t) * (c * k.choose t) :=
        by
        calc (n - t).choose (k - t) * (2 * n.choose t) = 2 * (n.choose t * (n - t).choose (k - t)) :=
              by ring
          _ = 2 * (n.choose k * k.choose t) := by rw [hid]
          _ = (2 * n.choose k) * k.choose t := by ring
          _ ≤ (c * (n - t).choose (k - t)) * k.choose t := Nat.mul_le_mul_right _ hlow
          _ = (n - t).choose (k - t) * (c * k.choose t) := by ring
      exact Nat.le_of_mul_le_mul_left this hpos
    have h3 := choose_mul_pow_le k n t hkn
    -- contradiction with `hcount`
    have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
    have hc' : (c : ℝ) * k ^ t < 2 * n ^ t := by
      rw [div_pow, mul_div_assoc', div_lt_iff₀ (by positivity)] at hcount
      exact hcount
    have h2R : (2 : ℝ) * n.choose t ≤ c * k.choose t := by exact_mod_cast h2
    have h3R : (k.choose t : ℝ) * n ^ t ≤ n.choose t * k ^ t := by exact_mod_cast h3
    have hchpos : (0 : ℝ) < n.choose t := by exact_mod_cast Nat.choose_pos (by omega)
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
    have : (2 : ℝ) * n.choose t * n ^ t < 2 * n.choose t * n ^ t := by
      calc (2 : ℝ) * n.choose t * n ^ t ≤ c * k.choose t * n ^ t :=
            mul_le_mul_of_nonneg_right h2R (by positivity)
        _ = c * (k.choose t * n ^ t) := by ring
        _ ≤ c * (n.choose t * k ^ t) := mul_le_mul_of_nonneg_left h3R hc0
        _ = n.choose t * (c * k ^ t) := by ring
        _ < n.choose t * (2 * n ^ t) := mul_lt_mul_of_pos_left hc' hchpos
        _ = 2 * n.choose t * n ^ t := by ring
    exact lt_irrefl _ this
  obtain ⟨W, hWk, hW1⟩ := hexW
  have hWcard : #W = k := (mem_powersetCard.mp hWk).2
  rcases Nat.lt_or_ge #((indepSets G t).filter (fun I => I ⊆ W)) 1 with h0 | h1
  · -- no independent `t`-set in `W`
    refine ⟨W, by omega, fun I hI hIt => ?_⟩
    by_contra hcon
    push_neg at hcon
    have : I ∈ (indepSets G t).filter (fun I => I ⊆ W) :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hIt, hcon⟩, hI⟩
    have := card_pos.mpr ⟨I, this⟩
    omega
  · -- exactly one: delete one of its vertices
    have hone : #((indepSets G t).filter (fun I => I ⊆ W)) = 1 := le_antisymm hW1 h1
    obtain ⟨I0, hI0⟩ := card_eq_one.mp hone
    have hI0mem : I0 ∈ (indepSets G t).filter (fun I => I ⊆ W) := by rw [hI0]; exact mem_singleton_self _
    have hI0t : #I0 = t := (mem_filter.mp (mem_filter.mp hI0mem).1).2.1
    obtain ⟨a, ha⟩ : I0.Nonempty := card_pos.mp (by omega)
    refine ⟨W.erase a, ?_, fun I hI hIt => ?_⟩
    · rw [card_erase_of_mem ((mem_filter.mp hI0mem).2 ha), hWcard]
    · by_contra hcon
      push_neg at hcon
      have hmem : I ∈ (indepSets G t).filter (fun I => I ⊆ W) :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hIt, hcon⟩, hI.trans (erase_subset _ _)⟩
      rw [hI0, mem_singleton] at hmem
      subst hmem
      exact (notMem_erase a W) (hI ha)

end MVR4t
