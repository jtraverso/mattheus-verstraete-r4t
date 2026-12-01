/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import MVR4t.Graph

/-!
# From `m`-sets to all larger sets (proof of Theorem 3, Section 3.2)

If every `m`-subset of `X` spans at least `T` ordered adjacent pairs, then averaging over the
`m`-subsets of `X` gives `T · |X|(|X| - 1) ≤ m(m - 1) · adjCnt G X` (`adjCnt_large`).
-/

@[expose] public section

namespace MVR4t

open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V]

lemma card_powersetCard_pair (X : Finset V) {a b : V} (ha : a ∈ X) (hb : b ∈ X) (hab : a ≠ b)
    (m : ℕ) (hm : 2 ≤ m) :
    #((powersetCard m X).filter (fun Y => a ∈ Y ∧ b ∈ Y)) = (#X - 2).choose (m - 2) := by
  have hsub : ({a, b} : Finset V) ⊆ X := by
    intro x hx; rw [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
  have hcard2 : #({a, b} : Finset V) = 2 := card_pair hab
  rw [← hcard2, ← card_sdiff_of_subset hsub, ← card_powersetCard]
  apply card_nbij' (fun Y => Y \ {a, b}) (fun Z => Z ∪ {a, b})
  · intro Y hY
    rw [mem_coe, mem_filter, mem_powersetCard] at hY
    rw [mem_coe, mem_powersetCard]
    refine ⟨sdiff_subset_sdiff hY.1.1 le_rfl, ?_⟩
    have hab' : ({a, b} : Finset V) ⊆ Y := by
      intro x hx; rw [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hY.2.1
      · exact hY.2.2
    rw [card_sdiff_of_subset hab', hY.1.2, hcard2]
  · intro Z hZ
    rw [mem_coe, mem_powersetCard] at hZ
    rw [mem_coe, mem_filter, mem_powersetCard]
    refine ⟨⟨union_subset (hZ.1.trans sdiff_subset) hsub, ?_⟩, ?_, ?_⟩
    · rw [card_union_of_disjoint (disjoint_of_subset_left hZ.1 sdiff_disjoint), hZ.2, hcard2]
      omega
    · exact mem_union_right _ (by simp)
    · exact mem_union_right _ (by simp)
  · intro Y hY
    rw [mem_coe, mem_filter] at hY
    simp only
    rw [sdiff_union_of_subset]
    intro x hx; rw [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hY.2.1
    · exact hY.2.2
  · intro Z hZ
    rw [mem_coe, mem_powersetCard] at hZ
    simp only
    rw [union_sdiff_right, sdiff_eq_self_of_disjoint]
    exact disjoint_of_subset_left hZ.1 sdiff_disjoint

lemma sum_adjCnt_powersetCard (G : SimpleGraph V) (X : Finset V) (m : ℕ) (hm : 2 ≤ m) :
    ∑ Y ∈ powersetCard m X, adjCnt G Y = adjCnt G X * (#X - 2).choose (m - 2) := by
  have hY : ∀ Y ∈ powersetCard m X, adjCnt G Y =
      ∑ l ∈ X, ∑ l' ∈ X, if G.Adj l l' ∧ l ∈ Y ∧ l' ∈ Y then 1 else 0 := by
    intro Y hYm
    have hsub := (mem_powersetCard.mp hYm).1
    unfold adjCnt
    rw [← sum_filter]
    have : X.filter (fun l => l ∈ Y) = Y := by
      ext x; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
    have e : ∀ l ∈ X, (∑ l' ∈ X, if G.Adj l l' ∧ l ∈ Y ∧ l' ∈ Y then 1 else 0) =
        if l ∈ Y then ∑ l' ∈ Y, if G.Adj l l' then 1 else 0 else 0 := by
      intro l _
      by_cases hl : l ∈ Y
      · rw [if_pos hl, ← this, sum_filter]
        apply sum_congr rfl; intro l' _
        by_cases h1 : G.Adj l l' <;> by_cases h2 : l' ∈ Y <;> simp [h1, h2, hl]
      · rw [if_neg hl]; apply sum_eq_zero; intro l' _; simp [hl]
    rw [sum_congr rfl e, ← sum_filter, this]
  rw [sum_congr rfl hY, sum_comm]
  unfold adjCnt
  rw [sum_mul]
  apply sum_congr rfl; intro l hl
  rw [sum_comm, sum_mul]
  apply sum_congr rfl; intro l' hl'
  rw [← card_filter]
  by_cases hadj : G.Adj l l'
  · rw [if_pos hadj, one_mul]
    rw [← card_powersetCard_pair X hl hl' (G.ne_of_adj hadj) m hm]
    congr 1; apply filter_congr; intro Y _; simp [hadj]
  · rw [if_neg hadj, zero_mul, card_eq_zero, filter_eq_empty_iff]
    intro Y _ h; exact hadj h.1

lemma choose_mul_identity (a b : ℕ) :
    (a + 2).choose (b + 2) * ((b + 2) * (b + 1)) = a.choose b * ((a + 2) * (a + 1)) := by
  have h1 := Nat.succ_mul_choose_eq (a + 1) (b + 1)
  have h2 := Nat.succ_mul_choose_eq a b
  calc (a + 2).choose (b + 2) * ((b + 2) * (b + 1))
      = ((a + 2).choose (b + 2) * (b + 2)) * (b + 1) := by ring
    _ = ((a + 2) * (a + 1).choose (b + 1)) * (b + 1) := by rw [← h1]
    _ = (a + 2) * ((a + 1).choose (b + 1) * (b + 1)) := by ring
    _ = (a + 2) * ((a + 1) * a.choose b) := by rw [← h2]
    _ = a.choose b * ((a + 2) * (a + 1)) := by ring

/-- **Averaging over `m`-subsets.** -/
theorem adjCnt_large (G : SimpleGraph V) (m T : ℕ) (hm : 2 ≤ m)
    (hgood : ∀ Y : Finset V, #Y = m → T ≤ adjCnt G Y) (X : Finset V) (hX : m ≤ #X) :
    T * (#X * (#X - 1)) ≤ adjCnt G X * (m * (m - 1)) := by
  obtain ⟨b, rfl⟩ : ∃ b, m = b + 2 := ⟨m - 2, by omega⟩
  obtain ⟨a, ha⟩ : ∃ a, #X = a + 2 := ⟨#X - 2, by omega⟩
  have hsum := sum_adjCnt_powersetCard G X (b + 2) hm
  have hlow : (#X).choose (b + 2) * T ≤ ∑ Y ∈ powersetCard (b + 2) X, adjCnt G Y := by
    rw [← card_powersetCard, ← smul_eq_mul, ← sum_const]
    apply sum_le_sum; intro Y hY; exact hgood Y (mem_powersetCard.mp hY).2
  rw [hsum, ha] at hlow
  simp only [Nat.add_sub_cancel] at hlow
  have hid := choose_mul_identity a b
  have hpos : 0 < a.choose b := Nat.choose_pos (by omega)
  rw [ha]
  simp only [Nat.add_sub_cancel, show a + 2 - 1 = a + 1 by omega, show b + 2 - 1 = b + 1 by omega]
  have key : a.choose b * (T * ((a + 2) * (a + 1))) ≤
      a.choose b * (adjCnt G X * ((b + 2) * (b + 1))) := by
    calc a.choose b * (T * ((a + 2) * (a + 1))) = T * (a.choose b * ((a + 2) * (a + 1))) := by
          ring
      _ = T * ((a + 2).choose (b + 2) * ((b + 2) * (b + 1))) := by rw [hid]
      _ = ((a + 2).choose (b + 2) * T) * ((b + 2) * (b + 1)) := by ring
      _ ≤ (adjCnt G X * a.choose b) * ((b + 2) * (b + 1)) := Nat.mul_le_mul_right _ hlow
      _ = a.choose b * (adjCnt G X * ((b + 2) * (b + 1))) := by ring
  exact Nat.le_of_mul_le_mul_left key hpos

end MVR4t
