/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import MVR4t.Chernoff
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Clique structure of a set of lines (Lemmas 1 and 2 of Mattheus–Verstraëte)

For a set `X` of lines, `s_p = |X_p|` is the number of lines of `X` through the point `p`.

* `sum_sz`: `∑_p s_p = (q + 1)|X|` when every line has `q + 1` points.
* `large_bound` (Lemma 2, (5)): if `2|X| ≤ B²` then the points with `s_p > B` have
  `∑ s_p ≤ 2|X|` (Cauchy–Schwarz and "two points span at most one line").
* `exists_good_U` (Lemma 1, with the paper's constants replaced by ours: `m = 256 q²`,
  small cliques `2 ≤ s_p ≤ 2^14 ℓ`, medium cliques `2^14 ℓ < s_p ≤ 32 q`): for `|X| = m` there
  is a family `U` of points, all of clique size between `2` and `c`, with
  `E = ∑_{p ∈ U} s_p (s_p - 1) ≥ 2048 q³` and `E ≥ 64 c ℓ m`.
-/

@[expose] public section

namespace MVR4t

open Finset
open scoped Classical

variable {P L : Type*} [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]
variable {inc : P → L → Prop}

lemma sum_sz (q : ℕ) (hline : ∀ l, #(univ.filter (fun p => inc p l)) = q + 1) (X : Finset L) :
    ∑ p, sz inc X p = (q + 1) * #X := by
  simp only [sz, lineSet, card_filter]
  rw [sum_comm]
  simp_rw [← card_filter, hline]
  rw [sum_const, smul_eq_mul, mul_comm]

/-- **Lemma 2, (5).** -/
theorem large_bound (hU : UniqueInter inc) (X : Finset L) (B : ℕ) (hB : 2 * #X ≤ B ^ 2) :
    ∑ p ∈ univ.filter (fun p => B < sz inc X p), sz inc X p ≤ 2 * #X := by
  set G := univ.filter (fun p => B < sz inc X p) with hG
  set v := ∑ p ∈ G, sz inc X p with hv
  set d : L → ℕ := fun l => #(G.filter (fun p => inc p l)) with hd
  have h1 : ∑ l ∈ X, d l = v := by
    simp only [hd, hv, sz, lineSet, card_filter]
    rw [sum_comm]
  have h2 : ∑ l ∈ X, d l ^ 2 ≤ v + #G ^ 2 := by
    have hoff : ∀ l, d l ^ 2 = d l + #((G.filter (fun p => inc p l)).offDiag) := by
      intro l
      simp only [hd]
      rw [offDiag_card, Nat.add_sub_cancel' (Nat.le_mul_self _), sq]
    simp_rw [hoff]
    rw [sum_add_distrib, h1]
    apply Nat.add_le_add_left
    calc ∑ l ∈ X, #((G.filter (fun p => inc p l)).offDiag)
        = ∑ l ∈ X, ∑ pp ∈ G.offDiag, if inc pp.1 l ∧ inc pp.2 l then 1 else 0 := by
          apply sum_congr rfl; intro l _
          rw [← card_filter]; congr 1; ext ⟨a, b⟩
          simp only [mem_offDiag, mem_filter]; tauto
      _ = ∑ pp ∈ G.offDiag, ∑ l ∈ X, if inc pp.1 l ∧ inc pp.2 l then 1 else 0 := sum_comm
      _ ≤ ∑ _pp ∈ G.offDiag, 1 := by
          apply sum_le_sum; intro pp hpp
          rw [← card_filter, card_le_one]
          intro a ha b hb
          simp only [mem_filter] at ha hb
          rcases hU ha.2.1 ha.2.2 hb.2.1 hb.2.2 with h | h
          · exact absurd h (mem_offDiag.mp hpp).2.2
          · exact h
      _ = #G.offDiag := by rw [sum_const, smul_eq_mul, mul_one]
      _ ≤ #G ^ 2 := by rw [offDiag_card, sq]; exact Nat.sub_le _ _
  have h3 : v ^ 2 ≤ #X * ∑ l ∈ X, d l ^ 2 := by
    rw [← h1]; exact sq_sum_le_card_mul_sum_sq
  have h4 : B * #G ≤ v := by
    rw [hv, mul_comm, ← smul_eq_mul, ← sum_const]
    apply sum_le_sum; intro p hp
    rw [hG, mem_filter] at hp; exact hp.2.le
  -- arithmetic
  have h5 : 2 * #X * #G ^ 2 ≤ v ^ 2 := by
    calc 2 * #X * #G ^ 2 ≤ B ^ 2 * #G ^ 2 := Nat.mul_le_mul_right _ hB
      _ = (B * #G) ^ 2 := by ring
      _ ≤ v ^ 2 := Nat.pow_le_pow_left h4 2
  have h6 : v ^ 2 ≤ 2 * #X * v := by
    have := Nat.mul_le_mul_left #X h2
    nlinarith
  rcases Nat.eq_zero_or_pos v with h0 | hpos
  · rw [h0]; exact Nat.zero_le _
  · rw [sq] at h6
    exact Nat.le_of_mul_le_mul_right (by linarith) hpos

/-- Parameters: `m = 256 q²`, small threshold `2^14 ℓ`, large threshold `32 q`. -/
theorem exists_good_U (hU : UniqueInter inc) (q ℓ : ℕ)
    (hline : ∀ l, #(univ.filter (fun p => inc p l)) = q + 1) (hP : Fintype.card P ≤ q ^ 3)
    (hℓ : 1 ≤ ℓ) (hqℓ : 2 ^ 20 * ℓ ^ 2 ≤ q) (X : Finset L) (hX : #X = 256 * q ^ 2) :
    ∃ U : Finset P, ∃ c : ℕ, 4 ≤ c ∧ (∀ p ∈ U, 2 ≤ sz inc X p ∧ sz inc X p ≤ c) ∧
      2048 * q ^ 3 ≤ ∑ p ∈ U, sz inc X p * (sz inc X p - 1) ∧
      64 * c * ℓ * (256 * q ^ 2) ≤ ∑ p ∈ U, sz inc X p * (sz inc X p - 1) := by
  set s := sz inc X with hs
  set θ := 2 ^ 14 * ℓ with hθ
  set B := 32 * q with hB
  have hℓ2 : 1 ≤ ℓ ^ 2 := Nat.one_le_pow _ _ hℓ
  have hq : 2 ^ 20 ≤ q := le_trans (by nlinarith) hqℓ
  have hθ2 : 2 ≤ θ := by rw [hθ]; nlinarith
  have hθB : θ < B := by
    rw [hθ, hB]
    have : ℓ ≤ ℓ ^ 2 := by nlinarith
    nlinarith
  set S := univ.filter (fun p => 2 ≤ s p ∧ s p ≤ θ) with hS
  set M := univ.filter (fun p => θ < s p ∧ s p ≤ B) with hM
  set G := univ.filter (fun p => B < s p) with hG
  set O := univ.filter (fun p => s p < 2) with hO
  have hsplit : ∑ p, s p = ∑ p ∈ O, s p + ∑ p ∈ S, s p + ∑ p ∈ M, s p + ∑ p ∈ G, s p := by
    simp only [hO, hS, hM, hG, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl; intro p _
    split_ifs <;> omega
  have htot : ∑ p, s p = (q + 1) * (256 * q ^ 2) := by rw [hs, sum_sz q hline, hX]
  have hOle : ∑ p ∈ O, s p ≤ q ^ 3 := by
    calc ∑ p ∈ O, s p ≤ ∑ _p ∈ O, 1 := by
          apply sum_le_sum; intro p hp; rw [hO, mem_filter] at hp; omega
      _ ≤ Fintype.card P := by rw [sum_const, smul_eq_mul, mul_one]; exact card_le_univ _
      _ ≤ q ^ 3 := hP
  have hGle : ∑ p ∈ G, s p ≤ 2 * (256 * q ^ 2) := by
    rw [← hX]
    apply large_bound hU X B
    rw [hX, hB]; nlinarith
  have hSM : 128 * q ^ 3 ≤ ∑ p ∈ S, s p + ∑ p ∈ M, s p := by
    have hq3 : 512 * q ^ 2 + 256 * q ^ 2 ≤ 127 * q ^ 3 := by nlinarith
    nlinarith
  by_cases hcase : 64 * q ^ 3 ≤ ∑ p ∈ S, s p
  · -- small cliques
    refine ⟨S, θ, le_trans (show 4 ≤ 2 ^ 14 * 1 by norm_num) (Nat.mul_le_mul_left (2 ^ 14) hℓ), fun p hp => ?_, ?_⟩
    · rw [hS, mem_filter] at hp; exact hp.2
    have hcard : #S ≤ q ^ 3 := (card_le_univ _).trans hP
    have hcs : (∑ p ∈ S, s p) ^ 2 ≤ #S * ∑ p ∈ S, s p ^ 2 := sq_sum_le_card_mul_sum_sq
    have hsq : 4096 * q ^ 3 ≤ ∑ p ∈ S, s p ^ 2 := by
      have hq3 : 0 < q ^ 3 := by positivity
      have h1 : (64 * q ^ 3) ^ 2 ≤ q ^ 3 * ∑ p ∈ S, s p ^ 2 :=
        (Nat.pow_le_pow_left hcase 2).trans (hcs.trans (Nat.mul_le_mul_right _ hcard))
      have h2 : q ^ 3 * (4096 * q ^ 3) ≤ q ^ 3 * ∑ p ∈ S, s p ^ 2 := by nlinarith
      exact Nat.le_of_mul_le_mul_left h2 hq3
    have hid : ∑ p ∈ S, s p * (s p - 1) + ∑ p ∈ S, s p = ∑ p ∈ S, s p ^ 2 := by
      rw [← sum_add_distrib]; apply sum_congr rfl; intro p hp
      rw [hS, mem_filter] at hp
      obtain ⟨k, hk⟩ : ∃ k, s p = k + 1 := ⟨s p - 1, by omega⟩
      rw [hk, Nat.add_sub_cancel]; ring
    have hSle : ∑ p ∈ S, s p ≤ (q + 1) * (256 * q ^ 2) := by
      rw [← htot]; exact sum_le_sum_of_subset (subset_univ _)
    have hE : 3584 * q ^ 3 ≤ ∑ p ∈ S, s p * (s p - 1) := by
      have : 256 * q ^ 2 ≤ 256 * q ^ 3 := by nlinarith
      nlinarith
    constructor
    · linarith
    · have : 64 * θ * ℓ * (256 * q ^ 2) ≤ 3584 * q ^ 3 := by
        rw [hθ]
        have h1 : 64 * (2 ^ 14 * ℓ) * ℓ * (256 * q ^ 2) = 2 ^ 28 * ℓ ^ 2 * q ^ 2 := by ring
        rw [h1]
        have h2 : 2 ^ 28 * ℓ ^ 2 ≤ 3584 * q := by nlinarith
        calc 2 ^ 28 * ℓ ^ 2 * q ^ 2 ≤ 3584 * q * q ^ 2 := Nat.mul_le_mul_right _ h2
          _ = 3584 * q ^ 3 := by ring
      linarith
  · -- medium cliques
    have hcaseM : 64 * q ^ 3 ≤ ∑ p ∈ M, s p := by have := not_le.mp hcase; linarith
    refine ⟨M, B, le_trans (show 4 ≤ 32 * 1 by norm_num) (Nat.mul_le_mul_left 32 (le_trans (show 1 ≤ 2 ^ 20 by norm_num) hq)),
      fun p hp => ?_, ?_⟩
    · rw [hM, mem_filter] at hp; exact ⟨by omega, hp.2.2⟩
    have hE : θ * ∑ p ∈ M, s p ≤ ∑ p ∈ M, s p * (s p - 1) := by
      rw [mul_sum]; apply sum_le_sum; intro p hp
      rw [hM, mem_filter] at hp
      rw [mul_comm]; apply Nat.mul_le_mul_left; omega
    have hE2 : 2 ^ 20 * ℓ * q ^ 3 ≤ ∑ p ∈ M, s p * (s p - 1) := by
      refine le_trans ?_ hE
      rw [hθ]
      calc 2 ^ 20 * ℓ * q ^ 3 = 2 ^ 14 * ℓ * (64 * q ^ 3) := by ring
        _ ≤ 2 ^ 14 * ℓ * ∑ p ∈ M, s p := Nat.mul_le_mul_left _ hcaseM
    constructor
    · have : 2048 * q ^ 3 ≤ 2 ^ 20 * ℓ * q ^ 3 :=
        Nat.mul_le_mul_right _ (le_trans (show 2048 ≤ 2 ^ 20 * 1 by norm_num) (Nat.mul_le_mul_left (2 ^ 20) hℓ))
      exact this.trans hE2
    · have e : 64 * (32 * q) * ℓ * (256 * q ^ 2) = 2 ^ 19 * ℓ * q ^ 3 := by ring
      have : 64 * B * ℓ * (256 * q ^ 2) ≤ 2 ^ 20 * ℓ * q ^ 3 := by
        rw [hB, e]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))
      exact this.trans hE2

end MVR4t
