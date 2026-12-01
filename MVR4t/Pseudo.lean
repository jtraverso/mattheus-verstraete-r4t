/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import MVR4t.CliqueLemma
public import Mathlib.Algebra.BigOperators.Field

/-!
# Pseudorandomness of the random block graph (Lemma 3 and Theorem 3 of Mattheus–Verstraëte)

* `card_bad_le` (Lemma 3): for a set `X` of `m = 256 q²` lines, at most a fraction
  `exp(-4 ℓ m)` of the colourings give fewer than `512 q³ = m² / (128 q)` ordered adjacent pairs
  inside `X`.
* `exists_good_coloring`: if moreover there are at most `2^{4ℓ}` lines, a union bound over the
  `m`-sets gives a colouring in which every `m`-set spans at least `512 q³` ordered adjacent pairs.
-/

@[expose] public section

namespace MVR4t

open Finset Real
open scoped Classical

variable {P L : Type*} [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]
variable {inc : P → L → Prop}

/-- **Lemma 3.** -/
theorem card_bad_le (hU : UniqueInter inc) (q ℓ : ℕ)
    (hline : ∀ l, #(univ.filter (fun p => inc p l)) = q + 1) (hP : Fintype.card P ≤ q ^ 3)
    (hℓ : 1 ≤ ℓ) (hqℓ : 2 ^ 20 * ℓ ^ 2 ≤ q) (X : Finset L) (hX : #X = 256 * q ^ 2) :
    (#(univ.filter (fun χ : P → Finset L => adjCnt (colGraph inc χ) X < 512 * q ^ 3)) : ℝ) ≤
      (2 : ℝ) ^ (Fintype.card L * Fintype.card P) * exp (-(4 * ℓ * (256 * q ^ 2) : ℝ)) := by
  obtain ⟨U, c, hc4, hUc, hE1, hE2⟩ := exists_good_U hU q ℓ hline hP hℓ hqℓ X hX
  set E := ∑ p ∈ U, sz inc X p * (sz inc X p - 1) with hEdef
  set lam : ℝ := 1 / (2 * c) with hlam
  have hcR : (4 : ℝ) ≤ c := by exact_mod_cast hc4
  have hcpos : (0 : ℝ) < c := by linarith
  have hlam0 : 0 ≤ lam := by positivity
  have hlam8 : lam ≤ 1 / 8 := by
    rw [hlam, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hsub : univ.filter (fun χ : P → Finset L => adjCnt (colGraph inc χ) X < 512 * q ^ 3) ⊆
      univ.filter (fun χ : P → Finset L =>
        (∑ p ∈ U, (wpt inc X p (χ p) : ℝ)) ≤ (E : ℝ) / 4) := by
    intro χ hχ
    rw [mem_filter] at hχ ⊢
    refine ⟨hχ.1, ?_⟩
    have h1 := wsum_le_adjCount hU χ X U
    have h2 : (∑ p ∈ U, wpt inc X p (χ p) : ℕ) * 4 ≤ E := by linarith
    rw [← Nat.cast_sum, le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
    exact_mod_cast h2
  have hsmall : ∀ p ∈ U, 2 * lam * (sz inc X p : ℝ) ≤ 1 := by
    intro p hp
    have : (sz inc X p : ℝ) ≤ c := by exact_mod_cast (hUc p hp).2
    rw [hlam]
    calc 2 * (1 / (2 * (c : ℝ))) * (sz inc X p : ℝ) = (sz inc X p : ℝ) / c := by
          field_simp
      _ ≤ 1 := by rw [div_le_one hcpos]; exact this
  have hchern := card_low_le X U lam ((E : ℝ) / 4) hlam0 hsmall
  -- the two sums
  have hs1 : ∑ p ∈ U, ((sz inc X p : ℝ) * (sz inc X p - 1) / 2) = (E : ℝ) / 2 := by
    rw [hEdef, Nat.cast_sum, sum_div]
    apply sum_congr rfl; intro p hp
    have h2 := (hUc p hp).1
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ sz inc X p), Nat.cast_one]
  have hs2 : ∑ p ∈ U, (sz inc X p : ℝ) ^ 2 ≤ 2 * (E : ℝ) := by
    rw [hEdef, Nat.cast_sum, mul_sum]
    apply sum_le_sum; intro p hp
    have h2 := (hUc p hp).1
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ sz inc X p), Nat.cast_one]
    have : (2 : ℝ) ≤ sz inc X p := by exact_mod_cast h2
    nlinarith
  have hexp : lam * ((E : ℝ) / 4) - lam * ∑ p ∈ U, ((sz inc X p : ℝ) * (sz inc X p - 1) / 2) +
      lam ^ 2 / 2 * ∑ p ∈ U, (sz inc X p : ℝ) ^ 2 ≤ -(4 * ℓ * (256 * q ^ 2) : ℝ) := by
    rw [hs1]
    have hE0 : (0 : ℝ) ≤ E := Nat.cast_nonneg _
    have h3 : lam ^ 2 / 2 * ∑ p ∈ U, (sz inc X p : ℝ) ^ 2 ≤ lam ^ 2 * E := by
      have := mul_le_mul_of_nonneg_left hs2 (by positivity : (0 : ℝ) ≤ lam ^ 2 / 2)
      linarith
    have h4 : lam * ((E : ℝ) / 4) - lam * ((E : ℝ) / 2) + lam ^ 2 * E ≤ -(lam * E / 8) := by
      have : lam ^ 2 * E ≤ lam * E / 8 := by
        have := mul_le_mul_of_nonneg_right hlam8 (mul_nonneg hlam0 hE0)
        nlinarith
      linarith
    have h5 : (4 * ℓ * (256 * q ^ 2) : ℝ) ≤ lam * E / 8 := by
      have hE2' : ((64 * c * ℓ * (256 * q ^ 2) : ℕ) : ℝ) ≤ E := by exact_mod_cast hE2
      push_cast at hE2'
      rw [hlam, one_div_mul_eq_div, div_div, le_div_iff₀ (by positivity)]
      nlinarith
    linarith
  calc (#(univ.filter (fun χ : P → Finset L => adjCnt (colGraph inc χ) X < 512 * q ^ 3)) : ℝ)
      ≤ #(univ.filter (fun χ : P → Finset L =>
          (∑ p ∈ U, (wpt inc X p (χ p) : ℝ)) ≤ (E : ℝ) / 4)) := by
        exact_mod_cast card_le_card hsub
    _ ≤ _ := hchern
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr hexp) (by positivity)

lemma two_pow_lt_exp (k : ℕ) (hk : 1 ≤ k) : (2 : ℝ) ^ k < exp k := by
  have h2 : (2 : ℝ) < exp 1 := by
    have := add_one_lt_exp (one_ne_zero (α := ℝ)); linarith
  calc (2 : ℝ) ^ k < exp 1 ^ k := pow_lt_pow_left₀ h2 (by norm_num) (by omega)
    _ = exp k := by rw [← exp_nat_mul, mul_one]

/-- **Theorem 3 for `m`-sets.** A colouring in which every set of `m = 256 q²` lines spans at
least `512 q³` ordered adjacent pairs. -/
theorem exists_good_coloring (hU : UniqueInter inc) (q ℓ : ℕ)
    (hline : ∀ l, #(univ.filter (fun p => inc p l)) = q + 1) (hP : Fintype.card P ≤ q ^ 3)
    (hℓ : 1 ≤ ℓ) (hqℓ : 2 ^ 20 * ℓ ^ 2 ≤ q) (hL : Fintype.card L ≤ 2 ^ (4 * ℓ)) :
    ∃ χ : P → Finset L, ∀ X : Finset L, #X = 256 * q ^ 2 →
      512 * q ^ 3 ≤ adjCnt (colGraph inc χ) X := by
  by_contra hcon
  push_neg at hcon
  set m := 256 * q ^ 2 with hm
  set Ntot := Fintype.card L * Fintype.card P
  have hcover : (univ : Finset (P → Finset L)) ⊆ (powersetCard m (univ : Finset L)).biUnion
      (fun X => univ.filter (fun χ : P → Finset L => adjCnt (colGraph inc χ) X < 512 * q ^ 3)) := by
    intro χ _
    obtain ⟨X, hX, hlt⟩ := hcon χ
    rw [mem_biUnion]
    exact ⟨X, mem_powersetCard.mpr ⟨subset_univ _, hX⟩, mem_filter.mpr ⟨mem_univ _, hlt⟩⟩
  have hcard := (card_le_card hcover).trans card_biUnion_le
  have htot : ((univ : Finset (P → Finset L)).card : ℝ) = (2 : ℝ) ^ Ntot := by
    rw [card_univ, Fintype.card_fun, Fintype.card_finset]
    push_cast; rw [← pow_mul]
  have hsumle : (∑ X ∈ powersetCard m (univ : Finset L),
      (#(univ.filter (fun χ : P → Finset L => adjCnt (colGraph inc χ) X < 512 * q ^ 3)) : ℝ)) ≤
      (Fintype.card L).choose m * ((2 : ℝ) ^ Ntot * exp (-(4 * ℓ * (256 * q ^ 2) : ℝ))) := by
    calc _ ≤ ∑ _X ∈ powersetCard m (univ : Finset L),
          (2 : ℝ) ^ Ntot * exp (-(4 * ℓ * (256 * q ^ 2) : ℝ)) := by
          apply sum_le_sum; intro X hX
          exact card_bad_le hU q ℓ hline hP hℓ hqℓ X (mem_powersetCard.mp hX).2
      _ = _ := by rw [sum_const, card_powersetCard, card_univ, nsmul_eq_mul]
  have hchoose : ((Fintype.card L).choose m : ℝ) ≤ (2 : ℝ) ^ (4 * ℓ * m) := by
    have h1 : (Fintype.card L).choose m ≤ (Fintype.card L) ^ m := Nat.choose_le_pow _ _
    have h2 : (Fintype.card L) ^ m ≤ (2 ^ (4 * ℓ)) ^ m := Nat.pow_le_pow_left hL m
    rw [← pow_mul] at h2
    exact_mod_cast h1.trans h2
  have hk : 1 ≤ 4 * ℓ * m := by
    have h1 : 1 ≤ ℓ ^ 2 := Nat.one_le_pow _ _ hℓ
    have : 1 ≤ q := le_trans (by linarith) hqℓ
    rw [hm]; nlinarith
  have hlt := two_pow_lt_exp (4 * ℓ * m) hk
  have hcardR : (2 : ℝ) ^ Ntot ≤
      (Fintype.card L).choose m * ((2 : ℝ) ^ Ntot * exp (-(4 * ℓ * (256 * q ^ 2) : ℝ))) := by
    calc (2 : ℝ) ^ Ntot = ((univ : Finset (P → Finset L)).card : ℝ) := htot.symm
      _ ≤ _ := by exact_mod_cast hcard
      _ ≤ _ := hsumle
  have hpos : (0 : ℝ) < 2 ^ Ntot := by positivity
  have : (2 : ℝ) ^ Ntot ≤ (2 : ℝ) ^ Ntot * ((2 : ℝ) ^ (4 * ℓ * m) * exp (-(4 * ℓ * m : ℕ) : ℝ)) := by
    calc (2 : ℝ) ^ Ntot ≤ _ := hcardR
      _ ≤ (2 : ℝ) ^ (4 * ℓ * m) * ((2 : ℝ) ^ Ntot * exp (-(4 * ℓ * (256 * q ^ 2) : ℝ))) :=
          mul_le_mul_of_nonneg_right hchoose (by positivity)
      _ = _ := by rw [hm]; push_cast; ring
  have hone : (2 : ℝ) ^ (4 * ℓ * m) * exp (-(4 * ℓ * m : ℕ) : ℝ) < 1 := by
    rw [exp_neg, ← div_eq_mul_inv, div_lt_one (exp_pos _)]
    exact hlt
  nlinarith

end MVR4t
