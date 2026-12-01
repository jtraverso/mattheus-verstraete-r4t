/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import MVR4t.Graph
public import MVR4t.MGF

/-!
# Lower tail of the edge count of the random block graph

We count colourings `χ : P → Finset L` (all `2^{|L||P|}` of them, i.e. uniform random
bipartitions at every point). For a set `X` of lines and a set `U` of points with
`2 λ s_p ≤ 1` for `p ∈ U` (where `s_p = |X_p|`), the number of colourings with
`∑_{p ∈ U} w_p(χ p) ≤ θ` is at most
`2^{|L||P|} exp(λθ - λ ∑_{p∈U} s_p(s_p-1)/2 + λ²/2 ∑_{p∈U} s_p²)` (`card_low_le`).
This replaces the Hoeffding–Azuma martingale bound of the paper by an exponential moment
computation (`bsum_le`), which gives the same order of magnitude.
-/

@[expose] public section

namespace MVR4t

open Finset Real
open scoped Classical

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- Summing a function of `|Y ∩ A|` over all `A ⊆ L`. -/
lemma sum_finset_inter_card (Y : Finset L) (f : ℕ → ℝ) :
    ∑ A : Finset L, f #(Y ∩ A) =
      (2 : ℝ) ^ (Fintype.card L - #Y) * ∑ k ∈ range (#Y + 1), ((#Y).choose k : ℝ) * f k := by
  have hmaps : ∀ A ∈ (univ : Finset (Finset L)), Y ∩ A ∈ Y.powerset :=
    fun A _ => mem_powerset.mpr inter_subset_left
  rw [← sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ B ∈ Y.powerset,
      ∑ A ∈ univ.filter (fun A : Finset L => Y ∩ A = B), f #(Y ∩ A) =
        (2 : ℝ) ^ (Fintype.card L - #Y) * f #B := by
    intro B hB
    rw [mem_powerset] at hB
    have hcard : #(univ.filter (fun A : Finset L => Y ∩ A = B)) = 2 ^ (Fintype.card L - #Y) := by
      rw [← card_compl Y, ← card_powerset]
      apply card_nbij' (fun A => A \ Y) (fun C => B ∪ C)
      · intro A _
        rw [mem_coe, mem_powerset]
        intro x hx; rw [mem_sdiff] at hx; rw [mem_compl]; exact hx.2
      · intro C hC
        rw [mem_coe, mem_powerset] at hC
        rw [mem_coe, mem_filter]
        refine ⟨mem_univ _, ?_⟩
        ext x; simp only [mem_inter, mem_union]
        constructor
        · rintro ⟨hxY, hx | hx⟩
          · exact hx
          · exact absurd hxY (mem_compl.mp (hC hx))
        · intro hx; exact ⟨hB hx, Or.inl hx⟩
      · intro A hA
        rw [mem_coe, mem_filter] at hA
        ext x; simp only [mem_union, mem_sdiff]
        constructor
        · rintro (hx | ⟨hx, -⟩)
          · rw [← hA.2] at hx; exact (mem_inter.mp hx).2
          · exact hx
        · intro hx
          by_cases hxY : x ∈ Y
          · left; rw [← hA.2]; exact mem_inter.mpr ⟨hxY, hx⟩
          · right; exact ⟨hx, hxY⟩
      · intro C hC
        rw [mem_coe, mem_powerset] at hC
        ext x; simp only [mem_sdiff, mem_union]
        constructor
        · rintro ⟨hx | hx, hxY⟩
          · exact absurd (hB hx) hxY
          · exact hx
        · intro hx; exact ⟨Or.inr hx, mem_compl.mp (hC hx)⟩
    rw [sum_congr rfl (fun A hA => by rw [(mem_filter.mp hA).2]), sum_const, hcard,
      nsmul_eq_mul]
    push_cast; ring
  rw [sum_congr rfl hfib, ← mul_sum]
  congr 1
  rw [sum_powerset_apply_card]
  apply sum_congr rfl; intro k _; rw [nsmul_eq_mul]

variable {P : Type*} [Fintype P] [DecidableEq P]
variable {inc : P → L → Prop}

/-- Size of `X_p`. -/
noncomputable def sz (inc : P → L → Prop) (X : Finset L) (p : P) : ℕ := #(lineSet inc X p)

lemma sum_exp_wpt (X : Finset L) (p : P) (lam : ℝ) :
    ∑ A : Finset L, exp (-(lam * (wpt inc X p A : ℝ))) =
      (2 : ℝ) ^ (Fintype.card L - sz inc X p) * bsum lam (sz inc X p) := by
  set f : ℕ → ℝ := fun k => exp (-(lam * (2 * (k : ℝ) * ((sz inc X p : ℝ) - k)))) with hf
  have h : ∀ A : Finset L, exp (-(lam * (wpt inc X p A : ℝ))) = f #(lineSet inc X p ∩ A) := by
    intro A
    simp only [hf, wpt, sz]
    have hsd : #(lineSet inc X p \ A) + #(lineSet inc X p ∩ A) = #(lineSet inc X p) :=
      card_sdiff_add_card_inter _ _
    have : (#(lineSet inc X p \ A) : ℝ) = (#(lineSet inc X p) : ℝ) - #(lineSet inc X p ∩ A) := by
      rw [← hsd]; push_cast; ring
    push_cast; rw [this]
  rw [sum_congr rfl (fun A _ => h A), sum_finset_inter_card]
  rfl

/-- **Chernoff bound for the lower tail of the clique contributions.** -/
theorem card_low_le (X : Finset L) (U : Finset P) (lam θ : ℝ) (hlam : 0 ≤ lam)
    (hsmall : ∀ p ∈ U, 2 * lam * (sz inc X p : ℝ) ≤ 1) :
    (#(univ.filter (fun χ : P → Finset L => (∑ p ∈ U, (wpt inc X p (χ p) : ℝ)) ≤ θ)) : ℝ) ≤
      (2 : ℝ) ^ (Fintype.card L * Fintype.card P) *
        exp (lam * θ - lam * ∑ p ∈ U, ((sz inc X p : ℝ) * (sz inc X p - 1) / 2) +
          lam ^ 2 / 2 * ∑ p ∈ U, (sz inc X p : ℝ) ^ 2) := by
  set W : (P → Finset L) → ℝ := fun χ => ∑ p ∈ U, (wpt inc X p (χ p) : ℝ) with hW
  set g : P → Finset L → ℝ := fun p A => if p ∈ U then exp (-(lam * (wpt inc X p A : ℝ))) else 1
  have hprod : ∀ χ : P → Finset L, exp (-(lam * W χ)) = ∏ p, g p (χ p) := by
    intro χ
    simp only [hW, g]
    rw [prod_ite_mem, univ_inter, mul_sum, ← sum_neg_distrib, exp_sum]
  -- Markov step
  have hmarkov : (#(univ.filter (fun χ : P → Finset L => W χ ≤ θ)) : ℝ) * exp (-(lam * θ)) ≤
      ∑ χ : P → Finset L, exp (-(lam * W χ)) := by
    rw [← nsmul_eq_mul, ← sum_const]
    calc ∑ _χ ∈ univ.filter (fun χ : P → Finset L => W χ ≤ θ), exp (-(lam * θ))
        ≤ ∑ χ ∈ univ.filter (fun χ : P → Finset L => W χ ≤ θ), exp (-(lam * W χ)) := by
          apply sum_le_sum; intro χ hχ
          rw [mem_filter] at hχ
          apply exp_le_exp.mpr
          have := mul_le_mul_of_nonneg_left hχ.2 hlam
          linarith
      _ ≤ ∑ χ : P → Finset L, exp (-(lam * W χ)) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => (exp_pos _).le)
  -- product formula
  have hsum : ∑ χ : P → Finset L, exp (-(lam * W χ)) = ∏ p, ∑ A : Finset L, g p A := by
    rw [sum_congr rfl (fun χ _ => hprod χ)]
    rw [prod_univ_sum (fun _ => (univ : Finset (Finset L))) g, Fintype.piFinset_univ]
  -- per-point bound
  set E : P → ℝ := fun p => if p ∈ U then
      -(lam * ((sz inc X p : ℝ) * (sz inc X p - 1) / 2)) + lam ^ 2 * (sz inc X p : ℝ) ^ 2 / 2
      else 0 with hE
  have hpt : ∀ p, ∑ A : Finset L, g p A ≤ (2 : ℝ) ^ Fintype.card L * exp (E p) := by
    intro p
    by_cases hp : p ∈ U
    · simp only [g, hE, if_pos hp]
      rw [sum_exp_wpt]
      have hb := bsum_le lam (sz inc X p) hlam (hsmall p hp)
      have hsz : sz inc X p ≤ Fintype.card L := card_le_univ _
      calc (2 : ℝ) ^ (Fintype.card L - sz inc X p) * bsum lam (sz inc X p)
          ≤ (2 : ℝ) ^ (Fintype.card L - sz inc X p) * (2 ^ sz inc X p *
              exp (-(lam * ((sz inc X p : ℝ) * (sz inc X p - 1) / 2)) +
                lam ^ 2 * (sz inc X p : ℝ) ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_left hb (by positivity)
        _ = _ := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hsz]
    · simp only [g, hE, if_neg hp, sum_const, card_univ, Fintype.card_finset, exp_zero,
        mul_one, nsmul_eq_mul, mul_one]
      norm_num
  have hall : ∏ p, ∑ A : Finset L, g p A ≤
      (2 : ℝ) ^ (Fintype.card L * Fintype.card P) * exp (∑ p, E p) := by
    calc ∏ p, ∑ A : Finset L, g p A ≤ ∏ p : P, ((2 : ℝ) ^ Fintype.card L * exp (E p)) :=
          prod_le_prod₀ (fun p _ => sum_nonneg (fun A _ => by
            simp only [g]; split_ifs <;> positivity)) (fun p _ => hpt p)
      _ = _ := by
          rw [prod_mul_distrib, prod_const, card_univ, ← pow_mul, exp_sum]
  have hEsum : ∑ p, E p = -(lam * ∑ p ∈ U, ((sz inc X p : ℝ) * (sz inc X p - 1) / 2)) +
      lam ^ 2 / 2 * ∑ p ∈ U, (sz inc X p : ℝ) ^ 2 := by
    simp only [hE]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_add_distrib, sum_neg_distrib,
      mul_sum, mul_sum]
    congr 1; apply sum_congr rfl; intro p _; ring
  have hexp_pos := exp_pos (-(lam * θ))
  have key : (#(univ.filter (fun χ : P → Finset L => W χ ≤ θ)) : ℝ) * exp (-(lam * θ)) ≤
      (2 : ℝ) ^ (Fintype.card L * Fintype.card P) * exp (∑ p, E p) := by
    rw [← hsum] at hall; exact hmarkov.trans hall
  rw [hEsum] at key
  have : (#(univ.filter (fun χ : P → Finset L => W χ ≤ θ)) : ℝ) ≤
      (2 : ℝ) ^ (Fintype.card L * Fintype.card P) *
        exp (-(lam * ∑ p ∈ U, ((sz inc X p : ℝ) * (sz inc X p - 1) / 2)) +
          lam ^ 2 / 2 * ∑ p ∈ U, (sz inc X p : ℝ) ^ 2) / exp (-(lam * θ)) := by
    rw [le_div_iff₀ hexp_pos]; exact key
  calc _ = (#(univ.filter (fun χ : P → Finset L => W χ ≤ θ)) : ℝ) := rfl
    _ ≤ _ := this
    _ = _ := by
        rw [mul_div_assoc, ← exp_sub]; congr 2; ring

end MVR4t
