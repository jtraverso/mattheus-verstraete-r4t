/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Norm and trace of `𝔽_{q²}` over `𝔽_q`

`F` is a finite field with `q²` elements, `q` prime. With `x^q` the Frobenius, the norm
`N x = x^(q+1)` and the trace `T y = y^q + y` take values in the fixed field
`K = {a | a^q = a}`, which has `q` elements; every trace fibre over `K` has `q` elements and every
norm fibre over `K \ {0}` has `q + 1` elements.
-/

@[expose] public section

namespace MVR4t

open Polynomial Finset

section roots

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- A nonzero polynomial has at most `natDegree` roots. -/
lemma card_roots_le (f : F[X]) (hf : f ≠ 0) :
    #(univ.filter (fun x => f.eval x = 0)) ≤ f.natDegree := by
  apply Polynomial.card_le_degree_of_subset_roots
  intro x hx
  rw [Finset.mem_val, mem_filter] at hx
  rw [mem_roots hf]
  exact hx.2

/-- If `f i ≤ b` on `s` and `∑ f = #s * b`, then `f i = b` on `s`. -/
lemma eq_of_sum_eq_card_mul {ι : Type*} (s : Finset ι) (f : ι → ℕ) (b : ℕ)
    (hle : ∀ i ∈ s, f i ≤ b) (hsum : ∑ i ∈ s, f i = #s * b) : ∀ i ∈ s, f i = b := by
  intro i hi
  by_contra hne
  have hlt : ∑ j ∈ s, f j < ∑ _j ∈ s, b :=
    Finset.sum_lt_sum hle ⟨i, hi, lt_of_le_of_ne (hle i hi) hne⟩
  rw [sum_const, smul_eq_mul] at hlt
  omega

end roots

section frob

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable (q : ℕ) [hq : Fact q.Prime] [CharP F q]

/-- The norm `x ↦ x^(q+1)`. -/
def nrm (x : F) : F := x ^ (q + 1)

/-- The trace `y ↦ y^q + y`. -/
def trc (y : F) : F := y ^ q + y

/-- The fixed field of the Frobenius, as a finset. -/
def fixK : Finset F := univ.filter (fun a => a ^ q = a)

variable {q}

lemma two_le_q : 2 ≤ q := hq.out.two_le

lemma frob_add (x y : F) : (x + y) ^ q = x ^ q + y ^ q := add_pow_char x y q

lemma frob_sub (x y : F) : (x - y) ^ q = x ^ q - y ^ q := sub_pow_char x y

lemma frob_neg (x : F) : (-x) ^ q = -x ^ q := by
  have := frob_sub (q := q) (0 : F) x
  simpa [zero_pow (ne_of_gt (lt_of_lt_of_le zero_lt_two (two_le_q (q := q))))] using this

variable (hF : Fintype.card F = q ^ 2)
include hF

lemma frob_frob (x : F) : (x ^ q) ^ q = x := by
  rw [← pow_mul, ← sq, ← hF, FiniteField.pow_card]

lemma nrm_fixed (x : F) : (nrm q x) ^ q = nrm q x := by
  unfold nrm
  rw [pow_succ, mul_pow, frob_frob hF]
  ring

lemma trc_fixed (y : F) : (trc q y) ^ q = trc q y := by
  unfold trc
  rw [frob_add, frob_frob hF]
  ring

omit hF in
lemma mem_fixK {a : F} : a ∈ fixK q ↔ a ^ q = a := by simp [fixK]

lemma card_fixK : #(fixK (F := F) q) = q := by
  apply le_antisymm
  · -- roots of `X^q - X`
    have hdeg : (X ^ q - X : F[X]).natDegree = q := by
      have h2 := two_le_q (q := q)
      rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp only [natDegree_X_pow, natDegree_X]
      omega
    have hne : (X ^ q - X : F[X]) ≠ 0 := by
      intro h; rw [h, natDegree_zero] at hdeg; have := two_le_q (q := q); omega
    calc #(fixK (F := F) q) = #(univ.filter (fun x => (X ^ q - X : F[X]).eval x = 0)) := by
          unfold fixK; congr 1; apply Finset.filter_congr; intro a _; simp [sub_eq_zero]
      _ ≤ _ := card_roots_le _ hne
      _ = q := hdeg
  · -- the prime field
    let φ : ZMod q →+* F := ZMod.castHom (dvd_refl q) F
    have hinj : Function.Injective φ := φ.injective
    calc q = Fintype.card (ZMod q) := (ZMod.card q).symm
      _ = #(univ.image φ) := by rw [card_image_of_injective _ hinj, card_univ]
      _ ≤ #(fixK (F := F) q) := by
          apply card_le_card
          intro a ha
          obtain ⟨b, -, rfl⟩ := mem_image.mp ha
          rw [mem_fixK, ← map_pow, ZMod.pow_card]

/-- Every trace fibre over the fixed field has exactly `q` elements. -/
lemma card_trc_fiber {a : F} (ha : a ^ q = a) :
    #(univ.filter (fun y => trc q y = a)) = q := by
  have hle : ∀ b ∈ fixK (F := F) q, #(univ.filter (fun y => trc q y = b)) ≤ q := by
    intro b _
    have hdeg : (X ^ q + X - C b : F[X]).natDegree = q := by
      have h2 := two_le_q (q := q)
      rw [natDegree_sub_C, natDegree_add_eq_left_of_natDegree_lt] <;>
        simp only [natDegree_X_pow, natDegree_X]
      omega
    have hne : (X ^ q + X - C b : F[X]) ≠ 0 := by
      intro h; rw [h, natDegree_zero] at hdeg; have := two_le_q (q := q); omega
    calc #(univ.filter (fun y => trc q y = b))
        = #(univ.filter (fun x => (X ^ q + X - C b : F[X]).eval x = 0)) := by
          congr 1; apply Finset.filter_congr; intro y _; simp [trc, sub_eq_zero]
      _ ≤ _ := card_roots_le _ hne
      _ = q := hdeg
  have hsum : ∑ b ∈ fixK (F := F) q, #(univ.filter (fun y => trc q y = b)) =
      #(fixK (F := F) q) * q := by
    rw [card_fixK hF, ← sq, ← hF, ← card_univ]
    symm
    apply card_eq_sum_card_fiberwise
    intro y _
    exact (mem_fixK).mpr (trc_fixed hF y)
  exact eq_of_sum_eq_card_mul _ _ _ hle hsum a ((mem_fixK).mpr ha)

omit hF in
lemma nrm_eq_zero {x : F} : nrm q x = 0 ↔ x = 0 := by
  unfold nrm; exact pow_eq_zero_iff (Nat.succ_ne_zero _)

/-- Every norm fibre over a nonzero element of the fixed field has exactly `q + 1` elements. -/
lemma card_nrm_fiber {a : F} (ha : a ^ q = a) (ha0 : a ≠ 0) :
    #(univ.filter (fun x => nrm q x = a)) = q + 1 := by
  set K' := (fixK (F := F) q).erase 0 with hK'
  have h0K : (0 : F) ∈ fixK (F := F) q := by
    rw [mem_fixK, zero_pow (ne_of_gt (lt_of_lt_of_le zero_lt_two (two_le_q (q := q))))]
  have hle : ∀ b ∈ K', #(univ.filter (fun x => nrm q x = b)) ≤ q + 1 := by
    intro b _
    have hdeg : (X ^ (q + 1) - C b : F[X]).natDegree = q + 1 := by
      rw [natDegree_sub_C, natDegree_X_pow]
    have hne : (X ^ (q + 1) - C b : F[X]) ≠ 0 := by
      intro h; rw [h, natDegree_zero] at hdeg; omega
    calc #(univ.filter (fun x => nrm q x = b))
        = #(univ.filter (fun x => (X ^ (q + 1) - C b : F[X]).eval x = 0)) := by
          congr 1; apply Finset.filter_congr; intro y _; simp [nrm, sub_eq_zero]
      _ ≤ _ := card_roots_le _ hne
      _ = q + 1 := hdeg
  have hfib0 : #(univ.filter (fun x : F => nrm q x = 0)) = 1 := by
    rw [card_eq_one]; refine ⟨0, ?_⟩; ext x; simp [nrm_eq_zero]
  have htot : ∑ b ∈ fixK (F := F) q, #(univ.filter (fun x => nrm q x = b)) = q ^ 2 := by
    rw [← hF, ← card_univ]
    symm
    apply card_eq_sum_card_fiberwise
    intro y _
    exact (mem_fixK).mpr (nrm_fixed hF y)
  have hsplit := Finset.add_sum_erase (fixK (F := F) q)
    (fun b => #(univ.filter (fun x => nrm q x = b))) h0K
  rw [htot, hfib0, ← hK'] at hsplit
  have hcardK' : #K' = q - 1 := by rw [hK', card_erase_of_mem h0K, card_fixK hF]
  have hsum : ∑ b ∈ K', #(univ.filter (fun x => nrm q x = b)) = #K' * (q + 1) := by
    rw [hcardK']
    have h2 := two_le_q (q := q)
    have : (q - 1) * (q + 1) = q ^ 2 - 1 := by
      zify [show 1 ≤ q by omega, Nat.one_le_pow 2 q (by omega)]; ring
    rw [this]; omega
  exact eq_of_sum_eq_card_mul _ _ _ hle hsum a (mem_erase.mpr ⟨ha0, (mem_fixK).mpr ha⟩)

end frob

end MVR4t
