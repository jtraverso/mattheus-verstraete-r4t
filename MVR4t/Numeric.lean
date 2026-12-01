/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Nat.Choose.Bounds

/-!
# Numerical estimates for the final count (Section 4.2)

With `n = q³(q-1)` lines, `m = 256 q²`, `r = 512 q ℓ`, `t = 8192 q ℓ²` and sampling ratio
`p = ℓ²/q`, the expected number `∑_{j ≤ r} C(n,j) C(m,t-j) p^t` of independent `t`-sets in the
sample is `< 2` (`count_bound`), when `ℓ ≥ 1`, `ℓ² ≤ q ≤ 2^ℓ`.
-/

@[expose] public section

namespace MVR4t

open Finset Real

lemma term_bound (q ℓ j : ℕ) (hℓ : 1 ≤ ℓ) (hqℓ : ℓ ^ 2 ≤ q) (hq2 : q ≤ 2 ^ ℓ) (hq : 2 ≤ q)
    (hj : j ≤ 512 * q * ℓ) :
    ((q ^ 3 * (q - 1)).choose j : ℝ) * ((256 * q ^ 2).choose (8192 * q * ℓ ^ 2 - j) : ℝ) *
      ((ℓ : ℝ) ^ 2 / q) ^ (8192 * q * ℓ ^ 2) ≤
      (2 : ℝ) ^ (2048 * (q * ℓ ^ 2)) * (1 / 4) ^ (4096 * (q * ℓ ^ 2)) := by
  set t := 8192 * q * ℓ ^ 2 with ht
  set u := t - j with hu
  set A := q * ℓ ^ 2 with hA
  have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hℓq : ℓ ≤ ℓ ^ 2 := by nlinarith
  have hA1 : 1 ≤ A := by rw [hA]; nlinarith
  have hjA : j ≤ 512 * A := by rw [hA]; nlinarith
  have hjt : j ≤ t := by rw [ht]; nlinarith
  have hu4 : 4096 * A ≤ u := by rw [hu, ht]; rw [hA] at hjA; omega
  set p : ℝ := (ℓ : ℝ) ^ 2 / q with hp
  have hp0 : 0 ≤ p := by positivity
  -- first factor
  have hk : ((q ^ 3 * (q - 1) : ℕ) : ℝ) * p ≤ (2 : ℝ) ^ (4 * ℓ) := by
    have h1 : ((q ^ 3 * (q - 1) : ℕ) : ℝ) * p = (ℓ : ℝ) ^ 2 * q ^ 2 * ((q - 1 : ℕ) : ℝ) := by
      rw [hp]; push_cast; field_simp
    rw [h1]
    have h2 : ((ℓ ^ 2 * q ^ 2 * (q - 1) : ℕ) : ℝ) ≤ ((2 ^ (4 * ℓ) : ℕ) : ℝ) := by
      apply Nat.cast_le.mpr
      calc ℓ ^ 2 * q ^ 2 * (q - 1) ≤ q * q ^ 2 * q :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ hqℓ) (Nat.sub_le _ _)
        _ = q ^ 4 := by ring
        _ ≤ (2 ^ ℓ) ^ 4 := Nat.pow_le_pow_left hq2 4
        _ = 2 ^ (4 * ℓ) := by rw [← pow_mul, mul_comm]
    push_cast at h2; exact h2
  have hf1 : ((q ^ 3 * (q - 1)).choose j : ℝ) * p ^ j ≤ (2 : ℝ) ^ (2048 * A) := by
    have hc : ((q ^ 3 * (q - 1)).choose j : ℝ) ≤ ((q ^ 3 * (q - 1) : ℕ) : ℝ) ^ j := by
      exact_mod_cast Nat.choose_le_pow _ _
    calc ((q ^ 3 * (q - 1)).choose j : ℝ) * p ^ j ≤ ((q ^ 3 * (q - 1) : ℕ) : ℝ) ^ j * p ^ j :=
          mul_le_mul_of_nonneg_right hc (pow_nonneg hp0 _)
      _ = (((q ^ 3 * (q - 1) : ℕ) : ℝ) * p) ^ j := by rw [mul_pow]
      _ ≤ ((2 : ℝ) ^ (4 * ℓ)) ^ j := pow_le_pow_left₀ (by positivity) hk j
      _ = (2 : ℝ) ^ (4 * ℓ * j) := by rw [← pow_mul]
      _ ≤ (2 : ℝ) ^ (2048 * A) := by
          apply pow_le_pow_right₀ (by norm_num)
          rw [hA]
          have : 4 * ℓ * j ≤ 4 * ℓ * (512 * q * ℓ) := Nat.mul_le_mul_left _ hj
          nlinarith
  -- second factor
  have hupos : 0 < u := by omega
  have huR : (0 : ℝ) < u := by exact_mod_cast hupos
  have hmp : ((256 * q ^ 2 : ℕ) : ℝ) * p = 256 * (A : ℝ) / q := by
    rw [hp, hA]; push_cast; field_simp
  have hf2 : ((256 * q ^ 2).choose u : ℝ) * p ^ u ≤ (1 / 4) ^ (4096 * A) := by
    have hc : ((256 * q ^ 2).choose u : ℝ) ≤ ((256 * q ^ 2 : ℕ) : ℝ) ^ u / u.factorial :=
      Nat.choose_le_pow_div u _
    have hfact : (u : ℝ) ^ u / u.factorial ≤ exp u := pow_div_factorial_le_exp (by positivity) u
    have he : exp (1 : ℝ) ≤ 3 := by have := exp_one_lt_d9; linarith
    have hfpos : (0 : ℝ) < u.factorial := by exact_mod_cast Nat.factorial_pos u
    -- (mp)^u / u! ≤ (e mp / u)^u ≤ (1/4)^u
    have hratio : exp 1 * (256 * (A : ℝ) / q) / u ≤ 1 / 4 := by
      have hA4 : (4096 : ℝ) * A ≤ u := by exact_mod_cast hu4
      have hAq : (A : ℝ) / q ≤ A := div_le_self (Nat.cast_nonneg _) (by exact_mod_cast (show 1 ≤ q by omega))
      rw [div_le_iff₀ huR]
      have : exp 1 * (256 * (A : ℝ) / q) ≤ 3 * (256 * A) := by
        rw [mul_div_assoc]
        apply mul_le_mul he _ (by positivity) (by norm_num)
        calc 256 * (A : ℝ) / q = 256 * ((A : ℝ) / q) := by ring
          _ ≤ 256 * A := by linarith
      nlinarith
    calc ((256 * q ^ 2).choose u : ℝ) * p ^ u
        ≤ ((256 * q ^ 2 : ℕ) : ℝ) ^ u / u.factorial * p ^ u :=
          mul_le_mul_of_nonneg_right hc (pow_nonneg hp0 _)
      _ = (256 * (A : ℝ) / q) ^ u / u.factorial := by rw [← hmp, mul_pow]; ring
      _ = (256 * (A : ℝ) / q / u) ^ u * ((u : ℝ) ^ u / u.factorial) := by
          rw [div_pow]; field_simp
      _ ≤ (256 * (A : ℝ) / q / u) ^ u * exp u :=
          mul_le_mul_of_nonneg_left hfact (by positivity)
      _ = (exp 1 * (256 * (A : ℝ) / q) / u) ^ u := by
          rw [← exp_one_pow, mul_pow, div_pow, div_pow, div_pow]; ring
      _ ≤ (1 / 4) ^ u := pow_le_pow_left₀ (by positivity) hratio u
      _ ≤ (1 / 4) ^ (4096 * A) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hu4
  calc ((q ^ 3 * (q - 1)).choose j : ℝ) * ((256 * q ^ 2).choose u : ℝ) * p ^ t
      = (((q ^ 3 * (q - 1)).choose j : ℝ) * p ^ j) * (((256 * q ^ 2).choose u : ℝ) * p ^ u) := by
        rw [show t = j + u by omega, pow_add]; ring
    _ ≤ (2 : ℝ) ^ (2048 * A) * (1 / 4) ^ (4096 * A) :=
        mul_le_mul hf1 hf2 (by positivity) (by positivity)

/-- **The expected number of independent `t`-sets in the sample is `< 2`.** -/
theorem count_bound (q ℓ : ℕ) (hℓ : 1 ≤ ℓ) (hqℓ : ℓ ^ 2 ≤ q) (hq2 : q ≤ 2 ^ ℓ) (hq : 2 ≤ q) :
    ((∑ j ∈ range (512 * q * ℓ + 1),
        (q ^ 3 * (q - 1)).choose j * (256 * q ^ 2).choose (8192 * q * ℓ ^ 2 - j) : ℕ) : ℝ) *
      ((ℓ : ℝ) ^ 2 / q) ^ (8192 * q * ℓ ^ 2) < 2 := by
  set A := q * ℓ ^ 2 with hA
  have hA1 : 1 ≤ A := by rw [hA]; nlinarith
  push_cast
  rw [sum_mul]
  calc ∑ j ∈ range (512 * q * ℓ + 1), ((q ^ 3 * (q - 1)).choose j : ℝ) *
        ((256 * q ^ 2).choose (8192 * q * ℓ ^ 2 - j) : ℝ) * ((ℓ : ℝ) ^ 2 / q) ^ (8192 * q * ℓ ^ 2)
      ≤ ∑ _j ∈ range (512 * q * ℓ + 1), (2 : ℝ) ^ (2048 * A) * (1 / 4) ^ (4096 * A) := by
        apply sum_le_sum; intro j hj
        rw [mem_range] at hj
        exact term_bound q ℓ j hℓ hqℓ hq2 hq (by omega)
    _ = (512 * q * ℓ + 1 : ℕ) * ((2 : ℝ) ^ (2048 * A) * (1 / 4) ^ (4096 * A)) := by
        rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ (6144 * A) * ((2 : ℝ) ^ (2048 * A) * (1 / 4) ^ (4096 * A)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have h1 : 512 * q * ℓ + 1 ≤ 6144 * A := by
          rw [hA]; have : ℓ ≤ ℓ ^ 2 := by nlinarith
          nlinarith
        have h2 : 6144 * A < 2 ^ (6144 * A) := Nat.lt_two_pow_self
        exact_mod_cast (h1.trans h2.le)
    _ = 1 := by
        rw [one_div, inv_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← mul_assoc,
          ← pow_add]
        rw [show 6144 * A + 2048 * A = 2 * (4096 * A) by ring]
        exact mul_inv_cancel₀ (by positivity)
    _ < 2 := by norm_num

end MVR4t
