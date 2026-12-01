/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import MVR4t.Construction
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# `r(4, t) = Ω(t³ / log⁴ t)` (Theorem 1 of Mattheus–Verstraëte, lower bound)

Given `t ≥ 2^64`, let `L = ⌊log₂ t⌋` and `Q = ⌊t / (16384 L²)⌋`; Bertrand's postulate gives a prime
`Q < q ≤ 2Q`, and the construction with `ℓ = L` yields a `K₄`-free graph with no independent set
of size `8192 q L² ≤ t` on at least `L² Q³ / 2 ≥ t³ / (2^46 L⁴) ≥ t³ / (2^50 log⁴ t)` vertices.
-/

@[expose] public section

namespace MVR4t

open Real

lemma pow_two_ge_L4 : ∀ L : ℕ, 64 ≤ L → 2 ^ 34 * L ^ 4 ≤ 2 ^ L := by
  intro L hL
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ L hL ih =>
    have h1 : (L + 1) ^ 4 ≤ 2 * L ^ 4 := by
      have h3 : 64 * L ^ 3 ≤ L ^ 4 := by
        rw [show L ^ 4 = L * L ^ 3 by ring]; exact Nat.mul_le_mul_right _ hL
      have h4 : 1 ≤ L := by omega
      nlinarith [Nat.pow_le_pow_left h4 3, Nat.pow_le_pow_left h4 2]
    calc 2 ^ 34 * (L + 1) ^ 4 ≤ 2 ^ 34 * (2 * L ^ 4) := Nat.mul_le_mul_left _ h1
      _ = 2 * (2 ^ 34 * L ^ 4) := by ring
      _ ≤ 2 * 2 ^ L := Nat.mul_le_mul_left _ ih
      _ = 2 ^ (L + 1) := by ring

/-- **Main theorem (graph form).** For all `t ≥ 2^64` there is a `K₄`-free graph with no
independent set of size `t` on at least `t³ / (2^50 log⁴ t)` vertices. -/
theorem main_graph (t : ℕ) (ht : 2 ^ 64 ≤ t) :
    ∃ N : ℕ, (t : ℝ) ^ 3 / (2 ^ 50 * Real.log t ^ 4) ≤ N ∧
      ∃ G : SimpleGraph (Fin N), G.CliqueFree 4 ∧ Gᶜ.CliqueFree t := by
  set L := Nat.log 2 t with hLdef
  have ht0 : t ≠ 0 := by positivity
  have hLt : 2 ^ L ≤ t := Nat.pow_log_le_self 2 ht0
  have htL : t < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) t
  have hL64 : 64 ≤ L := by
    rw [hLdef]; exact Nat.le_log_of_pow_le (by norm_num) ht
  have hL1 : 1 ≤ L := by omega
  have hL4 := pow_two_ge_L4 L hL64
  set D := 16384 * L ^ 2 with hD
  have hDpos : 0 < D := by positivity
  set Q := t / D with hQ
  have hQD : Q * D ≤ t := Nat.div_mul_le_self t D
  have hmod := Nat.div_add_mod t D
  have hmodlt := Nat.mod_lt t hDpos
  have hQD' : t < D * Q + D := by rw [hQ]; linarith
  -- `Q ≥ 2^20 L²`
  have hbig : 2 ^ 20 * L ^ 2 * D ≤ t := by
    calc 2 ^ 20 * L ^ 2 * D = 2 ^ 34 * L ^ 4 := by rw [hD]; ring
      _ ≤ 2 ^ L := hL4
      _ ≤ t := hLt
  have hQbig : 2 ^ 20 * L ^ 2 ≤ Q := by
    rw [hQ]; exact (Nat.le_div_iff_mul_le hDpos).mpr hbig
  have hQ2 : 2 ≤ Q := le_trans (le_trans (show 2 ≤ 2 ^ 20 * 1 by norm_num)
    (Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ hL1))) hQbig
  have hQ0 : Q ≠ 0 := by omega
  obtain ⟨q, hqp, hQq, hq2Q⟩ := Nat.exists_prime_lt_and_le_two_mul Q hQ0
  have : Fact q.Prime := ⟨hqp⟩
  have hqℓ : 2 ^ 20 * L ^ 2 ≤ q := by omega
  have hq2 : q ≤ 2 ^ L := by
    have hD4 : 4 ≤ D := by rw [hD]; nlinarith
    have h1 : 2 * Q * D < 2 ^ L * D := by
      calc 2 * Q * D = 2 * (Q * D) := by ring
        _ ≤ 2 * t := Nat.mul_le_mul_left _ hQD
        _ < 2 * 2 ^ (L + 1) := Nat.mul_lt_mul_of_pos_left htL (by norm_num)
        _ = 4 * 2 ^ L := by ring
        _ ≤ D * 2 ^ L := Nat.mul_le_mul_right _ hD4
        _ = 2 ^ L * D := by ring
    have := Nat.lt_of_mul_lt_mul_right h1
    omega
  obtain ⟨N, hN, H, hK4, hind⟩ := construction q L hL1 hqℓ hq2
  have htq : 8192 * q * L ^ 2 ≤ t := by
    calc 8192 * q * L ^ 2 ≤ 8192 * (2 * Q) * L ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hq2Q)
      _ = Q * D := by rw [hD]; ring
      _ ≤ t := hQD
  refine ⟨N, ?_, H, hK4, hind.mono htq⟩
  -- the vertex count
  have hQq' : Q + 1 ≤ q := hQq
  have hNnat : L ^ 2 * Q ^ 3 - 1 ≤ N := by
    refine le_trans ?_ hN
    apply Nat.sub_le_sub_right
    calc L ^ 2 * Q ^ 3 = L ^ 2 * Q ^ 2 * Q := by ring
      _ ≤ L ^ 2 * q ^ 2 * (q - 1) := by
          apply Nat.mul_le_mul
          · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
          · omega
  have hLQ1 : 1 ≤ L ^ 2 * Q ^ 3 := by
    have : 1 ≤ Q := by omega
    have : 1 ≤ L ^ 2 := Nat.one_le_pow _ _ hL1
    nlinarith [Nat.one_le_pow 3 Q (by omega)]
  have hNR : (L : ℝ) ^ 2 * (Q : ℝ) ^ 3 ≤ 2 * N := by
    have h1 : ((L ^ 2 * Q ^ 3 - 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hNnat
    rw [Nat.cast_sub hLQ1] at h1
    push_cast at h1
    have hLQ2 : 2 ≤ L ^ 2 * Q ^ 3 :=
      le_trans (show 2 ≤ 1 * 2 by norm_num) (Nat.mul_le_mul (Nat.one_le_pow _ _ hL1)
        (le_trans hQ2 (Nat.le_self_pow (by norm_num) Q)))
    have h2 : (2 : ℝ) ≤ (L : ℝ) ^ 2 * (Q : ℝ) ^ 3 := by exact_mod_cast hLQ2
    linarith
  have htR : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hDR : (D : ℝ) = 16384 * (L : ℝ) ^ 2 := by rw [hD]; push_cast; ring
  have hQR : (t : ℝ) ≤ 2 * D * Q := by
    have h1 : (t : ℝ) < D * Q + D := by exact_mod_cast hQD'
    have h2 : (D : ℝ) ≤ D * Q := by
      have : (1 : ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
      have : (0 : ℝ) ≤ D := Nat.cast_nonneg _
      nlinarith
    linarith
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hLlog : (L : ℝ) * Real.log 2 ≤ Real.log t := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hLt)
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hlogpos : 0 < Real.log t := by
    have : 0 < (L : ℝ) * Real.log 2 := by positivity
    linarith
  have hL2 : (L : ℝ) ≤ 2 * Real.log t := by nlinarith
  have hL4R : (L : ℝ) ^ 4 ≤ 16 * Real.log t ^ 4 := by
    have := pow_le_pow_left₀ (by positivity) hL2 4
    nlinarith
  rw [div_le_iff₀ (by positivity)]
  have hQ0R : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have h3 : (t : ℝ) ^ 3 ≤ (2 * D * Q) ^ 3 := pow_le_pow_left₀ htR.le hQR 3
  have h4 : (2 * (D : ℝ) * Q) ^ 3 = 2 ^ 45 * (L : ℝ) ^ 4 * ((L : ℝ) ^ 2 * (Q : ℝ) ^ 3) := by
    rw [hDR]; ring
  have h5 : 2 ^ 45 * (L : ℝ) ^ 4 * ((L : ℝ) ^ 2 * (Q : ℝ) ^ 3) ≤
      2 ^ 45 * (16 * Real.log t ^ 4) * (2 * N) := by
    apply mul_le_mul (mul_le_mul_of_nonneg_left hL4R (by norm_num)) hNR (by positivity)
      (by positivity)
  nlinarith

end MVR4t
