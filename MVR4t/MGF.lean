/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Data.Nat.Choose.Sum

/-!
# An exponential moment bound for a balanced binomial

For a sum `S` of `s` independent uniform signs, `E exp(μ S²) ≤ exp(μ s + 2 μ² s²)` when
`0 ≤ μ` and `4 μ s ≤ 1`. We prove it with binomial sums (no measure theory): writing
`S_{s+1} = S_s ± 1`, the identity `e^{μ(S-1)²} + e^{μ(S+1)²} = 2 e^{μ(S²+1)} cosh(2μS)` and
`cosh x ≤ e^{x²/2}` give `E e^{μ S_{s+1}²} ≤ e^μ E e^{(μ+2μ²) S_s²}`, and we iterate.

As a consequence, if the `s` vertices of a clique are split uniformly at random into two sides
`A, B`, then `E exp(-λ · 2|A||B|) ≤ exp(-λ s(s-1)/2 + λ² s²/2)` for `0 ≤ λ`, `2 λ s ≤ 1`
(`bsum_le`): the lower tail of the number of edges of the random complete bipartite graph.
-/

@[expose] public section

namespace MVR4t

open Finset Real

/-- `∑_k C(s,k) exp(μ (2k - s)²) = 2^s E exp(μ S²)`. -/
noncomputable def hsum (μ : ℝ) (s : ℕ) : ℝ :=
  ∑ k ∈ range (s + 1), (s.choose k : ℝ) * exp (μ * (2 * (k : ℝ) - s) ^ 2)

/-- Pascal's rule for weighted binomial sums. -/
lemma pascal_sum (s : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ range (s + 2), ((s + 1).choose k : ℝ) * f k =
      ∑ k ∈ range (s + 1), (s.choose k : ℝ) * (f k + f (k + 1)) := by
  rw [sum_range_succ', Nat.choose_zero_right]
  simp_rw [Nat.choose_succ_succ', Nat.cast_add, add_mul]
  rw [sum_add_distrib]
  have h1 : ∑ k ∈ range (s + 1), (s.choose k : ℝ) * (f k + f (k + 1)) =
      ∑ k ∈ range (s + 1), (s.choose k : ℝ) * f k +
        ∑ k ∈ range (s + 1), (s.choose k : ℝ) * f (k + 1) := by
    rw [← sum_add_distrib]; apply sum_congr rfl; intro k _; ring
  have h2 : ∑ k ∈ range (s + 1), (s.choose k : ℝ) * f k =
      ∑ k ∈ range s, (s.choose (k + 1) : ℝ) * f (k + 1) + f 0 := by
    rw [sum_range_succ', Nat.choose_zero_right, Nat.cast_one, one_mul]
  have h3 : ∑ k ∈ range (s + 1), (s.choose (k + 1) : ℝ) * f (k + 1) =
      ∑ k ∈ range s, (s.choose (k + 1) : ℝ) * f (k + 1) := by
    rw [sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero]
  rw [h1, h2, h3, Nat.cast_one, one_mul]
  ring

lemma exp_pair_le (μ S : ℝ) :
    exp (μ * (S - 1) ^ 2) + exp (μ * (S + 1) ^ 2) ≤
      2 * exp μ * exp ((μ + 2 * μ ^ 2) * S ^ 2) := by
  have hc := cosh_le_exp_half_sq (2 * μ * S)
  rw [cosh_eq] at hc
  have e1 : exp (μ * (S - 1) ^ 2) = exp (μ * (S ^ 2 + 1)) * exp (-(2 * μ * S)) := by
    rw [← exp_add]; ring_nf
  have e2 : exp (μ * (S + 1) ^ 2) = exp (μ * (S ^ 2 + 1)) * exp (2 * μ * S) := by
    rw [← exp_add]; ring_nf
  have e3 : 2 * exp μ * exp ((μ + 2 * μ ^ 2) * S ^ 2) =
      2 * exp (μ * (S ^ 2 + 1)) * exp ((2 * μ * S) ^ 2 / 2) := by
    rw [mul_assoc, mul_assoc, ← exp_add, ← exp_add]; ring_nf
  rw [e1, e2, e3]
  have hpos := exp_pos (μ * (S ^ 2 + 1))
  nlinarith

lemma hsum_succ_le (μ : ℝ) (s : ℕ) :
    hsum μ (s + 1) ≤ 2 * exp μ * hsum (μ + 2 * μ ^ 2) s := by
  unfold hsum
  rw [pascal_sum s (fun k => exp (μ * (2 * (k : ℝ) - ((s + 1 : ℕ) : ℝ)) ^ 2)), mul_sum]
  apply sum_le_sum
  intro k _
  have hc : (0 : ℝ) ≤ s.choose k := Nat.cast_nonneg _
  have := exp_pair_le μ (2 * (k : ℝ) - s)
  have ea : μ * (2 * (k : ℝ) - ((s + 1 : ℕ) : ℝ)) ^ 2 = μ * ((2 * (k : ℝ) - s) - 1) ^ 2 := by
    push_cast; ring
  have eb : μ * (2 * ((k + 1 : ℕ) : ℝ) - ((s + 1 : ℕ) : ℝ)) ^ 2 =
      μ * ((2 * (k : ℝ) - s) + 1) ^ 2 := by
    push_cast; ring
  simp only [ea, eb]
  calc (s.choose k : ℝ) * (exp (μ * ((2 * (k : ℝ) - s) - 1) ^ 2) +
        exp (μ * ((2 * (k : ℝ) - s) + 1) ^ 2))
      ≤ (s.choose k : ℝ) * (2 * exp μ * exp ((μ + 2 * μ ^ 2) * (2 * (k : ℝ) - s) ^ 2)) :=
        mul_le_mul_of_nonneg_left this hc
    _ = 2 * exp μ * ((s.choose k : ℝ) * exp ((μ + 2 * μ ^ 2) * (2 * (k : ℝ) - s) ^ 2)) := by
        ring

lemma hsum_nonneg (μ : ℝ) (s : ℕ) : 0 ≤ hsum μ s := by
  unfold hsum
  exact sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) (exp_pos _).le

/-- **Exponential moment of `S²`.** -/
theorem hsum_le : ∀ (s : ℕ) (μ : ℝ), 0 ≤ μ → 4 * μ * s ≤ 1 →
    hsum μ s ≤ 2 ^ s * exp (μ * s + 2 * μ ^ 2 * s ^ 2) := by
  intro s
  induction s with
  | zero =>
    intro μ _ _
    simp [hsum]
  | succ s ih =>
    intro μ hμ hcond
    push_cast at hcond
    set μ' := μ + 2 * μ ^ 2 with hμ'
    have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    have hμs : 4 * μ * s ≤ 1 - 4 * μ := by linarith
    have hμ4 : μ ≤ 1 / 4 := by nlinarith
    have hcond' : 4 * μ' * s ≤ 1 := by
      have : 8 * μ ^ 2 * s ≤ 4 * μ := by
        have h1 : 8 * μ ^ 2 * s = 2 * μ * (4 * μ * s) := by ring
        have h2 : 2 * μ * (4 * μ * s) ≤ 2 * μ * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        linarith
      rw [hμ']; nlinarith
    have hrec := hsum_succ_le μ s
    have hih := ih μ' (by positivity) hcond'
    have hkey : μ + (μ' * s + 2 * μ' ^ 2 * s ^ 2) ≤
        μ * ((s + 1 : ℕ) : ℝ) + 2 * μ ^ 2 * ((s + 1 : ℕ) : ℝ) ^ 2 := by
      push_cast
      have ht : 4 * μ * s ^ 2 ≤ s := by
        have := mul_le_mul_of_nonneg_right (show 4 * μ * s ≤ 1 by linarith) hs
        nlinarith
      have ht2 : 4 * μ ^ 2 * s ^ 2 ≤ 1 := by
        have h0 : 0 ≤ 2 * μ * s := by positivity
        have h1 : 2 * μ * s ≤ 1 := by linarith
        nlinarith
      have hdiff : μ * (s + 1) + 2 * μ ^ 2 * (s + 1) ^ 2 - (μ + (μ' * s + 2 * μ' ^ 2 * s ^ 2)) =
          2 * μ ^ 2 * (s + 1 - 4 * μ * s ^ 2 - 4 * μ ^ 2 * s ^ 2) := by
        rw [hμ']; ring
      have hnn : 0 ≤ 2 * μ ^ 2 * (s + 1 - 4 * μ * s ^ 2 - 4 * μ ^ 2 * s ^ 2) :=
        mul_nonneg (by positivity) (by linarith)
      linarith
    calc hsum μ (s + 1) ≤ 2 * exp μ * hsum μ' s := hrec
      _ ≤ 2 * exp μ * (2 ^ s * exp (μ' * s + 2 * μ' ^ 2 * s ^ 2)) :=
          mul_le_mul_of_nonneg_left hih (by positivity)
      _ = 2 ^ (s + 1) * exp (μ + (μ' * s + 2 * μ' ^ 2 * s ^ 2)) := by
          rw [Real.exp_add μ (μ' * s + 2 * μ' ^ 2 * s ^ 2), pow_succ]; ring
      _ ≤ 2 ^ (s + 1) * exp (μ * ((s + 1 : ℕ) : ℝ) + 2 * μ ^ 2 * ((s + 1 : ℕ) : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (exp_le_exp.mpr hkey) (by positivity)

/-- `∑_k C(s,k) exp(-λ·2k(s-k))`, i.e. `2^s E exp(-λ · 2|A||B|)` for a uniform split. -/
noncomputable def bsum (lam : ℝ) (s : ℕ) : ℝ :=
  ∑ k ∈ range (s + 1), (s.choose k : ℝ) * exp (-(lam * (2 * (k : ℝ) * ((s : ℝ) - k))))

/-- **Lower tail of a random complete bipartite graph on a clique.** -/
theorem bsum_le (lam : ℝ) (s : ℕ) (hlam : 0 ≤ lam) (hcond : 2 * lam * s ≤ 1) :
    bsum lam s ≤ 2 ^ s * exp (-(lam * ((s : ℝ) * (s - 1) / 2)) + lam ^ 2 * s ^ 2 / 2) := by
  have hb : bsum lam s = exp (-(lam / 2 * (s : ℝ) ^ 2)) * hsum (lam / 2) s := by
    unfold bsum hsum
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    have e : exp (-(lam * (2 * (k : ℝ) * ((s : ℝ) - k)))) =
        exp (-(lam / 2 * (s : ℝ) ^ 2)) * exp (lam / 2 * (2 * (k : ℝ) - s) ^ 2) := by
      rw [← exp_add]; congr 1; ring
    rw [e]; ring
  have h := hsum_le s (lam / 2) (by positivity) (by linarith)
  rw [hb]
  calc exp (-(lam / 2 * (s : ℝ) ^ 2)) * hsum (lam / 2) s
      ≤ exp (-(lam / 2 * (s : ℝ) ^ 2)) * (2 ^ s * exp (lam / 2 * s + 2 * (lam / 2) ^ 2 * s ^ 2)) :=
        mul_le_mul_of_nonneg_left h (exp_pos _).le
    _ = 2 ^ s * exp (-(lam * ((s : ℝ) * (s - 1) / 2)) + lam ^ 2 * s ^ 2 / 2) := by
        rw [mul_left_comm, ← exp_add]; congr 2; ring

end MVR4t
