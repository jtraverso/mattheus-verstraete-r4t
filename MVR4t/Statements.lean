/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import MVR4t.Final

/-!
# The statements in Mathlib-only form

* `onan_concrete`: Proposition 1 for four lines `y = m_i x + c_i` of `𝔽_{q²}²` pairwise meeting on
  the Hermitian curve `y^q + y = x^(q+1)`.
* `theorem3_concrete`: Theorem 3 on `Fin (q³(q-1))` for every prime `q ≥ 2^40`.
* `r4t_explicit`, `r4t_lower_bound`: Theorem 1 (lower bound).
-/

@[expose] public section

namespace MVR4t

open Finset SimpleGraph
open scoped Classical

/-- Proposition 1 in coordinates. -/
theorem onan_concrete {F : Type*} [Field F] [Fintype F] (q : ℕ) [Fact q.Prime] [CharP F q]
    (hF : Fintype.card F = q ^ 2) (m c : Fin 4 → F) (x y : Fin 4 → Fin 4 → F)
    (hl : Function.Injective (fun i => (m i, c i)))
    (hinc : ∀ i j, i ≠ j → y i j = m i * x i j + c i ∧ y i j = m j * x i j + c j ∧
      y i j ^ q + y i j = x i j ^ (q + 1))
    (hdist : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → (x i j, y i j) ≠ (x i k, y i k)) : False := by
  -- every line is a secant: it carries two distinct points of the curve
  have hsec : ∀ i, nrm q (m i) + trc q (c i) ≠ 0 := by
    intro i h0
    obtain ⟨j, k, hij, hik, hjk⟩ : ∃ j k : Fin 4, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
      fin_cases i
      · exact ⟨1, 2, by decide, by decide, by decide⟩
      · exact ⟨0, 2, by decide, by decide, by decide⟩
      · exact ⟨0, 1, by decide, by decide, by decide⟩
      · exact ⟨0, 1, by decide, by decide, by decide⟩
    apply hdist i j k hij hik hjk
    have key : ∀ j, i ≠ j → x i j = m i ^ q := by
      intro j hij
      obtain ⟨h1, -, h3⟩ := hinc i j hij
      have hon : trc q (m i * x i j + c i) = nrm q (x i j) := by
        rw [← h1]; simp only [trc, nrm]; exact h3
      rw [on_line_iff hF, add_comm, h0, nrm_eq_zero, sub_eq_zero] at hon
      exact hon
    have hx : x i j = x i k := by rw [key j hij, key k hik]
    have hy : y i j = y i k := by rw [(hinc i j hij).1, (hinc i k hik).1, hx]
    rw [hx, hy]
  let l : Fin 4 → ULn F q := fun i => ⟨(m i, c i), hsec i⟩
  let p : Fin 4 → Fin 4 → UPt F q := fun i j =>
    if h : i = j then ⟨(0, 0), by simp [trc, nrm, zero_pow (Nat.succ_ne_zero _),
        zero_pow (Nat.Prime.ne_zero Fact.out)]⟩
    else ⟨(x i j, y i j), by have := (hinc i j h).2.2; simp only [trc, nrm]; exact this⟩
  apply unital_no_onan hF l p
  · intro i j h; apply hl; simp only [l] at h; exact congrArg Subtype.val h
  · intro i j hij
    simp only [p, dif_neg hij, uinc, l]
    exact ⟨(hinc i j hij).1, (hinc i j hij).2.1⟩
  · intro i j k hij hik hjk h
    simp only [p, dif_neg hij, dif_neg hik] at h
    exact hdist i j k hij hik hjk (congrArg Subtype.val h)

lemma two_pow_ge_sq : ∀ L : ℕ, 40 ≤ L → 2 ^ 20 * (L + 1) ^ 2 ≤ 2 ^ L := by
  intro L hL
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ L hL ih =>
    have h1 : (L + 1 + 1) ^ 2 ≤ 2 * (L + 1) ^ 2 := by nlinarith
    calc 2 ^ 20 * (L + 1 + 1) ^ 2 ≤ 2 ^ 20 * (2 * (L + 1) ^ 2) := Nat.mul_le_mul_left _ h1
      _ = 2 * (2 ^ 20 * (L + 1) ^ 2) := by ring
      _ ≤ 2 * 2 ^ L := Nat.mul_le_mul_left _ ih
      _ = 2 ^ (L + 1) := by ring

lemma adjCnt_eq_filter {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X : Finset V) :
    adjCnt G X = #((X ×ˢ X).filter (fun p => G.Adj p.1 p.2)) := by
  rw [card_filter, sum_product]; rfl

/-- Theorem 3 on `Fin (q³(q-1))`. -/
theorem theorem3_concrete (q : ℕ) [Fact q.Prime] (hq : 2 ^ 40 ≤ q) :
    ∃ G : SimpleGraph (Fin (q ^ 3 * (q - 1))), G.CliqueFree 4 ∧
      ∀ X : Finset (Fin (q ^ 3 * (q - 1))), 256 * q ^ 2 ≤ #X →
        #X * (#X - 1) ≤ 128 * q * #((X ×ˢ X).filter (fun p => G.Adj p.1 p.2)) := by
  letI : Fintype (GaloisField q 2) := Fintype.ofFinite _
  set L := Nat.log 2 q
  have hL : 40 ≤ L := Nat.le_log_of_pow_le (by norm_num) hq
  have hqL : q < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) q
  have hLq : 2 ^ L ≤ q := Nat.pow_log_le_self 2 (by positivity)
  obtain ⟨G, hK4, hdens⟩ := good_graph (GaloisField q 2) q (galois_card q) (L + 1) (by omega)
    ((two_pow_ge_sq L hL).trans hLq) hqL.le
  have hcard : Fintype.card (ULn (GaloisField q 2) q) = q ^ 3 * (q - 1) := card_ULn (galois_card q)
  let e : Fin (q ^ 3 * (q - 1)) ≃ ULn (GaloisField q 2) q := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨G.comap e, cliqueFree_comap G e.toEmbedding hK4, fun X hX => ?_⟩
  have h := hdens (X.map e.toEmbedding) (by rw [card_map]; exact hX)
  rw [card_map] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  rw [← adjCnt_eq_filter]
  unfold adjCnt
  rw [sum_map]
  apply sum_congr rfl; intro i _
  rw [sum_map]
  rfl

/-- **Theorem 1 (lower bound), explicit form.** -/
theorem r4t_explicit (t : ℕ) (ht : 2 ^ 64 ≤ t) (n : ℕ)
    (hn : (n : ℝ) ≤ (t : ℝ) ^ 3 / (2 ^ 50 * Real.log t ^ 4)) :
    ∃ G : SimpleGraph (Fin n), G.CliqueFree 4 ∧ Gᶜ.CliqueFree t := by
  obtain ⟨N, hN, G, hG4, hGt⟩ := main_graph t ht
  exact ramsey_restrict G hG4 hGt n (by exact_mod_cast hn.trans hN)

/-- **Theorem 1 (lower bound): `r(4, t) = Ω(t³ / log⁴ t)`.** -/
theorem r4t_lower_bound : ∃ c : ℝ, 0 < c ∧ ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t → ∀ n : ℕ,
    (n : ℝ) ≤ c * (t : ℝ) ^ 3 / Real.log t ^ 4 →
      ∃ G : SimpleGraph (Fin n), G.CliqueFree 4 ∧ Gᶜ.CliqueFree t := by
  refine ⟨1 / 2 ^ 50, by positivity, 2 ^ 64, fun t ht n hn => r4t_explicit t ht n ?_⟩
  calc (n : ℝ) ≤ 1 / 2 ^ 50 * (t : ℝ) ^ 3 / Real.log t ^ 4 := hn
    _ = (t : ℝ) ^ 3 / (2 ^ 50 * Real.log t ^ 4) := by ring

end MVR4t
