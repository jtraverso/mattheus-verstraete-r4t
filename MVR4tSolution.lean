/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import MVR4t.Statements

/-!
# Proof of the statements in `MVR4tChallenge.lean`

The statements are restated verbatim and proved by the library `MVR4t`
(`MVR4t/Statements.lean` and the files it imports).
-/

@[expose] public section

namespace MattheusVerstraete

/-- **Theorem 1 (lower bound).** There are `c > 0` and `t₀` such that for every `t ≥ t₀` and
every `n ≤ c t³ / log⁴ t` some graph on `n` vertices has no `K₄` and no independent set of size
`t`; that is, `r(4, t) > c t³ / log⁴ t`. -/
theorem r4t_lower_bound : ∃ c : ℝ, 0 < c ∧ ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t → ∀ n : ℕ,
    (n : ℝ) ≤ c * (t : ℝ) ^ 3 / Real.log t ^ 4 →
      ∃ G : SimpleGraph (Fin n), G.CliqueFree 4 ∧ Gᶜ.CliqueFree t :=
  MVR4t.r4t_lower_bound

/-- **Theorem 1 (lower bound), explicit constants.** -/
theorem r4t_explicit (t : ℕ) (ht : 2 ^ 64 ≤ t) (n : ℕ)
    (hn : (n : ℝ) ≤ (t : ℝ) ^ 3 / (2 ^ 50 * Real.log t ^ 4)) :
    ∃ G : SimpleGraph (Fin n), G.CliqueFree 4 ∧ Gᶜ.CliqueFree t :=
  MVR4t.r4t_explicit t ht n hn

open scoped Classical in
/-- **Theorem 3.** A pseudorandom `K₄`-free graph for every prime `q ≥ 2^40`. -/
theorem theorem3 (q : ℕ) [Fact q.Prime] (hq : 2 ^ 40 ≤ q) :
    ∃ G : SimpleGraph (Fin (q ^ 3 * (q - 1))), G.CliqueFree 4 ∧
      ∀ X : Finset (Fin (q ^ 3 * (q - 1))), 256 * q ^ 2 ≤ X.card →
        X.card * (X.card - 1) ≤
          128 * q * ((X ×ˢ X).filter (fun p => G.Adj p.1 p.2)).card :=
  MVR4t.theorem3_concrete q hq

/-- **Proposition 1 (O'Nan).** In `𝔽_{q²}` (`q` prime), there are no four distinct lines
`y = mᵢ x + cᵢ` and points `(x i j, y i j)` on lines `i` and `j` and on the Hermitian curve
`y^q + y = x^(q+1)`, such that no point is common to three of the lines. -/
theorem hermitian_no_onan {F : Type*} [Field F] [Fintype F] (q : ℕ) [Fact q.Prime] [CharP F q]
    (hF : Fintype.card F = q ^ 2) (m c : Fin 4 → F) (x y : Fin 4 → Fin 4 → F)
    (hl : Function.Injective (fun i => (m i, c i)))
    (hinc : ∀ i j, i ≠ j → y i j = m i * x i j + c i ∧ y i j = m j * x i j + c j ∧
      y i j ^ q + y i j = x i j ^ (q + 1))
    (hdist : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → (x i j, y i j) ≠ (x i k, y i k)) : False :=
  MVR4t.onan_concrete q hF m c x y hl hinc hdist

end MattheusVerstraete
