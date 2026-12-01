/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# The O'Nan configuration (Mattheus–Verstraëte, Proposition 1)

Vectors of `F³` are written as triples. For a ring endomorphism `σ` of a field `F` we use the
sesquilinear form `h(u, v) = u₁ σ(v₁) - u₂ σ(v₃) - u₃ σ(v₂)`, whose isotropic vectors `(x, y, 1)`
are the affine points of the Hermitian curve `y^q + y = x^(q+1)` when `σ` is the Frobenius `x ↦ x^q`
of `𝔽_{q²}`.

`no_onan_core` is the determinant argument of the paper: three independent isotropic vectors
`A, B, C` with `A + B`, `C - A`, `B + C` isotropic do not exist, because the Gram matrix would be
singular (zero diagonal, skew off-diagonal) while it factors as `M J σ(M)ᵀ` with all factors
nonsingular. `no_onan_lines` translates four lines `L₁, …, L₄` with independent triples and
isotropic pairwise cross products into such `A, B, C`.
-/

@[expose] public section

namespace MVR4t

/-- Vectors of `F³`. -/
@[ext] structure V3 (F : Type*) where
  a : F
  b : F
  c : F

namespace V3

variable {F : Type*} [Field F]

/-- Scalar multiple. -/
def smul (t : F) (u : V3 F) : V3 F := ⟨t * u.a, t * u.b, t * u.c⟩

/-- Cross product. -/
def cross (u v : V3 F) : V3 F :=
  ⟨u.b * v.c - u.c * v.b, u.c * v.a - u.a * v.c, u.a * v.b - u.b * v.a⟩

/-- Determinant of the matrix with rows `u, v, w`. -/
def det (u v w : V3 F) : F :=
  u.a * (v.b * w.c - v.c * w.b) - u.b * (v.a * w.c - v.c * w.a) + u.c * (v.a * w.b - v.b * w.a)

/-- The sesquilinear form `h(u, v) = u₁ σ(v₁) - u₂ σ(v₃) - u₃ σ(v₂)`. -/
def herm (σ : F →+* F) (u v : V3 F) : F := u.a * σ v.a - u.b * σ v.c - u.c * σ v.b

/-- Sum of vectors. -/
def add (u v : V3 F) : V3 F := ⟨u.a + v.a, u.b + v.b, u.c + v.c⟩

/-- Difference of vectors. -/
def sub (u v : V3 F) : V3 F := ⟨u.a - v.a, u.b - v.b, u.c - v.c⟩

lemma herm_add_self (σ : F →+* F) (u v : V3 F) :
    herm σ (add u v) (add u v) = herm σ u u + herm σ v v + herm σ u v + herm σ v u := by
  simp only [herm, add, map_add]; ring

lemma herm_sub_self (σ : F →+* F) (u v : V3 F) :
    herm σ (sub u v) (sub u v) = herm σ u u + herm σ v v - herm σ u v - herm σ v u := by
  simp only [herm, sub, map_sub]; ring

lemma herm_smul_self (σ : F →+* F) (t : F) (u : V3 F) :
    herm σ (smul t u) (smul t u) = t * σ t * herm σ u u := by
  simp only [herm, smul, map_mul]; ring

/-- The Gram determinant of `h` factors as `-det(M) σ(det M)`. -/
lemma gram_det (σ : F →+* F) (A B C : V3 F) :
    let g := herm σ
    g A A * (g B B * g C C - g B C * g C B) - g A B * (g B A * g C C - g B C * g C A)
      + g A C * (g B A * g C B - g B B * g C A) = -(det A B C * σ (det A B C)) := by
  simp only [herm, det, map_sub, map_mul, map_add]; ring

lemma det_cross_cross (u v w : V3 F) :
    det (cross u v) (cross u w) (cross v w) = det u v w ^ 2 := by
  simp only [det, cross]; ring

lemma cross_add_right (u v w : V3 F) : cross u (add v w) = add (cross u v) (cross u w) := by
  ext <;> simp only [cross, add] <;> ring

lemma cross_smul_smul (s t : F) (u v : V3 F) : cross (smul s u) (smul t v) = smul (s * t) (cross u v) := by
  ext <;> simp only [cross, smul] <;> ring

lemma cross_anti (u v : V3 F) : cross v u = smul (-1) (cross u v) := by
  ext <;> simp only [cross, smul] <;> ring

lemma det_smul (r s t : F) (u v w : V3 F) :
    det (smul r u) (smul s v) (smul t w) = r * s * t * det u v w := by
  simp only [det, smul]; ring

/-- Cramer's rule in `F³`. -/
lemma cramer (u v w z : V3 F) :
    smul (det u v w) z = add (add (smul (det z v w) u) (smul (det u z w) v)) (smul (det u v z) w) := by
  ext <;> simp only [smul, add, det] <;> ring

/-- **Core of Proposition 1.** -/
theorem no_onan_core (σ : F →+* F) (A B C : V3 F) (hdet : det A B C ≠ 0)
    (hA : herm σ A A = 0) (hB : herm σ B B = 0) (hC : herm σ C C = 0)
    (hAB : herm σ (add A B) (add A B) = 0) (hCA : herm σ (sub C A) (sub C A) = 0)
    (hBC : herm σ (add B C) (add B C) = 0) : False := by
  rw [herm_add_self, hA, hB] at hAB
  rw [herm_sub_self, hC, hA] at hCA
  rw [herm_add_self, hB, hC] at hBC
  have key := gram_det σ A B C
  simp only at key
  rw [hA, hB, hC] at key
  have h1 : herm σ B A = -herm σ A B := by linear_combination hAB
  have h2 : herm σ A C = -herm σ C A := by linear_combination -hCA
  have h3 : herm σ C B = -herm σ B C := by linear_combination hBC
  rw [h1, h2, h3] at key
  have hz : det A B C * σ (det A B C) = 0 := by linear_combination key
  rcases mul_eq_zero.mp hz with h | h
  · exact hdet h
  · exact hdet ((map_eq_zero σ).mp h)

/-- **Four lines version.** Four vectors `L₀, …, L₃` of `F³`, any three of them independent, whose
six pairwise cross products are isotropic, do not exist. -/
theorem no_onan_lines (σ : F →+* F) (L : Fin 4 → V3 F)
    (hdet : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k → det (L i) (L j) (L k) ≠ 0)
    (hiso : ∀ i j : Fin 4, i ≠ j → herm σ (cross (L i) (L j)) (cross (L i) (L j)) = 0) : False := by
  set D := det (L 0) (L 1) (L 2) with hD
  have hD0 : D ≠ 0 := hdet 0 1 2 (by decide) (by decide) (by decide)
  -- coefficients of `L 3` in the basis `L 0, L 1, L 2`, multiplied by `D`
  set α := det (L 3) (L 1) (L 2)
  set β := det (L 0) (L 3) (L 2)
  set γ := det (L 0) (L 1) (L 3)
  have hα : α ≠ 0 := by
    have h := hdet 3 1 2 (by decide) (by decide) (by decide); exact h
  have hβ : β ≠ 0 := by
    intro h0
    apply hdet 0 2 3 (by decide) (by decide) (by decide)
    have : det (L 0) (L 2) (L 3) = -β := by simp only [β, det]; ring
    rw [this, h0, neg_zero]
  have hγ : γ ≠ 0 := by
    intro h0
    apply hdet 0 1 3 (by decide) (by decide) (by decide)
    exact h0
  have hcr := cramer (L 0) (L 1) (L 2) (L 3)
  -- scaled lines
  set M0 := smul α (L 0)
  set M1 := smul β (L 1)
  set M2 := smul γ (L 2)
  have hM3 : smul D (L 3) = add (add M0 M1) M2 := hcr
  set A := cross M0 M1
  set B := cross M0 M2
  set C := cross M1 M2
  have iso_smul : ∀ (t s : F) (i j : Fin 4), i ≠ j →
      herm σ (smul (t * s) (cross (L i) (L j))) (smul (t * s) (cross (L i) (L j))) = 0 := by
    intro t s i j hij
    rw [herm_smul_self, hiso i j hij, mul_zero]
  have hA : herm σ A A = 0 := by
    simp only [A, M0, M1, cross_smul_smul]; exact iso_smul _ _ 0 1 (by decide)
  have hB : herm σ B B = 0 := by
    simp only [B, M0, M2, cross_smul_smul]; exact iso_smul _ _ 0 2 (by decide)
  have hC : herm σ C C = 0 := by
    simp only [C, M1, M2, cross_smul_smul]; exact iso_smul _ _ 1 2 (by decide)
  -- `cross (L i) (D • L 3)` in terms of `A, B, C`
  have e0 : cross M0 (smul D (L 3)) = add A B := by
    rw [hM3, cross_add_right, cross_add_right]
    have : cross M0 M0 = ⟨0, 0, 0⟩ := by ext <;> simp only [cross] <;> ring
    rw [this]; ext <;> simp only [add, A, B] <;> ring
  have e1 : cross M1 (smul D (L 3)) = sub C A := by
    rw [hM3, cross_add_right, cross_add_right]
    have : cross M1 M1 = ⟨0, 0, 0⟩ := by ext <;> simp only [cross] <;> ring
    rw [this, cross_anti M0 M1]; ext <;> simp only [add, sub, smul, A, C] <;> ring
  have e2 : cross M2 (smul D (L 3)) = smul (-1) (add B C) := by
    rw [hM3, cross_add_right, cross_add_right]
    have : cross M2 M2 = ⟨0, 0, 0⟩ := by ext <;> simp only [cross] <;> ring
    rw [this, cross_anti M0 M2, cross_anti M1 M2]
    ext <;> simp only [add, smul, B, C] <;> ring
  have hAB : herm σ (add A B) (add A B) = 0 := by
    rw [← e0]; simp only [M0, cross_smul_smul]; exact iso_smul _ _ 0 3 (by decide)
  have hCA : herm σ (sub C A) (sub C A) = 0 := by
    rw [← e1]; simp only [M1, cross_smul_smul]; exact iso_smul _ _ 1 3 (by decide)
  have hBC : herm σ (add B C) (add B C) = 0 := by
    have h2 : herm σ (cross M2 (smul D (L 3))) (cross M2 (smul D (L 3))) = 0 := by
      simp only [M2, cross_smul_smul]; exact iso_smul _ _ 2 3 (by decide)
    rw [e2, herm_smul_self] at h2
    simpa [map_neg, map_one] using h2
  have hdetABC : det A B C ≠ 0 := by
    simp only [A, B, C, det_cross_cross, M0, M1, M2, det_smul]
    exact pow_ne_zero _ (mul_ne_zero (mul_ne_zero (mul_ne_zero hα hβ) hγ) hD0)
  exact no_onan_core σ A B C hdetABC hA hB hC hAB hCA hBC

end V3

end MVR4t
