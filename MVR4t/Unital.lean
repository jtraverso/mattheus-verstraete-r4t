/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import MVR4t.Field
public import MVR4t.ONan

/-!
# The affine part of the Hermitian unital

`F` is a field with `q²` elements, `q` prime. The points are the affine points `(x, y)` of the
Hermitian curve `y^q + y = x^(q+1)` (`q³` of them); the lines are the non-vertical secants
`y = m x + c`, i.e. the pairs `(m, c)` with `m^(q+1) + c^q + c ≠ 0` (`q³(q - 1)` of them). Every
secant contains exactly `q + 1` points, two distinct secants share at most one point, and there is
no O'Nan configuration (`unital_no_onan`, Proposition 1 of Mattheus–Verstraëte).

Compared with the paper we drop the point at infinity and the `q²` vertical secants; the
resulting partial linear space is a substructure of the Hermitian unital, which is all the proof
needs (it has `q⁴ - q³` lines instead of `q⁴ - q³ + q²`).
-/

@[expose] public section

namespace MVR4t

open Finset

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]
variable (q : ℕ) [hq : Fact q.Prime] [CharP F q]

/-- Affine points of the Hermitian curve `y^q + y = x^(q+1)`. -/
abbrev UPt := {pc : F × F // trc q pc.2 = nrm q pc.1}

/-- Non-vertical secants `y = m x + c` of the Hermitian curve. -/
abbrev ULn := {mc : F × F // nrm q mc.1 + trc q mc.2 ≠ 0}

variable {F q}

/-- Incidence: the point `(x, y)` lies on the line `y = m x + c`. -/
def uinc (p : UPt F q) (l : ULn F q) : Prop := p.1.2 = l.1.1 * p.1.1 + l.1.2

instance (p : UPt F q) (l : ULn F q) : Decidable (uinc p l) := by
  unfold uinc; infer_instance

variable (hF : Fintype.card F = q ^ 2)
include hF

lemma on_line_iff (x m c : F) :
    trc q (m * x + c) = nrm q x ↔ nrm q (x - m ^ q) = trc q c + nrm q m := by
  simp only [trc, nrm, frob_add, frob_sub, mul_pow, pow_succ _ q, frob_frob hF]
  constructor <;> intro h <;> linear_combination -h

lemma fixed_add {a b : F} (ha : a ^ q = a) (hb : b ^ q = b) : (a + b) ^ q = a + b := by
  rw [frob_add, ha, hb]

/-- Every secant contains exactly `q + 1` points of the curve. -/
lemma card_points_on_line (l : ULn F q) :
    #(univ.filter (fun p : UPt F q => uinc p l)) = q + 1 := by
  obtain ⟨⟨m, c⟩, hl⟩ := l
  set k := trc q c + nrm q m with hk
  have hk0 : k ≠ 0 := by rw [hk, add_comm]; exact hl
  have hkq : k ^ q = k := fixed_add hF (trc_fixed hF c) (nrm_fixed hF m)
  calc #(univ.filter (fun p : UPt F q => uinc p ⟨(m, c), hl⟩))
      = #(univ.filter (fun x : F => nrm q (x - m ^ q) = k)) := by
        apply Finset.card_bij (fun p _ => p.1.1)
        · intro p hp
          have hp' : p.1.2 = m * p.1.1 + c := (mem_filter.mp hp).2
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          rw [← on_line_iff hF, ← hp']; exact p.2
        · intro p hp p' hp' h
          have e1 : p.1.2 = m * p.1.1 + c := (mem_filter.mp hp).2
          have e2 : p'.1.2 = m * p'.1.1 + c := (mem_filter.mp hp').2
          apply Subtype.ext; apply Prod.ext h
          rw [e1, e2, h]
        · intro x hx
          have hx' : nrm q (x - m ^ q) = k := (mem_filter.mp hx).2
          refine ⟨⟨(x, m * x + c), (on_line_iff hF x m c).mpr hx'⟩, ?_, rfl⟩
          exact mem_filter.mpr ⟨mem_univ _, rfl⟩
    _ = #(univ.filter (fun x : F => nrm q x = k)) := by
        apply Finset.card_bij (fun x _ => x - m ^ q)
        · intro x hx; simpa using hx
        · intro x _ x' _ h; simpa using h
        · intro y hy
          exact ⟨y + m ^ q, by simpa using hy, by ring⟩
    _ = q + 1 := card_nrm_fiber hF hkq hk0

/-- There are `q³` points. -/
lemma card_UPt : Fintype.card (UPt F q) = q ^ 3 := by
  calc Fintype.card (UPt F q)
      = #(univ.filter (fun pc : F × F => trc q pc.2 = nrm q pc.1)) := Fintype.card_subtype _
    _ = ∑ x : F, #(univ.filter (fun y : F => trc q y = nrm q x)) := by
        rw [card_filter, ← univ_product_univ, sum_product]
        simp only [card_filter]
    _ = ∑ _x : F, q := by
        apply sum_congr rfl; intro x _; exact card_trc_fiber hF (nrm_fixed hF x)
    _ = q ^ 3 := by rw [sum_const, card_univ, hF, smul_eq_mul]; ring

/-- There are `q³ (q - 1)` secants. -/
lemma card_ULn : Fintype.card (ULn F q) = q ^ 3 * (q - 1) := by
  have h2 := two_le_q (q := q)
  calc Fintype.card (ULn F q)
      = #(univ.filter (fun mc : F × F => nrm q mc.1 + trc q mc.2 ≠ 0)) := Fintype.card_subtype _
    _ = ∑ m : F, #(univ.filter (fun c : F => nrm q m + trc q c ≠ 0)) := by
        rw [card_filter, ← univ_product_univ, sum_product]
        simp only [card_filter]
    _ = ∑ _m : F, (q ^ 2 - q) := by
        apply sum_congr rfl; intro m _
        have hfib := card_trc_fiber hF (a := -nrm q m) (by rw [frob_neg, nrm_fixed hF])
        have hsplit := card_filter_add_card_filter_not
          (s := (univ : Finset F)) (fun c : F => trc q c = -nrm q m)
        rw [card_univ, hF, hfib] at hsplit
        have : univ.filter (fun c : F => nrm q m + trc q c ≠ 0) =
            univ.filter (fun c : F => ¬ trc q c = -nrm q m) := by
          ext c; simp only [mem_filter, mem_univ, true_and]
          constructor
          · intro h h'; apply h; rw [h']; ring
          · intro h h'; apply h; linear_combination h'
        rw [this]; omega
    _ = q ^ 3 * (q - 1) := by
        rw [sum_const, card_univ, hF, smul_eq_mul]
        have : q ^ 2 - q = q * (q - 1) := by rw [Nat.mul_sub_one, sq]
        rw [this]; ring

/-- Two distinct secants share at most one point. -/
lemma unique_inter {p p' : UPt F q} {l l' : ULn F q} (h1 : uinc p l) (h2 : uinc p' l)
    (h3 : uinc p l') (h4 : uinc p' l') : p = p' ∨ l = l' := by
  unfold uinc at *
  by_cases hx : p.1.1 = p'.1.1
  · left
    apply Subtype.ext; apply Prod.ext hx
    rw [h1, h2, hx]
  · right
    have hsub : p.1.1 - p'.1.1 ≠ 0 := sub_ne_zero.mpr hx
    have hm : l.1.1 = l'.1.1 := by
      apply mul_right_cancel₀ hsub
      linear_combination h3 - h4 - h1 + h2
    apply Subtype.ext; apply Prod.ext hm
    linear_combination h3 - h1 - p.1.1 * hm

omit hF in
lemma herm_point (σ : F →+* F) (hσ : ∀ z, σ z = z ^ q) (p : UPt F q) :
    V3.herm σ ⟨p.1.1, p.1.2, 1⟩ ⟨p.1.1, p.1.2, 1⟩ = 0 := by
  have h := p.2
  simp only [trc, nrm] at h
  simp only [V3.herm, hσ, one_pow, pow_succ _ q] at *
  linear_combination -h

/-- **Proposition 1 (O'Nan).** No four secants pairwise meet on the curve with no point of the
curve on three of them. -/
theorem unital_no_onan (l : Fin 4 → ULn F q) (p : Fin 4 → Fin 4 → UPt F q)
    (hl : Function.Injective l)
    (hinc : ∀ i j, i ≠ j → uinc (p i j) (l i) ∧ uinc (p i j) (l j))
    (hdist : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → p i j ≠ p i k) : False := by
  have : ExpChar F q := ExpChar.prime hq.out
  let σ : F →+* F := frobenius F q
  have hσ : ∀ z, σ z = z ^ q := fun z => frobenius_def q z
  let L : Fin 4 → V3 F := fun i => ⟨(l i).1.1, -1, (l i).1.2⟩
  -- slopes are distinct
  have hslope : ∀ i j, i ≠ j → (l i).1.1 ≠ (l j).1.1 := by
    intro i j hij hm
    apply hij; apply hl
    obtain ⟨h1, h2⟩ := hinc i j hij
    unfold uinc at h1 h2
    apply Subtype.ext; apply Prod.ext hm
    linear_combination h2 - h1 - (p i j).1.1 * hm
  -- the cross product of two lines is a multiple of their common point
  have hcross : ∀ i j, i ≠ j → V3.cross (L i) (L j) =
      V3.smul ((l j).1.1 - (l i).1.1) ⟨(p i j).1.1, (p i j).1.2, 1⟩ := by
    intro i j hij
    obtain ⟨h1, h2⟩ := hinc i j hij
    unfold uinc at h1 h2
    ext
    · simp only [V3.cross, V3.smul, L]; linear_combination h2 - h1
    · simp only [V3.cross, V3.smul, L]
      linear_combination -(l j).1.1 * h1 + (l i).1.1 * h2
    · simp only [V3.cross, V3.smul, L]; ring
  apply V3.no_onan_lines σ L
  · intro i j k hij hik hjk hdet
    obtain ⟨h1, h2⟩ := hinc i j hij
    unfold uinc at h1 h2
    have hfac : V3.det (L i) (L j) (L k) =
        ((l j).1.1 - (l i).1.1) * ((l k).1.1 * (p i j).1.1 - (p i j).1.2 + (l k).1.2) := by
      simp only [V3.det, L]
      linear_combination ((l j).1.1 - (l k).1.1) * h1 + ((l k).1.1 - (l i).1.1) * h2
    rw [hfac] at hdet
    rcases mul_eq_zero.mp hdet with h | h
    · exact hslope i j hij (by linear_combination -h)
    · -- `p i j` lies on `l k`, so it equals `p i k`
      have hon : uinc (p i j) (l k) := by unfold uinc; linear_combination -h
      obtain ⟨h3, h4⟩ := hinc i k hik
      rcases unique_inter hF h1 h3 hon h4 with h' | h'
      · exact hdist i j k hij hik hjk h'
      · exact hik (hl h')
  · intro i j hij
    rw [hcross i j hij, V3.herm_smul_self, herm_point σ hσ, mul_zero]

end MVR4t
