/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import MVR4t.Unital
public import MVR4t.Pseudo
public import MVR4t.Extend
public import MVR4t.Sampling
public import MVR4t.Numeric
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# The construction for one prime `q` (Theorem 3 and Section 4.2)

For a prime `q` and `ℓ ≥ 1` with `2^20 ℓ² ≤ q ≤ 2^ℓ`:

* `pseudorandom_graph` (Theorem 3): a `K₄`-free graph on the `q³(q-1)` secants of the affine
  Hermitian unital in which every set `X` of at least `256 q²` vertices spans at least
  `|X|(|X|-1) / (128 q)` ordered adjacent pairs (that is, `e(X) ≥ |X|(|X|-1)/(256 q)`);
* `construction`: a `K₄`-free graph on at least `ℓ² q² (q-1) - 1` vertices with no independent set
  of size `8192 q ℓ²`.
-/

@[expose] public section

namespace MVR4t

open Finset SimpleGraph Real
open scoped Classical

section comap

variable {V W : Type*}

lemma cliqueFree_comap (G : SimpleGraph W) (e : V ↪ W) {s : ℕ} (h : G.CliqueFree s) :
    (G.comap e).CliqueFree s := by
  intro S hS
  apply h (S.map e)
  rw [isNClique_iff] at hS ⊢
  refine ⟨?_, by rw [card_map]; exact hS.2⟩
  intro x hx y hy hxy
  rw [coe_map] at hx hy
  obtain ⟨i, hi, rfl⟩ := hx
  obtain ⟨j, hj, rfl⟩ := hy
  have hij : i ≠ j := fun h => hxy (by rw [h])
  exact hS.1 hi hj hij

lemma compl_cliqueFree_comap (G : SimpleGraph W) (e : V ↪ W) (t : ℕ)
    (h : ∀ I : Finset W, (∀ x ∈ I, x ∈ Set.range e) → #I = t → ∃ a ∈ I, ∃ b ∈ I, G.Adj a b) :
    (G.comap e)ᶜ.CliqueFree t := by
  intro S hS
  rw [isNClique_iff] at hS
  obtain ⟨a, ha, b, hb, hab⟩ := h (S.map e)
    (fun x hx => by obtain ⟨i, -, rfl⟩ := mem_map.mp hx; exact ⟨i, rfl⟩)
    (by rw [card_map]; exact hS.2)
  obtain ⟨i, hi, rfl⟩ := mem_map.mp ha
  obtain ⟨j, hj, rfl⟩ := mem_map.mp hb
  have hij : i ≠ j := fun h => by subst h; exact G.irrefl hab
  have := hS.1 (mem_coe.mpr hi) (mem_coe.mpr hj) hij
  rw [compl_adj] at this
  exact this.2 hab

lemma edge_of_compl_cliqueFree (G : SimpleGraph W) (t : ℕ) (h : Gᶜ.CliqueFree t)
    (I : Finset W) (hI : #I = t) : ∃ a ∈ I, ∃ b ∈ I, G.Adj a b := by
  by_contra hcon
  push_neg at hcon
  apply h I
  rw [isNClique_iff]
  refine ⟨fun a ha b hb hab => ?_, hI⟩
  rw [compl_adj]
  exact ⟨hab, hcon a ha b hb⟩

/-- Restricting a Ramsey graph to fewer vertices. -/
lemma ramsey_restrict {N : ℕ} (G : SimpleGraph (Fin N)) {s t : ℕ} (hs : G.CliqueFree s)
    (ht : Gᶜ.CliqueFree t) (n : ℕ) (hn : n ≤ N) :
    ∃ H : SimpleGraph (Fin n), H.CliqueFree s ∧ Hᶜ.CliqueFree t := by
  let e : Fin n ↪ Fin N := Fin.castLEEmb hn
  exact ⟨G.comap e, cliqueFree_comap G e hs,
    compl_cliqueFree_comap G e t (fun I _ hI => edge_of_compl_cliqueFree G t ht I hI)⟩

end comap

section field

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]
variable (q : ℕ) [hq : Fact q.Prime] [CharP F q]

lemma unital_hyps (hF : Fintype.card F = q ^ 2) :
    UniqueInter (uinc (F := F) (q := q)) ∧ NoONan (uinc (F := F) (q := q)) ∧
      (∀ l : ULn F q, #(univ.filter (fun p : UPt F q => uinc p l)) = q + 1) := by
  refine ⟨fun p p' l l' h1 h2 h3 h4 => unique_inter hF h1 h2 h3 h4,
    fun l p hl hinc hdist => unital_no_onan hF l p hl hinc hdist, fun l => ?_⟩
  convert card_points_on_line hF l

lemma card_ULn_le (hF : Fintype.card F = q ^ 2) (ℓ : ℕ) (hq2 : q ≤ 2 ^ ℓ) :
    Fintype.card (ULn F q) ≤ 2 ^ (4 * ℓ) := by
  rw [card_ULn hF]
  calc q ^ 3 * (q - 1) ≤ q ^ 3 * q := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ = q ^ 4 := by ring
    _ ≤ (2 ^ ℓ) ^ 4 := Nat.pow_le_pow_left hq2 4
    _ = 2 ^ (4 * ℓ) := by rw [← pow_mul, mul_comm]

/-- The graph of Theorem 3 on the secants, with its two properties. -/
theorem good_graph (hF : Fintype.card F = q ^ 2) (ℓ : ℕ) (hℓ : 1 ≤ ℓ)
    (hqℓ : 2 ^ 20 * ℓ ^ 2 ≤ q) (hq2 : q ≤ 2 ^ ℓ) :
    ∃ G : SimpleGraph (ULn F q), G.CliqueFree 4 ∧
      ∀ X : Finset (ULn F q), 256 * q ^ 2 ≤ #X →
        #X * (#X - 1) ≤ 128 * q * adjCnt G X := by
  obtain ⟨hU, hO, hline⟩ := unital_hyps F q hF
  have hP : Fintype.card (UPt F q) ≤ q ^ 3 := (card_UPt hF).le
  obtain ⟨χ, hχ⟩ := exists_good_coloring hU q ℓ (fun l => by convert hline l) hP hℓ hqℓ (card_ULn_le F q hF ℓ hq2)
  refine ⟨colGraph uinc χ, colGraph_cliqueFree hU hO χ, fun X hX => ?_⟩
  have hq1 : 1 ≤ q := le_trans (by nlinarith [Nat.one_le_pow 2 ℓ hℓ]) hqℓ
  have hm2 : 2 ≤ 256 * q ^ 2 := by nlinarith
  have hl := adjCnt_large (colGraph uinc χ) (256 * q ^ 2) (512 * q ^ 3) hm2
    (fun Y hY => hχ Y hY) X hX
  set N := #X
  set a := adjCnt (colGraph uinc χ) X
  have hmm : (256 * q ^ 2) * (256 * q ^ 2 - 1) ≤ (256 * q ^ 2) * (256 * q ^ 2) :=
    Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have h1 : 512 * q ^ 3 * (N * (N - 1)) ≤ 512 * q ^ 3 * (128 * q * a) := by
    calc 512 * q ^ 3 * (N * (N - 1)) ≤ a * ((256 * q ^ 2) * (256 * q ^ 2 - 1)) := hl
      _ ≤ a * ((256 * q ^ 2) * (256 * q ^ 2)) := Nat.mul_le_mul_left _ hmm
      _ = 512 * q ^ 3 * (128 * q * a) := by ring
  exact Nat.le_of_mul_le_mul_left h1 (Nat.mul_pos (by norm_num) (pow_pos (by omega) 3))

/-- **The construction for one prime.** -/
theorem construction_field (hF : Fintype.card F = q ^ 2) (ℓ : ℕ) (hℓ : 1 ≤ ℓ)
    (hqℓ : 2 ^ 20 * ℓ ^ 2 ≤ q) (hq2 : q ≤ 2 ^ ℓ) :
    ∃ N : ℕ, ℓ ^ 2 * q ^ 2 * (q - 1) - 1 ≤ N ∧
      ∃ H : SimpleGraph (Fin N), H.CliqueFree 4 ∧ Hᶜ.CliqueFree (8192 * q * ℓ ^ 2) := by
  obtain ⟨G, hK4, hdens⟩ := good_graph F q hF ℓ hℓ hqℓ hq2
  have hℓ2 : 1 ≤ ℓ ^ 2 := Nat.one_le_pow _ _ hℓ
  have hq20 : 2 ^ 20 ≤ q := le_trans (by nlinarith) hqℓ
  have hqℓ' : ℓ ^ 2 ≤ q := le_trans (by nlinarith) hqℓ
  have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hq0 : (q : ℝ) ≠ 0 := hqR.ne'
  have hq20' : 1048576 ≤ q := le_trans (by norm_num) hq20
  set n := Fintype.card (ULn F q) with hn
  have hncard : n = q ^ 3 * (q - 1) := card_ULn hF
  set β : ℝ := 1 / (128 * q) with hβ
  have hβ0 : 0 ≤ β := by positivity
  have hβ1 : β ≤ 1 := by
    rw [hβ, div_le_one (by linarith)]
    have : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
    linarith
  -- degree condition
  have hdeg : ∀ X : Finset (ULn F q), 256 * q ^ 2 ≤ #X →
      ∃ v ∈ X, ((#X : ℝ) - 1) * β ≤ #(X.filter (G.Adj v)) := by
    intro X hX
    have hne : X.Nonempty := card_pos.mp (by nlinarith)
    obtain ⟨v, hv, hmax⟩ := exists_max_image X (fun v => #(X.filter (G.Adj v))) hne
    refine ⟨v, hv, ?_⟩
    have hsum : adjCnt G X ≤ #X * #(X.filter (G.Adj v)) := by
      unfold adjCnt
      calc ∑ l ∈ X, ∑ m ∈ X, (if G.Adj l m then 1 else 0)
          = ∑ l ∈ X, #(X.filter (G.Adj l)) := by
            apply sum_congr rfl; intro l _; rw [card_filter]
        _ ≤ ∑ _l ∈ X, #(X.filter (G.Adj v)) := sum_le_sum hmax
        _ = #X * #(X.filter (G.Adj v)) := by rw [sum_const, smul_eq_mul]
    have h1 := (hdens X hX).trans (Nat.mul_le_mul_left (128 * q) hsum)
    have hXpos : 0 < #X := card_pos.mpr hne
    have h2 : #X - 1 ≤ 128 * q * #(X.filter (G.Adj v)) := by
      have : #X * (#X - 1) ≤ #X * (128 * q * #(X.filter (G.Adj v))) := by
        calc #X * (#X - 1) ≤ 128 * q * (#X * #(X.filter (G.Adj v))) := h1
          _ = #X * (128 * q * #(X.filter (G.Adj v))) := by ring
      exact Nat.le_of_mul_le_mul_left this hXpos
    have h3 : ((#X : ℝ) - 1) ≤ 128 * q * #(X.filter (G.Adj v)) := by
      have : ((#X - 1 : ℕ) : ℝ) ≤ ((128 * q * #(X.filter (G.Adj v)) : ℕ) : ℝ) := by
        exact_mod_cast h2
      rw [Nat.cast_sub (by omega)] at this; push_cast at this; exact this
    rw [hβ]
    rw [mul_one_div, div_le_iff₀ (by linarith)]
    linarith
  -- the number of shrinking steps
  have hr : (n : ℝ) * (1 - β) ^ (512 * q * ℓ) < ((256 * q ^ 2 : ℕ) : ℝ) := by
    have h1 : (1 - β) ^ (512 * q * ℓ) ≤ exp (-(4 * ℓ : ℝ)) := by
      calc (1 - β) ^ (512 * q * ℓ) ≤ exp (-β) ^ (512 * q * ℓ) :=
            pow_le_pow_left₀ (by linarith) (one_sub_le_exp_neg β) _
        _ = exp (-(4 * ℓ : ℝ)) := by
            rw [← exp_nat_mul]; congr 1; rw [hβ]; push_cast
            rw [mul_neg, neg_inj, show (512 : ℝ) * q * ℓ * (1 / (128 * q)) = 4 * ℓ * (q / q) by ring,
              div_self hq0, mul_one]
    have h2 : (n : ℝ) ≤ (2 : ℝ) ^ (4 * ℓ) := by
      exact_mod_cast card_ULn_le F q hF ℓ hq2
    have h3 : (2 : ℝ) ^ (4 * ℓ) < exp ((4 * ℓ : ℕ) : ℝ) := two_pow_lt_exp (4 * ℓ) (by omega)
    have h4 : (1 : ℝ) ≤ ((256 * q ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ 256 * q ^ 2 by nlinarith)
    calc (n : ℝ) * (1 - β) ^ (512 * q * ℓ) ≤ (2 : ℝ) ^ (4 * ℓ) * exp (-(4 * ℓ : ℝ)) :=
          mul_le_mul h2 h1 (by positivity) (by positivity)
      _ < exp ((4 * ℓ : ℕ) : ℝ) * exp (-(4 * ℓ : ℝ)) :=
          mul_lt_mul_of_pos_right h3 (exp_pos _)
      _ = 1 := by rw [← exp_add]; push_cast; simp
      _ ≤ _ := h4
  have hne : Nonempty (ULn F q) := by
    rw [← Fintype.card_pos_iff, ← hn, hncard]
    exact Nat.mul_pos (pow_pos (by omega) 3) (by omega)
  have hcount := card_indep_le (G := G) β hβ0 hβ1 (256 * q ^ 2) hdeg (512 * q * ℓ) hr (8192 * q * ℓ ^ 2)
  -- sampling
  set k := ℓ ^ 2 * q ^ 2 * (q - 1) with hk
  have hkn : k ≤ n := by
    rw [hncard, hk]
    calc ℓ ^ 2 * q ^ 2 * (q - 1) ≤ q * q ^ 2 * (q - 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hqℓ')
      _ = q ^ 3 * (q - 1) := by ring
  have htk : 8192 * q * ℓ ^ 2 ≤ k := by
    rw [hk]
    have : 8192 ≤ q * (q - 1) := by
      have : 1048575 ≤ q - 1 := by omega
      nlinarith
    calc 8192 * q * ℓ ^ 2 ≤ q * (q - 1) * q * ℓ ^ 2 := by
          apply Nat.mul_le_mul_right; exact Nat.mul_le_mul_right _ this
      _ = ℓ ^ 2 * q ^ 2 * (q - 1) := by ring
  have hratio : (k : ℝ) / n = (ℓ : ℝ) ^ 2 / q := by
    rw [hncard, hk]
    have h1 : ((q - 1 : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (show 0 < q - 1 by omega)).ne'
    push_cast
    rw [div_eq_div_iff (mul_ne_zero (pow_ne_zero 3 hq0) h1) hq0]
    ring
  have hcnt : (#(indepSets G (8192 * q * ℓ ^ 2)) : ℝ) *
      ((k : ℝ) / n) ^ (8192 * q * ℓ ^ 2) < 2 := by
    rw [hratio]
    have hb := count_bound q ℓ hℓ hqℓ' hq2 (by omega)
    have hc2 : #(indepSets G (8192 * q * ℓ ^ 2)) ≤ ∑ j ∈ range (512 * q * ℓ + 1),
        (q ^ 3 * (q - 1)).choose j * (256 * q ^ 2).choose (8192 * q * ℓ ^ 2 - j) := by
      rw [← hncard]; exact hcount
    refine lt_of_le_of_lt ?_ hb
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast hc2
  obtain ⟨W, hWk, hWind⟩ := exists_sample G k (8192 * q * ℓ ^ 2) (by nlinarith) htk hkn hcnt
  -- transport to `Fin #W`
  let e : Fin #W ↪ ULn F q := ⟨fun i => (W.equivFin.symm i : ULn F q), fun i j h => by
    simpa using Subtype.ext h⟩
  refine ⟨#W, hWk, G.comap e, cliqueFree_comap G e hK4, ?_⟩
  apply compl_cliqueFree_comap G e
  intro I hI hIt
  apply hWind I _ hIt
  intro x hx
  obtain ⟨i, rfl⟩ := hI x hx
  exact (W.equivFin.symm i).2

end field

/-- The field with `q²` elements. -/
lemma galois_card (q : ℕ) [Fact q.Prime] :
    @Fintype.card (GaloisField q 2) (Fintype.ofFinite _) = q ^ 2 := by
  exact (@Nat.card_eq_fintype_card (GaloisField q 2) (Fintype.ofFinite _)).symm.trans
    (GaloisField.card q 2 (by norm_num))

/-- **The construction for one prime** (over `GaloisField q 2`). -/
theorem construction (q : ℕ) [Fact q.Prime] (ℓ : ℕ) (hℓ : 1 ≤ ℓ)
    (hqℓ : 2 ^ 20 * ℓ ^ 2 ≤ q) (hq2 : q ≤ 2 ^ ℓ) :
    ∃ N : ℕ, ℓ ^ 2 * q ^ 2 * (q - 1) - 1 ≤ N ∧
      ∃ H : SimpleGraph (Fin N), H.CliqueFree 4 ∧ Hᶜ.CliqueFree (8192 * q * ℓ ^ 2) := by
  letI : Fintype (GaloisField q 2) := Fintype.ofFinite _
  exact construction_field (GaloisField q 2) q (galois_card q) ℓ hℓ hqℓ hq2

end MVR4t
