/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset

/-!
# Counting independent sets (Proposition 4 of Mattheus–Verstraëte, Kleitman–Winston)

Let `G` be a graph on `n` vertices, `0 ≤ β ≤ 1`, and suppose that every set `X` of at least `R`
vertices contains a vertex with at least `β (|X| - 1)` neighbours in `X`. If
`n (1 - β)^r < R`, then the number of independent sets of size `t` is at most
`∑_{j ≤ r} C(n, j) C(R, t - j)` (`card_indep_le`).

The proof is the Kleitman–Winston algorithm: repeatedly take a vertex `v` of high degree in the
current set `X` (a fixed choice `pick X`); if `v` is in the independent set `I`, record it in the
fingerprint and delete `v` and its neighbours, otherwise delete `v`. The final set (the container)
depends only on the fingerprint, has fewer than `R` vertices, and contains the rest of `I`.
-/

@[expose] public section

namespace MVR4t

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) (R : ℕ) (pick : Finset V → V)

/-- One step of the algorithm with membership oracle `S`. -/
noncomputable def kwStep (S X : Finset V) : Finset V :=
  if pick X ∈ S then X \ insert (pick X) (X.filter (G.Adj (pick X))) else X.erase (pick X)

lemma kwStep_subset (S X : Finset V) : kwStep G pick S X ⊆ X := by
  unfold kwStep; split_ifs
  · exact sdiff_subset
  · exact erase_subset _ _

lemma pick_not_mem_kwStep (S X : Finset V) : pick X ∉ kwStep G pick S X := by
  unfold kwStep; split_ifs
  · simp
  · simp

lemma card_kwStep_lt (S X : Finset V) (h : pick X ∈ X) : #(kwStep G pick S X) < #X :=
  card_lt_card ⟨kwStep_subset G pick S X, fun hs => pick_not_mem_kwStep G pick S X (hs h)⟩

/-- Whether the algorithm stops at `X`. -/
def kwStop (X : Finset V) : Prop := #X < R ∨ pick X ∉ X

/-- The container reached from `X` with oracle `S`. -/
noncomputable def kwCont (S X : Finset V) : Finset V :=
  if h : kwStop R pick X then X else kwCont S (kwStep G pick S X)
termination_by #X
decreasing_by
  simp only [kwStop, not_or, not_not] at h
  exact card_kwStep_lt G pick S X h.2

/-- The fingerprint collected from `X` with oracle `S`. -/
noncomputable def kwFp (S X : Finset V) : Finset V :=
  if h : kwStop R pick X then ∅ else
    if pick X ∈ S then insert (pick X) (kwFp S (kwStep G pick S X)) else kwFp S (kwStep G pick S X)
termination_by #X
decreasing_by
  all_goals simp only [kwStop, not_or, not_not] at h
  all_goals exact card_kwStep_lt G pick S X h.2

lemma kwCont_stop {S X : Finset V} (h : kwStop R pick X) : kwCont G R pick S X = X := by
  rw [kwCont]; simp [h]

lemma kwCont_go {S X : Finset V} (h : ¬ kwStop R pick X) :
    kwCont G R pick S X = kwCont G R pick S (kwStep G pick S X) := by
  rw [kwCont]; simp [h]

lemma kwFp_stop {S X : Finset V} (h : kwStop R pick X) : kwFp G R pick S X = ∅ := by
  rw [kwFp]; simp [h]

lemma kwFp_go {S X : Finset V} (h : ¬ kwStop R pick X) :
    kwFp G R pick S X = if pick X ∈ S then insert (pick X) (kwFp G R pick S (kwStep G pick S X))
      else kwFp G R pick S (kwStep G pick S X) := by
  rw [kwFp]; simp [h]

lemma kwFp_subset (I : Finset V) : ∀ n, ∀ X : Finset V, #X = n → kwFp G R pick I X ⊆ I ∩ X := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro X hX
    by_cases h : kwStop R pick X
    · rw [kwFp_stop G R pick h]; exact empty_subset _
    · have hv : pick X ∈ X := by simp only [kwStop, not_or, not_not] at h; exact h.2
      have hlt := card_kwStep_lt G pick I X hv
      have ih' := ih _ (hX ▸ hlt) _ rfl
      have hsub := kwStep_subset G pick I X
      rw [kwFp_go G R pick h]
      split_ifs with hI
      · intro x hx; rw [mem_insert] at hx
        rcases hx with rfl | hx
        · exact mem_inter.mpr ⟨hI, hv⟩
        · have := ih' hx; exact mem_inter.mpr ⟨(mem_inter.mp this).1, hsub (mem_inter.mp this).2⟩
      · intro x hx
        have := ih' hx; exact mem_inter.mpr ⟨(mem_inter.mp this).1, hsub (mem_inter.mp this).2⟩

lemma kwCont_eq (I : Finset V) : ∀ n, ∀ X S : Finset V, #X = n →
    (∀ w ∈ X, w ∈ S ↔ w ∈ kwFp G R pick I X) → kwCont G R pick S X = kwCont G R pick I X := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro X S hX hS
    by_cases h : kwStop R pick X
    · rw [kwCont_stop G R pick h, kwCont_stop G R pick h]
    · have hv : pick X ∈ X := by simp only [kwStop, not_or, not_not] at h; exact h.2
      have hfpI := kwFp_subset G R pick I _ (kwStep G pick I X) rfl
      have hvS : pick X ∈ S ↔ pick X ∈ I := by
        rw [hS _ hv, kwFp_go G R pick h]
        split_ifs with hI
        · simp [hI]
        · constructor
          · intro hm; exact (mem_inter.mp (hfpI hm)).1
          · intro hm; exact absurd hm hI
      have hstep : kwStep G pick S X = kwStep G pick I X := by
        unfold kwStep; simp only [hvS]
      rw [kwCont_go G R pick h, kwCont_go G R pick h, hstep]
      apply ih _ (hX ▸ card_kwStep_lt G pick I X hv) _ _ rfl
      intro w hw
      have hwX := kwStep_subset G pick I X hw
      have hwv : w ≠ pick X := fun e => pick_not_mem_kwStep G pick I X (e ▸ hw)
      rw [hS w hwX, kwFp_go G R pick h]
      split_ifs with hI
      · rw [mem_insert]; simp [hwv]
      · rfl

lemma kwCover (I : Finset V) (hI : ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) :
    ∀ n, ∀ X : Finset V, #X = n → I ∩ X ⊆ kwFp G R pick I X ∪ kwCont G R pick I X := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro X hX
    by_cases h : kwStop R pick X
    · rw [kwCont_stop G R pick h]; intro x hx; exact mem_union_right _ (mem_inter.mp hx).2
    · have hv : pick X ∈ X := by simp only [kwStop, not_or, not_not] at h; exact h.2
      have ih' := ih _ (hX ▸ card_kwStep_lt G pick I X hv) (kwStep G pick I X) rfl
      rw [kwFp_go G R pick h, kwCont_go G R pick h]
      intro w hw
      obtain ⟨hwI, hwX⟩ := mem_inter.mp hw
      by_cases hwv : w = pick X
      · subst hwv
        rw [if_pos hwI]; exact mem_union_left _ (mem_insert_self _ _)
      · by_cases hw' : w ∈ kwStep G pick I X
        · have := ih' (mem_inter.mpr ⟨hwI, hw'⟩)
          split_ifs
          · rcases mem_union.mp this with h1 | h1
            · exact mem_union_left _ (mem_insert_of_mem h1)
            · exact mem_union_right _ h1
          · exact this
        · exfalso
          unfold kwStep at hw'
          split_ifs at hw' with hpI
          · simp only [mem_sdiff, mem_insert, mem_filter, not_and, not_or] at hw'
            have hadj : G.Adj (pick X) w := by
              by_contra hna; exact (hw' hwX).2 ⟨hwX, hna⟩ |>.elim
            exact hI _ hpI _ hwI hadj
          · exact hw' (mem_erase.mpr ⟨hwv, hwX⟩)

variable {G R pick}

lemma kwCont_card (hpick : ∀ X : Finset V, R ≤ #X → pick X ∈ X) (S : Finset V) :
    ∀ n, ∀ X : Finset V, #X = n → #(kwCont G R pick S X) < R := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro X hX
    by_cases h : kwStop R pick X
    · rw [kwCont_stop G R pick h]
      rcases h with h | h
      · exact h
      · by_contra hc; exact h (hpick X (not_lt.mp hc))
    · have hv : pick X ∈ X := by simp only [kwStop, not_or, not_not] at h; exact h.2
      rw [kwCont_go G R pick h]
      exact ih _ (hX ▸ card_kwStep_lt G pick S X hv) _ rfl

lemma kwFp_card (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hpick : ∀ X : Finset V, R ≤ #X → pick X ∈ X)
    (hdeg : ∀ X : Finset V, R ≤ #X → ((#X : ℝ) - 1) * β ≤ #(X.filter (G.Adj (pick X))))
    (I : Finset V) : ∀ n, ∀ X : Finset V, #X = n → ∀ j : ℕ, (#X : ℝ) * (1 - β) ^ j < R →
      #(kwFp G R pick I X) ≤ j := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro X hX j hj
    by_cases h : kwStop R pick X
    · rw [kwFp_stop G R pick h]; simp
    · have hv : pick X ∈ X := by simp only [kwStop, not_or, not_not] at h; exact h.2
      have hRX : R ≤ #X := by simp only [kwStop, not_or, not_lt] at h; exact h.1
      have hlt := card_kwStep_lt G pick I X hv
      have ih' := ih _ (hX ▸ hlt) (kwStep G pick I X) rfl
      have h1β : 0 ≤ 1 - β := by linarith
      rw [kwFp_go G R pick h]
      split_ifs with hI
      · -- `v ∈ I`: the set shrinks by the factor `1 - β`
        have hj0 : j ≠ 0 := by
          rintro rfl
          rw [pow_zero, mul_one] at hj
          exact absurd (Nat.cast_le.mpr hRX) (not_le.mpr hj)
        obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        have hnot : pick X ∉ X.filter (G.Adj (pick X)) := by simp
        have hsubN : insert (pick X) (X.filter (G.Adj (pick X))) ⊆ X :=
          insert_subset hv (filter_subset _ _)
        have hcardX' : (#(kwStep G pick I X) : ℝ) =
            #X - 1 - #(X.filter (G.Adj (pick X))) := by
          unfold kwStep; rw [if_pos hI, card_sdiff_of_subset hsubN, card_insert_of_notMem hnot]
          have := card_le_card hsubN
          rw [card_insert_of_notMem hnot] at this
          rw [Nat.cast_sub this]; push_cast; ring
        have hshrink : (#(kwStep G pick I X) : ℝ) ≤ #X * (1 - β) := by
          rw [hcardX']
          have := hdeg X hRX
          nlinarith
        have := ih' j' (by
          calc (#(kwStep G pick I X) : ℝ) * (1 - β) ^ j' ≤ #X * (1 - β) * (1 - β) ^ j' :=
                mul_le_mul_of_nonneg_right hshrink (pow_nonneg h1β _)
            _ = #X * (1 - β) ^ (j' + 1) := by ring
            _ < R := hj)
        calc #(insert (pick X) (kwFp G R pick I (kwStep G pick I X)))
            ≤ #(kwFp G R pick I (kwStep G pick I X)) + 1 := card_insert_le _ _
          _ ≤ j' + 1 := by omega
      · apply ih' j
        calc (#(kwStep G pick I X) : ℝ) * (1 - β) ^ j ≤ #X * (1 - β) ^ j :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hlt.le) (pow_nonneg h1β _)
          _ < R := hj

/-- Independent `t`-sets of `G`. -/
noncomputable def indepSets (G : SimpleGraph V) (t : ℕ) : Finset (Finset V) :=
  univ.filter (fun I => #I = t ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b)

lemma sum_card_le_grouped (r : ℕ) (f : ℕ → ℕ) :
    ∑ S ∈ (univ : Finset (Finset V)).filter (fun S => #S ≤ r), f #S =
      ∑ j ∈ range (r + 1), (Fintype.card V).choose j * f j := by
  have hmaps : ∀ S ∈ (univ : Finset (Finset V)).filter (fun S => #S ≤ r), #S ∈ range (r + 1) := by
    intro S hS; rw [mem_filter] at hS; rw [mem_range]; omega
  rw [← sum_fiberwise_of_maps_to hmaps]
  apply sum_congr rfl; intro j hj
  rw [sum_congr rfl (fun S hS => by rw [(mem_filter.mp hS).2]), sum_const, smul_eq_mul]
  congr 1
  rw [← card_univ, ← card_powersetCard]
  congr 1; ext S
  simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
  rw [mem_range] at hj
  constructor
  · rintro ⟨-, h⟩; exact h
  · intro h; exact ⟨by omega, h⟩

/-- **Proposition 4 (Kleitman–Winston counting).** -/
theorem card_indep_le [Nonempty V] (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (R : ℕ)
    (hdeg : ∀ X : Finset V, R ≤ #X → ∃ v ∈ X, ((#X : ℝ) - 1) * β ≤ #(X.filter (G.Adj v)))
    (r : ℕ) (hr : (Fintype.card V : ℝ) * (1 - β) ^ r < R) (t : ℕ) :
    #(indepSets G t) ≤ ∑ j ∈ range (r + 1), (Fintype.card V).choose j * R.choose (t - j) := by
  -- the choice function
  have hex : ∀ X : Finset V, ∃ v, R ≤ #X → v ∈ X ∧ ((#X : ℝ) - 1) * β ≤ #(X.filter (G.Adj v)) := by
    intro X
    by_cases hX : R ≤ #X
    · obtain ⟨v, hv, h⟩ := hdeg X hX; exact ⟨v, fun _ => ⟨hv, h⟩⟩
    · exact ⟨Classical.arbitrary V, fun h => absurd h hX⟩
  choose pick hpick using hex
  have hpick1 : ∀ X : Finset V, R ≤ #X → pick X ∈ X := fun X h => (hpick X h).1
  have hpick2 : ∀ X : Finset V, R ≤ #X → ((#X : ℝ) - 1) * β ≤ #(X.filter (G.Adj (pick X))) :=
    fun X h => (hpick X h).2
  set T := ((univ : Finset (Finset V)).filter (fun S => #S ≤ r)).sigma
    (fun S => powersetCard (t - #S) (kwCont G R pick S univ)) with hT
  have hinj : #(indepSets G t) ≤ #T := by
    apply card_le_card_of_injOn (fun I => ⟨kwFp G R pick I univ, I \ kwFp G R pick I univ⟩)
    · intro I hI
      rw [mem_coe, indepSets, mem_filter] at hI
      obtain ⟨-, hIt, hIind⟩ := hI
      have hfpI : kwFp G R pick I univ ⊆ I := fun x hx =>
        (mem_inter.mp (kwFp_subset G R pick I _ univ rfl hx)).1
      rw [mem_coe, hT, mem_sigma, mem_filter, mem_powersetCard]
      refine ⟨⟨mem_univ _, ?_⟩, ?_, ?_⟩
      · exact kwFp_card β hβ0 hβ1 hpick1 hpick2 I _ univ rfl r (by rw [card_univ]; exact hr)
      · intro x hx
        rw [mem_sdiff] at hx
        have hcov := kwCover G R pick I hIind _ univ rfl (mem_inter.mpr ⟨hx.1, mem_univ x⟩)
        rw [kwCont_eq G R pick I _ univ (kwFp G R pick I univ) rfl (fun w _ => Iff.rfl)]
        rcases mem_union.mp hcov with h | h
        · exact absurd h hx.2
        · exact h
      · rw [card_sdiff_of_subset hfpI, hIt]
    · intro I hI J hJ heq
      simp only [Sigma.mk.injEq] at heq
      obtain ⟨h1, h2⟩ := heq
      rw [mem_coe, indepSets, mem_filter] at hI hJ
      have hfpI : kwFp G R pick I univ ⊆ I := fun x hx =>
        (mem_inter.mp (kwFp_subset G R pick I _ univ rfl hx)).1
      have hfpJ : kwFp G R pick J univ ⊆ J := fun x hx =>
        (mem_inter.mp (kwFp_subset G R pick J _ univ rfl hx)).1
      have h2' : I \ kwFp G R pick I univ = J \ kwFp G R pick J univ := by
        have := h2; rw [h1] at this ⊢; exact eq_of_heq this
      calc I = kwFp G R pick I univ ∪ (I \ kwFp G R pick I univ) :=
            (union_sdiff_of_subset hfpI).symm
        _ = kwFp G R pick J univ ∪ (J \ kwFp G R pick J univ) := by rw [h1, ← h2', h1]
        _ = J := union_sdiff_of_subset hfpJ
  refine hinj.trans ?_
  rw [hT, card_sigma]
  calc ∑ S ∈ (univ : Finset (Finset V)).filter (fun S => #S ≤ r),
        #(powersetCard (t - #S) (kwCont G R pick S univ))
      ≤ ∑ S ∈ (univ : Finset (Finset V)).filter (fun S => #S ≤ r), R.choose (t - #S) := by
        apply sum_le_sum; intro S _
        rw [card_powersetCard]
        exact Nat.choose_le_choose _ (kwCont_card hpick1 S _ univ rfl).le
    _ = _ := sum_card_le_grouped r (fun j => R.choose (t - j))

end MVR4t
