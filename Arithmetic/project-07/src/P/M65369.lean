module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.LinearCombination

@[expose] public section

open Finset

private lemma w346319 {F : Type*} [Fintype F]
    (f : F × F × F × F → F × F × F × F) (hf : ∀ x, f (f x) = x)
    (p r : F × F × F × F → Prop) [DecidablePred p] [DecidablePred r]
    (h : ∀ x, p x ↔ r (f x)) : #{x | p x} = #{x | r x} := by
  refine card_nbij' f f ?_ ?_ ?_ ?_
  · intro x hx
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
    exact (h x).1 hx
  · intro x hx
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
    exact (h (f x)).2 (by rwa [hf])
  · intro x _
    exact hf x
  · intro x _
    exact hf x

private lemma w728099 {F : Type*} [Field F]
    [Fintype F] [DecidableEq F] (α β γ δ e t : F) (hα : α ≠ 0) :
    #{x : F × F × F × F | x.1 * x.2.2.2 - x.2.1 * x.2.2.1 = e ∧
        α * x.1 + β * x.2.1 + γ * x.2.2.1 + δ * x.2.2.2 = t} ≤ 2 * Fintype.card F ^ 2 := by
  have hq : #(univ : Finset (F × F)) = Fintype.card F ^ 2 := by
    simp [sq]
  rw [← card_filter_add_card_filter_not (fun x : F × F × F × F ↦ α * x.2.2.1 + β * x.2.2.2 = 0),
    two_mul]
  apply add_le_add
  · refine (card_le_card_of_injOn (fun x ↦ (x.2.1, x.2.2.2)) (t := univ)
      (by intro _ _; exact mem_univ _) ?_).trans hq.le
    rintro ⟨a, b, c, d⟩ hx ⟨a', b', c', d'⟩ hy hxy
    simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨rfl, rfl⟩ := hxy
    obtain ⟨⟨-, h2⟩, h3⟩ := hx
    obtain ⟨⟨-, h2'⟩, w977972⟩ := hy
    have hc : α * (c - c') = 0 := by linear_combination h3 - w977972
    obtain rfl : c = c' := sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left hα)
    have ha : α * (a - a') = 0 := by linear_combination h2 - h2'
    obtain rfl : a = a' := sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_left hα)
    rfl
  · refine (card_le_card_of_injOn (fun x ↦ (x.2.2.1, x.2.2.2)) (t := univ)
      (by intro _ _; exact mem_univ _) ?_).trans hq.le
    rintro ⟨a, b, c, d⟩ hx ⟨a', b', c', d'⟩ hy hxy
    simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨rfl, rfl⟩ := hxy
    obtain ⟨⟨h1, h2⟩, h3⟩ := hx
    obtain ⟨⟨w860464, h2'⟩, -⟩ := hy
    have ha : (α * c + β * d) * (a - a') = 0 := by
      linear_combination c * (h2 - h2') + β * (h1 - w860464)
    have hb : (α * c + β * d) * (b - b') = 0 := by
      linear_combination d * (h2 - h2') - α * (h1 - w860464)
    obtain rfl : a = a' := sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_left h3)
    obtain rfl : b = b' := sub_eq_zero.mp ((mul_eq_zero.mp hb).resolve_left h3)
    rfl

theorem w823525 {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (α β γ δ e t : F) (h : α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0 ∨ δ ≠ 0) :
    #{x : F × F × F × F | x.1 * x.2.2.2 - x.2.1 * x.2.2.1 = e ∧
        α * x.1 + β * x.2.1 + γ * x.2.2.1 + δ * x.2.2.2 = t} ≤ 2 * Fintype.card F ^ 2 := by
  rcases h with hα | hβ | hγ | hδ
  · exact w728099 α β γ δ e t hα
  · refine le_of_eq_of_le (w346319
      (fun x ↦ (x.2.1, x.1, x.2.2.2, x.2.2.1)) (fun _ ↦ rfl) _
      (fun x ↦ x.1 * x.2.2.2 - x.2.1 * x.2.2.1 = -e ∧
        β * x.1 + α * x.2.1 + δ * x.2.2.1 + γ * x.2.2.2 = t) fun x ↦ ?_)
      (w728099 β α δ γ (-e) t hβ)
    constructor <;> rintro ⟨h1, h2⟩ <;> dsimp only at h1 h2 ⊢ <;> constructor <;>
      first | linear_combination h1 | linear_combination -h1 | linear_combination h2
  · refine le_of_eq_of_le (w346319
      (fun x ↦ (x.2.2.1, x.2.2.2, x.1, x.2.1)) (fun _ ↦ rfl) _
      (fun x ↦ x.1 * x.2.2.2 - x.2.1 * x.2.2.1 = -e ∧
        γ * x.1 + δ * x.2.1 + α * x.2.2.1 + β * x.2.2.2 = t) fun x ↦ ?_)
      (w728099 γ δ α β (-e) t hγ)
    constructor <;> rintro ⟨h1, h2⟩ <;> dsimp only at h1 h2 ⊢ <;> constructor <;>
      first | linear_combination h1 | linear_combination -h1 | linear_combination h2
  · refine le_of_eq_of_le (w346319
      (fun x ↦ (x.2.2.2, x.2.2.1, x.2.1, x.1)) (fun _ ↦ rfl) _
      (fun x ↦ x.1 * x.2.2.2 - x.2.1 * x.2.2.1 = e ∧
        δ * x.1 + γ * x.2.1 + β * x.2.2.1 + α * x.2.2.2 = t) fun x ↦ ?_)
      (w728099 δ γ β α e t hδ)
    constructor <;> rintro ⟨h1, h2⟩ <;> dsimp only at h1 h2 ⊢ <;> constructor <;>
      first | linear_combination h1 | linear_combination -h1 | linear_combination h2
