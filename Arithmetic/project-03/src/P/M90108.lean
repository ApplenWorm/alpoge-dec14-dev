module
public import P.M77800

@[expose] public section

noncomputable section
namespace w387988.w898504.w099631
open Finset Real
open scoped Classical

variable {Ω Ω' Ω₁ Ω₂ w264150 α β : Type}

theorem w250369 (μ : w403676 Ω) (X : Ω → α) {s : Finset α} (hs : μ.supp.image X ⊆ s) :
    μ.w536605 X = ∑ x ∈ s, negMulLog (μ.w987722 fun ω => X ω = x) := by
  unfold w403676.w536605
  refine sum_subset hs fun x _ hx => ?_
  have hempty : μ.supp.filter (fun ω => X ω = x) = ∅ := by
    refine filter_eq_empty_iff.2 fun ω hω hX => hx ?_
    exact mem_image.2 ⟨ω, hω, hX⟩
  simp [w403676.w987722, hempty]

theorem w893650 (μ : w403676 Ω) (ν : w403676 Ω') (X : Ω → α) (Y : Ω' → α)
    (h : ∀ E : α → Prop, (μ.w987722 fun ω => E (X ω)) = ν.w987722 fun ω => E (Y ω)) : μ.w536605 X = ν.w536605 Y := by
  rw [w250369 μ X (subset_union_left (s₂ := ν.supp.image Y)),
    w250369 ν Y (subset_union_right (s₁ := μ.supp.image X))]
  exact sum_congr rfl fun x _ => by rw [h (· = x)]

theorem w282982 (μ : w403676 Ω) (ν : w403676 Ω') (X : Ω → α) (Y : Ω → β) (X' : Ω' → α) (Y' : Ω' → β)
    (h : ∀ E : α × β → Prop, (μ.w987722 fun ω => E (X ω, Y ω)) = ν.w987722 fun ω => E (X' ω, Y' ω)) :
    μ.w974530 X Y = ν.w974530 X' Y' := by
  unfold w403676.w974530
  rw [w893650 μ ν _ _ fun E => h E, w893650 μ ν Y Y' fun E => h fun p => E p.2]

theorem w693795 (s : Finset Ω) (E : Ω → Prop) :
    (w403676.v656763 s).w987722 E = #(s.filter E) / #s := by
  simp [w403676.w987722, w403676.v656763, div_eq_mul_inv]

theorem w352134 (A : Finset Ω₁) (B : Finset Ω₂) (E : Ω₁ × Ω₂ → Prop) :
    ((w403676.v656763 A).v227210 (w403676.v656763 B)).w987722 E = #((A ×ˢ B).filter E) / (#A * #B) := by
  simp [w403676.w987722, w403676.v227210, w403676.v656763, div_eq_mul_inv, mul_comm]

theorem w127741 (A : Finset Ω₁) (B : Finset Ω₂) (C : Finset w264150) (hC : C.Nonempty)
    (E : Ω₁ × Ω₂ → Prop) :
    (w403676.v656763 (A ×ˢ B ×ˢ C)).w987722 (fun ω => E (ω.1, ω.2.1)) = ((w403676.v656763 A).v227210 (w403676.v656763 B)).w987722 E := by
  rw [w693795, w352134]
  have hcard : #((A ×ˢ B ×ˢ C).filter fun ω => E (ω.1, ω.2.1)) = #((A ×ˢ B).filter E) * #C := by
    simp only [card_filter, sum_product, sum_mul]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    split_ifs <;> simp
  have w819175 : (#C : ℝ) ≠ 0 := by exact_mod_cast hC.card_pos.ne'
  rw [hcard, card_product, card_product]
  push_cast
  rw [← mul_assoc, mul_div_mul_right _ _ w819175]

theorem w647791 {γ : Type} (μ : w403676 Ω) (W : Ω → γ) (hμ : μ.w249543) (E : Ω → Prop) :
    ((μ.v003468 W).w987722 fun x => E x.1) = μ.w987722 E := by
  unfold w403676.w987722 w403676.v003468
  simp only
  rw [filter_filter, sum_filter, sum_product, sum_filter]
  refine sum_congr rfl fun ω₁ h₁ => ?_
  by_cases hE : E ω₁
  · simp only [hE, and_true, ite_true]
    set p := μ.w987722 fun ω => W ω = W ω₁ with w218842
    have hp : p = ∑ y ∈ μ.supp, if W ω₁ = W y then μ.w y else 0 := by
      rw [w218842, w403676.w987722, sum_filter]
      exact sum_congr rfl fun y _ => by simp only [eq_comm]
    have hle : μ.w ω₁ ≤ p :=
      single_le_sum (f := μ.w) (fun ω _ => hμ.1 ω) (mem_filter.2 ⟨h₁, rfl⟩)
    calc (∑ y ∈ μ.supp, if W ω₁ = W y then μ.w ω₁ * μ.w y / μ.w987722 (fun ω => W ω = W ω₁) else 0)
        = μ.w ω₁ / p * ∑ y ∈ μ.supp, if W ω₁ = W y then μ.w y else 0 := by
          rw [mul_sum]
          refine sum_congr rfl fun y _ => ?_
          split_ifs
          · rw [w218842]
            ring
          · ring
      _ = μ.w ω₁ := by
          rw [← hp]
          by_cases hp0 : p = 0
          · rw [hp0, mul_zero]
            linarith [hμ.1 ω₁]
          · rw [div_mul_cancel₀ _ hp0]
  · simp [hE]

theorem w464647 {γ : Type} (μ : w403676 Ω) (W : Ω → γ) (hμ : μ.w249543) (E : Ω → Prop) :
    ((μ.v003468 W).w987722 fun x => E x.2) = μ.w987722 E := by
  rw [← w647791 μ W hμ E]
  unfold w403676.w987722 w403676.v003468
  simp only
  rw [filter_filter, filter_filter]
  refine sum_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) ?_
  · intro x hx
    simp only [mem_filter, mem_product] at hx ⊢
    exact ⟨⟨hx.1.2, hx.1.1⟩, hx.2.1.symm, hx.2.2⟩
  · intro x hx
    simp only [mem_filter, mem_product] at hx ⊢
    exact ⟨⟨hx.1.2, hx.1.1⟩, hx.2.1.symm, hx.2.2⟩
  · intro x hx
    simp only [mem_filter] at hx
    simp only [Prod.fst_swap, Prod.snd_swap, hx.2.1]
    ring

end w387988.w898504.w099631
