module
public import P.M77800

@[expose] public section

noncomputable section
namespace w387988.w898504.w819970
open Finset
open scoped Classical

variable {Ω₁ Ω₂ w264150 γ : Type}

theorem w717247 (A : Finset Ω₁) (B : Finset Ω₂) (C : Finset w264150) (W : Ω₁ × Ω₂ → γ)
    (f : (Ω₁ × Ω₂ × w264150) × (Ω₁ × Ω₂ × w264150) → ℝ) :
    ∑ x ∈ ((w403676.v656763 (A ×ˢ B ×ˢ C)).v003468 fun ω => W (ω.1, ω.2.1)).supp, f x =
      ∑ p ∈ ((A ×ˢ B) ×ˢ (A ×ˢ B)).filter (fun p => W p.1 = W p.2), ∑ c ∈ C, ∑ c' ∈ C,
        f ((p.1.1, p.1.2, c), (p.2.1, p.2.2, c')) := by
  have hr : (∑ p ∈ ((A ×ˢ B) ×ˢ (A ×ˢ B)).filter (fun p => W p.1 = W p.2), ∑ c ∈ C, ∑ c' ∈ C,
        f ((p.1.1, p.1.2, c), (p.2.1, p.2.2, c'))) =
      ∑ y ∈ ((A ×ˢ B) ×ˢ (A ×ˢ B)).filter (fun p => W p.1 = W p.2) ×ˢ (C ×ˢ C),
        f ((y.1.1.1, y.1.1.2, y.2.1), (y.1.2.1, y.1.2.2, y.2.2)) := by
    rw [sum_product]
    exact sum_congr rfl fun p _ => by rw [sum_product]
  rw [hr]
  refine sum_nbij' (fun x => (((x.1.1, x.1.2.1), (x.2.1, x.2.2.1)), (x.1.2.2, x.2.2.2)))
    (fun y => ((y.1.1.1, y.1.1.2, y.2.1), (y.1.2.1, y.1.2.2, y.2.2))) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl)
  · intro x hx
    simp only [w403676.v003468, w403676.v656763, mem_filter, mem_product] at hx ⊢
    tauto
  · intro y hy
    simp only [w403676.v003468, w403676.v656763, mem_filter, mem_product] at hy ⊢
    tauto

theorem w628330 (A : Finset Ω₁) (B : Finset Ω₂) (C : Finset w264150) (W : Ω₁ × Ω₂ → γ)
    (G : Ω₁ → Ω₂ → Ω₁ → Ω₂ → Prop) (H : Ω₁ → w264150 → Prop) (good : Ω₁ → Prop)
    (w926297 : ∀ a, good a → (#C : ℝ) ≤ 2 * #(C.filter (H a))) :
    ((w403676.v656763 (A ×ˢ B ×ˢ C)).v003468 fun ω => W (ω.1, ω.2.1)).w987722
        (fun x => G x.1.1 x.1.2.1 x.2.1 x.2.2.1 ∧ good x.1.1) ≤
      2 * ((w403676.v656763 (A ×ˢ B ×ˢ C)).v003468 fun ω => W (ω.1, ω.2.1)).w987722
        (fun x => G x.1.1 x.1.2.1 x.2.1 x.2.2.1 ∧ H x.1.1 x.1.2.2) := by
  set ν := (w403676.v656763 (A ×ˢ B ×ˢ C)).v003468 fun ω => W (ω.1, ω.2.1) with hν
  set wt : Ω₁ × Ω₂ → ℝ := fun p => (1 / #(A ×ˢ B ×ˢ C) * (1 / #(A ×ˢ B ×ˢ C))) /
    (w403676.v656763 (A ×ˢ B ×ˢ C)).w987722 (fun ω => W (ω.1, ω.2.1) = W p) with hwt
  have w169137 : ∀ p, 0 ≤ wt p := fun p => div_nonneg (by positivity)
    (sum_nonneg fun _ _ => by simp only [w403676.v656763]; positivity)
  have hw : ∀ x, ν.w x = wt (x.1.1, x.1.2.1) := fun x => rfl
  have w300820 : ∀ E : (Ω₁ × Ω₂ × w264150) × (Ω₁ × Ω₂ × w264150) → Prop, ν.w987722 E =
      ∑ p ∈ ((A ×ˢ B) ×ˢ (A ×ˢ B)).filter (fun p => W p.1 = W p.2), ∑ c ∈ C, ∑ c' ∈ C,
        if E ((p.1.1, p.1.2, c), (p.2.1, p.2.2, c')) then wt p.1 else 0 := by
    intro E
    rw [w403676.w987722, sum_filter, hν, w717247]
    rfl
  rw [w300820, w300820, mul_sum]
  refine sum_le_sum fun p _ => ?_
  dsimp only
  by_cases hG : G p.1.1 p.1.2 p.2.1 p.2.2
  · by_cases hg : good p.1.1
    · simp only [hG, hg, true_and, and_self, ite_true, sum_const, nsmul_eq_mul]
      rw [← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul]
      have := w926297 _ hg
      have h0 := w169137 p.1
      have hc : (0 : ℝ) ≤ #C := by positivity
      nlinarith [mul_nonneg hc h0]
    · simp only [hG, hg, and_false, ite_false, sum_const_zero]
      exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> simp [w169137])
  · simp [hG]

end w387988.w898504.w819970
