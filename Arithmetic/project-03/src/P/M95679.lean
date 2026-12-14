module
public import P.M77800

@[expose] public section

noncomputable section
namespace w387988.w898504.w674781
open Finset
open scoped Classical

variable {Ω₁ Ω₂ w264150 : Type}

theorem w420156 (A : Finset Ω₁) (B : Finset Ω₂) (C : Finset w264150) (hB : B.Nonempty)
    (E : Ω₁ → Ω₂ → w264150 → Prop) : ∃ b₀ ∈ B, (w403676.v656763 (A ×ˢ B ×ˢ C)).w987722 (fun ω => E ω.1 ω.2.1 ω.2.2) ≤
      (w403676.v656763 (A ×ˢ B ×ˢ C)).w987722 (fun ω => E ω.1 b₀ ω.2.2) := by
  set g : Ω₂ → ℝ := fun b => ∑ a ∈ A, ∑ c ∈ C, if E a b c then (1 : ℝ) else 0 with hg
  obtain ⟨b₀, hb₀, hmax⟩ := B.exists_max_image g hB
  refine ⟨b₀, hb₀, ?_⟩
  have key : ∀ F : Ω₁ → Ω₂ → w264150 → Prop, (w403676.v656763 (A ×ˢ B ×ˢ C)).w987722 (fun ω => F ω.1 ω.2.1 ω.2.2) =
      (∑ b ∈ B, ∑ a ∈ A, ∑ c ∈ C, if F a b c then (1 : ℝ) else 0) * (1 / #(A ×ˢ B ×ˢ C)) := by
    intro F
    simp only [w403676.w987722, w403676.v656763, sum_filter, sum_product]
    rw [sum_comm, sum_mul]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun c _ => ?_
    split_ifs <;> simp
  rw [key E, key fun a _ c => E a b₀ c]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  calc ∑ b ∈ B, ∑ a ∈ A, ∑ c ∈ C, (if E a b c then (1 : ℝ) else 0) = ∑ b ∈ B, g b := rfl
    _ ≤ ∑ b ∈ B, g b₀ := sum_le_sum fun b hb => hmax b hb
    _ = ∑ b ∈ B, ∑ a ∈ A, ∑ c ∈ C, (if E a b₀ c then (1 : ℝ) else 0) := rfl

end w387988.w898504.w674781
