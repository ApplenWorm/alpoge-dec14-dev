module
public import P.M44901
public import P.M95510
public import P.M77087

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

def w932320 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c : ℕ, ∀ (w : w178017 L) (ω : v052466) (β : L ≃ₐ[ℚ] L) (S G w046264 l : ℝ) (Y q : ℕ) [NeZero q],
    w.w913560 ω S G → w.w809109 ≤ w046264 → 2 ≤ w046264 → Real.log S ≤ w046264 → Real.log G ≤ w046264 →
    ω.v804745 (l ^ c) (Real.exp w046264) → w.w183439 ω Y (S ^ c)⁻¹ → 100 * w046264 ≤ Real.sqrt S → S ^ c ≤ l → l ^ 2 ≤ G →
    l ^ 3 ≤ G → l ^ 4 ≤ G → l ^ c ≤ Y → w.w323743 ω S 1 (fun _ : Unit => q) → Real.log q ≤ w046264 →
    ∃ U : ℝ → ℝ≥0, Measurable U ∧ (∀ μ, U μ ≤ 1) ∧ (∀ μ ∈ Set.Icc (l / 2) (2 * l), U μ = 1) ∧
      w.v753664 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => w710744 U) β (fun _ => q) (l * w046264 ^ c) (200 / S)

end w883580.Field.v690086
