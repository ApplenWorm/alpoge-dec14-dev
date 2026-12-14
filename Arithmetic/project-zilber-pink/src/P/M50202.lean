module
public import P.M44901
public import P.M95510
public import P.M09715

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

def w127755 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c : ℕ, ∀ (w : w178017 L) (ω : v052466) (β : L ≃ₐ[ℚ] L) (S G w046264 z lam : ℝ) (Y n B N k q : ℕ) [NeZero q],
    w.w913560 ω S G → w.w809109 ≤ w046264 → w.w183439 ω Y (S ^ c)⁻¹ → 2 ≤ w046264 → Real.log S ≤ w046264 → Real.log G ≤ w046264 →
    Real.log Y ≤ w046264 → 2 ≤ B → 2 * B + 5 ≤ n → (n : ℝ) ≤ Real.sqrt S → (N : ℝ) ≤ Real.sqrt S → S ^ c ≤ k →
    ((k : ℝ) * S) ^ c ≤ lam / k → lam ^ c ≤ Y → lam ^ 3 ≤ G → w.w323743 ω S n (fun _ : Unit => q) → 1 ≤ z →
    Real.log q ≤ z → z ≤ Real.sqrt S →
    w.v753664 ω S n (fun (_ : Nat.Primes) (_ : Unit) => w883580.v872073 (w883580.w063852 k lam) (1 / (2 * B)) N) β
      (fun _ => q) (N * lam * z * w046264 ^ c) (10 * N / S)

end w883580.Field.v690086
