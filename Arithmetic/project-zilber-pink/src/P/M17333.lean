module
public import P.M71284
public import P.M14197

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466

def w903334 : Prop :=
  ∃ c : ℕ, ∀ (w : w178017) (ω : v052466) (S G : ℝ), w913560 ω S G →
    ∀ (t : ℝ) (k Y B i₀ n N' : ℕ) [NeZero (Y * N')],
      S ^ c ≤ t → S ^ c ≤ (k : ℝ) → ((k : ℝ) * t) ^ c ≤ (Y : ℝ) → ω.v820467 Y (S ^ c)⁻¹ →
      2 ≤ B → (B : ℝ) ≤ S → i₀ + B + 3 ≤ n →
      (2 * (Y : ℝ)) ^ (n + 6) ≤ ((Y * N' : ℕ) : ℝ) → Real.log ((Y * N' : ℕ) : ℝ) ≤ S / 2 →
      w874342 w ω S n (w545922 Y N') (w610601 t ((k : ℝ) * t)) (1 / (2 * (B : ℝ))) i₀ (S⁻¹ ^ 8)
          (2 * Y) t ((k : ℝ) * t) (Real.sqrt (2 * Real.log ((Y * N' : ℕ) : ℝ) + 2)) ∧
        w428852 ω S n (w545922 Y N') (Y * N') Y

end w883580
