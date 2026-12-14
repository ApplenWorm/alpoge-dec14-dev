module
public import P.M51577

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466

def w222413 : Prop :=
  ∃ c : ℕ, ∀ (w : w178017) (ω : v052466) (S G T lo hi : ℝ) (Y n j q : ℕ) [NeZero q],
    w913560 ω S G → 100 ≤ T → T ^ c ≤ S → ω.v820467 Y (S ^ c)⁻¹ → n * Real.log (2 * Y) ≤ T → 1 ≤ j → j ≤ n →
    1 ≤ lo → (S * hi / lo) ^ c ≤ lo → lo < hi → (hi * S) ^ c ≤ Y → (hi * S) ^ c ≤ ω.Λ →
    (Y : ℝ) ^ n * (hi * S) ^ c ≤ q → (q : ℝ) ≤ Real.exp T →
    w.v753664 ω S n (fun (_ : Nat.Primes) (_ : Unit) => v108763 j (Set.Ioc lo hi)) (fun _ => q) (hi * T ^ c) T⁻¹

end w883580
