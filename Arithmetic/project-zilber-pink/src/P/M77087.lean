module
public import P.M04735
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

namespace w178017
variable (w : w178017)

def w558781 (P : Nat.Primes) (γ : ℝ → ℝ≥0) (e : w131897 → ZMod (P : ℕ)) : (w.A.res P).M.F :=
  (w.core P).v133105 ((w.digits P).w173384 γ e)

def w416937 (ω : v052466) (f : ℝ → ℝ≥0) {q : ℕ} (X : w131897 → ZMod q) (y : w.A.M.F) (δ τ ε : ℝ) : Prop :=
  ω.w953472 ε fun P => ∀ e : w131897 → ZMod (P : ℕ), w239044 τ e (w136914 X) → dist (w.A.w420401 P y) (w.w558781 P f e) ≤ δ

def w122264 (ω : v052466) (f : ℝ → ℝ≥0) (q : ℕ) [NeZero q] (R B δ τ ε : ℝ) : Prop :=
  ∀ X : w131897 → ZMod q, w369767 X → ∃ y, IsRat w.d y R B ∧ w.w416937 ω f X y δ τ ε

end w178017

def w561439 (k : ℕ) (f : ℝ → ℝ≥0) : Prop := ∀ μ : ℝ, f μ = 0 ∨ (2 * μ / k ≤ (f μ : ℝ) ∧ (f μ : ℝ) ≤ μ)

def w130215 (k : ℕ) (f : ℝ → ℝ≥0) : ℝ → ℝ≥0 := fun μ => if f μ = 0 then 0 else Real.toNNReal μ / k


def w734125 (k : ℕ) (f : ℝ → ℝ≥0) : ℝ → ℝ≥0 := fun μ => max (f μ - Real.toNNReal μ / k) (f μ / 2)

def w932320 : Prop :=
  ∃ c : ℕ, ∀ (w : w178017) (ω : v052466) (S G L l : ℝ) (Y q : ℕ) [NeZero q],
    w913560 ω S G → 2 ≤ L → Real.log S ≤ L → Real.log G ≤ L → ω.v804745 (l ^ c) (Real.exp L) →
    ω.v820467 Y (S ^ c)⁻¹ → 100 * L ≤ Real.sqrt S → S ^ c ≤ l → l ^ 2 ≤ G → l ^ 3 ≤ G → l ^ 4 ≤ G → l ^ c ≤ Y →
    w323743 ω S 1 (fun _ : Unit => q) → Real.log q ≤ L →
    ∃ U : ℝ → ℝ≥0, Measurable U ∧ (∀ μ, U μ ≤ 1) ∧ (∀ μ ∈ Set.Icc (l / 2) (2 * l), U μ = 1) ∧
      w.v753664 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => w710744 U) (fun _ => q) (l * L ^ c) (200 / S)

end w883580
