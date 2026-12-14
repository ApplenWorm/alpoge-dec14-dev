module
public import P.M70160
public import P.M19535
public import P.M29175
public import P.M54326

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w357961.w080701.w063112 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w559891 {w : w178017 L} {P : Nat.Primes} {n : ℕ} [NeZero ((P : ℕ) ^ n)] {τ : ℝ}
    {E : w131897 → ZMod ((P : ℕ) ^ n)} {V : w131897 → 𝓞 L} (h : w.w625872 P n τ E V) :
    w.w098394 P n τ (fun _ : Unit => E) (fun _ => V) :=
  ⟨w883580.w866054 h.1, fun _ => h.2⟩

theorem w894570 {w : w178017 L} {P : Nat.Primes} {n : ℕ} [NeZero ((P : ℕ) ^ n)] {τ : ℝ}
    {E E' : w131897 → ZMod ((P : ℕ) ^ n)} {V V' : w131897 → 𝓞 L} (h : w.w625872 P n τ E V) (h' : w.w625872 P n τ E' V')
    (hp : w369767 (v908891 E E')) :
    w.w098394 P n τ (Sum.elim (fun _ : Unit => E) (fun _ : Unit => E')) (Sum.elim (fun _ => V) (fun _ => V')) := by
  refine ⟨w883580.w637036 hp, fun α => ?_⟩
  cases α with
  | inl _ => exact h.2
  | inr _ => exact h'.2

theorem w178017.w107396 (w : w178017 L) (P : Nat.Primes) {γ : ℝ → ℝ≥0} (w418518 : Measurable γ)
    (hγ : ∀ μ, γ μ ≤ 1) {e : w131897 → ZMod (P : ℕ)} (he : w369767 e) :
    w225675 (w.v886128.w173384 P γ e) ≤ Real.sqrt (Real.log P) :=
  w883580.w178017.w107396 w.v886128 P w418518 hγ he

end w883580.Field.v690086
