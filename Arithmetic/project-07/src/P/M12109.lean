module
public import P.M06465

@[expose] public section

noncomputable section

namespace w439130.w642147

open NumberField Module Polynomial

def w674836 : Prop :=
  ∀ (F : Type) [Field F] (f : F[X]), finrank F f.SplittingField ≤ f.natDegree.factorial

def w110363 : Prop :=
  ∀ (L : Type) [Field L] (k : ℕ) (a : Fin (k + 2) → L), Function.Injective a →
    ∃ ρ : Fin (k + 1) → L, w065634 ρ ∧ ∃ c : L, c ≠ 0 ∧
      ∀ x : L, ∏ i, (x - a i) = c * w941099 ρ ((x - a 0) / (a 1 - a 0))

def w737407 : Prop :=
  ∀ (L : Type) [Field L] (m : ℕ) (a : Fin (m + 1) → L), Function.Injective a →
    ∃ b : Fin m → L, Function.Injective b ∧ ∃ c : L, c ≠ 0 ∧ ∀ x : L, x ≠ a 0 →
      (∏ i, (x - a i)) * (x - a 0)⁻¹ ^ (m + 1) = c * ∏ j, ((x - a 0)⁻¹ - b j)

def w450043 : Prop :=
  w674836 → w110363 → w737407 → (∀ N k e : ℕ, w772194 N (k + 2) → v265048 N k e) →
    w142183

end w439130.w642147
