module

public import P.M79029

@[expose] public section

namespace w920300

open NumberField

namespace w043154

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical in
def w124057 (c : w043154 K) : Prop :=
  ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
    (∀ s : ℂ, 1 < s.re → f s = (if c.v137734 then s - 1 else 1) * c.w040367 s) ∧
    ∀ s : ℂ, 0 < s.re → f s = 0 → s.re = 1 / 2

def w472109 (c : w043154 K) (n : ℕ) : Prop :=
  ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I c.modulus → c.toFun I ^ n = 1

end w043154

def w753708 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (c : w043154 K), c.w124057

namespace w507089.v977017

def w911309 (E : ℂ → ℂ) : Prop :=
  ∃ (n : ℕ) (a : Fin n → ℂ) (b : Fin n → ℕ) (e : Fin n → ℤ), (∀ i, ‖a i‖ ≤ 1 ∧ 2 ≤ b i) ∧
    ∀ s : ℂ, E s = ∏ i, (1 - a i * (b i : ℂ) ^ (-s)) ^ e i

end w507089.v977017

end w920300
