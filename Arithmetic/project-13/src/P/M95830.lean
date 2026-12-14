import P.M19092
import P.M74154

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013
open w357961 w357961.w075803 NumberField
open w439130.E (w143928 v037641 w524132 w487940 w468998)

variable {A : v166225} {n : ℕ}
structure Over (S₀ : w143928 A.d₀ n) (S : v501792 A n) : Prop where
  mem : ∀ P ∈ S.W, P.1 ∈ S₀.W
  card : S₀.W.card - 3 * w836812 A.F ≤ S.card
  eq : S.c₀ = 2000 ∧ S.pmin = S₀.pmin ∧ S.w794754 = S₀.w794754 ∧ S.lam = S₀.lam ∧ S.κ = S₀.κ' ∧ S.w392597 = S₀.w392597 ∧
      S.w806956 = S₀.w806956 ∧ S.η = S₀.η
  zeta : S.ζ = S₀.ζ'

def w965798 : Prop := ∀ {A : v166225} {n : ℕ} (S₀ : w143928 A.d₀ n)
    (ξ : ∀ P : Nat.Primes, w672285 (p := P) (A.A₀.res P) n),
  v602443 A 2000 → 0 ≤ S₀.κ' → (∀ P ∈ S₀.W, w565755 (S₀.ζ' P) (ξ P) S₀.κ' S₀.lam) → ∃ S : v501792 A n,
      Over S₀ S

end w439130.w906888.w682013
