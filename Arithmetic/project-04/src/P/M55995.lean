module
public import P.M80188

@[expose] public section

namespace w439130.v262029.w374723.w410618
open w439130.V.w618655 w439130.V.w214750

def w293674 (b : ℕ) : ℕ := ack (4 * b + 21) (b + 5)

def w546638 (A : ℕ → ℕ) : Prop :=
  w767388 A ∧ w855058 A w704523 ∧ w855058 A v349236 ∧ w855058 A fun G => w139311 G fun _ => True

def w934852 (k : ℕ) (P : (ℕ → ℕ) → Prop) : Prop := ∀ A : ℕ → ℕ, w546638 A → w855058 (w126701^[k] A) P

end w439130.v262029.w374723.w410618
