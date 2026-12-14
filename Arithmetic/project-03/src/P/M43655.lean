module
public import P.M00016

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField

def w867768 (a w : List ℤ) : List ℤ := w.tail ++ [(List.zipWith (· * ·) a w).sum]

def w875853 (a init : List ℤ) (m : ℕ) : ℤ := ((w867768 a)^[m] init).headD 0

def w029831 (a init : List ℤ) : ℕ := ((a ++ init).map Int.natAbs).foldr max 0

def w622670 (a init : List ℤ) : Prop :=
  init.length = a.length ∧ (w643889 fun i : Fin a.length => a.get i).Separable ∧
    (w643889 fun i : Fin a.length => a.get i).coeff 0 ≠ 0

def w457890 : Prop :=
  w797821 → ∀ C : ℕ × ℕ → ℕ, Computable C → w937905 (fun n d => C (n, d)) →
    ∃ f : List ℤ × List ℤ → Bool, Computable f ∧ ∀ a init : List ℤ, w622670 a init →
      (f (a, init) = true ↔ ∀ m, 0 ≤ w875853 a init m)

def w161348 : Prop :=
  ∀ N : ℕ → ℕ → ℕ, Computable₂ N → w682054 N →
    ∃ f : List ℤ × List ℤ → Bool, Computable f ∧ ∀ a init : List ℤ, w622670 a init →
      (f (a, init) = true ↔ ∀ m, 0 ≤ w875853 a init m)

end w439130.v447140.v804606
