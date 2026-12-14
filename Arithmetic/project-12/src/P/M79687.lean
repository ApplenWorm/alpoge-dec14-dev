import P.M02726

namespace w439130.E.v798222

def w704038 : Prop := Primrec₂ fun a b : ℕ => a ^ b

def w605462 : Prop :=
  ∀ (α : Type) [Primcodable α] (f g : α → ℕ), Computable f → Computable g →
    Computable (fun x => f x + g x) ∧ Computable (fun x => f x * g x) ∧ Computable (fun x => f x ^ g x) ∧
      Computable (fun x => max (f x) (g x)) ∧ Computable (fun x => f x - g x)

def w964004 : Prop :=
  ∀ (α : Type) [Primcodable α] (f : ℕ → ℕ) (m n : α → ℕ), Computable f → Computable m → Computable n →
    Computable fun x => f^[m x] (n x)

def w216963 : Prop := Computable₂ w719260

def w895126 : Prop :=
  ∀ m m' n n' : ℕ, n ≤ w719260 m n ∧ (m ≤ m' → n ≤ n' → w719260 m n ≤ w719260 m' n') ∧
    w719260 m (w719260 m' n) = w719260 (m + m') n ∧
    ∀ a b : ℕ, a ≤ w719260 m n → b ≤ w719260 m n →
      a + b ≤ w719260 (m + 3) n ∧ a * b ≤ w719260 (m + 3) n ∧ a ^ b ≤ w719260 (m + 3) n

end w439130.E.v798222
