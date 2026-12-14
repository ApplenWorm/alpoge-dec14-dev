import P.M11896

namespace w439130.E.v798222

def w704038 : Prop := Primrec₂ fun a b : ℕ => a ^ b

def w605462 : Prop :=
  ∀ (α : Type) [Primcodable α] (f g : α → ℕ), Computable f → Computable g →
    Computable (fun x => f x + g x) ∧ Computable (fun x => f x * g x) ∧
        Computable (fun x => f x ^ g x) ∧
      Computable (fun x => max (f x) (g x)) ∧ Computable (fun x => f x - g x)

end w439130.E.v798222
