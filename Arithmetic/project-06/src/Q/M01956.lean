module
public import Q.M50374

@[expose] public section

namespace w933934
open Finset w552359
open Classical
noncomputable section

def w085452 {α : Type} [LinearOrder α] {u : ℕ} (l : v188849 u × Fin u) (it : v188849 u → α) (p : v188849 u) : α :=
  if p l.2 = 0 then min (it p) (it (p + l.1)) else max (it p) (it (p + l.1))
def v424760 {α β : Type} [LinearOrder α] {u : ℕ} (key : α → β) :
    List (v188849 u × Fin u) → (v188849 u → α) → Prop
  | [], _ => True
  | l :: w222901, it => (∀ p, key (it p) = key (it (p + l.1)) → it p = it (p + l.1)) ∧
      v424760 key w222901 (w085452 l it)
def w331293 : Prop := ∀ u, ∃ ly : List (v188849 u × Fin u), ly.length ≤ (u + 1) ^ 2 ∧
  ∀ (α β : Type) [LinearOrder α] [LinearOrder β] (key : α → β), Monotone key →
    ∀ it : v188849 u → α, v424760 key ly it ↔ ∀ p q, key (it p) = key (it q) → it p = it q

end
end w933934
