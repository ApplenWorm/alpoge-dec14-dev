module

public import P.M04735

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w903466 w357961.w080701

def w950391 (A : v746865) (u : A.M.F) : Prop := ∃ x : w142571 v642603, x.v818032 ∧ A.F x = u

def w595660 (A : v746865) : Prop :=
  ∀ (ℓ : Nat.Primes) (x x' : w142571 v642603), x.v818032 → x'.v818032 →
    dist ((A.pl ℓ).v885041 (A.F x)) ((A.pl ℓ).v885041 (A.F x')) = dist (A.F x).w219048 (A.F x').w219048

end w883580
