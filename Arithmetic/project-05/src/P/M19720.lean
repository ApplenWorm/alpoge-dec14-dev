import P.M48495
import P.M09318

namespace w439130.w859866.w451509
open Polynomial w439130.w409989.w451509

theorem w314957 : w793295 (w218176 w760124) :=
  w946035 w573878

theorem w372096 : w086084 (w430385 w760124) :=
  w367833 w573878

theorem w933669 : w540967 (w825112 w760124) (w313165 w760124) :=
  w052091 w573878

theorem w166650 {f : ℤ[X]} (hsep : (f.map (Int.castRingHom ℚ)).Separable)
    (hr : 1 ≤ f.natDegree) (hl : w669161 f) : {p : ℕ | p.Prime ∧ Squarefree (f.eval (p : ℤ))}.Infinite :=
  w447249 w573878 hsep hr hl

theorem w027964 :
    Computable (fun x : ℕ × ℕ × ℕ => w218176 w760124 x.1 x.2.1 x.2.2) ∧
      Computable₂ (w430385 w760124) ∧
      Computable (fun x : ℕ × ℕ × ℕ => w825112 w760124 x.1 x.2.1 x.2.2) ∧
      Computable (w313165 w760124) :=
  w703658 w647667

end w439130.w859866.w451509
