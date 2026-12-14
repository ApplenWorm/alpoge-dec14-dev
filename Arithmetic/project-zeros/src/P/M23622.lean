module

public import P.M13752
public import P.M28661
public import P.M68071
public import P.M26028
public import P.M65294
public import P.M95182

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v477383.w925054

open w883580 w357961 w357961.w080701 w903466

theorem w663108 {A : v746865} {k : ℕ} (w858857 : Fin k → Matrix (Fin 2) (Fin 2) ℤ)
    (w557112 : ∀ v, (w858857 v).det = 1)
    (hap : Pairwise fun v v' => w858857 v 0 0 * w858857 v' 0 1 - w858857 v 0 1 * w858857 v' 0 0 ≠ 0) (R : ℕ) (x : Fin k → A.M.F)
    (g : w328301) (p : ℚ × ℚ) :
    g • ((w348812 w858857 w557112 hap (fun v => w904492.w381057 R (x v)) R fun v => w904492.w179018 R _).v565840.v892529 p).w219048 =
      ((w348812 w858857 w557112 hap (fun v => w904492.w381057 R (g • x v)) R fun v => w904492.w179018 R _).v565840.v892529 p).w219048 := by
  have hz : ∀ v, (w348812 w858857 w557112 hap (fun v => w904492.w381057 R (g • x v)) R fun v => w904492.w179018 R _).z v =
      w322504.w842033 (A.act.hom g) (A.w610832 g Unit)
        ((w348812 w858857 w557112 hap (fun v => w904492.w381057 R (x v)) R fun v => w904492.w179018 R _).z v) := fun v => by
    show w904492.w381057 R (g • x v) = w322504.w842033 (A.act.hom g) (A.w610832 g Unit) (w904492.w381057 R (x v))
    rw [w058570.v050755]
    exact (w194274.w445771 (A.act.hom g) (A.w610832 g Unit) R (x v)).symm
  rw [w904492.w052004 (A.act.hom g) (A.w610832 g Unit)
    (w348812 w858857 w557112 hap (fun v => w904492.w381057 R (x v)) R fun v => w904492.w179018 R _)
    (w348812 w858857 w557112 hap (fun v => w904492.w381057 R (g • x v)) R fun v => w904492.w179018 R _) rfl hz p,
    w058570.v050755, ← w010284.w506150]
  rfl

end w920300.v477383.w925054
