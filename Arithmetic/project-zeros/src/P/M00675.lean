module

public import P.M44989
public import P.M22145
public import P.M50779
public import P.M69642

@[expose] public section

noncomputable section

namespace w920300.w403676

open w357961 w357961.v746865 w357961.w904492 Matrix

variable {A : v746865} (d : v622112 A) {ι κ : Type} [Fintype ι] [Fintype κ]

def tor (S : A.M.Sub ι) (t : Matrix κ ι ℚ) : ℝ :=
  d.w921249 S t - d.deg S + d.deg (S ⊓ v747052.Sub.v663963 t ⊥) + d.deg (S.map t : A.M.Sub κ)

variable [DecidableEq κ]

def w207480 {m : ℕ} (G : A.M.Sub (Fin m × κ)) (j : ℕ) : A.M.Sub (Fin m × κ) :=
  G ⊓ v747052.Sub.v663963 (Matrix.of fun p q : Fin m × κ => if p = q ∧ (p.1 : ℕ) < j then (1 : ℚ) else 0) ⊥

def w715969 {m : ℕ} (j : Fin m) : Matrix κ (Fin m × κ) ℚ :=
  Matrix.of fun k q => if q = (j, k) then 1 else 0

def w569136 {m : ℕ} (G : A.M.Sub (Fin m × κ)) : ℝ :=
  ∑ j : Fin m, d.w921249 (w207480 G j) (w715969 (κ := κ) j)

end w920300.w403676
