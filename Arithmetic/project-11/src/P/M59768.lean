import P.M86531
import P.M93603

noncomputable section

namespace w403962.w364144

abbrev w241067 (B : Type) (s A : ℕ) := B × Fin 3 × (Fin s → Set.Icc (-(A : ℤ)) A)

variable {γ Φ B : Type} {s A : ℕ}

def w241067.v495401 (f : w241067 B s A) (i : Fin s) : ℤ := (f.2.2 i).1

def w241067.shift (f : w241067 B s A) : ℕ := if f.2.1 = 0 then 0 else 1

def w241067.w106467 (l c W : ℕ) (f : w241067 B s A) : ℕ :=
  if f.2.1 = 0 then (if f.v495401 = 0 then 0 else min (l + c + ∑ i, (f.v495401 i).natAbs) W)
  else W

abbrev w254846 (γ Φ B : Type) (s A : ℕ) :=
  w759676.w832406 γ (Fin s ⊕ w241067 B s A × Bool) (Φ ⊕ Unit ⊕ Fin s)
    (Option (Fin s)) (w241067 B s A)

end w403962.w364144

end
