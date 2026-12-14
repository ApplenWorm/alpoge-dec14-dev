module

public import P.M13905
public import P.M86677
public import P.M49694

@[expose] public section

noncomputable section
namespace w883580
open w357961 Polynomial

section Ring
variable {R : Type} [CommRing R]

def w206463 (p : R × R) : R[X] := C p.1 * X + C p.2

theorem w850127 (p : R × R) : (w206463 p).natDegree ≤ 1 :=
  natDegree_linear_le

end Ring

section Field
variable {K : Type} [Field K]

def w482464 (γ : Matrix (Fin 2) (Fin 2) K) (p : K × K) : K × K :=
  (p.1 * γ 0 0 + p.2 * γ 1 0, p.1 * γ 0 1 + p.2 * γ 1 1)

theorem w035559 (γ : Matrix (Fin 2) (Fin 2) K) : w904492.w741098 γ 1 = 1 := by
  ext i j
  fin_cases i; fin_cases j
  simp [w904492.w741098]

end Field

end w883580
