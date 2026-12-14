module
public import P.M39924
public import P.M82107
public import P.M37826
public import P.M50243

@[expose] public section

namespace w387988.v622112

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

noncomputable def w668754 (X : Matrix (Fin 2) (Fin 2) ℤ) (τ : ℍ) : ℂ :=
  (X.det : ℂ) / ((X 1 0 : ℂ) * τ + X 1 1)

end w387988.v622112
