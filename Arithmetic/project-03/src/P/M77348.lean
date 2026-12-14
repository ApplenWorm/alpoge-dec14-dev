module
public import P.M69993
public import P.M40530
public import P.M22873

@[expose] public section

noncomputable section

open w563048.V IntermediateField
open scoped WithZero

namespace w655421

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [w523590 k F]

omit [IsAlgClosed k] [w523590 k F] in
variable (k) in
def w903725 (x : F) : Prop := Transcendental k x ∧ Algebra.IsSeparable k⟮x⟯ F

omit [IsAlgClosed k] [w523590 k F] in
variable (k) in
open Classical in
def w093574 (x : F) : Derivation k F F :=
  if h : ∃ d : Derivation k F F, d x = 1 then h.choose else 0

variable (k) in
def w084503 (x : F) (P : v921748 k F) : ℤ := P.v121985 (w093574 k P.u x)

variable (k) in
open Classical in
def w963748 (x : F) : w385141 k F :=
  if h : (Function.support fun P : v921748 k F => w084503 k x P).Finite then Finsupp.ofSupportFinite _ h
  else 0

variable (k) in
def w943667 (x : F) (n : ℕ) : Submodule k F := w169090 ((n : ℤ) • w963748 k x)

end w655421
