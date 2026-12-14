module

public import P.M79430
public import P.M27881
public import P.M65867
public import P.M21443
public import P.M13756

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w296662.w565755.v249888
open w357961 w357961.w075803 w903466 w920300.w296662
open w357961.w560388 (v645707 w623087 w169362)

def w924238 : Prop := w134372 fun _ ξ _ => ∀ {B : Type} [Fintype B] [DecidableEq B],
  w492574 ξ (1 : Matrix B B (v608917 _)) ∧ ∀ g h : Matrix B B (v608917 _), w492574 ξ g → w492574 ξ h → w492574 ξ (g * h)

def w516558 : Prop := w134372 fun {p} _ _ {_} {n} _ ξ _ => ∀ {B : Type} [Fintype B] [DecidableEq B]
  (g h : Matrix B B (v608917 p)), (∀ a b, (p : v608917 p) ^ n ∣ g a b - h a b) → w492574 ξ g → w492574 ξ h

def w550080 : Prop := w134372 fun {p} _ _ _ _ _ ξ _ => ∀ {B : Type} [Fintype B] [DecidableEq B]
  (a b : B) (c : ℤ), a ≠ b → w492574 ξ (Matrix.transvection a b (c : v608917 p))

def w122698 : Prop := w134372 fun {p} _ _ _ _ _ ξ _ => ∀ {B : Type} [Fintype B] [DecidableEq B]
  (a : B) (t : (w080701.w702044 p)ˣ), w492574 ξ (Matrix.diagonal (Function.update 1 a (WittVector.teichmuller p (t : w080701.w702044 p))))

def w357172 : Prop := w434613 → w134372 fun {p} _ _ _ _ _ ξ _ =>
  (∀ {B : Type} [Fintype B] [DecidableEq B] (g : Matrix B B (v608917 p)), g.det = 1 → w492574 ξ g) → w987148 ξ

end w920300.w296662.w565755.v249888
