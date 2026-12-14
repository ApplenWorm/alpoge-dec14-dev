module
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

namespace w439130.w056416



def w285482 (A : Type) [CommRing A] : Type := FractionRing A

variable (k A : Type) [CommRing k] [CommRing A] [IsDomain A] [Algebra k A]

noncomputable instance : Field (w285482 A) := inferInstanceAs (Field (FractionRing A))

noncomputable instance : Algebra A (w285482 A) := inferInstanceAs (Algebra A (FractionRing A))

instance : IsFractionRing A (w285482 A) := inferInstanceAs (IsFractionRing A (FractionRing A))

noncomputable abbrev w285482.v850816 : Algebra k (w285482 A) :=
  ((algebraMap A (w285482 A)).comp (algebraMap k A)).toAlgebra

end w439130.w056416
