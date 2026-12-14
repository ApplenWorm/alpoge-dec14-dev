module
public import P.M94702
public import P.M25666
public import P.M28911
public import P.M38574
public import P.M73365
public import P.M84351
public import P.M71108

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



def w476782 {K L : Type} [Field K] [Field L] [NumberField L] [Algebra K L] (l : ℕ)
    (w : HeightOneSpectrum (𝓞 L)) (σ : L ≃ₐ[K] L) : Prop :=
  ∀ x : L, w.valuation L x ≤ 1 → w.valuation L (σ x - x ^ l) < 1

structure w434199 : Prop where
  kronecker : w079657
  w509322 : w210971
  w611655 : w782678
  w342277 : w944028
  w688432 : w704753
  symmetric : w039463
  w157794 : w205310
  w816061 : w356851
  separation : w786731
  linear : w198060
  w084097 : w871048
  w308158 : w828645
  w383786 : w207341
  w958072 : w341627
  w596854 : w032589
  w874740 : w673922
  w713340 : w964972

end w387988
