module

public import P.M84607

@[expose] public section

noncomputable section
namespace w357961.w708050
universe u
open v747052
variable {R : Type} [CommRing R] {I : Type} {M : I → v747052.{u} R} {ι : Type} [Fintype ι]

theorem w817572 (S : ∀ i, (M i).Sub Unit) : w816899 (fun i => (S i).pow ι) = (w816899 S).pow ι :=
  Sub.ext fun _ => w383104.trans <| (forall_congr' fun _ => Sub.v998217).trans <| forall_comm.trans <|
    (Sub.v998217.trans (forall_congr' fun _ => w383104)).symm

end w357961.w708050
