module

public import P.M84607

@[expose] public section

noncomputable section
namespace w357961.w708050
universe u
open v747052
variable {R : Type} [CommRing R] {I : Type} {M : I → v747052.{u} R} {ι : Type} [Fintype ι]

theorem w817572 (S : ∀ i, (M i).Sub Unit) : w816899 (fun i => (S i).pow ι) = (w816899 S).pow ι := by
  apply Subtype.ext
  ext x
  rw [w383104]
  simp only [Sub.pow, Submodule.mem_iInf, Submodule.mem_comap]
  constructor
  · intro h j
    exact w383104.2 fun i => h i j
  · intro h i j
    exact w383104.1 (h j) i

end w357961.w708050
