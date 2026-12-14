module
public import P.M93886

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField

theorem w899165 : w354325 := by
  intro K _ _ n q L hn hnq hL j
  have hs : Function.Injective fun i : Fin n =>
      Equiv.swap (Fin.castLE hnq ⟨0, hn⟩) j (Fin.castLE hnq i) :=
    (Equiv.injective _).comp (Fin.castLE_injective hnq)
  have h := (hL _ hs).ne_zero ⟨0, hn⟩
  simpa using h

end w439130.v447140.v804606
