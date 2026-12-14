module
public import P.M43861
public import P.M82843

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField

theorem w358349 : w418874 := by
  refine ⟨fun a h0 hg i => ?_, w863121⟩
  have h1 : a 1 = -a 0 := by omega
  have w264725 : ∀ j : Fin 2, (a j).natAbs = (a 0).natAbs :=
    Fin.forall_fin_two.2 ⟨rfl, by rw [h1, Int.natAbs_neg]⟩
  have hd : a i ∣ Finset.univ.gcd a :=
    Finset.dvd_gcd fun j _ => Int.natAbs_dvd_natAbs.1 (by rw [w264725 i, w264725 j])
  rw [hg] at hd
  exact Int.isUnit_iff_abs_eq.1 (isUnit_of_dvd_one hd)

end w439130.v447140.v804606
