module

public import P.M96269

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w357961
universe u

namespace w322504
variable {R : Type} [CommRing R] {M : w322504.{u} R} {𝒰 : Set (M.Sub Unit)} {ι : Type} [Fintype ι]

theorem w060036 {s : Set (M.Sub ι)} (hs : s.Finite) (h : ∀ A ∈ s, v747052.v968609 𝒰 ι A) :
    v747052.v968609 𝒰 ι (sSup s) := by
  obtain ⟨t, rfl⟩ := hs.exists_finset_coe
  rw [← Finset.sup_id_eq_sSup]
  exact Finset.sup_induction (.bot ι) (fun _ a _ b => a.sup b) fun A hA => h A hA
theorem w297200 {s : Set (M.Sub ι)} (hs : s.Finite) (h : ∀ A ∈ s, v747052.v968609 𝒰 ι A) :
    v747052.v968609 𝒰 ι (sInf s) := by
  obtain ⟨t, rfl⟩ := hs.exists_finset_coe
  rw [← Finset.inf_id_eq_sInf]
  exact Finset.inf_induction (v747052.v968609.top ι) (fun _ a _ b => a.inf b) fun A hA => h A hA
end w322504

end w357961
