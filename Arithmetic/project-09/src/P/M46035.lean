module

public import P.M96269

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w357961
universe u

namespace w322504
variable {R : Type} [CommRing R] {M : w322504.{u} R} {𝒰 : Set (M.Sub Unit)} {ι : Type} [Fintype ι]

theorem w060036 {s : Set (M.Sub ι)} (hs : s.Finite) (h : ∀ A ∈ s, v747052.v968609 𝒰 ι A) : v747052.v968609 𝒰 ι (sSup s) := by
  induction s, hs using Set.Finite.induction_on with
  | empty => rw [sSup_empty]; exact .bot ι
  | insert _ _ ih =>
    rw [sSup_insert]
    exact (h _ (Set.mem_insert _ _)).sup (ih fun A hA => h A (Set.mem_insert_of_mem _ hA))

theorem w297200 {s : Set (M.Sub ι)} (hs : s.Finite) (h : ∀ A ∈ s, v747052.v968609 𝒰 ι A) : v747052.v968609 𝒰 ι (sInf s) := by
  induction s, hs using Set.Finite.induction_on with
  | empty => rw [sInf_empty]; exact .top ι
  | insert _ _ ih =>
    rw [sInf_insert]
    exact (h _ (Set.mem_insert _ _)).inf (ih fun A hA => h A (Set.mem_insert_of_mem _ hA))
end w322504

end w357961
