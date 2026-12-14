module

public import P.M47839
public import P.M82155
public import P.M98120
public import P.M13490

@[expose] public section

open UpperHalfPlane Polynomial ModularForm

open scoped MatrixGroups

noncomputable section

namespace w243448

theorem w691879 (m : ℕ) (τ : ℍ) : (w875505 m τ).Monic := by
  exact monic_prod_of_monic _ _ fun x _ ↦ monic_X_sub_C _

theorem w252229 (m : ℕ) (τ : ℍ) :
    (w875505 m τ).natDegree = (w579006 m).card := by
  rw [w875505, natDegree_prod_of_monic _ _ fun x _ ↦ monic_X_sub_C _]
  simp

theorem w182044 (m : ℕ) (γ : SL(2, ℤ)) (τ : ℍ) :
    w875505 m (γ • τ) = w875505 m τ := by
  obtain ⟨e, he⟩ := w994974 m γ
  rw [w875505, w875505, ← Finset.prod_coe_sort (w579006 m),
    ← Finset.prod_coe_sort (w579006 m)]
  refine Fintype.prod_equiv e _ _ fun x ↦ ?_
  obtain ⟨δ, hδ⟩ := he x
  rw [hδ τ, w280800]

end w243448
