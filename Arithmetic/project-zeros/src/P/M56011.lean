module

public import P.M82919

@[expose] public section

namespace w920300.v335278.w334899

open NumberField IsDedekindDomain

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

open IntermediateField

noncomputable def w375720 (H : Subgroup Gal(M/ℚ)) : Gal(M/fixedField H) ≃* H :=
  (fixingSubgroupEquiv (fixedField H)).symm.trans
    (MulEquiv.subgroupCongr (fixingSubgroup_fixedField H))

noncomputable def w792657 (H : Subgroup Gal(M/ℚ)) (ψ : H →* ℂˣ) : Gal(M/fixedField H) →* ℂˣ :=
  ψ.comp (w375720 H).toMonoidHom

theorem w398005 (H : Subgroup Gal(M/ℚ)) : w229611 (fixedField H) M = H := by
  refine Eq.trans ?_ (fixingSubgroup_fixedField H)
  ext σ
  show (∀ x : fixedField H, σ (algebraMap (fixedField H) M x) = algebraMap (fixedField H) M x) ↔
    (∀ x : (fixedField H : Set M), σ • (x : M) = x)
  exact ⟨fun h x => h ⟨x, x.2⟩, fun h x => h ⟨x, x.2⟩⟩

theorem w074921 (H : Subgroup Gal(M/ℚ)) (ψ : H →* ℂˣ) :
    w780900 H ψ = w376962 (w229611 (fixedField H) M) (w303974 (fun g => (w792657 H ψ g : ℂ))) := by
  have e := w398005 H
  funext g
  unfold w780900 w376962
  have hc : Nat.card (w229611 (fixedField H) M) = Nat.card H := by rw [e]
  rw [hc]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hm : x⁻¹ * g * x ∈ H
  · have hm' : x⁻¹ * g * x ∈ w229611 (fixedField H) M := by rw [e]; exact hm
    rw [dif_pos hm, dif_pos hm']
    unfold w303974 w792657
    simp only [MonoidHom.comp_apply]
    congr 2
  · have hm' : x⁻¹ * g * x ∉ w229611 (fixedField H) M := by rw [e]; exact hm
    rw [dif_neg hm, dif_neg hm']

end w920300.v335278.w334899
