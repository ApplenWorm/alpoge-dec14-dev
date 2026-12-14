module
public import P.M63833

public section

noncomputable section
namespace w439130.v262029.w374723.v074912
open MvPolynomial w439130.V.w618655 w439130.V.w618655.v074912

namespace w519494

theorem w420331 {ι F : Type} [Field F] (T : Finset ι) (x : ι → F) (h : MvPolynomial ι ℤ)
    (H : MvPolynomial (Option T) ℤ) :
    aeval x (aeval (fun o : Option T => o.elim h fun t => X (t : ι)) H) =
      aeval (fun o : Option T => o.elim (aeval x h) fun t => x t) H := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 2
  funext o
  cases o <;> simp

end w519494

theorem w204158 : w654823 := by
  intro w758730 w188932 w184002 w652742 w606282 ι F _ _ _ _ T ρ x h g hx ⟨W, w547309, w948687, hW⟩
  obtain ⟨β, w152520, w783283, w159613⟩ := w652742 ι T W g w547309 w948687
  obtain ⟨D, hD⟩ := w188932 ι T ρ
  refine ⟨(w247467 T W).coeff β, w152520, w783283, ?_⟩
  rw [← w519494.w420331]
  have key := w184002 (MvPolynomial ι ℤ) F {i // i ∉ T} (aeval x).toRingHom (fun j => ρ j) (w981541 T ρ).det D
    (map (aeval fun o : Option T => o.elim h fun t => X (t : ι)).toRingHom (w247467 T W)) β
    (fun j => hx.1 j j.2) (w758730 ι F T ρ x hx) (fun k j => hD k j) ((w606282 ι T ρ h W).trans hW)
    (fun β' hβ' => w159613 β' (support_map_subset _ _ hβ'))
  simpa [coeff_map] using key

end w439130.v262029.w374723.v074912
