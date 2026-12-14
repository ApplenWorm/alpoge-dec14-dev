import P.M97865
import P.M89923

open Filter
noncomputable section
namespace w439130.w906888.w565755
open w357961 w357961.w075803 w903466 w357961.w560388 w439130.w906888

theorem w328417 (comm : w205921) (w990904 : w356957) (w253013 : w336758) : w298881 := by
  intro p _ _ W _ Dg S U lam m hU hI ok o ho ι c t w920358 N N' hc w418967 hunif w070485 w070265 w435227 w516984
  obtain ⟨c', hc'⟩ := w253013 p W Dg S U lam m hU hI ok o ho ι c w920358 N' hc w418967 hunif w435227 w516984
  have hC := comm p W Dg S U lam m hU hI ok o ho ι N N' w070485 w070265 w435227 w516984
  have hk := w990904 p W Dg S U lam m hU hI ok o ho ι c w920358 N N' hc w418967 hunif w070485 w070265 w435227 w516984
  refine ⟨c' + c', hc'.mono fun D hD => ?_⟩
  have e : w717125 D t⁻¹ = (w717125 D t)⁻¹ := by simp [w717125]
  rw [e]
  exact w894073.w592853 (Fact.out : p.Prime).ne_zero hC hk hD (w717125 D t)

end w439130.w906888.w565755
