import P.M83199
import P.M42369
import P.M72157
import P.M87601
import P.M45088

noncomputable section

open scoped LaurentSeries

namespace w439130.w705092.w151119
open w541206 w541206.v476208 w419262 w438592.w002023

theorem w584149 : w886779 := by
  intro hC R _ _ _ g D hg hs hD hdisc
  have hcop : (4 * g + 1).Coprime (4 * g) := by
    rw [Nat.coprime_comm, Nat.coprime_self_add_right]
    exact Nat.coprime_one_right _
  have hrel : ∀ (t : Fin (4 * g + 1) → Fin ((4 * g + 2) ^ 4 + 1)) (u : Fin (4 * g) → Fin ((4 * g + 2) ^ 4 + 1)),
      ∃ F, w707149 (4 * g + 1) (4 * g) (w796543 D t) (w252617 D u) F := fun t u =>
    (hC.w930249.relation R (4 * g + 1) (4 * g) _ _ (by omega) (by omega) hcop (w919705 hD t)
      (w618002 hD u)).2.2.2 g D inferInstance hD (w191761 t) (w614830 u)
  choose F hF using hrel
  have w477261 := w605547.v317138 hC hD hg hs hdisc F hF
  rw [← RingHom.smooth_algebraMap]
  refine RingHom.Smooth.ofLocalizationSpanTarget _ _ w477261 ?_
  rintro ⟨_, ⟨l, rfl⟩⟩
  have w387345 := w624375.w729470 hC.w930249 (by omega) (by omega) hcop (w191761 l.1) (w614830 l.2)
    (w919705 hD l.1) (w618002 hD l.2) (hF l.1 l.2) fun x hx =>
      w189344.w847883 hC.w930249 hD (by omega) (by omega) hcop (w191761 l.1) (w614830 l.2)
        (w919705 hD l.1) (w618002 hD l.2) (hF l.1 l.2) hx
  rw [← IsScalarTower.algebraMap_eq, RingHom.smooth_algebraMap]
  exact w387345

end w439130.w705092.w151119
