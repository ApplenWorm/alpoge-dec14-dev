import P.M55593

noncomputable section
namespace w439130.w906888.v602443.w514021.v262492
open w357961 NumberField w439130.w906888 w439130.w906888.w682013

theorem w560893 : w627754 → w220551 := by
  intro congr A ι κ _ _ t t' S h
  have w240723 : A.B.v918804 t S = A.B.v918804 t' S := by
    unfold w585747.v918804
    exact tsum_congr fun ℓ => by rw [congr A ℓ t t' S h]
  unfold v542752
  rw [w748890.w349900 h, w748890.v094646 h, w240723]

end w439130.w906888.v602443.w514021.v262492
