module
public import P.M04729

@[expose] public section

noncomputable section

namespace w439130.w611278

theorem w292568 : w954921 := by
  intro g L K _ _ _ _ m w ℓ h
  unfold w219925.w229363
  refine le_iInf fun L' => le_iInf fun _ => le_iInf fun _ => le_iInf fun _ => le_iInf fun K' =>
    le_iInf fun _ => le_iInf fun _ => le_iInf fun _ => le_iInf fun _ => le_iInf fun _ =>
    le_iInf fun _ => le_iInf fun w' => le_iInf fun hinj => le_iInf fun hadj =>
    le_iInf fun w448920 => ?_
  obtain ⟨O, h1, h2, h3⟩ := h L' K' w' hinj hadj w448920
  refine le_iSup_of_le O (le_iSup_of_le h1 (le_iSup_of_le h2 ?_))
  refine le_sInf ?_
  rintro _ ⟨t, ht, rfl⟩
  exact EReal.coe_le_coe_iff.mpr (h3 t ht)

end w439130.w611278
