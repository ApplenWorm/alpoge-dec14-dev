import Mathlib

noncomputable section

namespace w341306.w792351

theorem field {Ω : Type} [Field Ω] [CharZero Ω] (T : Finset Ω) : ∃ (F : Type) (_ : Field F) (_ : CharZero F) (_ : Algebra F Ω) (T' : Finset F)
    (j : Subring.closure (T : Set Ω) →+* F), (⊤ : IntermediateField ℚ F).FG ∧ (algebraMap F Ω).comp j = Subring.subtype _ ∧
      ∀ O : ValuationSubring F, (∀ c ∈ T', c ∈ O) → ∃ i : Subring.closure (T : Set Ω) →+* O, O.subtype.comp i = j := by
  classical
  obtain ⟨F, hF⟩ : ∃ F, F = Subfield.closure (T : Set Ω) := ⟨_, rfl⟩
  have s : ∀ c ∈ T, c ∈ F := fun c h => hF.ge (Subfield.subset_closure h)
  have m : ∀ c (h : c ∈ T), (⟨c, s c h⟩ : F) ∈ T.subtype (· ∈ F) := fun c h => Finset.mem_subtype.2 h
  generalize T.subtype (· ∈ F) = T' at m
  obtain ⟨j, hj⟩ : ∃ j : Subring.closure (T : Set Ω) →+* F, ∀ a, (j a : Ω) = a :=
    ⟨(Subring.subtype _).codRestrict F fun a => (Subring.closure_le (t := F.toSubring)).2 s a.2, fun _ => rfl⟩
  refine ⟨F, inferInstance, inferInstance, inferInstance, T', j, ⟨T', eq_top_iff.2 fun z _ => ?_⟩, RingHom.ext hj, fun O hO => ⟨j.codRestrict O fun a => ?_, RingHom.ext fun _ => rfl⟩⟩
  · obtain ⟨w, h, e⟩ := (Subfield.closure_le (t := (IntermediateField.adjoin ℚ (T' : Set F)).toSubfield.map F.subtype)).2
      (fun c h => ⟨_, IntermediateField.subset_adjoin ℚ _ (m c h), rfl⟩) (hF.le z.2)
    obtain rfl : w = z := Subtype.ext e
    exact h
  · obtain ⟨w, h, e⟩ := (Subring.closure_le (t := O.toSubring.map F.subtype)).2 (fun c h => ⟨_, hO _ (m c h), rfl⟩) a.2
    obtain rfl : w = j a := Subtype.ext (e.trans (hj a).symm)
    exact h

end w341306.w792351
