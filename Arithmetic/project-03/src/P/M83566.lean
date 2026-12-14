import P.M65371

noncomputable section

namespace w439130.w285463

open w705092

theorem w144739 : w096146 := by
  intro hFG w646408 w491196 hR F _ _ C
  have w653367 : w199692 F C.field := ⟨(w646408 F C).1, w491196 F C⟩
  have w694793 : C.w382262 = w097822 F C.field := by
    obtain ⟨e, he⟩ := (w646408 F C).2
    have hx : ∀ x : C.X,
        w334086 F (w461946 x : Set C.field) = w334086 F ((e x).1 : Set C.field) := by
      intro x
      rw [← (he x).1]
      rfl
    simp only [w382262, w097822, hx]
    rw [e.iInf_comp
      (g := fun W : {W : ValuationSubring C.field // Over F W} => w334086 F (W.1 : Set C.field))]
    rw [iInf_subtype']
  refine ⟨w653367, w694793, ?_, hR F C⟩
  exact ((hFG F C.field).1 C.w236986).2 ⟨w653367, by rw [w236986, w694793]⟩

end w439130.w285463
