import P.M10948

noncomputable section

namespace w439130.w618655

open V.w052580 w824234 w201844

theorem w502314 : w201844 := by
  intro T hK w106401 w385405 α _ R hR
  obtain ⟨E, hE, w120792⟩ := hR
  obtain ⟨f, hf, hfG⟩ := T.enum.w935871 (w607992 T hE) (w480504 T hK w106401 w385405 E)
  refine w137021 (T.w773799.any (R := fun (b : α × v426013) x => w231743 b.2 x)
    (T.w773799.comp (w273251 T).1 Computable.snd Computable.snd) (Computable.snd.comp hf))
    fun a x => ?_
  obtain ⟨hI, hO, hC⟩ := hfG a
  constructor
  · intro hx
    by_contra hno
    apply hC x
    refine ⟨fun p hp w407392 => ?_, fun o ho w821787 => hno ⟨o, ho, w821787⟩⟩
    obtain ⟨θ, hθ⟩ := w915478 _ w407392.2 (fun i => (p.2.1.getD i []).val x) p.2.2.2.2
    apply hI p hp (v189870 θ x)
    refine ⟨w407392, hθ, ?_⟩
    by_contra w264725
    push Not at w264725
    exact hx ((w120792 a x).2 ⟨fun j => (p.2.2.1.getD j []).val (v189870 θ x) / p.2.2.2.1.val x, w264725⟩)
  · rintro ⟨o, ho, w821787⟩ hx
    exact hO o ho x ⟨w821787, (w120792 a x).1 hx⟩

end w439130.w618655
