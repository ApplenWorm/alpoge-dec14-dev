import P.M08963
import P.M34790

noncomputable section

namespace w439130.w034418.v610620

open w902588 IntermediateField Module Set
open scoped NNReal Classical

theorem w428672 : w127593 := by
  rintro ad F M _ _ _ _ ⟨L, Ω, _, _, _, t, i, hb, hi, rfl⟩
  have hM := ad.mean L Ω t hb
  have hs := fun A : Finset M => (w733592.w111828.v717013 hM i A).1
  refine ⟨fun A B S h => ?_, fun A B ⟨f, w085608, hf⟩ => ?_⟩
  · refine Eq.trans (congrArg v463997 (funext fun b => ?_)) (hM.w327158.add _ _ (hs A) (hs B))
    exact congrFun h (b.1.comap i)
  · have h0 := (map_ne_zero i).2 w085608
    obtain ⟨h1, h2⟩ := hM.product _ h0
    refine (hM.w327158.mono hM.both (hs A) (hM.map₂ (· + ·) _ _ (by simp) (hs B) h1) fun b => ?_).trans
      ((hM.w327158.add _ _ (hs B) h1).trans (by rw [h2, add_zero, ht])).le
    have h3 := hf (b.1.comap i) fun c hc => by
      obtain ⟨l, hl⟩ := hi c
      rw [Valuation.comap_apply, hl]
      exact b.2.1 l fun e => hc (by simpa [e] using hl)
    have h4 : Real.log (b.1 (i f)) ≤ v510590 id B (b.1.comap i) - v510590 id A (b.1.comap i) :=
      (Real.log_le_iff_le_exp (NNReal.coe_pos.2 (pos_iff_ne_zero.2 ((map_ne_zero b.1).2 h0)))).2 h3
    change v510590 id A (b.1.comap i) ≤ v510590 id B (b.1.comap i) + -Real.log (b.1 (i f))
    linarith

end w439130.w034418.v610620
