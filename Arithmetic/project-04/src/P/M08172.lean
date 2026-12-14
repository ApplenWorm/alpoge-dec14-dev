import P.M50736
import P.M37499

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857
open w772194 (v506607 w142498)

namespace w800163
variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] {n d : ℕ} {U V : w166840 X n} {J : X → ℂ} {π : X' → X}

private theorem w472199 (h : U.w575226 V J) (hπ : U.v372544 π d) : V.v372544 π d :=
  ⟨hπ.1.mono (w376503 h), fun x hx => hπ.2 x (w376503 h hx)⟩

private theorem w826239 (h : U.w575226 V J) (j : Fin n) : V.w418478 fun x => U.p x j := by
  have := h.2.2.2.1 _ (w113339 (U := U) (MvPolynomial.X j))
  simpa only [MvPolynomial.eval_X] using this

theorem w733708 (sh : w742713) (co : w875126) (hU : U.w169128) (h : U.w575226 V J) (hπ : U.v372544 π d)
    (f : X' → ℂ) : ((v036057 U V).pull π).w750543 f ↔ (V.pull π).w750543 f := by
  have hV := w472199 h hπ
  have hc : ContinuousOn π (π ⁻¹' V.Ω) := hV.1.continuousOn
  have hs : (V.pull π).Ω ⊆ (U.pull π).Ω := preimage_mono (w376503 h)
  constructor
  · intro hf
    have hl : w891391 (v036057 (U.pull π) (V.pull π)) := by
      refine w255873 sh (co n X X' U π d hU hπ).1 hs fun z hz => ?_
      have hz' : ContinuousWithinAt π (π ⁻¹' U.Ω) z := hπ.1.continuousOn z (hs hz)
      exact hz'.tendsto_nhdsWithin (fun _ hy => hy) (w386471 sh hU h hz)
    exact w618872 hl rfl (fun j => w676910 hc (w826239 h j).1) hf
  · intro hf
    exact w618872 (w244877 sh (co n X X' V π d h.1 hV).1) rfl
      (fun j => w676910 (W := v036057 U V) hc (w702805 h j)) hf

theorem w236862 (sh : w742713) (co : w875126) (hU : U.w169128) (h : U.w575226 V J) (hπ : U.v372544 π d)
    {f : X' → ℂ} (hf : (U.pull π).w418478 f) : (V.pull π).w418478 f := by
  have hV := w472199 h hπ
  have hs : (V.pull π).Ω ⊆ (U.pull π).Ω := preimage_mono (w376503 h)
  have hm := (co n X X' V π d h.1 hV).2.2.2.1
  refine w339571 hs (fun z hz => hU.2.1 _ (hs hz)) (fun j => hm _ (w826239 h j))
    (hm _ (h.2.2.2.1 _ (w865337 hU.2.1))) hf ((w733708 sh co hU h hπ f).1 ?_)
  exact w822934 hs hf.1

end w800163

theorem w863592 : w329506 := by
  intro _ w846178 sh co _ n X _ U V J hU h
  have hd := w001616 sh hU h
  refine ⟨⟨h.1, h.2.1, ?_⟩, hd, fun X' _ π d hπ => ⟨w800163.w472199 h hπ,
    w800163.w502329 hπ.1 hd, w800163.w733708 sh co hU.1 h hπ,
    fun _ hf => w800163.w236862 sh co hU.1 h hπ hf⟩⟩
  obtain ⟨x, hx⟩ := h.2.1
  obtain ⟨g, hg, w976298, -⟩ := h.2.2.1
  rw [w976298] at hx ⊢
  exact w800163.w768296 w846178 sh hU hg.1 ⟨x, hx⟩

end w439130.w705092.v776857
