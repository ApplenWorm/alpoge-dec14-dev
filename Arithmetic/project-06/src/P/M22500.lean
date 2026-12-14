import P.M34622

noncomputable section
namespace w439130.w906888.w731238.w853034
open w357961.w560388.w846893 w439130.w906888

theorem w960563 (hF : w699201) (hL : w994296) : w214751 := by
  intro p _ ι _ _ dep
  obtain ⟨c, hc⟩ := w262928 (p := p)
  obtain ⟨π, hπ, w574495⟩ := hF p dep c hc
  refine ⟨π, w888348 p dep c (w357961.w080701.w702044 p), v908241 dep c (w357961.w080701.w702044 p), hπ, w574495, ?_⟩
  intro A _ _ D t ht w469651
  obtain ⟨ϱ, ν, hl, w592256⟩ := hL p dep (w357961.w080701.w702044 p) c hc A D t ht w469651
  exact ⟨ϱ, ν, hl, fun x y hxy => w592256 x y hxy⟩

end w439130.w906888.w731238.w853034
