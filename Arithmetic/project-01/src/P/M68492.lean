import P.M47764

noncomputable section
namespace w439130.w078010
open NumberField Matrix

theorem w054961 : w180215 := by
  intro w306706 w361885 F ι _ _ _ _ n M Φ G w o hG hinj w557112 hint hbound
  obtain ⟨τ, hτ, -, w181343⟩ := w306706 F ι n M Φ w hinj w557112 hint
  have w219502 := w361885 F n ((Φ w * M).submatrix τ id) w G (hG.trans w181343) hτ
    (fun i k => hint (τ i) k)
  have hpos : 0 < w ((Φ w * M).submatrix τ id).det := FinitePlace.pos_iff.mpr hτ
  calc Real.exp (-o) = (Real.exp o)⁻¹ := Real.exp_neg o
    _ ≤ (w ((Φ w * M).submatrix τ id).det)⁻¹ := inv_anti₀ hpos (hbound τ)
    _ ≤ _ := w219502

end w439130.w078010
