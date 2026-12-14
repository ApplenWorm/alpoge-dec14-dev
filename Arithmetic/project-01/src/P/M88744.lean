module

public import P.M04729
public import P.M50325

noncomputable section

namespace w439130.w611278

public theorem w932764 :
    w327422 := by
  intro hE hH L' K' _ _ _ _ δ l hl F O w257657 hfin hδ w924802 w724715 D hDF w463900 x hx
  obtain ⟨K₁, _, _, _, _, O₁, D₁, F₁, w465270, w731726, w148438, w361978, w554964, w290046, w177007, w868462⟩ :=
    hE L' K' F O w257657 hfin D hDF w463900
  have hmem : ∀ z : K', algebraMap K' K₁ z ∈ O₁ ↔ z ∈ O := by
    intro z; rw [← w465270]; exact Iff.rfl
  have hcast : algebraMap K' K₁ (l : K') = (l : K₁) := map_natCast _ _
  have hl₁ : (l : K₁) ∈ O₁ := hcast ▸ (hmem _).2 w924802
  have hl₁' : (l : K₁)⁻¹ ∉ O₁ := by
    rw [← hcast, ← map_inv₀, hmem]; exact w724715
  have hx₁ : algebraMap K' K₁ x ≠ 0 := (map_ne_zero _).2 hx
  have h := hH L' K₁ δ l hl F₁ O₁ w148438 w361978 w554964 (w290046.trans hδ) hl₁ hl₁' D₁ w177007 w868462
    (algebraMap K' K₁ x) hx₁
  rwa [w731726, ← map_inv₀, ← map_mul, ← hcast, ← map_pow, ← map_mul, hmem] at h

end w439130.w611278
