module
public import P.M44073

@[expose] public section

namespace w387988

theorem w632830 : w345409 := by
  intro h δ hδ
  obtain ⟨C, hC⟩ := h δ hδ
  refine ⟨C, fun W hΔ w159613 => le_trans ?_ (hC W hΔ w159613)⟩
  have hle : |W.Δ| ≤ max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) |W.Δ| := le_max_right _ _
  exact_mod_cast hle

end w387988
