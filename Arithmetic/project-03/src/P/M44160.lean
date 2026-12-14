module

public import P.M13684

public section

namespace w439130.w611278

open NumberField IsDedekindDomain

variable {g : ℕ}

private theorem w696710 {L : Type} [Field L] [NumberField L] {c : L}
    (hc : c ≠ 0) : {w : HeightOneSpectrum (𝓞 L) | w.valuation L c ≠ 1}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 L) c).union
    (HeightOneSpectrum.Support.finite (𝓞 L) c⁻¹)).subset ?_
  intro w hw
  simp only [Set.mem_ofPred_eq] at hw
  simp only [Set.mem_union, HeightOneSpectrum.Support, Set.mem_ofPred_eq, map_inv₀]
  rcases lt_or_gt_of_ne hw with h | h
  · exact Or.inr (one_lt_inv_iff₀.2 ⟨(Valuation.pos_iff _).2 hc, h⟩)
  · exact Or.inl h

private theorem w063842 {L : Type} [Field L] [NumberField L]
    {w : HeightOneSpectrum (𝓞 L)} {c : L} (h : w.valuation L c = 1) :
    w823236 w w c = 0 := by
  simp [w823236, w316878, h]

theorem w937695 : w286548 (g := g) := by
  intro L K _ _ _ _ m ⟨c, hc, hbound⟩ w473490
  refine ((w696710 hc).union (Filter.eventually_cofinite.1 w473490)).subset ?_
  intro w hw
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
  have hle := hbound w
  rw [w063842 h.1, EReal.coe_zero] at hle
  exact hw (le_antisymm hle h.2)

end w439130.w611278
