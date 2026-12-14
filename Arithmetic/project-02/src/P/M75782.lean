import P.M70473
import P.M08963

namespace w439130.w034418.v610620

open w902588 IntermediateField Module
open scoped NNReal

theorem w882147 : w042531 := by
  intro hA hP hD hH hR hW hB F M _ _ _ _ _ fg P N H Z ε hε w258098 h
  obtain ⟨_ | r, x, hx⟩ := (hR F M).1 fg
  · refine ⟨0, 1, one_ne_zero, fun v w573381 => ?_⟩
    have := hx.fin
    rw [Set.range_eq_empty, adjoin_empty] at this
    have : FiniteDimensional F M := .trans F (⊥ : IntermediateField F M) M
    have e : size (fun i => v (id i)) Z = 1 := le_antisymm (v022012.2 ⟨le_rfl, fun z _ => by
      rcases eq_or_ne z 0 with rfl | z0
      exacts [by simp, ((hA F M v w573381).2 z z0 (Algebra.IsAlgebraic.isAlgebraic z)).le]⟩) (w985024 _ _)
    simp only [zero_smul, zero_sub, Pi.neg_apply, v510590, e]
    simp
  obtain ⟨l, X, W, c⟩ := hB F M r x hx
  obtain ⟨P', -, p, w188036⟩ := hP M P H
  obtain ⟨N', -, q, w240417⟩ := hP M N H
  obtain ⟨n, hn⟩ := hW _ _ _ r l X W _ ⟨P', w258098.mono p, rfl⟩ _ ⟨N', w258098.mono q, rfl⟩ _ ⟨H, w258098, rfl⟩ ε hε fun A a => by
    obtain ⟨η, γ, e, g, c⟩ := c A a
    rw [c _ w258098, c _ (w258098.mono p), c _ (w258098.mono q), (hH F M η e).1 _ _ _ w188036, (hH F M η e).1 _ _ _ w240417]
    nlinarith [mul_le_mul_of_nonneg_left (h η e) g.le]
  obtain ⟨a, ha⟩ := hD F M H Z w258098
  refine ⟨a * n, ?_⟩
  have := w618655.add (w618655.v246168 hn a) ha
  rwa [w188036, w240417, add_sub_add_right_eq_sub, smul_sub, sub_add_sub_cancel, smul_smul] at this

end w439130.w034418.v610620
