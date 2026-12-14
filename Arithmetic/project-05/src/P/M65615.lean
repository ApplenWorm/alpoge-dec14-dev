module
public import P.M87487

@[expose] public section

noncomputable section

namespace w439130.w165611

namespace w594238

variable {F : Type} [Field F] {δ : ℕ}

theorem w498234 {f : w247009 F δ} {B C : ℕ} (h : f.w153270 B) (hBC : B ≤ C) : f.w153270 C :=
  le_trans h (by exact_mod_cast hBC)

end w594238

open w594238 in
theorem w787306 : w594238 := by
  intro w272167 hMin F _ _ H δ hδ
  obtain ⟨B, hB⟩ := H δ hδ
  refine ⟨max B 2, fun f => ?_⟩
  by_cases h2 : f.w153270 2
  · exact w498234 h2 (le_max_right B 2)
  · obtain ⟨g, M, hfg, hg⟩ := hMin F δ f h2
    exact w498234 ((w272167 F δ f g M B hfg).mp (hB g hg)) (le_max_left B 2)

end w439130.w165611
