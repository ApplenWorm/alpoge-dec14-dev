module
public import P.M20550

@[expose] public section

noncomputable section

namespace w439130.w165611.w451509

open w439130.w165611

namespace w790049

variable {F : Type} [Field F] {δ : ℕ}

theorem w498234 {f : w247009 F δ} {B C : ℕ} (h : f.w153270 B) (hBC : B ≤ C) : f.w153270 C :=
  le_trans h (by exact_mod_cast hBC)

end w790049

open w790049 in
theorem w007809 : w790049 := by
  intro w272167 hMin F _ _ B hB δ hδ f
  by_cases h2 : f.w153270 2
  · exact w498234 h2 (by omega)
  · obtain ⟨g, M, hfg, hg⟩ := hMin F δ f h2
    exact w498234 ((w272167 F δ f g M (B δ) hfg).mp (hB δ hδ g hg)) (by omega)

end w439130.w165611.w451509
