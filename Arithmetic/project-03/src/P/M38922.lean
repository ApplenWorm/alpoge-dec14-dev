import P.M35401

namespace w823596

open NumberField IsDedekindDomain Module Real

noncomputable def v341924 (F : Type) [Field F] [NumberField F] : ℝ := log |(discr F : ℝ)|

noncomputable def w900349 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) : ℝ :=
  log (Ideal.absNorm v.asIdeal)

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]

theorem w341084 : v341924 F = log (discr F).natAbs := by rw [v341924, Nat.cast_natAbs, Int.cast_abs]

theorem w082721 : 1 ≤ (discr F).natAbs := Int.natAbs_pos.2 (discr_ne_zero F)

theorem w431843 : 0 ≤ v341924 F := w341084 (F := F) ▸ log_natCast_nonneg _

theorem w300179 (v : HeightOneSpectrum (𝓞 F)) : 0 ≤ w900349 v := log_natCast_nonneg _

end w823596
