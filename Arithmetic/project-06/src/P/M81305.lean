module
public import P.M71087

@[expose] public section

namespace w017667

open NumberField IsDedekindDomain Real Module w351061

variable {F : Type} [Field F] [NumberField F]

noncomputable def w698702 (v : HeightOneSpectrum (𝓞 F)) (x : F) : ℤ :=
  -WithZero.log (v.valuation F x)

noncomputable def w235342 (S : Set (HeightOneSpectrum (𝓞 F))) : ℝ :=
  (∑ᶠ v ∈ S, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def w967502 (n : ℕ) (j : F) : Set (HeightOneSpectrum (𝓞 F)) :=
  {v | (n : 𝓞 F) ∉ v.asIdeal ∧ (w698702 v j = 1 ∨ w698702 v j = 2 ∨ w698702 v (j - 1728) = 1)}

def w321388 (n M : ℕ) (j : F) : Set (HeightOneSpectrum (𝓞 F)) :=
  {v | (n : 𝓞 F) ∉ v.asIdeal ∧ 0 < -w698702 v j ∧ -w698702 v j < M}

def w043280 (F : Type) [Field F] [NumberField F] (κ c : ℝ) : Prop :=
  ∀ x : F, x ≠ 0 → x ≠ 1 → ht x ≤ κ * w647290 x + c

end w017667
