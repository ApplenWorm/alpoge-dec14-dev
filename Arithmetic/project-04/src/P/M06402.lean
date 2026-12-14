module
public import P.M01398

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Function.Periodic
open scoped MatrixGroups ModularForm Manifold

noncomputable def w235342 {F : Type} [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) : ℝ :=
  (∑ᶠ v ∈ S, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def w967502 {F : Type} [Field F] [NumberField F] (n : ℕ) (j : F) :
    Set (HeightOneSpectrum (𝓞 F)) :=
  {v | (n : 𝓞 F) ∉ v.asIdeal ∧ (w698702 v j = 1 ∨ w698702 v j = 2 ∨ w698702 v (j - 1728) = 1)}

def w321388 {F : Type} [Field F] [NumberField F] (n M : ℕ) (j : F) :
    Set (HeightOneSpectrum (𝓞 F)) :=
  {v | (n : 𝓞 F) ∉ v.asIdeal ∧ 0 < -w698702 v j ∧ -w698702 v j < M}

def w054014 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (j : F) (n M : ℕ), j ≠ 0 → j ≠ 1728 → 6 ∣ n → n ≠ 0 →
    0 < M → w647290 (j / 1728) ≤ log n + (5 / 6 + 1 / M) * ht j + w235342 (w967502 n j) +
      w235342 (w321388 n M j) + 2 * log 1728

def w607880 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (κ c : ℝ), w897408 F κ c → 0 ≤ κ →
    ∀ (j : F) (n M : ℕ) (ε : ℝ), j ≠ 0 → j ≠ 1728 → 6 ∣ n → n ≠ 0 → 0 < M →
    w235342 (w967502 n j) + w235342 (w321388 n M j) ≤ ε * (ht j + 1) →
    κ * (5 / 6 + 1 / M + ε) < 1 →
    ht j ≤ (κ * (log n + ε + 2 * log 1728) + c + log 1728) / (1 - κ * (5 / 6 + 1 / M + ε))

end w387988
