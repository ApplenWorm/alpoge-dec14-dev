import Mathlib
import P.M33870
import P.M62015

namespace v648205

open NumberField IsDedekindDomain

noncomputable section

def w363873 (C : ℝ) : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L],
    (∀ a b : Gal(L/K), a * b = b * a) → ∀ (σ : Gal(L/K)) (x : ℝ), 2 ≤ x →
    |(w092037 (w698405 σ) x : ℝ) - w732168 σ * w670450 x| ≤
      C * w732168 σ * √x * (w025156 L + Module.finrank ℚ L * Real.log x)

def w413646 (C : ℝ) : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L],
    (∀ a b : Gal(L/K), a * b = b * a) → ∀ σ : Gal(L/K), 1 < Module.finrank ℚ L →
    ∃ v ∈ w698405 σ, (Ideal.absNorm v.asIdeal).Prime ∧
      ¬ ((Ideal.absNorm v.asIdeal : ℤ) ∣ discr L) ∧
      (Ideal.absNorm v.asIdeal : ℝ) ≤ C * w025156 L ^ 2

end

end v648205
