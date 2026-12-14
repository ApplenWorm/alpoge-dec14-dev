import Mathlib
import P.M28223
import P.M62824

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.Core

open NumberField IsDedekindDomain MvPolynomial

noncomputable section

variable {F : Type*} [Field F] [NumberField F]

abbrev w034681 (w : HeightOneSpectrum (𝓞 F)) (x : F) : ℝ := NumberField.HeightOneSpectrum.adicAbv F w x

def w291968 (y q : Fin 5 → F) : Fin 11 → F :=
  ![1, y 0, y 1, y 2, y 3, y 4, q 0, q 1, q 2, q 3, q 4]

def v621234 (w : HeightOneSpectrum (𝓞 F)) (y q : Fin 5 → F) (T : ℕ) : Prop :=
  (∀ i, w.valuation F (y i) ≤ 1) ∧ (∀ i, w.valuation F (q i) ≤ 1) ∧
    w034681 w (q 0 - y 0) < 1 ∧
    ∀ i ∈ ({2, 3, 4} : Finset (Fin 5)),
      w034681 w ((T.factorial : F) * (q i - ∑ j ∈ Finset.range T,
          aeval y ((D ℤ)^[j] (X i)) * (q 0 - y 0) ^ j / (j.factorial : F))) ≤
        w034681 w (q 0 - y 0) ^ T

def w426908 (y : Fin 5 → F) (M : ℕ) : Prop :=
  ∀ i ∈ ({2, 3, 4} : Finset (Fin 5)), ∃ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 ∧ G.totalDegree ≤ M ∧
    ∀ j : ℕ, aeval y ((D ℚ)^[j] (aeval (![X 0, X i] : Fin 2 → w550267 ℚ) G)) = 0

def w229605 (K : ℕ) : ℕ := K ^ (50000 ^ 11)

def Core : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F), w767388 y → w767388 q → q 0 - y 0 ≠ 0 →
    ∀ K : ℕ, 1024 ≤ K →
      v818239 (y 0) ≤ (w229605 K : ℝ) ∨ w426908 y (w229605 K) ∨
        ∀ S : Finset (HeightOneSpectrum (𝓞 F)), (∀ w ∈ S, ∀ T ≤ w229605 K, v621234 w y q T) →
          ∑ w ∈ S, Real.log (w034681 w (q 0 - y 0))⁻¹ / (Module.finrank ℚ F : ℝ) ≤
            Height.logHeight (w291968 y q) / (Module.finrank ℚ F : ℝ) / (K : ℝ) + (w229605 K : ℝ)

end

end w733392.Core
