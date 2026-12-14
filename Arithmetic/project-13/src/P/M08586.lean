import P.M57941

noncomputable section
namespace w439130.w906888
open NumberField IsDedekindDomain Module

def w249830 : Prop := ∀ (F : Type) [Field F] [NumberField F], 0 ≤ w836812 F ∧
  (∀ B B' : ℕ, B ≤ B' → v088870 B F ≤ v088870 B' F) ∧ (∀ B : ℕ, (B : ℝ) ≤ v088870 B F) ∧
  (∀ B c : ℕ, c ≤ B → B * ((1 + Real.log (finrank ℚ F)) ^ c + w836812 F) ≤ v088870 B F) ∧
  ∀ B c : ℕ, c * v088870 B F ≤ v088870 (c * B) F

end w439130.w906888
