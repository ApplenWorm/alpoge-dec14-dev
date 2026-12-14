import P.M61201

set_option autoImplicit false
noncomputable section
namespace w581521.w926680
open MvPolynomial
open W hiding w043453 w747304 w751762 w895720
open w810138.F (w340002)

section
variable {e : ℕ} (t : Fin e → ℂ)
def w043453 (O : ValuationSubring ℂ) : Prop := ∀ p : MvPolynomial (Fin e) ℂ, (∀ μ, p.coeff μ ∈ w340002) → ∀ ρ : ℂ,
  (ρ * eval t p ∈ O ↔ ∀ μ, ρ * p.coeff μ ∈ O)
def w747304 (δ : Fin e → Derivation ℚ ℂ ℂ) (ν : ℕ) (E : Subfield ℂ) : Prop :=
  ∀ O, w043453 t O → ∀ f ∈ E, ∀ j, ν * (δ j f / f) ∈ O
end
def w895720 : Prop := ∀ e, ∃ c : ℝ, ∀ (t : Fin e → ℂ) (k : ℕ) (B : ℝ) (a : ℂ), AlgebraicIndependent ℚ t →
  Int (Set.univ : Set Unit) w340002 k (fun _ => a) (fun _ => (Fin.cons 1 t : Fin (e + 1) → ℂ)) → (∀ O, w043453 t O → a ∈ O) →
  w953472 t 2 (Real.exp B) a → v441415 (Set.univ : Set Unit) (B + c * k) k (fun _ => a) fun _ => (Fin.cons 1 t : Fin (e + 1) → ℂ)
def w751762 : Prop := ∀ e (t : Fin e → ℂ) δ, Dual t δ → w747304 t δ 1 (v457408 t) ∧ ∀ (E : IntermediateField (v457408 t) ℂ) (ν μ : ℕ)
  (E' : IntermediateField E ℂ), FiniteDimensional (v457408 t) E → FiniteDimensional E E' → w747304 t δ ν E.toSubfield →
    (IsGalois E E' ∧ Module.finrank E E' ∣ μ ∨ (Module.finrank E E').factorial ∣ μ) → w747304 t δ (ν * μ) E'.toSubfield

end w581521.w926680
