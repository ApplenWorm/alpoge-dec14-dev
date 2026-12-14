import P.M83141
import P.M12102
import P.M34914

namespace w595962

open w242173.K Matrix w439130.w611278 MvPolynomial

def w031002 (g M : ℕ) : Prop := ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
  ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : w935068 g M → L),
    w046480 i (w667951 M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      Ideal.map (map i) (w798904 L i τ M) = w798904 ℂ (RingHom.id ℂ) τ M ∧
      ∀ s : L →+* ℂ, ∃ (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : w935068 g M ≃ w935068 g M)
        (ε : w935068 g M → ℂ) (κ : ℂ), w137641 τ' ∧ (∀ c, ‖ε c‖ = 1) ∧
          w798904 L i τ M = w669031 L s τ' M σ ε ∧
          (fun c => ε c * w667951 M τ' (σ c)) = κ • (s ∘ y)

def w001898 (g : ℕ) : ℕ := w493923 g * w586307 g

def w136858 : Prop := ∀ g M : ℕ, ∀ hM : 0 < M, w001898 g ∣ M → w031002 g M ∧ w073470 g M hM

variable {g : ℕ}

noncomputable def w264123 (M : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    ℂ := ex (w040329 (v422919 M l).1 ⬝ᵥ w040329 (v422919 M l).2) * w393588 true Ω z (v422919 M l) (.inl (.inl true))

noncomputable def w600508 (M n : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (c : w935068 g M) : ℂ :=
  w264123 M Ω z (fun j => (c.1 j : ℕ), fun j => (n * c.2 j : ℕ))

end w595962
