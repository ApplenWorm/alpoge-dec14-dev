import P.M45749

noncomputable section
namespace w403962.w560503.w338905
open w439130 w439130.v447140 w439130.v447140.v804606
open MvPolynomial

variable (R : Type) [CommRing R] {N q d : ℕ}

def w316148 (G : ℕ) (f : Fin q) : MvPolynomial (w295913 N q d) R := ∏ i : Fin N, X (w295913.u f i) ^ G

def w275360 (G : ℕ) (f : Fin q) : MvPolynomial (w295913 N q d) R := ∏ f' ∈ Finset.univ.erase f, w316148 R G f'

def w826097 (B : Fin q → Matrix (Fin N) (Fin N) R) (w546357 : Fin d → Fin q) (M M₀ : ℤ) (w403562 : ℕ)
    (j₁ j₂ : Fin N)
    (e G w413139 r : ℕ) : w291855 N q d → MvPolynomial (w295913 N q d) R
  | .inl (ρ, i, b) => X (w295913.n ρ i b) - X (w295913.f670928 ρ) * w327987 R B (w546357 ρ) i b
  | .inr (.inl ρ) => X (w295913.n' ρ) - X (w295913.f670928 ρ) * X w295913.w456816
  | .inr (.inr (.inl k)) =>
    ![X w295913.v034202 - (∑ ρ : Fin d, X (w295913.f670928 ρ)) ^ e * X w295913.w456816,
      X w295913.v054334 - X w295913.v034202 * ∏ f : Fin q, w316148 R G f] k
  | .inr (.inr (.inr (.inl (f, i, b)))) => C (M : R) ^ r * w327987 R B f i b - X (w295913.u f i) ^ r * X
      (w295913.y' f i b)
  | .inr (.inr (.inr (.inr k))) =>
    ![(∑ f : Fin q, X (w295913.A f) * w275360 R G f) - C (M : R) ^ w413139,
      C (M₀ : R) * w947365 R j₁ - X w295913.g * X w295913.a,
      C (M₀ : R) * (w947365 R j₂ + C (w403562 : R) * w947365 R j₁) - X w295913.g * X w295913.v337716,
      X w295913.v356608 * X w295913.a + X w295913.v356603 * X w295913.v337716 - C (M₀ : R)] k

end w403962.w560503.w338905
