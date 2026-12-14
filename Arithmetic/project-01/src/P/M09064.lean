import P.M75553

namespace w595962

open w242173.K Matrix

def w183200 (g : ℕ) : ℕ := 4 * 4 ^ g

def w561475 (g : ℕ) : ℕ := (g + 3) * w183200 g + 1

abbrev w315044 (g N M : ℕ) : Type :=
  w529675 (Fin g) M ⊕ w529675 (Fin g) M ⊕ (Option (Fin g) → w529675 (Fin g) N) × w529675 (Fin g) M

variable {g : ℕ}

noncomputable def w618230.w733528 (γ : w618230 (Fin g)) (Ω : Matrix (Fin g) (Fin g) ℂ) (a : V (Fin g)) (j : Option (Fin g)) : ℂ :=
  γ.phase a * w324956 Ω (γ.map a) j

noncomputable def v220501 (N M : ℕ) (a : V (Fin g)) (χ : w529675 (Fin g) 2 → w529675 (Fin g) M)
    (ρ : V (Fin g) → Option (Fin g) → ℂ) : w315044 g N M → ℂ
  | .inl b => ρ (v749107 b) none ^ w561475 g
  | .inr (.inl b) => (∏ c, ρ (v749107 (χ c)) none) ^ 4 * ρ (v749107 b) none ^ ((g + 2) * w183200 g + 1)
  | .inr (.inr (I, b)) =>
    (M ^ g * (of fun i j => ex (sym (v749107 (I i)) a) * ρ (a + v749107 (I i)) j).det) ^ w183200 g * ρ (v749107 b) none

def w134742 {M : ℕ} (χ : w529675 (Fin g) 2 → w529675 (Fin g) M) : Prop :=
  ∀ q : V (Fin g), v154270 4 q 0 → ∃ c, v154270 2 (v749107 (χ c)) q

def w310339 (g M : ℕ) : ℕ := (M ^ (2 * g) * (4 * M)) ^ (2 * M ^ (2 * g))

def w982784 (g : ℕ) : ℕ := w561475 g * ((g + 1).factorial + 10 * (g + 2) ^ 3)

def w345416 (g M R : ℕ) : ℕ := ((g + 1).factorial * (M * (10 * R) ^ (g + 1)) ^ (g + 1)) ^ w561475 g

def w211005 (g M R : ℕ) : ℕ := w310339 g M + w982784 g + 2 ^ w561475 g * w345416 g M R +
  M ^ 2 * (2 * g + 2) * R + M ^ (2 * g * (g + 2)) + (g + 1) ^ 2

end w595962
