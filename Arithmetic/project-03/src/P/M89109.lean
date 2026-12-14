module
public import P.M51821
public import P.M56484

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open MvPolynomial

abbrev w295913 (N q d : ℕ) : Type :=
  (Fin (N - 1) × Fin N) ⊕ Fin d ⊕ (Fin d × Fin N × Fin (N - 1)) ⊕ Fin d ⊕ (Fin q × Fin N) ⊕
    (Fin q × Fin N × Fin (N - 1)) ⊕ Fin q ⊕ Fin 8

namespace w295913
variable {N q d : ℕ}
abbrev y (b : Fin (N - 1)) (i : Fin N) : w295913 N q d := .inl (b, i)
abbrev f670928 (ρ : Fin d) : w295913 N q d := .inr (.inl ρ)
abbrev n (ρ : Fin d) (i : Fin N) (b : Fin (N - 1)) : w295913 N q d := .inr (.inr (.inl (ρ, i, b)))
abbrev n' (ρ : Fin d) : w295913 N q d := .inr (.inr (.inr (.inl ρ)))
abbrev u (f : Fin q) (i : Fin N) : w295913 N q d := .inr (.inr (.inr (.inr (.inl (f, i)))))
abbrev y' (f : Fin q) (i : Fin N) (b : Fin (N - 1)) : w295913 N q d := .inr (.inr (.inr (.inr (.inr (.inl (f, i, b))))))
abbrev A (f : Fin q) : w295913 N q d := .inr (.inr (.inr (.inr (.inr (.inr (.inl f))))))
abbrev v122109 (k : Fin 8) : w295913 N q d := .inr (.inr (.inr (.inr (.inr (.inr (.inr k))))))
abbrev w456816 : w295913 N q d := v122109 0
abbrev v034202 : w295913 N q d := v122109 1
abbrev v054334 : w295913 N q d := v122109 2
abbrev a : w295913 N q d := v122109 3
abbrev v337716 : w295913 N q d := v122109 4
abbrev g : w295913 N q d := v122109 5
abbrev v356608 : w295913 N q d := v122109 6
abbrev v356603 : w295913 N q d := v122109 7
end w295913

abbrev w291855 (N q d : ℕ) : Type :=
  (Fin d × Fin N × Fin (N - 1)) ⊕ Fin d ⊕ Fin 2 ⊕ (Fin q × Fin N × Fin (N - 1)) ⊕ Fin 4

def w539149 {N : ℕ} (j : Fin N) (i : Fin (N - 1)) : Fin N :=
  ⟨if i.1 < j.1 then i.1 else i.1 + 1, by have := i.2; have := j.2; split_ifs <;> omega⟩

section
variable (R : Type) [CommRing R] {N q d : ℕ}

def w327987 (B : Fin q → Matrix (Fin N) (Fin N) R) (f : Fin q) (i : Fin N) (b : Fin (N - 1)) :
    MvPolynomial (w295913 N q d) R :=
  ∑ j : Fin N, C (B f i j) * X (w295913.y b j)

def w947365 (j : Fin N) : MvPolynomial (w295913 N q d) R :=
  (-1) ^ (j : ℕ) * Matrix.det (Matrix.of fun b i : Fin (N - 1) => (X (w295913.y b (w539149 j i)) : MvPolynomial (w295913 N q d) R))

def w745381 (f : Fin q) : MvPolynomial (w295913 N q d) R :=
  ∏ f' ∈ Finset.univ.erase f, ∏ i : Fin N, X (w295913.u f' i)

def w071081 (B : Fin q → Matrix (Fin N) (Fin N) R) (w546357 : Fin d → Fin q) (M M₀ : ℤ) (w403562 : ℕ) (j₁ j₂ : Fin N)
    (e G r : ℕ) : w291855 N q d → MvPolynomial (w295913 N q d) R
  | .inl (ρ, i, b) => X (w295913.n ρ i b) - X (w295913.f670928 ρ) * w327987 R B (w546357 ρ) i b
  | .inr (.inl ρ) => X (w295913.n' ρ) - X (w295913.f670928 ρ) * X w295913.w456816
  | .inr (.inr (.inl k)) =>
    ![X w295913.v034202 - (∑ ρ : Fin d, X (w295913.f670928 ρ)) ^ e * X w295913.w456816,
      X w295913.v054334 - X w295913.v034202 * ∏ f : Fin q, ∏ i : Fin N, X (w295913.u f i) ^ G] k
  | .inr (.inr (.inr (.inl (f, i, b)))) => C (M : R) ^ r * w327987 R B f i b - X (w295913.u f i) ^ r * X (w295913.y' f i b)
  | .inr (.inr (.inr (.inr k))) =>
    ![(∑ f : Fin q, X (w295913.A f) * w745381 R f) - C (M : R),
      C (M₀ : R) * w947365 R j₁ - X w295913.g * X w295913.a,
      C (M₀ : R) * (w947365 R j₂ + C (w403562 : R) * w947365 R j₁) - X w295913.g * X w295913.v337716,
      X w295913.v356608 * X w295913.a + X w295913.v356603 * X w295913.v337716 - C (M₀ : R)] k
end

def w359502 {N q d : ℕ} : ℕ → w295913 N q d
  | 0 => w295913.v054334
  | _ + 1 => w295913.v337716

end w439130.v447140.v804606
