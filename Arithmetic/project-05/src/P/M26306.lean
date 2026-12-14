module
public import P.M53531

@[expose] public section

noncomputable section

namespace w439130.w165611

open NumberField Height IsDedekindDomain Real Module MvPolynomial

namespace w247009

variable {F : Type} [Field F] {δ : ℕ} (f : w247009 F δ)

def v010477 (e : Fin 2) (a : ℕ) : F := (f.form e).coeff (Finsupp.single 0 a + Finsupp.single 1 (δ - a))

def w164317 (p : Fin 2 × Fin (δ + 1)) : F := f.v010477 p.1 p.2

def v788940 : Matrix (Fin 2 × Fin δ) (Fin 2 × Fin δ) F := fun r c =>
  if (r.2 : ℕ) ≤ (c.2 : ℕ) + δ * (c.1 : ℕ) ∧ (c.2 : ℕ) + δ * (c.1 : ℕ) ≤ δ + r.2 then
    f.v010477 r.1 (δ + r.2 - ((c.2 : ℕ) + δ * (c.1 : ℕ)))
  else 0

def v438406 : F := f.v788940.det

def w014778 : ℕ → Fin 2 → MvPolynomial (Fin 2) F
  | 0 => X
  | i + 1 => fun e => bind₁ (w014778 i) (f.form e)

def w682723 (j : ℕ) (a : Fin j → Fin δ) : MvPolynomial (Fin 2) F :=
  ∏ i : Fin j, f.w014778 i 0 ^ (a i : ℕ) * f.w014778 i 1 ^ (δ - 1 - a i)

def w966096 (v : AbsoluteValue F ℝ) : Prop :=
  IsNonarchimedean v ∧ v f.v438406 = (⨆ p, v (f.w164317 p)) ^ (2 * δ)

end w247009

def w727030 {F : Type} [Field F] {σ : Type} (P : MvPolynomial σ F) (v : AbsoluteValue F ℝ) : ℝ :=
  ⨆ s : P.support, v (P.coeff s)

end w439130.w165611
