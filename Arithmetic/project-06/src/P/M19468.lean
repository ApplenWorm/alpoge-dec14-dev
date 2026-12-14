module
public import P.M70882
public import P.M25666

@[expose] public section

namespace w387988

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

noncomputable def w390277 (f : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : ℂ :=
  ((p : ℂ) ^ 2)⁻¹ * ∑ Y, ZMod.stdAddChar (w624301 X Y) * f Y

def w016627 (F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ) (A : ℕ)
    (c : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) : Prop :=
  ∀ X, w935909 p A (F X) (fun k => c ((k : ℤ) - A) X) ∧
    (∀ m : ℤ, m < -(A : ℤ) → c m X = 0) ∧ ∀ m : ℤ, (m : ZMod p) ≠ -X.det → c m X = 0

def w831107 (F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ) : Prop :=
  (∃ A c, w016627 F A c) ∧
    ∀ X τ, F X (ModularGroup.S • τ) = w390277 (fun Y => F Y τ) X

def w935269 (F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ) : Prop :=
  w831107 F ∧ ∃ (A d : ℕ) (c : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ), 0 < d ∧
    w016627 F A c ∧ ∀ m X, ∃ z : ℤ, c m X = z / d

def w288755 (F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ)
    (P : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) : Prop :=
  ∃ A c, w016627 F A c ∧ ∀ (m : ℕ) X, c (-(m : ℤ)) X = (P (m, X) : ℂ)

variable (p) in
noncomputable def w431246 : Submodule ℚ (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) :=
  Submodule.span ℚ {P | ∃ F, w935269 F ∧ w288755 F P}

variable (p) in
noncomputable def w367238 : Submodule ℚ (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) :=
  Submodule.span ℚ
    ({P | ∃ (m : ℕ) (X : Matrix (Fin 2) (Fin 2) (ZMod p)), (m : ZMod p) ≠ X.det ∧ P = Finsupp.single (m, X) 1} ∪
      {P | ∃ (m : ℕ) (X : Matrix (Fin 2) (Fin 2) (ZMod p)), P = Finsupp.single (m, X) 1 - Finsupp.single (m, -X) 1})

variable (p) in
abbrev w613433 : Type :=
  (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) ⧸ (w431246 p ⊔ w367238 p)

def w427299 (G : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ)
    (g : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) : Prop :=
  (∀ X, w935909 p 0 (G X) (fun m => g m X)) ∧
    (∀ (m : ℕ) X, (m : ZMod p) ≠ X.det → g m X = 0) ∧
    ∀ X τ, G X (ModularGroup.S • τ) =
      (τ : ℂ) ^ 2 * (((p : ℂ) ^ 2)⁻¹ * ∑ Y, ZMod.stdAddChar (-w624301 X Y) * G Y τ)

def w707149 (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (w090870 w320258 : ℕ → ℝ) : Prop :=
  ∀ G g, w427299 G g → HasSum (fun w125775 : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) =>
    (w797635 w090870 w320258 ψ w125775.2 w125775.1 : ℂ) * g w125775.1 w125775.2) 0

noncomputable def w006719 (lam : (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) →ₗ[ℚ] ℚ) (m : ℕ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : ℂ :=
  (lam (Finsupp.single (m, X) 1) : ℂ)

def w009098 (A : ℕ) (c : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (g : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (n : ℤ) : ℂ :=
  ∑ X, ∑ m ∈ Finset.range ((n * p + A).toNat + 1), c (n * p - m) X * g m X

noncomputable def w246524 (φ : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (Y : Matrix (Fin 2) (Fin 2) (ZMod p)) : ℂ :=
  (p : ℂ)⁻¹ * ∑ v : Fin 2 → ZMod p,
    φ !![Y 0 0, v 0; Y 1 0, v 1] * ZMod.stdAddChar (v 0 * Y 1 1 - v 1 * Y 0 1)

noncomputable def w597505
    (f : MvPolynomial (Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) ℚ)
    (Y₀ : Matrix (Fin 2) (Fin 2) (ZMod p)) (k : ZMod p) (Y : Matrix (Fin 2) (Fin 2) (ZMod p))
    (τ : ℍ) : ℂ :=
  ∑ h : GL (Fin 2) (ZMod p), if Y = Y₀ * (h : Matrix (Fin 2) (Fin 2) (ZMod p)) then
    ZMod.stdAddChar (k * (h : Matrix (Fin 2) (Fin 2) (ZMod p)).det) *
      MvPolynomial.aeval (fun w136914 : Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0} =>
        w709496 w136914.1 p ((h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate.mulVec w136914.2.1) τ) f
  else 0

noncomputable def w154874
    (f : MvPolynomial (Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) ℚ)
    (Y₀ : Matrix (Fin 2) (Fin 2) (ZMod p)) (k : ZMod p) (X : Matrix (Fin 2) (Fin 2) (ZMod p))
    (τ : ℍ) : ℂ :=
  w246524 (fun Y => w597505 f Y₀ k Y τ) X

noncomputable def w404567 (P : Polynomial ℂ) (τ : ℍ) : ℂ :=
  (2 * π * Complex.I)⁻¹ * deriv (fun z : ℂ => P.eval (w949631 (ofComplex z))) (τ : ℂ)

end w387988
