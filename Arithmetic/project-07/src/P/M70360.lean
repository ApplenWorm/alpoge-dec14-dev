module
public import P.M53531
public import P.M08075

@[expose] public section

noncomputable section

namespace w439130.w165611

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def w566672 : Prop :=
  ∀ (F : Type) [Field F] (n : ℕ) (D : MvPolynomial (Fin 2) F), D.IsHomogeneous n → ∀ x : Fin (n + 1) → Fin 2 → F,
    w693082 x → (∀ k, eval (x k) D = 0) → D = 0

def w687077 : Prop := ∀ (F : Type) [Field F] (δ : ℕ) (f : w247009 F δ), IsRelPrime (f.form 0) (f.form 1)

def w522304 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : w247009 F δ) (P₀ P₁ : MvPolynomial (Fin 2) F), P₀.IsHomogeneous δ →
    P₁.IsHomogeneous δ → P₀ * f.form 1 = P₁ * f.form 0 → ∃ a : F, P₀ = C a * f.form 0 ∧ P₁ = C a * f.form 1

def w931157 : Prop := w687077 → w522304

def w830667 : Prop :=
  ∀ (F : Type) [Field F] (E : Subfield F) (m n : ℕ) (A : Matrix (Fin m) (Fin n) E) (v : Fin n → F), v ≠ 0 →
    (A.map (E.subtype : E →+* F)).mulVec v = 0 → (∀ w, (A.map (E.subtype : E →+* F)).mulVec w = 0 → ∃ a : F, w = a • v) →
      ∃ c : F, c ≠ 0 ∧ ∀ i, c * v i ∈ E

def w161289 : Prop :=
  ∀ (F : Type) [Field F] (E : Subfield F) (δ : ℕ) (f : w247009 F δ), (∀ t : F, f.w504043 ![t, 1] → t ∈ E) →
    ¬ f.w153270 (2 * δ + 2) → ∃ c : F, c ≠ 0 ∧ ∀ e m, c * (f.form e).coeff m ∈ E

def w035064 : Prop :=
  w562592 → w676904 → w566672 → w522304 → w830667 → w161289

end w439130.w165611
