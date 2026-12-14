module
public import P.M12422
public import P.M65650
public import P.M92227

@[expose] public section

noncomputable section

namespace w439130.w611278

open CategoryTheory AlgebraicGeometry NumberField Module MvPolynomial

def w518980 {g M : ℕ} (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ) (c : w935068 g M)
    (z : Fin g → ℂ) : ℂ :=
  w304546 M τ z c / w304546 M τ z (w450659 hM)

namespace w864268

variable {F : Type} [Field F]

def w852396 (A : w864268 F) {σ : F →+* ℂ} {U : A.toOver.left.Opens}
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.v566686 σ)
    (N Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ) : Prop :=
  w420814 t u ∧ N.det ≠ 0 ∧
    ∀ v, u (N.mulVec v) = 0 ↔ ∃ m : Fin A.dim ⊕ Fin A.dim → ℤ,
      v = (Matrix.fromCols Ω 1).mulVec fun j => (m j : ℂ)

def w679184 (A : w864268 F) {σ : F →+* ℂ} {n : ℕ} (u : (Fin n → ℂ) →+ A.v566686 σ)
    (N : Matrix (Fin n) (Fin n) ℂ) (M : ℕ) (z : Fin n → ℂ) : A.v566686 σ :=
  u (N.mulVec ((M : ℂ)⁻¹ • z))

def w754741 (A : w864268 F) {σ : F →+* ℂ} {n : ℕ} (ψ : (Fin n → ℂ) → A.v566686 σ)
    (f : A.v777681) (h : (Fin n → ℂ) → ℂ) (V : Set (Fin n → ℂ)) : Prop :=
  ∃ (U : A.toOver.left.Opens) (_ : Nonempty U) (s : Γ(A.toOver.left, U)),
    (A.toOver.left.germToFunctionField U).hom s = f ∧
    ∀ z ∈ V, ⊤ ≤ (Additive.toMul (ψ z)).left ⁻¹ᵁ U ∧
      h z = w331436 (Additive.toMul (ψ z)).left U s

end w864268

def w914164 : Prop :=
  ∀ (F : Type) [Field F] (A : w864268 F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.v566686 σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ), 0 < M → w864268.w420814 t u →
    N.det ≠ 0 →
    (∀ (f : A.v777681) (V₀ : Set (Fin A.dim → ℂ)), IsOpen V₀ → V₀.Nonempty →
      ∃ (h : (Fin A.dim → ℂ) → ℂ) (V : Set (Fin A.dim → ℂ)), V ⊆ V₀ ∧ IsOpen V ∧ V.Nonempty ∧
        DifferentiableOn ℂ h V ∧ A.w754741 (A.w679184 u N M) f h V) ∧
    (∀ (f f' : A.v777681) (h : (Fin A.dim → ℂ) → ℂ) (V : Set (Fin A.dim → ℂ)), IsOpen V →
      V.Nonempty → A.w754741 (A.w679184 u N M) f h V → A.w754741 (A.w679184 u N M) f' h V →
      f = f') ∧
    ∀ (n : ℕ) (c : Fin n → ℂ) (f : Fin n → A.v777681) (h : Fin n → (Fin A.dim → ℂ) → ℂ)
      (V : Set (Fin A.dim → ℂ)), IsOpen V → V.Nonempty →
      (letI := σ.toAlgebra; LinearIndependent F c) →
      (∀ k, A.w754741 (A.w679184 u N M) (f k) (h k) V) → (∀ z ∈ V, ∑ k, c k * h k z = 0) →
      ∀ k, f k = 0

def w548258 : Prop :=
  ∀ (M : ℕ) (hM : 0 < M), 8 ∣ M →
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : w864268 K)
      (σ : K →+* ℂ) (Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ) (U : A.toOver.left.Opens)
      (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.v566686 σ)
      (N : Matrix (Fin A.dim) (Fin A.dim) ℂ), w137641 Ω → A.w852396 t u N Ω →
    ∀ (L : Type) [Field L] [NumberField L] [Algebra K L] (j : L →ₐ[K] AlgebraicClosure ℚ)
      (i : L →+* ℂ) (y : w935068 A.dim M → L), i.comp (algebraMap K L) = σ →
      w046480 i (w667951 M Ω) y → A.w784846 (4 * M ^ 2) j →
    ∀ c : w935068 A.dim M, ∃ (n : ℕ) (a : Fin n → L) (f : Fin n → A.v777681),
      ∀ V₀ : Set (Fin A.dim → ℂ), IsOpen V₀ → V₀.Nonempty →
      ∃ (h : Fin n → (Fin A.dim → ℂ) → ℂ) (V : Set (Fin A.dim → ℂ)), V ⊆ V₀ ∧ IsOpen V ∧ V.Nonempty ∧
      (∀ k, A.w754741 (A.w679184 u N M) (f k) (h k) V) ∧
      ∀ z ∈ V, w518980 hM Ω c z = ∑ k, i (a k) * h k z

def w799726 : Prop :=
  ∀ (M : ℕ), 0 < M → 8 ∣ M →
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : w864268 K)
      (σ : K →+* ℂ) (Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ)
      (U : A.toOver.left.Opens) (t : Fin A.dim → Γ(A.toOver.left, U))
      (u : (Fin A.dim → ℂ) →+ A.v566686 σ) (N : Matrix (Fin A.dim) (Fin A.dim) ℂ), w137641 Ω →
      A.w852396 t u N Ω →
    ∀ (f : A.v777681) (V₀ : Set (Fin A.dim → ℂ)), IsOpen V₀ → V₀.Nonempty →
      ∃ (P Q : MvPolynomial (w935068 A.dim M) ℂ) (e : ℕ) (h : (Fin A.dim → ℂ) → ℂ)
        (V : Set (Fin A.dim → ℂ)), P.IsHomogeneous e ∧ Q.IsHomogeneous e ∧ V ⊆ V₀ ∧
      IsOpen V ∧ V.Nonempty ∧ A.w754741 (A.w679184 u N M) f h V ∧
      ∀ z ∈ V, eval (fun c => w304546 M Ω z c) Q ≠ 0 ∧
        h z = eval (fun c => w304546 M Ω z c) P / eval (fun c => w304546 M Ω z c) Q

def w207085 : Prop :=
  w581263 → w101391 → w122312 → w914164 →
    w548258 → w799726 → w161109 →
    w982792

def w287970 : Prop :=
  ∀ (M : ℕ), 0 < M → 8 ∣ M →
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : w864268 K)
      (σ : K →+* ℂ) (Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ) (U : A.toOver.left.Opens)
      (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.v566686 σ)
      (N : Matrix (Fin A.dim) (Fin A.dim) ℂ), w137641 Ω → A.w852396 t u N Ω →
    ∀ (L : Type) [Field L] [NumberField L] [Algebra K L] (j : L →ₐ[K] AlgebraicClosure ℚ)
      (i : L →+* ℂ) (y : w935068 A.dim M → L), i.comp (algebraMap K L) = σ →
      w046480 i (w667951 M Ω) y → A.w784846 (4 * M ^ 2) j →
      w211016 L i Ω M

def w435550 : Prop :=
  w581263 → w539907 → w914164 → w548258 →
    w161109 → w287970

end w439130.w611278
