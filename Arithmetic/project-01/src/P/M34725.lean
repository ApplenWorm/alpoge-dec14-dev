import P.M21270

set_option autoImplicit false
noncomputable section
namespace w872523
open w630365 CategoryTheory AlgebraicGeometry MonObj Module Matrix Multiplicative
open scoped MatrixGroups
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {K : w186652} (X : ℕ) (A B : w864268 K)

def v995985 : Prop := ∃ l : List (w864268 K), l.length ≤ X ∧ ∀ B : w864268 K, B.v931964 = A.v931964 →
  (∃ f : A.toGrp ⟶ B.toGrp, (kernel (algebraMap K v864631) f).Finite) → ∃ C ∈ l, Nonempty (B.toGrp ≅ C.toGrp)

def v794786 : Prop := ∃ N, 0 < N ∧ N ≤ X ∧ ∀ f : A.toGrp ⟶ B.toGrp, kernel (algebraMap K v864631) f ⊆ {1} →
  ∃ f' : B.toGrp ⟶ A.toGrp, (f ≫ f').hom.hom = 𝟙 A.X ^ N

def v154270 : Prop := ∀ n, X < n → ∀ φ : w207321 A → w207321 B, w254602 n φ →
  (∀ s P, P ^ n = 1 → φ (v089970 s P) = v089970 s (φ P)) → (∀ P, P ^ n = 1 → φ P = 1 → P = 1) →
    ∃ f : A.toGrp ⟶ B.toGrp, (kernel (algebraMap K v864631) f).Finite

section
variable {A} {σ : K →+* ℂ} (u : (Fin A.v931964 → ℂ) →+ Additive (A.v294081 σ))
def w420814 : Prop := ∃ (U : _) (t : Fin A.v931964 → Γ(A.X.left, U)), Function.Surjective u ∧
  (∀ V s, IsOpen {z | ⊤ ≤ (u z).toMul.left ⁻¹ᵁ V} ∧
    DifferentiableOn ℂ (fun z => v080867 (u z).toMul.left V s) {z | ⊤ ≤ (u z).toMul.left ⁻¹ᵁ V}) ∧
  ⊤ ≤ (u 0).toMul.left ⁻¹ᵁ U ∧ HasFDerivAt (fun z i => v080867 (u z).toMul.left U (t i)) (ContinuousLinearMap.id ℂ _) 0

theorem w156126 (Λ) : A.w248542 σ Λ ↔
    ∃ u : _ →+ Additive (A.v294081 σ), u.ker = Λ ∧ w420814 u :=
  ⟨fun ⟨u, U, t, a, b⟩ => ⟨u, a, U, t, b⟩, fun ⟨u, a, U, t, b⟩ => ⟨u, U, t, a, b⟩⟩

def w674139 {I : Type} [Fintype I] (P : Matrix (Fin A.v931964) I ℂ) (E : Matrix I I ℤ) : Prop :=
  ∀ τ : ℂ ≃+* ℂ, (∀ x, τ (σ x) = σ x) → ∀ n : ℕ, n ≠ 0 → ∀ m q : Fin 2 → I → ℤ,
    (∀ k, (u (P *ᵥ fun i => q k i / n)).toMul.left = w756521 (τ : ℂ →+* ℂ) ≫ (u (P *ᵥ fun i => m k i / n)).toMul.left) →
      τ (Complex.exp (2 * Real.pi * Complex.I * ((m 0 ⬝ᵥ E *ᵥ m 1 : ℤ) / n))) =
        Complex.exp (2 * Real.pi * Complex.I * ((q 0 ⬝ᵥ E *ᵥ q 1 : ℤ) / n))
end

def w385435 : Prop := ∀ σ (u : _ →+ Additive (A.v294081 σ)), w420814 u →
  ∃ (P : _) (j : w599178 A.v931964 ℝ) (E : _), v359387 u.ker P j ∧ v209832 j E ∧ E.det ≤ X ∧ w674139 u P E

def w803312 : Prop := ∀ g d (K : w186652) [NumberField K] (A B : w864268 K), finrank ℚ K ≤ d → A.v931964 ≤ g →
  B.v931964 ≤ g → v995985 (bound g d) A ∧ v794786 (bound g d) A B ∧ v154270 (bound g d) A B ∧
    w385435 (bound g d) A

def w104550 : Prop := ∀ g d, ∃ S : Finset (w599178 g ℝ), S.card ≤ bound g d ∧
  ∀ (K : w186652) [NumberField K] (A : w864268 K), finrank ℚ K ≤ d → A.v931964 = g → ∀ σ Λ P (j : w599178 g ℝ),
    A.w248542 σ Λ → v359387 Λ P j → IsLieAbelian (w431114 j) → ∃ P', ∃ j' ∈ S, v359387 Λ P' j'

variable {A} in
def w779566 {n : ℕ} (e : Multiplicative (Fin 2 → ZMod n) →* w207321 A) (s : v864631 ≃ₐ[K] v864631)
    (a : Matrix (Fin 2) (Fin 2) (ZMod n)) : Prop := ∀ v, v089970 s (e (ofAdd v)) = e (ofAdd (a *ᵥ v))

def w309814 : Prop := ∃ M, 0 < M ∧ M ≤ X ∧ ∀ n ≠ 0, ∀ e : Multiplicative (Fin 2 → ZMod n) →* w207321 A, Function.Injective e →
  (∀ a : SL(2, ZMod n), (∃ Y : Matrix (Fin 2) (Fin 2) (ZMod n), a.1 = 1 + M • Y) → ∃ s ∈ commutator _, w779566 e s a.1) ∧
    Nat.card (GL (Fin 2) (ZMod n)) ≤ X * Nat.card {a : GL (Fin 2) (ZMod n) | ∃ s, w779566 e s a.1}

def w270966 : Prop := ∀ d (K : w186652) [NumberField K] (A : w864268 K), finrank ℚ K ≤ d → A.v931964 = 1 →
  w945875 (w199037 A) ℤ → w309814 (bound 1 d) A

end w872523
