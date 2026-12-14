import P.M16618

noncomputable section
namespace w230523
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {ι : Type} [Fintype ι] [DecidableEq ι]
def w962158 (U : Set (Matrix ι ι ℚ)) (N : ℕ) : Prop :=
  0 < N ∧ ∀ A : Matrix ι ι ℤ, ∃ B : Matrix ι ι ℤ, w277309 B ∈ U ∧ ∀ Y ∈ U, (((N : ℚ) • w277309 A - w277309 B) * Y).trace = 0
def w344292 (U : Set (Matrix ι ι ℚ)) : Prop := ∀ x ∈ U, (∀ y ∈ U, (x * y).trace = 0) → x = 0
def w065835 (U : Set (Matrix ι ι ℚ)) : Set (Matrix ι ι ℚ) := {x | ∀ y ∈ U, (x * y).trace = 0}
def w568142 (U U' : Set (Matrix ι ι ℚ)) : Set (Matrix ι ι ℚ) := {x | ∀ y ∈ U, x * y - y * x ∈ U'}
def w707904 (J : Matrix ι ι ℝ) : Set (Matrix ι ι ℚ) := {x | J * w343542 x = w343542 x * J}
def Std (E : Matrix ι ι ℤ) : Prop := E * E = -1 ∧ ∀ i j, |E i j| ≤ 1
def w236842 {R : Type} [Zero R] (A : Matrix ι ι R) : Matrix (ι × ι) (ι × ι) R := blockDiagonal fun _ => A
def w427383 {R : Type} (x : Matrix ι ι R) : ι × ι → R := fun p => x p.1 p.2
def w857491 (θ : (ι → ℝ) → ℂ) (x : ι × ι → ℝ) : ℂ := ∏ j, θ fun i => x (i, j)
structure w579524 (J : Matrix ι ι ℝ) (C : Subalgebra ℚ (Matrix ι ι ℚ)) : Prop where
  mt : ∀ x, w440270 J x → x ∈ C
  w481399 : w707904 J = w568142 C {0}
  nd : w344292 (C : Set (Matrix ι ι ℚ))
  least : ∃ W, IsLeast (w470615 (w236842 J) (w011396 (w427383 (2 • (1 : Matrix ι ι ℤ))))) W ∧
    ∀ x, w427383 x ∈ W ↔ x ∈ w000152 (C : Set (Matrix ι ι ℚ))

def w109557 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (θ : (ι → ℝ) → ℂ)
  (s : ℂ), s ≠ 0 → (w385834 E J θ → w385834 E J (s • θ)) ∧ (∀ g, w971331 g E θ → w971331 g E (s • θ)) ∧
  ∀ k Q, v419327 E θ k Q → v419327 E (s • θ) k Q

def w033410 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (θ : (ι → ℝ) → ℂ)
  (g : ℕ) (k : IntermediateField ℚ ℂ) (η : ℝ), w385834 E J θ → w971331 g E θ → I ∈ k → 0 ≤ η →
  (∀ c, θ (w755921 c) ∈ k ∧ IsIntegral ℤ (θ (w755921 c)) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ (θ (w755921 c))‖ ≤ Real.exp η) →
  v441415 k ((2 : ℂ) ^ g • θ) (η + g + Fintype.card ι)

def w799655 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (θ : (ι → ℝ) → ℂ),
  (∀ x y : Matrix ι ι ℝ, v407895 (w236842 E) (w427383 x) (w427383 y) = (xᵀ * w343542 (w277309 E) * y).trace ∧ w236842 x *ᵥ w427383 y = w427383 (x * y)) ∧
  (w704041 E J → w704041 (w236842 E) (w236842 J)) ∧ (Std E → Std (w236842 E)) ∧ (w385834 E J θ → w385834 (w236842 E) (w236842 J) (w857491 θ)) ∧
  (∀ k η, v441415 k θ η → v441415 k (w857491 θ) (Fintype.card ι * η)) ∧
  ∀ N (σ : ℂ ≃+* ℂ) u, v874542 E θ N σ u → v874542 (w236842 E) (w857491 θ) N σ (w236842 u)

def w588463 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (U : Submodule ℚ (Matrix ι ι ℚ)),
  w065835 (w065835 (U : Set (Matrix ι ι ℚ))) = U ∧ (∀ x, w343542 x ∈ w000152 (U : Set (Matrix ι ι ℚ)) ↔ x ∈ U) ∧
  ∀ Y, Y ∈ w000152 (U : Set (Matrix ι ι ℚ)) ↔ ∀ B ∈ w065835 (U : Set (Matrix ι ι ℚ)), (w343542 B * Y).trace = 0

def w970999 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ (U : Submodule ℚ (Matrix ι ι ℚ)) (X : ℝ),
  0 ≤ X → v721114 (U : Set (Matrix ι ι ℚ)) X → v721114 (w065835 (U : Set (Matrix ι ι ℚ))) ((X + 2) ^ c) ∧
    (w344292 (U : Set (Matrix ι ι ℚ)) → ∃ N : ℕ, w962158 (U : Set (Matrix ι ι ℚ)) N ∧ (N : ℝ) ≤ (X + 2) ^ c)

def w749787 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ X : ℝ, 0 ≤ X →
  (∀ (U : Set (Matrix ι ι ℚ)) Y, X ≤ Y → v721114 U X → v721114 U Y) ∧
  (∀ E : Matrix ι ι ℤ, Std E → v721114 {x | w522554 E x} ((X + 2) ^ c)) ∧
  ∀ U U' : Submodule ℚ (Matrix ι ι ℚ), v721114 (U : Set (Matrix ι ι ℚ)) X → v721114 (U' : Set (Matrix ι ι ℚ)) X →
    v721114 ((U ⊔ U' : Submodule ℚ _) : Set (Matrix ι ι ℚ)) X ∧
    v721114 ((U : Set (Matrix ι ι ℚ)) ∩ U') ((X + 2) ^ c) ∧ v721114 (w568142 (U : Set (Matrix ι ι ℚ)) U') ((X + 2) ^ c)

def v436134 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι],
  (∀ T : Finset (Matrix ι ι ℤ), ∃ e : ℕ, 0 < e ∧ ∀ (N : ℤ) (A : Matrix ι ι ℤ), (∀ B ∈ T, e * N ∣ (B * A).trace) →
    ∃ A₀, (∀ B ∈ T, (B * A₀).trace = 0) ∧ w217070 N A A₀) ∧
  ∀ (U : Submodule ℚ (Matrix ι ι ℚ)) (A : Matrix ι ι ℤ),
    (∀ N : ℕ, 0 < N → ∃ B, w277309 B ∈ U ∧ w217070 N A B) → w277309 A ∈ U

def w428923 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ (𝔫 : LieSubalgebra ℚ (Matrix ι ι ℚ))
  (q δ : ℕ) (𝒰 : Set (Matrix ι ι ℤ)), v940485 (𝔫 : Set (Matrix ι ι ℚ)) → 0 < q → 0 < δ →
  (∀ u ∈ 𝒰, IsCoprime u.det q ∧ w264209 (𝔫 : Set (Matrix ι ι ℚ)) q u) →
  (∀ q' : ℕ, q' ∣ q → ∀ x, w277309 x ∈ 𝔫 → (∀ u ∈ 𝒰, (q' : ℤ) ∣ (u * x).trace) → ∀ i j, (q' : ℤ) ∣ δ * x i j) →
  ∀ x, w277309 x ∈ 𝔫 → (∀ y, w277309 y ∈ 𝔫 → (q : ℤ) ∣ (x * y).trace) →
    ∀ i j, (q : ℤ) ∣ ((c.factorial * δ) ^ c : ℕ) * x i j

def w926895 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ)
  (W : Submodule ℝ (ι → ℝ)) (X : ℝ), w704041 E J → Std E → (∀ i j, |J i j| ≤ X) → IsRat W → (∀ x ∈ W, J *ᵥ x ∈ W) →
  ∃ P : Matrix ι ι ℚ, (∀ x, w343542 P *ᵥ x ∈ W) ∧ (∀ x ∈ W, w343542 P *ᵥ x = x) ∧
    (∀ x y, v407895 E (w343542 P *ᵥ x) y = v407895 E x (w343542 P *ᵥ y)) ∧ P ∈ w707904 J ∧ ∀ i j, |(P i j : ℝ)| ≤ (X + 2) ^ c

def v297605 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ), w704041 E J → ∃ C, w579524 J C

def w209888 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ)
  (θ : (ι → ℝ) → ℂ) (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (η X : ℝ) (C : Subalgebra ℚ (Matrix ι ι ℚ))
  (𝒪 : AddSubgroup (Matrix ι ι ℤ)) (N' : ℕ), w385834 E J θ → v441415 k θ η → Std E → 0 ≤ X → (∀ i j, |J i j| ≤ X) →
  w579524 J C → 0 < N' → (∀ z : Matrix ι ι ℤ, N' • z ∈ 𝒪) → 1 ∈ 𝒪 → v419327 E θ k (fun _ u => ∀ a ∈ 𝒪, u * a ∈ 𝒪) →
  ∃ δ : ℕ, 0 < δ ∧ (δ : ℝ) ≤ (Module.finrank ℚ k + η + X + 2) ^ c ∧ ∀ w ∈ C, ∀ w' ∈ C,
    (∀ a ∈ 𝒪, ∃ z : ℤ, (wᵀ * w277309 E * w277309 a).trace = z) → (∀ a ∈ 𝒪, ∃ z : ℤ, (w'ᵀ * w277309 E * w277309 a).trace = z) →
    ∃ z : ℤ, δ * (wᵀ * w277309 E * w').trace = z

def w608183 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (X : ℝ)
  (C : Subalgebra ℚ (Matrix ι ι ℚ)), w704041 E J → Std E → 0 ≤ X → (∀ i j, |J i j| ≤ X) → w579524 J C →
  ∃ (pr : Matrix ι ι ℚ →ₗ[ℚ] Matrix ι ι ℚ) (e : ℕ), 0 < e ∧ (∀ x, pr x ∈ C) ∧ (∀ x ∈ C, pr x = x) ∧
    (∀ x y, ((pr x)ᵀ * w277309 E * y).trace = (xᵀ * w277309 E * pr y).trace) ∧
    (∀ i j a b, |(pr (single i j 1) a b : ℝ)| ≤ (X + 2) ^ c) ∧ (∀ z, ∃ z', (e : ℚ) • pr (w277309 z) = w277309 z') ∧
    ∀ (N : ℤ) u, w404323 J (e * N) u → ∃ m : Matrix ι ι ℤ, pr (w277309 u) = w277309 (u + N • m)

def w248003 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ)
  (θ : (ι → ℝ) → ℂ) (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (η X : ℝ)
  (𝔫 : LieSubalgebra ℚ (Matrix ι ι ℚ)) (q : ℕ), w385834 E J θ → v441415 k θ η → Std E → 0 ≤ X → (∀ i j, |J i j| ≤ X) →
  v940485 (𝔫 : Set (Matrix ι ι ℚ)) → (∀ x ∈ 𝔫, w440270 J x) → w962158 (𝔫 : Set (Matrix ι ι ℚ)) q →
  v419327 E θ k (fun N u => w404323 J N u ∧ w264209 (𝔫 : Set (Matrix ι ι ℚ)) N u) →
  v721114 (w707904 J) ((Module.finrank ℚ k + η + X + 2) ^ c) ∧
    ∃ N : ℕ, w962158 (𝔫 : Set (Matrix ι ι ℚ)) N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + X + 2) ^ c

def w042989 : Prop := ∀ (A : Type) [AddCommGroup A] (B : A →+ A →+ ℤ) (ρ : A → A), (∀ x y, B x y = B y x) →
  (∀ x, x ≠ 0 → 0 < B x x) → (∀ x y, B (ρ x) (ρ y) = B x y) → (∀ x, ∃ y, ρ x - x = 4 • y) → ∀ x, ρ x = x

def w459039 : Prop := ∀ (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (κ : Type) [Fintype κ] (x : κ → ℂ)
  (S : Finset (κ → ℂ)), (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → (fun i => σ (x i)) ∈ S) →
  ∃ k' : IntermediateField ℚ ℂ, FiniteDimensional ℚ k' ∧ k ≤ k' ∧
    Module.finrank ℚ k' ≤ Module.finrank ℚ k * S.card ∧ ∀ i, x i ∈ k'

def w367924 : Prop := ∀ (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (x : ℂ) (η : ℝ), x ∈ k → x ≠ 0 → 0 ≤ η →
  IsIntegral ℤ x → (∀ σ : ℂ ≃+* ℂ, ‖σ x‖ ≤ Real.exp η) → Real.exp (-(Module.finrank ℚ k * η)) ≤ ‖x‖

def w931733 : Prop := ∀ (L : Type) [Field L] [NumberField L] (κ : Type) [Fintype κ] (y : κ → L), y ≠ 0 →
  ∃ s : L, s ≠ 0 ∧ ∀ i, IsIntegral ℤ (s * y i) ∧ ∀ φ : L →+* ℂ, ‖φ (s * y i)‖ ≤ Real.exp (Height.logHeight y)

end w230523
