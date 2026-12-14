import P.M58304
import P.M74127
set_option autoImplicit false
noncomputable section
namespace w230523
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def w632926 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, w299695.w524132 R₀ → Fintype.card ι ≤ R₀ → ∃ c : ℕ, c ≤ w299695.E 1 R₀ ∧
  ∀ (U : Submodule ℚ (Matrix ι ι ℚ)) (X : ℝ),
  0 ≤ X → v721114 (U : Set (Matrix ι ι ℚ)) X → v721114 (w065835 (U : Set (Matrix ι ι ℚ))) ((X + 2) ^ c) ∧
    (w344292 (U : Set (Matrix ι ι ℚ)) → ∃ N : ℕ, w962158 (U : Set (Matrix ι ι ℚ)) N ∧ (N : ℝ) ≤ (X + 2) ^ c)
def w849656 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, w299695.w524132 R₀ → Fintype.card ι ≤ R₀ → ∃ c : ℕ, c ≤ w299695.E 2 R₀ ∧
  ∀ X : ℝ, 0 ≤ X →
  (∀ (U : Set (Matrix ι ι ℚ)) Y, X ≤ Y → v721114 U X → v721114 U Y) ∧
  (∀ E : Matrix ι ι ℤ, Std E → v721114 {x | w522554 E x} ((X + 2) ^ c)) ∧
  ∀ U U' : Submodule ℚ (Matrix ι ι ℚ), v721114 (U : Set (Matrix ι ι ℚ)) X → v721114 (U' : Set (Matrix ι ι ℚ)) X →
    v721114 ((U ⊔ U' : Submodule ℚ _) : Set (Matrix ι ι ℚ)) X ∧
    v721114 ((U : Set (Matrix ι ι ℚ)) ∩ U') ((X + 2) ^ c) ∧ v721114 (w568142 (U : Set (Matrix ι ι ℚ)) U') ((X + 2) ^ c)
def w184138 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, w299695.w524132 R₀ → Fintype.card ι ≤ R₀ → ∃ c : ℕ, c ≤ w299695.E 1 R₀ ∧
  ∀ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ)
  (W : Submodule ℝ (ι → ℝ)) (X : ℝ), w704041 E J → Std E → (∀ i j, |J i j| ≤ X) → IsRat W → (∀ x ∈ W, J *ᵥ x ∈ W) →
  ∃ P : Matrix ι ι ℚ, (∀ x, w343542 P *ᵥ x ∈ W) ∧ (∀ x ∈ W, w343542 P *ᵥ x = x) ∧
    (∀ x y, v407895 E (w343542 P *ᵥ x) y = v407895 E x (w343542 P *ᵥ y)) ∧ P ∈ w707904 J ∧ ∀ i j, |(P i j : ℝ)| ≤ (X + 2) ^ c
def w039817 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, w299695.w524132 R₀ → Fintype.card ι ≤ R₀ → ∃ c : ℕ, c ≤ w299695.E 4 R₀ ∧
  ∀ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ)
  (θ : (ι → ℝ) → ℂ) (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (η X : ℝ) (C : Subalgebra ℚ (Matrix ι ι ℚ))
  (𝒪 : AddSubgroup (Matrix ι ι ℤ)) (N' : ℕ), w385834 E J θ → v441415 k θ η → Std E → 0 ≤ X → (∀ i j, |J i j| ≤ X) →
  w579524 J C → 0 < N' → (∀ z : Matrix ι ι ℤ, N' • z ∈ 𝒪) → 1 ∈ 𝒪 → v419327 E θ k (fun _ u => ∀ a ∈ 𝒪, u * a ∈ 𝒪) →
  ∃ δ : ℕ, 0 < δ ∧ (δ : ℝ) ≤ (Module.finrank ℚ k + η + X + 2) ^ c ∧ ∀ w ∈ C, ∀ w' ∈ C,
    (∀ a ∈ 𝒪, ∃ z : ℤ, (wᵀ * w277309 E * w277309 a).trace = z) → (∀ a ∈ 𝒪, ∃ z : ℤ, (w'ᵀ * w277309 E * w277309 a).trace = z) →
    ∃ z : ℤ, δ * (wᵀ * w277309 E * w').trace = z
def w938378 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, w299695.w524132 R₀ → Fintype.card ι ≤ R₀ → ∃ c : ℕ, c ≤ w299695.E 3 R₀ ∧
  ∀ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (X : ℝ)
  (C : Subalgebra ℚ (Matrix ι ι ℚ)), w704041 E J → Std E → 0 ≤ X → (∀ i j, |J i j| ≤ X) → w579524 J C →
  ∃ (pr : Matrix ι ι ℚ →ₗ[ℚ] Matrix ι ι ℚ) (e : ℕ), 0 < e ∧ (∀ x, pr x ∈ C) ∧ (∀ x ∈ C, pr x = x) ∧
    (∀ x y, ((pr x)ᵀ * w277309 E * y).trace = (xᵀ * w277309 E * pr y).trace) ∧
    (∀ i j a b, |(pr (single i j 1) a b : ℝ)| ≤ (X + 2) ^ c) ∧ (∀ z, ∃ z', (e : ℚ) • pr (w277309 z) = w277309 z') ∧
    ∀ (N : ℤ) u, w404323 J (e * N) u → ∃ m : Matrix ι ι ℤ, pr (w277309 u) = w277309 (u + N • m)
def w218829 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, w299695.w524132 R₀ → Fintype.card ι ≤ R₀ → ∃ c : ℕ, c ≤ w299695.E 5 R₀ ∧
  ∀ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ)
  (θ : (ι → ℝ) → ℂ) (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (η X : ℝ)
  (𝔫 : LieSubalgebra ℚ (Matrix ι ι ℚ)) (q : ℕ), w385834 E J θ → v441415 k θ η → Std E → 0 ≤ X → (∀ i j, |J i j| ≤ X) →
  v940485 (𝔫 : Set (Matrix ι ι ℚ)) → (∀ x ∈ 𝔫, w440270 J x) → w962158 (𝔫 : Set (Matrix ι ι ℚ)) q →
  v419327 E θ k (fun N u => w404323 J N u ∧ w264209 (𝔫 : Set (Matrix ι ι ℚ)) N u) →
  v721114 (w707904 J) ((Module.finrank ℚ k + η + X + 2) ^ c) ∧
    ∃ N : ℕ, w962158 (𝔫 : Set (Matrix ι ι ℚ)) N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + X + 2) ^ c

end w230523
