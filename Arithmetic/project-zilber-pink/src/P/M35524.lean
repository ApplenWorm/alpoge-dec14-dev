import Mathlib

noncomputable section
namespace w230523
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def w221971 (t : ℝ) : ℂ := exp (2 * Real.pi * I * t)
def v407895 (E : Matrix ι ι ℤ) (x y : ι → ℝ) : ℝ := x ⬝ᵥ (E.map (Int.cast : ℤ → ℝ)) *ᵥ y
def w142498 (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ := v407895 E (J *ᵥ x) x
def w011396 (a : ι → ℤ) : ι → ℝ := fun i => (a i : ℝ)
def v099498 (N : ℕ) (a : ι → ℤ) : ι → ℝ := fun i => (a i : ℝ) / N

structure w704041 (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) : Prop where
  w313531 : Eᵀ = -E
  w317477 : IsUnit E.det
  sq : J * J = -1
  sym : ∀ x y, v407895 E (J *ᵥ x) y = v407895 E (J *ᵥ y) x
  pos : ∀ x, x ≠ 0 → 0 < w142498 E J x

def w062698 (E : Matrix ι ι ℤ) (y : ι → ℝ) (f : (ι → ℝ) → ℂ) : (ι → ℝ) → ℂ :=
  fun p => w221971 (v407895 E y p / 2) * f (p + y)
def v015092 (J : Matrix ι ι ℝ) (t : ℂ) (w : ι → ℝ) : ι → ℝ := t.re • w + t.im • J *ᵥ w

structure w750543 (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (f : (ι → ℝ) → ℂ) : Prop where
  cont : Continuous f
  w536605 : ∀ q w, Differentiable ℂ fun t : ℂ =>
    w062698 E q f (v015092 J t w) * exp ((Real.pi * ‖t‖ ^ 2 * w142498 E J w / 2 : ℝ) : ℂ)

structure w385834 (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (θ : (ι → ℝ) → ℂ) : Prop where
  w455305 : w704041 E J
  w499379 : w750543 E J θ
  w443008 : ∀ a : ι → ℤ, w062698 E (w011396 a) θ = θ ∨ w062698 E (w011396 a) θ = -θ
  even : ∀ x, θ (-x) = θ x
  ne : θ ≠ 0

def w755921 (c : ι → Fin 2) : ι → ℝ := fun i => ((c i : ℕ) : ℝ) / 2

def w971331 (g : ℕ) (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) : Prop :=
  ∃ s : (ι → Fin 2) → ℂ, (∀ c, s c = 1 ∨ s c = -1) ∧ ∀ x y z w : ι → ℝ,
    (2 : ℂ) ^ g * (θ x * θ y * θ z * θ w) = ∑ c, s c *
      (w062698 E (w755921 c) θ ((1 / 2 : ℝ) • (x + y + z + w)) * w062698 E (w755921 c) θ ((1 / 2 : ℝ) • (x + y - z - w)) *
        w062698 E (w755921 c) θ ((1 / 2 : ℝ) • (x - y + z - w)) * w062698 E (w755921 c) θ ((1 / 2 : ℝ) • (x - y - z + w)))

structure v441415 (k : IntermediateField ℚ ℂ) (θ : (ι → ℝ) → ℂ) (η : ℝ) : Prop where
  nonneg : 0 ≤ η
  int : ∀ N a, 0 < N → IsIntegral ℤ (θ (v099498 N a))
  conj : ∀ (σ : ℂ ≃+* ℂ) N a, 0 < N → ‖σ (θ (v099498 N a))‖ ≤ Real.exp η
  sup : ∀ x, ‖θ x‖ ≤ Real.exp η
  mem : ∀ a, θ (v099498 2 a) ∈ k
  ne : ∃ a, θ (v099498 2 a) ≠ 0

def v874542 (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) (N : ℕ) (σ : ℂ → ℂ) (u : Matrix ι ι ℤ) : Prop :=
  (∃ (κ : ℂ) (e : ι → ℤ), ∀ a, σ (θ (v099498 N a)) = κ * w062698 E (v099498 2 e) θ (v099498 N (u *ᵥ a))) ∧
  ∀ a b, σ (w221971 (v407895 E (v099498 N a) (v099498 N b) / 2)) = w221971 (v407895 E (v099498 N (u *ᵥ a)) (v099498 N (u *ᵥ b)) / 2)

def IsRat (W : Submodule ℝ (ι → ℝ)) : Prop := W ≤ Submodule.span ℝ {x | x ∈ W ∧ ∃ a, x = w011396 a}
def w470615 (J : Matrix ι ι ℝ) (ω : ι → ℝ) : Set (Submodule ℝ (ι → ℝ)) :=
  {W | IsRat W ∧ (∀ x ∈ W, J *ᵥ x ∈ W) ∧ ω ∈ W}
def Dual (E : Matrix ι ι ℤ) (L : AddSubgroup (ι → ℤ)) (y : ι → ℝ) : Prop :=
  ∀ a ∈ L, ∃ z : ℤ, v407895 E y (w011396 a) = z

def w277309 (z : Matrix ι ι ℤ) : Matrix ι ι ℚ := z.map (Int.cast : ℤ → ℚ)
def w343542 (x : Matrix ι ι ℚ) : Matrix ι ι ℝ := x.map (Rat.cast : ℚ → ℝ)
def w000152 (U : Set (Matrix ι ι ℚ)) : Submodule ℝ (Matrix ι ι ℝ) := Submodule.span ℝ (w343542 '' U)
structure v547096 (U : Set (Matrix ι ι ℚ)) (p : Matrix ι ι ℚ →ₗ[ℚ] Matrix ι ι ℚ) : Prop where
  mem : ∀ x, p x ∈ U
  fix : ∀ x ∈ U, p x = x
  w775305 : ∀ x, ∀ y ∈ U, trace ((x - p x) * y) = 0
def v699124 (U : Set (Matrix ι ι ℚ)) (N : ℕ) : Prop :=
  0 < N ∧ ∃ p, v547096 U p ∧ ∀ z : Matrix ι ι ℤ, ∃ z', (N : ℚ) • p (w277309 z) = w277309 z'
def v721114 (U : Set (Matrix ι ι ℚ)) (X : ℝ) : Prop :=
  U ⊆ Submodule.span ℚ {x | x ∈ U ∧ ∃ z : Matrix ι ι ℤ, x = w277309 z ∧ ∀ i j, (|z i j| : ℝ) ≤ X}
def w522554 (E : Matrix ι ι ℤ) (x : Matrix ι ι ℚ) : Prop := xᵀ * w277309 E + w277309 E * x = 0
def v047363 (J : Matrix ι ι ℝ) (U : Set (Matrix ι ι ℚ)) : Prop := ∀ x ∈ U, J * w343542 x - w343542 x * J ∈ w000152 U
def w440270 (J : Matrix ι ι ℝ) (x : Matrix ι ι ℚ) : Prop :=
  ∀ 𝔪 : LieSubalgebra ℚ (Matrix ι ι ℚ), J ∈ w000152 (𝔪 : Set (Matrix ι ι ℚ)) → x ∈ 𝔪
def v940485 (U : Set (Matrix ι ι ℚ)) : Prop :=
  U ⊆ Submodule.span ℚ {z | ∃ x ∈ U, ∃ y ∈ U, z = x * y - y * x}
structure w668408 (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (𝔥 : LieSubalgebra ℚ (Matrix ι ι ℚ)) : Prop where
  sp : ∀ x ∈ 𝔥, w522554 E x
  mem : J ∈ w000152 (𝔥 : Set (Matrix ι ι ℚ))
  w107538 : ∀ x ∈ 𝔥, ∀ y ∈ 𝔥, w440270 J (x * y - y * x)
def w217070 (N : ℤ) (x y : Matrix ι ι ℤ) : Prop := ∀ i j, N ∣ (x - y) i j
def w404323 (J : Matrix ι ι ℝ) (N : ℤ) (u : Matrix ι ι ℤ) : Prop :=
  ∀ ψ : Matrix ι ι ℤ, J * w343542 (w277309 ψ) = w343542 (w277309 ψ) * J → w217070 N (u * ψ) (ψ * u)
def w264209 (U : Set (Matrix ι ι ℚ)) (N : ℤ) (u : Matrix ι ι ℤ) : Prop :=
  ∀ x : Matrix ι ι ℤ, w277309 x ∈ U → ∃ x' : Matrix ι ι ℤ, w277309 x' ∈ U ∧ w217070 N (u * x) (x' * u)
structure w338719 (J : Matrix ι ι ℝ) (𝔫 : LieSubalgebra ℚ (Matrix ι ι ℚ)) : Prop where
  w323419 : v940485 (𝔫 : Set (Matrix ι ι ℚ))
  sub : ∀ x ∈ 𝔫, w440270 J x
  w059037 : ∀ x y, w440270 J x → w440270 J y → x * y - y * x ∈ 𝔫

end w230523
