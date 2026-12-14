import P.M73757

set_option autoImplicit false
noncomputable section
namespace w228282.v542856
open Matrix Complex w810138 MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {n : ℕ}

def w321856 {R ι : Type} [Zero R] (n : ℕ) (v : ι → R) : Matrix ι (Fin (n + 1)) R := Matrix.of fun i => Fin.cons (v i) 0
def w553964 (y : Fin n → ℂ) : w300491 (n + 1) := diagonal (Fin.cons 0 fun j => log (y j) / (Real.pi * I))
def v458770 (p : w167165 g n) : w300491 (g + (n + 1)) :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks p.1 (w321856 n p.2.1) (w321856 n p.2.1)ᵀ (w553964 p.2.2))
def w087680 (n : ℕ) : Sub (n + 1) := Submodule.span ℚ {single 0 0 1}
def w996675 (𝔥 : Lie g) (B : Submodule ℚ (w613553 g → ℚ)) (v₀ : w613553 g → ℚ) (L : Submodule ℚ (Fin n → ℚ)) (w₀ : Fin n → ℚ) :
    Set (w167165 g n) := {p | p.1 ∈ v232593 𝔥 ∧
      (∃ v ∈ w534672 ℝ (B : Set (w613553 g → ℚ)), p.2.1 = w443008 p.1 fun i => (v₀ i : ℝ) + v i) ∧
      ∃ w ∈ w534672 ℂ (L : Set (Fin n → ℚ)), p.2.2 = fun j => w221971 ((w₀ j : ℂ) + w j)}
def w513363 : Prop := ∀ g n M c 𝒯, w767388 g M c 𝒯 → ∀ D : v974137 g (n + 1) M (w087680 n),
  (∀ S', (S' ⊆ up (w982834 g (n + 1)) D.θ v458770 (v003294 g n) ∧ D.w060384 S') ↔ ∃ 𝔥 B v₀ L w₀, (v232593 𝔥).Nonempty ∧
    (∀ a ∈ 𝔥, ∀ b ∈ B, a *ᵥ b ∈ B) ∧ S' = up (w982834 g (n + 1)) D.θ v458770 (w996675 𝔥 B v₀ L w₀)) ∧
  ∃ 𝔥 T, w668408 𝔥 T ∧ v482476 g (w087680 n) ≤ 𝔥 ∧ up (w982834 g (n + 1)) D.θ v458770 (v003294 g n) = w059429 (w457624 g (n + 1) M) (v460018 𝔥 T) ∧
    w457948 𝔥 T = g * (g + 1) / 2 + g + n + 1
def v703851 (τ : w300491 g) (v : w613553 g → ℝ) : ℂ := (fun j => (v (.inr j) : ℂ)) ⬝ᵥ w443008 τ v
def w957165 (m : ℕ) (f : w300491 g → (Fin g → ℂ) → ℂ) (τ : w300491 g) (v : w613553 g → ℝ) : ℂ := f τ (w443008 τ v) * w221971 (-(m * v703851 τ v))
def w658534 (Γ : Subgroup (w467740 g)) (k m : ℕ) (u : w300491 g → (w613553 g → ℝ) → ℂ) : Prop :=
  (∀ γ ∈ Γ, ∀ τ ∈ w499241 g, ∀ v, u (v089970 γ.1 τ) (toR (v886128 γ.1) *ᵥ v) = (den γ.1 τ).det ^ k * u τ v) ∧
  (∀ τ ∈ w499241 g, ∀ v, ∀ l : w613553 g → ℤ, u τ (v + fun i => (l i : ℝ)) =
    w221971 (m * ((fun i => (l i : ℝ)) ⬝ᵥ J (Fin g) ℝ *ᵥ v : ℝ)) * u τ v) ∧
  ∀ (γ : w467740 g) (c : ℝ), 0 < c → ∃ C : ℝ, ∀ τ ∈ w499241 g,
    (τ.map im - c • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef → ∀ v, ‖u (v089970 γ.1 τ) v‖ ≤ C * ‖(den γ.1 τ).det‖ ^ k
def w752158 : Prop := ∀ g, (∀ τ ∈ w499241 g, Function.Surjective (w443008 τ) ∧ ∀ (γ : w467740 g) v,
    w275704 γ.1 τ (w443008 τ v) = w443008 (v089970 γ.1 τ) (toR (v886128 γ.1) *ᵥ v)) ∧
  ∀ (Γ : Subgroup (w467740 g)) k m f, w155963 Γ k m f ↔
    DifferentiableOn ℂ (fun p : (Fin g → Fin g → ℂ) × (Fin g → ℂ) => f (Matrix.of p.1) p.2)
      {p | Matrix.of p.1 ∈ w499241 g} ∧ w658534 Γ k m (w957165 m f)

theorem w317136 {R ι : Type} [CommRing R] [Fintype ι] (p q : ι → R) :
    (w321856 n q)ᵀ * w321856 n p = (q ⬝ᵥ p) • single 0 0 1 := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [w321856, Matrix.mul_apply, dotProduct, Matrix.single_apply, (Fin.succ_ne_zero _).symm]
theorem w217337 {R ι κ : Type} [CommRing R] [Fintype ι] (A : Matrix κ ι R) (p : ι → R) : A * w321856 n p = w321856 n (A *ᵥ p) := by
  ext i j
  refine Fin.cases ?_ (fun j => ?_) j <;> simp [w321856, Matrix.mul_apply, Matrix.mulVec, dotProduct]
theorem w846704 {R ι : Type} [AddZeroClass R] (p q : ι → R) : w321856 n (p + q) = w321856 n p + w321856 n q := by
  ext i j
  refine Fin.cases ?_ (fun j => ?_) j <;> simp [w321856]
theorem w556592 {R S ι : Type} [Zero R] [Zero S] (f : R → S) (h : f 0 = 0) (p : ι → R) :
    (w321856 n p).map f = w321856 n fun i => f (p i) := by
  ext i j
  refine Fin.cases ?_ (fun j => ?_) j <;> simp [w321856, h]
theorem w120287 (τ : w300491 g) (v : w613553 g → ℝ) (y : Fin n → ℂ) :
    v458770 (τ, w443008 τ v, y) = v749107 τ (w321856 n v) (w553964 y + v703851 τ v • single 0 0 1) := by
  have a : w805591 τ * v708981 (w321856 n v) = w321856 n (w443008 τ v) := by rw [v708981, w556592 _ ofReal_zero, w217337]; rfl
  have b : v708981 (w321856 n v).toRows₂ = w321856 n fun j => (v (.inr j) : ℂ) := w556592 _ ofReal_zero fun j => v (.inr j)
  rw [v749107, a, b, w317136, w317136, dotProduct_comm (w443008 τ v), v458770, v703851]
  congr 2
  module

end w228282.v542856
