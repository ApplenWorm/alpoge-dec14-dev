import P.M57602
import P.M31213

set_option autoImplicit false
noncomputable section
namespace w175273
open Matrix Complex w581521

variable {n : ℕ}

def v508012 (R : Type) [Field R] (x : Fin n → ℚ) : Fin n → R := fun i => (x i : R)

def w779923 (L : w148367 n) (w : Fin n → ℚ) (R : Type) [Field R] (k : ℕ) : Set (Fin n → R) :=
  {x | ad L R (v508012 R w) *ᵥ x = (k : R) • x}

structure w194980 (n : ℕ) where
  L : w148367 n
  w : Fin n → ℚ
  u : Submodule ℚ (Fin n → ℚ)
  deg : ad L ℚ w * (ad L ℚ w - 1) * (ad L ℚ w - 2) = 0
  w481399 : ∀ x ∈ w779923 L w ℚ 0, x ⬝ᵥ w825663 L ℚ *ᵥ w = 0 → ∀ s ∈ w779923 L w ℚ 2, ad L ℚ x *ᵥ s = 0
  low : (u : Set (Fin n → ℚ)) ⊆ w779923 L w ℚ 2

variable (D : w194980 n)

def v229830 (J : Fin n → ℝ) : Prop :=
  J ∈ w779923 D.L D.w ℝ 0 ∧
  (∀ x ∈ w779923 D.L D.w ℝ 0, (ad D.L ℝ J ^ 3) *ᵥ x = -(ad D.L ℝ J *ᵥ x) ∧ (x ≠ 0 → x ⬝ᵥ w825663 D.L ℝ *ᵥ v508012 ℝ D.w = 0 →
    x ⬝ᵥ (w825663 D.L ℝ * (1 + (2 : ℝ) • ad D.L ℝ J ^ 2)) *ᵥ x < 0)) ∧
  (∃ χ : Fin n → ℝ, ∀ v ∈ w779923 D.L D.w ℝ 1, ((4 : ℝ) • ad D.L ℝ J ^ 2) *ᵥ v = -v ∧
    (v ≠ 0 → 0 < χ ⬝ᵥ ad D.L ℝ v *ᵥ ad D.L ℝ J *ᵥ v)) ∧
  ∀ s ∈ w779923 D.L D.w ℝ 2, ad D.L ℝ J *ᵥ s = 0

def w715738 : Set (Fin n → ℂ) :=
  {μ | ∃ J v s, v229830 D J ∧ v ∈ w779923 D.L D.w ℝ 1 ∧ s ∈ w779923 D.L D.w ℂ 2 ∧
    μ = ((1 + ad D.L ℂ s) * (1 + ad D.L ℝ v + (2 : ℝ)⁻¹ • ad D.L ℝ v ^ 2).map ofReal) *ᵥ
      fun i => -I * J i - D.w i / 2}

variable (μ₀ : Fin n → ℂ)

def v202846 : Set (Fin n → ℂ) := connectedComponentIn (w715738 D) μ₀

def w293545 : ℕ := n - (ad D.L ℂ μ₀ + 1).rank

abbrev w196953 := Fin n → Fin (w293545 D μ₀) → ℂ

def w012146 (μ : Fin n → ℂ) (B : w196953 D μ₀) : Prop :=
  μ ∈ v202846 D μ₀ ∧ (ad D.L ℂ μ)ᵀ * Matrix.of B = -Matrix.of B ∧ (Matrix.of B).rank = w293545 D μ₀

def w323984 (a : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  a.det ≠ 0 ∧ (∀ x, a * ad D.L ℝ x = ad D.L ℝ (a *ᵥ x) * a) ∧ (∀ s ∈ w779923 D.L D.w ℝ 2, a *ᵥ s = s) ∧
    (fun μ => a.map ofReal *ᵥ μ) '' v202846 D μ₀ = v202846 D μ₀

def v724242 (Γ : Subgroup (GL (Fin n) ℤ)) : Prop :=
  (∀ γ ∈ Γ, w323984 D μ₀ (γ.1.map (Int.cast : ℤ → ℝ))) ∧ ∃ T : Set (GL (Fin n) ℤ), T.Finite ∧
    ∀ γ : GL (Fin n) ℤ, w323984 D μ₀ (γ.1.map (Int.cast : ℤ → ℝ)) → ∃ t ∈ T, t⁻¹ * γ ∈ Γ

variable (Γ : Subgroup (GL (Fin n) ℤ))

structure w232148 (k : ℕ) (χ : Fin n → ℚ) (f : w196953 D μ₀ → ℂ) : Prop where
  holo : AnalyticOn ℂ f {B | ∃ μ, w012146 D μ₀ μ B}
  wt : ∀ μ B, w012146 D μ₀ μ B → ∀ g : Matrix (Fin (w293545 D μ₀)) (Fin (w293545 D μ₀)) ℂ, g.det ≠ 0 →
    f (Matrix.of B * g) * g.det ^ k = f B
  inv : ∀ γ ∈ Γ, ∀ μ B, w012146 D μ₀ μ B → f ((γ.1.map (Int.cast : ℤ → ℂ))ᵀ * Matrix.of B) = f B
  index : ∀ s ∈ w779923 D.L D.w ℂ 2, ∀ μ B, w012146 D μ₀ μ B →
    f ((1 + ad D.L ℂ s)ᵀ * Matrix.of B) = w228282.w221971 (v508012 ℂ χ ⬝ᵥ s) * f B
  bdd : ∀ μ B, w012146 D μ₀ μ B → ∃ C : ℝ, ∀ a, w323984 D μ₀ a → ‖f ((a.map ofReal)ᵀ * Matrix.of B)‖ ≤ C

def w382262 : Set ((Fin n → ℂ) → ℂ) :=
  {F | ∃ (k : ℕ) (s : Finset (Fin n → ℚ)) (f : (Fin n → ℚ) → w196953 D μ₀ → ℂ),
    (∀ χ ∈ s, w232148 D μ₀ Γ k χ (f χ) ∧ ∀ χ' ∈ s, ∀ x ∈ D.u, χ ⬝ᵥ x = χ' ⬝ᵥ x) ∧
      ∀ μ B, w012146 D μ₀ μ B → (F μ = 0 ↔ ∑ χ ∈ s, f χ B = 0)}

def Eqv (μ μ' : Fin n → ℂ) : Prop := ∃ γ ∈ Γ, ∃ s ∈ w228282.w534672 ℂ (D.u : Set (Fin n → ℚ)),
  μ' = (γ.1.map (Int.cast : ℤ → ℂ) * (1 + ad D.L ℂ s)) *ᵥ μ

def v232593 (U : Submodule ℚ (Fin n → ℚ)) : Set (Fin n → ℂ) :=
  {μ ∈ v202846 D μ₀ | μ ∈ w228282.w534672 ℂ (U : Set (Fin n → ℚ))}

def w733592 (S : Set (Fin n → ℂ)) : Prop :=
  ∃ U : Submodule ℚ (Fin n → ℚ), (∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) ∧ D.u ≤ U ∧
    (v232593 D μ₀ U).Nonempty ∧ S = w228282.v954721 (Eqv D Γ) (v232593 D μ₀ U)

def w789668 : Prop :=
  ∀ (n : ℕ) (D : w194980 n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ)), μ₀ ∈ w715738 D → v724242 D μ₀ Γ →
    w228282.w924622 (v202846 D μ₀) (w382262 D μ₀ Γ) (w733592 D μ₀ Γ) (Eqv D Γ) (w293545 D μ₀ - Module.finrank ℚ D.u)

end w175273
