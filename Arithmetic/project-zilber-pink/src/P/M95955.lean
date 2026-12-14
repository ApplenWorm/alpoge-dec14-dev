import P.M57602

set_option autoImplicit false
noncomputable section
namespace w581521
open Matrix

variable {n : ℕ} (L : w148367 n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))

def w643614 (U : Submodule ℚ (Fin n → ℚ)) : Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ ((fun (x : Fin n → ℚ) (i : Fin n) => (x i : ℝ)) '' (U : Set (Fin n → ℚ)))

def v645707 (U : Submodule ℚ (Fin n → ℚ)) (J : Fin n → ℝ) : Prop :=
  J ∈ v202846 L J₀ ∧ (∀ x ∈ U, ∀ y ∈ U, ad L ℚ x *ᵥ y ∈ U) ∧ ∀ x ∈ U, (ad L ℝ J *ᵥ fun i => (x i : ℝ)) ∈ w643614 U

def v117186 (U : Submodule ℚ (Fin n → ℚ)) (J : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {y | ∃ γ ∈ Γ, ∃ y' ∈ v202846 L J₀, y' - J ∈ w643614 U ∧ y = v089970 γ y'}

def w634093 (S : Set (Fin n → ℝ)) : Prop := ∃ U J, v645707 L J₀ U J ∧ S = v117186 L J₀ Γ U J

def w773262 (W : Set (Fin n → ℝ)) : ℤ :=
  (sInf {m | ∃ S, w634093 L J₀ Γ S ∧ W ⊆ S ∧ dim L J₀ Γ S = m} : ℕ) - (dim L J₀ Γ W : ℤ)

def w598899 (V W : Set (Fin n → ℝ)) : Prop :=
  w989219 L J₀ Γ W ∧ W ⊆ V ∧
    ∀ W', w989219 L J₀ Γ W' → W ⊂ W' → W' ⊆ V → w773262 L J₀ Γ W < w773262 L J₀ Γ W'

def w413564 : Prop :=
  (∀ U J, v645707 L J₀ U J → w989219 L J₀ Γ (v117186 L J₀ Γ U J) ∧ dim L J₀ Γ (v117186 L J₀ Γ U J) =
    Module.finrank ℝ ↥(w643614 U ⊓ LinearMap.range (ad L ℝ J).mulVecLin) / 2) ∧
  ∀ W, w989219 L J₀ Γ W → ∃ S, IsLeast {S | w634093 L J₀ Γ S ∧ W ⊆ S} S

def w944042 {κ : Type} (a : ℕ) (f : ℂ → κ → ℂ) : Prop :=
  ∀ j : Fin (a + 1) → κ, ∃ P : MvPolynomial (Fin (a + 1)) ℂ, P ≠ 0 ∧
    ∀ t ∈ Metric.ball (0 : ℂ) 1, MvPolynomial.eval (fun i => f t (j i)) P = 0

def w851888 : Prop :=
  ∀ (y : ℂ → Fin n → ℝ) (B : ℂ → w196953 L J₀), DifferentiableOn ℂ B (Metric.ball 0 1) →
    (∀ t ∈ Metric.ball (0 : ℂ) 1, w012146 L J₀ (y t) (B t)) → (∃ t ∈ Metric.ball (0 : ℂ) 1, y t ≠ y 0) →
    ∃ S, w634093 L J₀ Γ S ∧ y '' Metric.ball 0 1 ⊆ S ∧ ∀ V a, w989219 L J₀ Γ V → y '' Metric.ball 0 1 ⊆ V →
      w944042 a (fun t (p : Fin n × Fin (w293545 L J₀)) => B t p.1 p.2) → dim L J₀ Γ S < a + dim L J₀ Γ V

def w940044 : Prop :=
  ∀ V, w989219 L J₀ Γ V → ∃ 𝒰 : Set (Submodule ℚ (Fin n → ℚ)), 𝒰.Finite ∧ ∀ W, w598899 L J₀ Γ V W →
    ∃ U ∈ 𝒰, ∃ J, v645707 L J₀ U J ∧ IsLeast {S | w634093 L J₀ Γ S ∧ W ⊆ S} (v117186 L J₀ Γ U J)

def v868193 : Prop :=
  ∀ (n : ℕ) (L : w148367 n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)), J₀ ∈ w715738 L → v724242 L J₀ Γ →
    v006856 L J₀ Γ ∧ w413564 L J₀ Γ ∧ w851888 L J₀ Γ ∧ w940044 L J₀ Γ

end w581521
