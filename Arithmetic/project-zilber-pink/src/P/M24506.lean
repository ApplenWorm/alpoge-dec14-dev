import P.M64158
import P.M30595

set_option autoImplicit false
noncomputable section
namespace w174642
open Matrix Complex v805736 v805736.w693728
open w810138 (w300491 v460876 w467740 Lie v089970 den w408147 v232593 w499241 w040329 toR v886128 w668408 w457948)
open w581521 (w148367 ad w825663 w715738 v202846 w293545 w196953 w012146 w323984 v724242)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def v594492 (τ : w300491 g) : ℝ := 1 + ((w040329 τ)ᵀ * w040329 τ).trace
def w414667 (𝔥 : Lie g) : Set (w300491 g → ℂ) := {f | w750543 (v232593 𝔥) f ∧ ∃ (C : ℝ) (n : ℕ), ∀ τ ∈ v232593 𝔥, ‖f τ‖ ≤ C * v594492 τ ^ n}
def w070671 (𝔥 : Lie g) : Subgroup (w467740 g) := Subgroup.closure {δ | w536022 𝔥 (w041377 δ)}
section
variable (𝔥 : Lie g) {G : Type} [Group G] (a : G → w300491 g → w300491 g) (j : G → w300491 g → ℂ) (ν : w300491 g → ℝ)
def w938593 : Prop := ∃ G₀ : Subgroup G, G₀.FiniteIndex ∧ ∀ γ ∈ G₀, ∃ δ ∈ w070671 𝔥, ∀ τ ∈ v232593 𝔥, a γ τ = v089970 δ.1 τ
def w962158 : Prop := ∃ Λ : Subgroup (w070671 𝔥), Λ.FiniteIndex ∧ ∀ δ ∈ Λ, ∃ γ, ∀ τ ∈ v232593 𝔥, a γ τ = v089970 δ.1.1 τ
def w373012 : Prop := ∃ (C : ℝ) (n : ℕ), 0 < n ∧ ∀ τ ∈ v232593 𝔥, 0 < ν τ ∧ 1 ≤ C * ν τ * v594492 τ ^ n ∧ ν τ ^ n * v594492 τ ≤ C
structure w704127 : Prop where
  sp : w810138.w522554 𝔥
  ne : (v232593 𝔥).Nonempty
  mul : ∀ τ ∈ v232593 𝔥, a 1 τ = τ ∧ ∀ γ, a γ τ ∈ v232593 𝔥 ∧
    ∀ δ, a (δ * γ) τ = a δ (a γ τ) ∧ j (δ * γ) τ = j δ (a γ τ) * j γ τ
  w499379 : ∀ γ, w750543 (v232593 𝔥) (j γ) ∧ ∀ p q, w750543 (v232593 𝔥) fun τ => a γ τ p q
  rat : ∀ γ, ∃ (φ : 𝔥 ≃ₗ⁅ℚ⁆ 𝔥) (ψ : v460876 g ℝ →ₗ[ℝ] v460876 g ℝ), (∀ A : 𝔥, ψ (toR A.1) = toR (φ A).1) ∧
    ∀ τ ∈ v232593 𝔥, w040329 (a γ τ) = ψ (w040329 τ)
  w317477 : ∀ γ, ∀ τ ∈ v232593 𝔥, ‖j γ τ‖ ^ 2 * ν (a γ τ) = ν τ
  nu : w373012 𝔥 ν
  ker : {γ | ∀ τ ∈ v232593 𝔥, a γ τ = τ}.Finite
  up : w938593 𝔥 a
def w746268 (Γ : Subgroup G) : Set (w300491 g → ℂ) := {f | ∃ k : ℕ, w750543 (v232593 𝔥) f ∧
  (∀ γ ∈ Γ, ∀ τ ∈ v232593 𝔥, f (a γ τ) = j γ τ ^ k * f τ) ∧ ∃ C : ℝ, ∀ τ ∈ v232593 𝔥, ‖f τ‖ ^ 2 * ν τ ^ k ≤ C}
end

def w005369 : Prop := ∀ g (𝔥 : Lie g) τ₀, w668408 𝔥 τ₀ → (∀ f, w750543 (v232593 𝔥) f →
    AnalyticOn ℂ (fun τ : Fin g → Fin g → ℂ => f (Matrix.of τ)) {τ | Matrix.of τ ∈ v232593 𝔥}) ∧
  ∀ (ι : Type) (f : ι → w300491 g → ℂ), (∀ i, w750543 (v232593 𝔥) (f i)) →
    (∀ R : ℝ, ∃ u : ι → ℝ, Summable u ∧ ∀ i, ∀ τ ∈ v232593 𝔥, v594492 τ ≤ R → ‖f i τ‖ ≤ u i) →
      w750543 (v232593 𝔥) fun τ => ∑' i, f i τ
def w812411 : Prop := ∀ g (𝔥 : Lie g) (G : Type) [Group G] (a : G → w300491 g → w300491 g) j ν, w704127 𝔥 a j ν → ∀ Γ W,
  v556251 (v232593 𝔥) (w746268 𝔥 a j ν Γ) W ↔ v556251 (v232593 𝔥) (w414667 𝔥) W ∧ v609327 a Γ W = W
def w210211 : Prop := w005369 → w812411
def w963937 : Prop := ∀ g (𝔥 : Lie g) τ₀, w668408 𝔥 τ₀ →
  w194980 𝔥 (fun δ : w070671 𝔥 => v089970 δ.1.1) (fun δ τ => (den δ.1.1 τ).det) 1 ∧ ∀ Γ W,
    v556251 (v232593 𝔥) (w382262 𝔥 (fun δ : w070671 𝔥 => v089970 δ.1.1) (fun δ τ => (den δ.1.1 τ).det) 1 Γ) W ↔
      v556251 (v232593 𝔥) (w414667 𝔥) W ∧ v609327 (fun δ : w070671 𝔥 => v089970 δ.1.1) Γ W = W
def w770974 : Prop := w550012 → w812411 → w963937
def w446365 : Prop := ∀ g (𝔥 : Lie g) (G : Type) [Group G] (a : G → w300491 g → w300491 g) j w, w194980 𝔥 a j w →
  ∀ Λ : Subgroup G, Λ.FiniteIndex → w810138.F.w937705 (v232593 𝔥) (w382262 𝔥 a j w Λ) ∧ ∀ τ ∈ v232593 𝔥,
    w924622 (v232593 𝔥) (w382262 𝔥 a j w Λ) (w733592 𝔥 a Λ) (fun p q => ∃ γ ∈ Λ, q = a γ p) (w457948 𝔥 τ)
def w579039 : Prop := ∀ g (𝔥 : Lie g) (G : Type) [Group G] (a : G → w300491 g → w300491 g) j ν, w704127 𝔥 a j ν → w962158 𝔥 a →
  ∀ τ ∈ v232593 𝔥, w924622 (v232593 𝔥) (w746268 𝔥 a j ν ⊤) (w733592 𝔥 a ⊤) (fun p q => ∃ γ, q = a γ p) (w457948 𝔥 τ)
def w408297 : Prop := w812411 → w963937 → w446365 → w579039

namespace v748001
variable {n m : ℕ} {L : w148367 n} {J₀ : Fin n → ℝ} (c : v748001 L J₀ g m)
def w687699 (R : Type) [Field R] (x : Fin n → R) : v460876 g R := ∑ i, x i • (c.ρ i).map (Rat.cast : ℚ → R)
def v463679 (x : Fin n → ℝ) : v460876 g ℝ := (2 : ℝ) • c.w687699 ℝ x + ∑ k, c.t k • toR (c.z k)
def v674267 : Lie g := LieSubalgebra.lieSpan ℚ _ (Set.range c.ρ ∪ Set.range c.z)
def w878349 (τ : w300491 g) (x : Fin n → ℝ) : Prop := τ ∈ v232593 c.v674267 ∧ w810138.w040329 τ = c.v463679 x
def w696799 {Γ : Subgroup (GL (Fin n) ℤ)} (a : Γ → w300491 g → w300491 g) : Prop := ∀ γ τ x, c.w878349 τ x → c.w878349 (a γ τ) (w581521.v089970 γ.1 x)
end v748001
def v783589 (P : ∀ {g n m : ℕ} {L : w148367 n} {J₀ : Fin n → ℝ}, v748001 L J₀ g m → Prop) : Prop :=
  ∀ g n m (L : w148367 n) J₀ (c : v748001 L J₀ g m), J₀ ∈ w715738 L → P c

def w228005 : Prop := v783589 fun {_ n m L J₀} c => w668408 c.v674267 c.τ₀ ∧ c.w878349 c.τ₀ J₀ ∧ w293545 L J₀ = w457948 c.v674267 c.τ₀ ∧ (w825663 L ℚ).det ≠ 0 ∧
  (∀ A, A ∈ c.v674267 ↔ ∃ (x : Fin n → ℚ) (y : Fin m → ℚ), A = c.w687699 ℚ x + ∑ k, y k • c.z k) ∧
  ∀ (R : Type) [Field R] [CharZero R], Function.Injective (c.w687699 R) ∧ Function.Injective (ad L R) ∧ ∀ x y,
    c.w687699 R (ad L R x *ᵥ y) = c.w687699 R x * c.w687699 R y - c.w687699 R y * c.w687699 R x ∧
    ad L R (ad L R x *ᵥ y) = ad L R x * ad L R y - ad L R y * ad L R x ∧
    x ⬝ᵥ w825663 L R *ᵥ y = (ad L R x * ad L R y).trace ∧ (ad L R x)ᵀ * w825663 L R + w825663 L R * ad L R x = 0
def w188430 : Prop := v783589 fun {_ _ _ L J₀} c => ∀ τ ∈ v232593 c.v674267, ∃ x ∈ v202846 L J₀, c.w878349 τ x
def w242089 : Prop := v783589 fun {_ _ _ L J₀} c => ∀ x ∈ v202846 L J₀, ∃ τ, c.w878349 τ x
def w846000 : Prop := v783589 fun {g _ _ L J₀} c => ∃ (B : w300491 g → w196953 L J₀) (T : w196953 L J₀ → Fin g → Fin g → ℂ) (d : w196953 L J₀ → ℂ),
  (∀ p q, w750543 (v232593 c.v674267) fun τ => B τ p q) ∧ AnalyticOn ℂ T {F | ∃ x, w012146 L J₀ x F} ∧
  AnalyticOn ℂ d {F | ∃ x, w012146 L J₀ x F} ∧ ∀ τ x, c.w878349 τ x → w012146 L J₀ x (B τ) ∧
    (of (B c.τ₀))ᴴ * w825663 L ℂ * of (B τ) = (of (B c.τ₀))ᴴ * w825663 L ℂ * of (B c.τ₀) ∧
    ∀ F, w012146 L J₀ x F → of (T F) = τ ∧ ∃ u : Matrix _ _ ℂ, u.det ≠ 0 ∧ of F = of (B τ) * u ∧ d F = u.det
def w245590 : Prop := v783589 fun {g _ _ L J₀} c => ∀ B : w300491 g → w196953 L J₀, (∀ τ x, c.w878349 τ x → w012146 L J₀ x (B τ) ∧
    (of (B c.τ₀))ᴴ * w825663 L ℂ * of (B τ) = (of (B c.τ₀))ᴴ * w825663 L ℂ * of (B c.τ₀)) →
  w373012 c.v674267 fun τ => ‖((of (B τ))ᴴ * w825663 L ℂ * of (B τ)).det‖
def w148846 : Prop := v783589 fun {g n _ L J₀} c => ∀ (Γ : Subgroup (GL (Fin n) ℤ)) (a : Γ → w300491 g → w300491 g),
  (∀ γ ∈ Γ, w323984 L J₀ γ) → c.w696799 a → w938593 c.v674267 a ∧ {γ | ∀ τ ∈ v232593 c.v674267, a γ τ = τ}.Finite
def w992987 : Prop := v783589 fun {g n _ L J₀} c => ∀ (Γ : Subgroup (GL (Fin n) ℤ)) (a : Γ → w300491 g → w300491 g),
  v724242 L J₀ Γ → c.w696799 a → w962158 c.v674267 a
def w264206 : Prop := v783589 fun {g n _ L J₀} c => (∀ U : Submodule ℚ (Fin n → ℚ), (∀ x ∈ U, ∀ y ∈ U, ad L ℚ x *ᵥ y ∈ U) →
    ∃ 𝔨 ≤ c.v674267, ∀ τ x, c.w878349 τ x → (τ ∈ v232593 𝔨 ↔ x ∈ w581521.v232593 L J₀ U)) ∧
  (∀ 𝔨 ≤ c.v674267, (v232593 𝔨).Nonempty → ∃ U : Submodule ℚ (Fin n → ℚ), (∀ x ∈ U, ∀ y ∈ U, ad L ℚ x *ᵥ y ∈ U) ∧
    ∀ τ x, c.w878349 τ x → (τ ∈ v232593 𝔨 ↔ x ∈ w581521.v232593 L J₀ U)) ∧
  ∀ γ, w323984 L J₀ γ → ∃ (φ : c.v674267 ≃ₗ⁅ℚ⁆ c.v674267) (ψ : v460876 g ℝ →ₗ[ℝ] v460876 g ℝ), (∀ A : c.v674267, ψ (toR A.1) = toR (φ A).1) ∧
    ∀ x, c.v463679 (w581521.v089970 γ x) = ψ (c.v463679 x)
def w969954 : Prop := w005369 → w579039 → w228005 → w188430 → w242089 → w846000 → w245590 → w148846 → w992987 → w264206 → w789668

end w174642
