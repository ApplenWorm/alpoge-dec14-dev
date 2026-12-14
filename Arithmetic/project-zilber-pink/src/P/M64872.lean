import P.M80093

set_option autoImplicit false
noncomputable section
namespace w581521.w380013
open Matrix w063846

def v516306 {n : ℕ} (F : Type) [Field F] [CharZero F] (a : w295602 n ℚ) : w295602 n F := fun i => (a i : F)
def w769829 {n : ℕ} (F : Type) [Field F] [CharZero F] (U : w508236 n) : Submodule F (w295602 n F) :=
  Submodule.span F ((fun x i => (x i : F)) '' (U : Set (w295602 n ℚ)))
def w868536 : Prop := ∀ (D : w063846), ∀ y ∈ D.X, ∀ d δ (F : Type) [Field F] [CharZero F], w933418.w940399 D D d δ → w933418.v159054 δ y = y →
  w294958 D.L (δ.map (Rat.cast : ℚ → F)) → (∀ m : ℕ, 0 < m → ∀ a b, δ ^ m *ᵥ a = a → δ ^ m *ᵥ b = b → ad D.L ℚ a *ᵥ b = 0) →
  ∃ 𝔱, w871026 D 𝔱 y ∧ ∀ m : ℕ, 0 < m → (∀ a, δ ^ m *ᵥ a = a ↔ a ∈ 𝔱) ∧ ∀ x, ∃ a ∈ 𝔱, ∃ z, x = a + (δ ^ m - 1) *ᵥ z
def w113618 : Prop := ∀ n l (H : w692049.w555103 n l), w476069.Std H → ∀ (F : Type) [Field F] [CharZero F], ∀ t ∈ w476069.T H (⊤ : Subring F),
  (∀ i, H.wt i ≠ 0 → ∀ m : ℕ, 0 < m → t i i ^ m ≠ 1) → ∀ g ∈ w476069.G H ⊤ (⊤ : Subring F), g * t = t * g → g ∈ w476069.T H ⊤
def w345119 : Prop := ∀ (D : w063846) 𝔱 x, w871026 D 𝔱 x → ∃ t ∈ 𝔱, ∀ (F : Type) [Field F] [CharZero F] (g : w427199 D.n F), Lie.v298013 D.L g →
  (∀ a ∈ 𝔱, g *ᵥ v516306 F a = v516306 F a) → g ∈ Algebra.adjoin F {ad D.L F (v516306 F t)}
def w870908 : Prop := ∀ (D : w063846) U y 𝔱 x ρ, D.w668408 U y → (∃ a ∈ U, ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ U) → w871026 D 𝔱 x → w036862 D 𝔱 ρ →
  (∀ m : ℕ, 0 < m → ∀ a, ρ ^ m *ᵥ a = a → a ∈ 𝔱) → ∀ (F : Type) [Field F] [CharZero F] (a g : w427199 D.n F), Lie.v298013 D.L a →
  ρ.map Rat.cast * a = a * g → (∀ z ∈ U, g *ᵥ v516306 F z ∈ w769829 F U) → ∀ z ∈ 𝔱, a⁻¹ *ᵥ v516306 F z ∈ w769829 F U
def w889314 : Prop := ∀ (D : w063846) (F : Type) [Field F] [CharZero F] (g A : w427199 D.n F) (h : w295602 D.n F), w294958 D.L g → w744042 (ad D.L F h) →
  (∀ b b', ad D.L F h *ᵥ b = 0 → ad D.L F h *ᵥ b' = 0 → ad D.L F b *ᵥ b' = 0) → ad D.L F h * A = 0 →
  (∀ v, (g - 1) ^ D.n *ᵥ v = 0 → A *ᵥ v = 0 → v = 0) → ∀ a b, g *ᵥ a = a → g *ᵥ b = b → ad D.L F a *ᵥ b = 0
def w034212 : Prop := ∀ (D : w063846) (l : ℕ) [Fact l.Prime] (g : w427199 D.n ℚ_[l]), 2 < l → Lie.v298013 D.L g →
  (∀ i j, ‖(g - 1) i j‖ ≤ ‖(l : ℚ_[l])‖ ∧ ‖g⁻¹ i j‖ ≤ 1) → ∃ a, ad D.L _ a ∈ Algebra.adjoin ℚ_[l] {g} ∧
    ∀ z, ad D.L _ a *ᵥ z = 0 ↔ g *ᵥ z = z
def w421698 : Prop := ∀ (D : w063846) (C : D.v410370) σ y u U, C.w180751 σ y y u → D.w668408 U y → v743419 u U U

end w581521.w380013
