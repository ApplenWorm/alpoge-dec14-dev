import P.M43630

set_option autoImplicit false
noncomputable section
namespace w581521.w608183
open Matrix NumberField
open L (w954675 w178655)
open w692049 (w962158)
open E (w870640)
open w209888 (w525304 v208099 w570455 w816164 v523025 w934757 w397177 w460300 w518530 w811879)
open w926680 (w871141 w770535)
open W (w039537 w093127)

def w670450 {D : w063846} {Γ : Type} [Group Γ] (ρ : Γ → ℕ → w427199 D.n ℤ) {l : ℕ} [Fact l.Prime] (ϱ : Γ →* w872068 D.n l) : Prop :=
  ∀ g, ϱ g ∈ w513889 D.L l ∧ ∀ N : ℕ, 0 < N → w779333 (w972854 l) ‖(N : ℚ_[l])‖ ((ϱ g).1 - w622489 _ (ρ g N))
def w719631 : Prop := ∀ (D : w063846) (Γ : Type) [Group Γ] ρ (l : ℕ) [Fact l.Prime] (v : v921748 l), v208099 D ρ → ∃ ϱ : Γ →* w872068 D.n l, w670450 ρ ϱ ∧
  ∀ g, w320304 v (ϱ g) ∈ w943703 D.L v.toVal 1 ∧ ∀ U, (w570455 U (ρ g) → ∀ a ∈ v015092 U, w320304 v (ϱ g) ∈ v817048 a) ∧
    (v743419 (ρ g) U U → ∀ a ∈ v015092 U, (w320304 v (ϱ g)).1 *ᵥ a ∈ v015092 U) ∧ ∀ (D' : w063846) ρ' (w457498 : Γ →* w872068 D'.n l) β, w670450 ρ' w457498 →
      w234091.w693517 (ρ g) (ρ' g) U β β → ∀ a ∈ v015092 U, (w320304 v (w457498 g)).1 *ᵥ w871141 β *ᵥ a = w871141 β *ᵥ (w320304 v (ϱ g)).1 *ᵥ a
def v419327 {D D' : w063846} (i : w231743 D D') {Γ : Type} [Group Γ] (ρ : Γ → ℕ → w427199 D.n ℤ) (ρ' : Γ → ℕ → w427199 D'.n ℤ) : Prop := v208099 D ρ ∧
  ((∀ g, w570455 i.𝔱 (ρ g)) ∨ (∀ g, w570455 i.w123008 (ρ g)) ∨ (v208099 D' ρ' ∧
    ∀ g, v743419 (ρ g) i.U i.U ∧ w570455 (w525304 D i.U i.t) (ρ g) ∧ w234091.w693517 (ρ g) (ρ' g) i.U i.β i.β))
def v132881 {D D' : w063846} {i : w231743 D D'} {c q : ℕ} {s : w329807 i c q} (τ : w445784 s) (l : w682678) : Subgroup (GL (Fin D.n) ℂ) :=
  G D.L ℂ ⊓ v888293 (Set.range fun σ : ℂ ≃+* ℂ => i.e.map σ) ⊓ (⨅ a ∈ v015092 (w525304 D i.U i.t), v817048 a) ⊓ w646443 D.L (τ.v l).toVal τ.h (τ.r l)
def w518069 : Prop := w159674 fun C D _ i _ _ s => ∀ τ : w445784 s, ∀ l ∈ τ.𝓛, ∀ (Γ : Type) [Group Γ] ρ ρ' (ϱ : Γ →* w872068 D.n l), v419327 i ρ ρ' →
  w670450 ρ ϱ → let Γ₁ := (v132881 τ l).comap ((w320304 (τ.v l)).comp ϱ); Γ₁.index ≠ 0 ∧ Γ₁.index ≤ C
def w879276 : Prop := w189009 fun _ D _ _ _ _ _ τ _ C _ q₁ κ => ∀ l ∈ τ.𝓛, ∀ k ∈ w943703 D.L (w972854 l) (l.1 ^ (C * q₁.factorization l))⁻¹,
  w320304 (τ.v l) k ∈ v132881 τ l → ∀ k₁ ∈ G κ.D₁.L ℚ_[l], k₁.1 = κ.b.ext _ k.1 → k₁ ∈ κ.g.P l
def w409836 : Prop := ∀ C₃ : ℕ, w189009 fun k D _ i _ _ _ τ _ _ _ q₁ κ => ∃ 𝒢, (∀ R : Finset _, ↑R ⊆ κ.g.w421579 →
    (∀ q ∈ κ.g.w421579, ∃ q' ∈ R, q'⁻¹ * q ∈ κ.g.Γ.map w858857) → w397177 κ.g.Γ κ.M (κ.b.v159054 R) 𝒢) ∧
  ∀ (Γ : Type) [Group Γ] ρ, v208099 D ρ → (∀ l ∈ τ.𝓛, ∀ ϱ : Γ →* w872068 D.n l, w670450 ρ ϱ →
      let Γ₁ := (v132881 τ l).comap ((w320304 (τ.v l)).comp ϱ); Γ₁.index ≠ 0 ∧ Γ₁.index ≤ C₃) → ∃ Γ₁ : Subgroup Γ, Γ₁.index ≠ 0 ∧
    Γ₁.index ≤ (q₁ * i.N.divisors.card) ^ k ∧ ∀ g ∈ Γ₁, (ρ g (κ.M ^ 3)).map (Int.cast : ℤ → ZMod (κ.M ^ 3)) ∈ 𝒢
def w765474 : Prop := w671555 fun {_ D₁ _ _ q} b => ∀ Γ (M n : ℕ) (R : Finset (w476069 D₁.n)) (X : ℝ), D₁.n ≤ n → w816164 D₁ Γ M →
  (∀ a ∈ R, a ∈ Q D₁ ∧ w962158 M a.1) → 2 ≤ X → q ≤ X → Real.log M ≤ X → Real.log R.card ≤ X → w460300 Γ M (b.v159054 R) n X

def v840495 (D : w063846) (x : w295602 D.n ℝ) (g : w476069 D.n) : ℝ := (w178655 D.L x * w093127 g⁻¹.1 * w178655 D.L x * w093127 g.1).trace
def w513712 : Prop := ∀ (D : w063846) (g : w476069 D.n) (π π₀ θ : w427199 D.n ℂ), ∀ x ∈ D.X, w954675 D.L g.1 → θ = (w178655 D.L x).map (↑) →
  (∀ a ∈ [π, π₀], a * a = a ∧ aᴴ * w825663 D.L ℂ = w825663 D.L ℂ * a ∧ (θ * a = a ∨ θ * a = -a)) →
  let ξ := (π * w871141 g.1 * π₀ * w871141 g⁻¹.1).trace; ‖ξ‖ ≤ v840495 D x g ∧ (ξ = 0 → π * w871141 g.1 * π₀ = 0)
def w268837 : Prop := ∀ n, ∃ c : ℕ, ∀ D : w063846, D.n ≤ n → ∀ y ∈ D.X, ∀ g : w476069 D.n, D.Hom D g.1 →
  (w770535 D y (w039537 g.1 y - y) ≤ 1 → ∀ j ≤ n, v840495 D y (g ^ j) ≤ c) ∧ ∀ Z : ℕ, g ∈ (D.w499190 3).map w858857 →
    (Z + (w825663 D.L ℤ).det.natAbs + 2) ^ c * w770535 D y (w039537 g.1 y - y) < 1 → ∃ a, IsNilpotent (ad D.L ℚ (w684624 a)) ∧
      ad D.L ℚ (w684624 a) ∈ Submodule.span ℚ {A | ∃ j ≤ n, A = (g ^ j).1} ∧ Z * w770535 D y (w729349 (w684624 a)) < 1 ∧ (a = 0 → g = 1)
section
variable {D D' : w063846} {i : w231743 D D'} {c q c₁ C C' q₁ : ℕ} {s : w329807 i c q} {τ : w445784 s} (κ : w886229 τ c₁ C C' q₁)
def w886229.x' : w295602 κ.D₁.n ℝ := w039537 (w622489 ℚ κ.b.ι) i.x'
def w886229.w062698 (q₂ : ℕ) (a : w476069 κ.D₁.n) : Prop := a ∈ Q κ.D₁ ∧ 0 < q₂ ∧ ∀ l : w682678, (l ∉ τ.𝓛 → w488775 (w972854 l) ‖(q₂ : ℚ_[l])‖⁻¹ (w733344 l a)) ∧
  (l ∈ τ.𝓛 → ∃ k ∈ κ.g.P l, (k * κ.g.t l)⁻¹ * w733344 l a ∈ κ.g.K' l)
def w886229.w563048 (A : w427199 κ.D₁.n ℚ) : Prop := ∀ j, ad D.L ℂ (s.R'.z j) * i.e ≠ 0 → ∀ a ∈ v015092 i.w123008,
  (s.R'.π j * κ.b.J' * w871141 A * κ.b.J) *ᵥ a = 0
end
def w697220 : Prop := w189009 fun k D _ i _ _ s τ _ _ _ q₁ κ => ∀ q₂ a a', κ.w062698 q₂ a → κ.w062698 q₂ a' → ∀ j, s.R'.z j ∈ lo D.L (-τ.hw) (-1) →
  ∀ l ∈ τ.𝓛, ∀ σ : ℂ ≃+* ℂ, let ξ := (τ.v l).ν (σ (s.R'.π j * κ.b.J' * w871141 (a * a'⁻¹).1 * κ.b.J * (1 - ∑ j, s.R'.π j) * κ.b.J' *
      w871141 (a * a'⁻¹)⁻¹.1 * κ.b.J).trace * q₁ ^ k)
    ξ ≤ l.1 ^ (8 * τ.a l) ∧ ((¬ ∃ ρ, (τ.v l).v821721 ρ ∧ w822690 i.F σ ρ) → ξ ≤ 1 ∧
      (w822690 (s.L ⊔ s.L') σ (.refl ℂ) → ξ ≤ max (τ.r l) (l.1 ^ τ.a l)⁻¹))
def w718370 : Prop := w189009 fun k _ _ i c _ _ τ _ _ _ q₁ κ => 20 * c ^ 6 ≤ Module.finrank ℚ i.F → ∀ (q₂ H : ℕ) a a', κ.w062698 q₂ a → κ.w062698 q₂ a' →
  v840495 κ.D₁ κ.x' (a * a'⁻¹) ≤ H → (q₁ + q₂ + H) ^ k < τ.N → κ.w563048 (a * a'⁻¹).1
def w676976 : Prop := w189009 fun k _ _ i _ _ _ _ _ _ _ _ κ => ∀ N : ℕ, 0 < N →
  {A | ∃ d ∈ Q κ.D₁, w962158 N d.1 ∧ κ.w563048 d.1 ∧ A = w871141 d⁻¹.1 * κ.b.J * i.e}.encard ≤ ((2 * N.divisors.card) ^ k : ℕ)
def w250134 : Prop := w189009 fun k _ _ _ _ _ _ _ _ _ _ q₁ κ => ∀ (q₂ : ℕ) a y y', κ.w062698 q₂ a → y' = a.1 *ᵥ w684624 y →
  IsNilpotent (ad κ.D₁.L ℚ y') → κ.w563048 (ad κ.D₁.L ℚ y') → (q₁ + q₂) ^ k * w770535 κ.D₁ κ.x' (w729349 y') < 1 → y = 0
def w830746 : Prop := w189009 fun k _ _ i c _ _ τ _ _ _ q₁ κ => 20 * c ^ 6 ≤ Module.finrank ℚ i.F → ∀ (E Z r : ℕ) (R R' : Finset _), R' ⊆ R →
  κ.g.v405171 R' → (q₁ + E) ^ k < τ.N → (q₁ + E) ^ k ≤ Z → r * ((q₁ + E) * i.N.divisors.card) ^ k ≤ R'.card →
  w934757 κ.g.Γ κ.M (κ.b.v159054 R) i.p i.p' E Z r i.x'
def w170018 : Prop := ∀ S, w926680.w926431 S → w950166 → w034446 → w541794 → w486235 → w790667 → w765474 → w518069 → w409836 → w830746 → w749718 → w811879
end w581521.w608183
