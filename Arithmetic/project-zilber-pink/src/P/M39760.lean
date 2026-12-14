import P.M68704
import P.M61042
import P.M44627
import P.M58300
import P.M83473
import P.M97553

set_option autoImplicit false
noncomputable section
namespace w581521.w418758
open Matrix w260135
open w810138 (v460876 w300491 w613553 w040329 w814766 w499241)
open E (w870640)

section
variable {D : w063846} {g : ℕ} (y : w295602 D.n ℝ) (U : w508236 D.n) (ρ : w295602 D.n ℚ →ₗ[ℚ] v460876 g ℚ) (τ : w300491 g) (i : v460876 g ℚ)
abbrev w138673 : Subalgebra ℚ (v460876 g ℚ) := Algebra.adjoin ℚ (insert i (ρ '' U))
abbrev w413114 : Subalgebra ℚ (v460876 g ℚ) := Subalgebra.centralizer ℚ (insert i (ρ '' U))
abbrev w650785 (K : Type) [Field K] [CharZero K] : Submodule K (w295602 D.n K) :=
  Submodule.span K ((fun (x : w295602 D.n ℚ) j => (x j : K)) '' U)
def w413139 (m l : ℕ) [Fact l.Prime] : Set (v460876 g ℚ_[l]) := insert (w342685 _ i)
  ((fun x => (m : ℚ_[l]) • w541791 ρ _ x) '' {x ∈ w650785 U ℚ_[l] | ∀ j, x j ∈ PadicInt.subring l})
structure w254209 : Prop where
  dA : ∃ b b' : w613553 g × w613553 g → v460876 g ℚ, w015127 (w138673 U ρ i).toSubmodule b b'
  w523663 : ∀ a ∈ w413114 U ρ i, (∀ c ∈ w413114 U ρ i, (a * c).trace = 0) → a = 0
  w010438 : ∀ b ∈ w413114 U ρ i, w342685 ℝ b * w040329 τ = w040329 τ * w342685 ℝ b ∧ v201174 b ∈ w413114 U ρ i
  w648733 : ∀ (m l : ℕ) [Fact l.Prime], 0 < m → Algebra.adjoin ℚ_[l] (w413139 U ρ i m l) = w427540 ℚ_[l] (w138673 U ρ i)
structure w161820 (m M : ℕ) : Prop where
  un : w265173 y U ρ τ i
  pos : 0 < m
  int : ∀ (l : ℕ) [Fact l.Prime], ∀ x ∈ w413139 U ρ i m l, x ∈ w635444 l
  w757149 : ∀ (l : ℕ) [Fact l.Prime], l ∣ M → ∀ ⦃x⦄, x ∈ w702044 (w413139 U ρ i m l) → x ∈ w635444 l
structure w773707 where
  τ : w300491 g
  ρ' : w295602 D.n ℚ →ₗ[ℚ] v460876 g ℚ
  γ : (v460876 g ℚ)ˣ
  V : ∀ (l : ℕ) [Fact l.Prime], (v460876 g ℚ_[l])ˣ
  w : ∀ (l : ℕ) [Fact l.Prime], (w427199 D.n ℚ_[l])ˣ
  re : Real D U ρ' y τ
  en : ∀ b ∈ w413114 U ρ i, w342685 ℝ (γ.1 * b * γ⁻¹.1) * w040329 τ = w040329 τ * w342685 ℝ (γ.1 * b * γ⁻¹.1) ∧
    v201174 (γ.1 * b * γ⁻¹.1) = γ.1 * v201174 b * γ⁻¹.1
  int : ∀ (l : ℕ) [Fact l.Prime], ((V l).1 ∈ w635444 l ∧ (V l)⁻¹.1 ∈ w635444 l) ∧ (w l).1 ∈ w635444 l ∧ (w l)⁻¹.1 ∈ w635444 l
  vb : ∀ (l : ℕ) [Fact l.Prime], ∀ b ∈ w413114 U ρ i, (V l).1 * w342685 _ b = w342685 _ (γ.1 * b * γ⁻¹.1) * (V l).1
  w944199 : ∀ (l : ℕ) [Fact l.Prime], ∀ x ∈ w650785 U ℚ_[l], ((w l).1 *ᵥ x ∈ w650785 U ℚ_[l] ∧ (w l)⁻¹.1 *ᵥ x ∈ w650785 U ℚ_[l]) ∧
    (V l).1 * w541791 ρ _ x = w541791 ρ' _ ((w l).1 *ᵥ x) * (V l).1
def w108615 (r : ℕ) : Prop := ∀ a ∈ w823596 (w138673 U ρ i), ∀ z ∈ spectrum ℂ (w342685 ℂ a), w581013 r z
variable {y U ρ i} (c₁ c₂ : w773707 y U ρ i)
def w109292 {K : Type} [Field K] [CharZero K] (φ : v460876 g K) : Prop := (∀ x ∈ U, φ * w342685 K (c₁.ρ' x) = w342685 K (c₂.ρ' x) * φ) ∧
  ∀ b ∈ w413114 U ρ i, φ * w342685 K (c₁.γ.1 * b * c₁.γ⁻¹.1) = w342685 K (c₂.γ.1 * b * c₂.γ⁻¹.1) * φ
def v162158 (T φ : v460876 g ℚ) : Prop := w109292 c₁ c₂ φ ∧ ∀ ψ, w109292 c₂ c₁ ψ → (ψ * φ).trace = (ψ * T).trace
def w849999 (l : ℕ) [Fact l.Prime] : Prop := ∃ χ : (v460876 g ℚ_[l])ˣ, w109292 c₁ c₂ χ.1 ∧ χ.1 ∈ w635444 l ∧ χ⁻¹.1 ∈ w635444 l
end
def w480281 (P : ∀ {D : w063846} {g : ℕ}, w295602 D.n ℝ → w508236 D.n → (w295602 D.n ℚ →ₗ[ℚ] v460876 g ℚ) → w300491 g → v460876 g ℚ → ℕ → Prop) : Prop :=
  ∀ (D : w063846) g, ∃ c : ℕ, ∀ y U ρ τ i, @P D g y U ρ τ i c

def w443054 : Prop := ∀ (D : w063846) g U ρ y (τ : w300491 g), Real D U ρ y τ → ∀ x ∈ w398963 U,
  (w541791 ρ ℝ x)ᵀ * w814766 τ = -(w814766 τ * w541791 ρ ℝ (L.w178655 D.L y *ᵥ x)) ∧
    w040329 τ * w541791 ρ ℝ x - w541791 ρ ℝ x * w040329 τ = (2 : ℝ) • w541791 ρ ℝ (ad D.L ℝ y *ᵥ x)
def w590087 : Prop := w480281 fun y U ρ τ i _ => w265173 y U ρ τ i → w254209 U ρ τ i
def w090680 : Prop := w480281 fun {D g} y U ρ τ i _ => w265173 y U ρ τ i → ∀ ρ' (τ' : w300491 g) i', Real D U ρ' y τ' → i' * i' = -1 →
  (∀ x ∈ U, i' * ρ' x = ρ' x * i') → ∃ α : v460876 g ℚ →ₗ[ℚ] v460876 g ℚ, α 1 = 1 ∧ α i = i' ∧ (∀ x ∈ U, α (ρ x) = ρ' x) ∧
    ∀ a ∈ w138673 U ρ i, ∀ b ∈ w138673 U ρ i, α (a * b) = α a * α b
def w035661 : Prop := w480281 fun y U ρ τ i _ => w265173 y U ρ τ i → ∀ r, w082618 U ρ r → w108615 U ρ i (2 * r)
def w983492 : Prop := w480281 fun {_ g} y U ρ τ i m => w265173 y U ρ τ i → ∀ M, 0 < M →
  ∃ ρ', ∃ τ' : w300491 (4 * Fintype.card (w613553 g)), ∃ i', w161820 y U ρ' τ' i' m M ∧ ∀ r, w082618 U ρ r → w082618 U ρ' r
def w563263 (S : w911996) : Prop := w480281 fun {D _} y U ρ τ i c => w265173 y U ρ τ i → ∀ k, (S.C D).w231743 k y → ∃ k₁ : w870640, k ≤ k₁ ∧
  FiniteDimensional ℚ k₁ ∧ Module.finrank ℚ k₁ ≤ c * Module.finrank ℚ k ∧ ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k₁, σ a = a) →
    ∃ (d : w773707 y U ρ i) (v : _), w810138.w180751 σ τ d.τ v
def v508713 : Prop := w480281 fun {D _} y U ρ τ i c => ∀ m M N, w161820 y U ρ τ i m M → D.v699124 U N → ∀ (c₁ c₂ : w773707 y U ρ i) (l : ℕ)
  [Fact l.Prime], ¬l ∣ c.factorial * m * N → ∀ T, w914793 T → ∃ φ, v162158 c₁ c₂ T φ ∧ w342685 ℚ_[l] φ ∈ w635444 l
def w007594 : Prop := w480281 fun {_ g} y U ρ τ i c => w265173 y U ρ τ i → ∃ f : w773707 y U ρ i → Fin c, ∀ c₁ c₂, f c₁ = f c₂ →
  (∃ φ : (v460876 g ℚ)ˣ, w109292 c₁ c₂ φ.1) ∧ ∀ φ, w109292 c₁ c₂ φ → w342685 ℝ φ * w040329 c₁.τ = w040329 c₂.τ * w342685 ℝ φ
def w380002 : Prop := w480281 fun {_ g} y U ρ τ i c => ∀ m M, w161820 y U ρ τ i m M → ∀ (l : ℕ) [Fact l.Prime], l ∣ M →
  (∃ f : w773707 y U ρ i → Fin c, ∀ c₁ c₂, f c₁ = f c₂ → (∃ φ : (v460876 g ℚ)ˣ, w109292 c₁ c₂ φ.1) → w849999 c₁ c₂ l) ∧
    ∀ r, w108615 U ρ i r → ∀ (c₁ c₂ : w773707 y U ρ i) T φ, w849999 c₁ c₂ l → w914793 T → v162158 c₁ c₂ T φ →
      w342685 ℚ_[l] (((c.factorial * r : ℕ) : ℚ) • φ) ∈ w635444 l

end w581521.w418758
