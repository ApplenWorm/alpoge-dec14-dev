module
public import P.M24752

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
namespace w883580.Field.v690086
open w357961

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def w974472 (R : ℕ) (τ₀ τ₁ : L ≃ₐ[ℚ] L) (r : ℕ) : L ≃ₐ[ℚ] L := if r + 1 = R then τ₀ else τ₁

structure v887503 (g : w566519) (n R : ℕ) (τ₀ τ₁ : L ≃ₐ[ℚ] L) (ϑ : ℝ) where
  S : ℕ → (L ≃ₐ[ℚ] L) → v088177 g
  l : ℕ → ℕ
  Lw : ℕ → ℕ
  w514851 : ∀ r τ' i, (S r τ').φ i = 1
  w079639 : ∀ r τ' i, (S r τ').f i ≤ n
  w559472 : ∀ τ' i, (S 0 τ').f i = 0
  w599225 : ∀ r < R, Real.exp ((Lw r : ℝ) * g.η) ≤ ϑ
  w239707 : ∀ r < R, ∀ i, (S (r + 1) (w974472 R τ₀ τ₁ r)).f i =
    (S r (w974472 R τ₀ τ₁ r)).f i + if l r ≤ i ∧ i < l r + Lw r then 1 else 0
  w875135 : ∀ r < R, ∀ τ', τ' ≠ w974472 R τ₀ τ₁ r → (S (r + 1) τ').f = (S r τ').f

def v887503.mono {g : w566519} {n R : ℕ} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {ϑ w769879 : ℝ} (C : v887503 g n R τ₀ τ₁ ϑ) (h : ϑ ≤ w769879) :
    v887503 g n R τ₀ τ₁ w769879 :=
  { C with w599225 := fun r hr => (C.w599225 r hr).trans h }

end w883580.Field.v690086
