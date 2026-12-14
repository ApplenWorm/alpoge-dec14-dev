import P.M38413

set_option autoImplicit false
noncomputable section
namespace w581521.w933418
open Matrix

variable {p : ℕ} [Fact p.Prime] {v : v921748 p} {D : w063846} {C : D.v410370} {s : v088177}
def w788159 (D : w063846) (r m : ℕ) (U : w508236 D.n) (α : w427199 D.n ℚ) : Prop := (∃ j, w940399 D D (r ^ j) α) ∧ Eqv r m α 1 ∧ (∀ x ∈ U, α *ᵥ x ∈ U) ∧
  ∀ a, (∀ x ∈ U, ad D.L ℚ a *ᵥ x = 0) → α *ᵥ a = a
def w164906 (𝒜 : ∀ M, Set (w289150 v C s M)) (r m : ℕ) (c : w295602 D.n ℝ) (𝔱 : w508236 D.n) : Prop := ∀ M, M.Coprime p → ∀ a ∈ 𝒜 (3 * M),
  ∀ U, U = ⊤ ∨ w014786 c 𝔱 U → ∀ x, ∀ y ∈ D.v460018 U c, ∀ E (n : ℕ) (b : Fin n → v.V) (h : Fin n → a.R), a.w662836 x y E →
    IsUnit (∑ l, b l * x (h l)) → ∃ α x' E', w788159 D r m U α ∧ a.w662836 x' (v159054 α c) E' ∧ IsUnit (∑ l, b l * x' (h l))
def w412132 (𝒜 : ∀ M, Set (w289150 v C s M)) : Prop := ∀ M, ∀ a ∈ 𝒜 M, ∀ c ∈ 𝒜 M, ∀ η g x y E, Over c a η g 1 →
  a.w662836 (RingHom.comp x η) y E → ∃ E', c.w662836 x y E'

end w581521.w933418
