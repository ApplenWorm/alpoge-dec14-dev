import P.M11866
import P.M26497
import P.M31581

set_option autoImplicit false
noncomputable section
namespace w399838.Q
open w581521 w581521.w063846 Matrix MvPolynomial

def w290879 {B κ : Type} (b : ℕ) (X : Set B) (θ : B → κ → ℂ) (S : Set B) : Prop :=
  ∃ 𝒢 : Set (MvPolynomial κ ℂ), (∀ P ∈ 𝒢, v071449 b P) ∧ S = {y ∈ X | ∀ P ∈ 𝒢, ∀ s : ℂ, eval (s • θ y) P = 0}
variable (F : ℕ → ℕ)
def w441269 : Prop := ∀ (D : w063846) R U, w224615 D R → w424436.w496833 R U → D.Sub U → (v232593 D.L D.y₀ U).Nonempty → ∃ (H : w063846) (α : _) (z : _),
  w224615 H (F R) ∧ w599178 (F R) α ∧ w436018 ℝ (F R) z ∧ w271790 H D α z ∧ v232593 D.L D.y₀ U = (w343542 α *ᵥ · + z) '' H.X
def w588512 : Prop := w189009 fun D C M R => ∀ Γ, D.w499190 M ≤ Γ → Γ ≤ D.w499190 1 → ∀ S, w571007 D.L D.y₀ Γ R S → w290879 (F R) D.X (C.θ M) S
def w937554 : Prop := w189009 fun D C M R => ∃ a ≤ F R, ∃ (r : ℕ) (θ' : Fin r → w196953 D.L D.y₀ → ℂ) (ζ' : ℂ),
  C.ζ M ∈ IntermediateField.adjoin ℚ {ζ'} ∧ v827334 D.L D.y₀ θ' M (F R) ζ' ∧ w399838.F.w534253 D (C.θ M) θ' ζ' a ∧
    ∀ b S, w524132 b → w290879 b D.X (C.θ M) S → w838303 D.L D.y₀ θ' (A 9 b) S
def w720146 : Prop := ∀ (D : w063846) M Γ, 0 < M → D.w499190 M ≤ Γ → Γ ≤ D.w499190 1 → ∀ S V W, w061664 D.L D.y₀ Γ V W →
  IsLeast {S | w733592 D.L D.y₀ Γ S ∧ W ⊆ S} S → v005280 D.L D.y₀ Γ W (V ∩ S)
def w974839 : Prop := ∀ F, w265480 F → w424436.w744042 F → w424436.w287672 F → w441269 (w733626 F)
def w679081 : Prop := ∀ F, w886645 F → w883958 F → w441269 F → w588512 (w733626 F)
def w424917 : Prop := w399838.F.w007567 → w399838.F.w662694 → w720146 → ∀ F, w290201 F → w937554 F → w588512 F → v531393

end w399838.Q
