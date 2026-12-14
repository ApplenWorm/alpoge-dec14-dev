import P.M45727

set_option autoImplicit false
noncomputable section
namespace w848704
open MvPolynomial
variable {N d : ℕ}

def w201436.v930451 (f : w201436 ℂ N d) (Y : Set (Fin (N + 1) → ℂ)) : Prop := ∃ a b : ℕ, a < b ∧ f.v987712^[b] '' Y = f.v987712^[a] '' Y
def v466447 (Y : Set (Fin (N + 1) → ℂ)) (x : Fin (N + 1) → ℂ) : Set (Fin (N + 1) → ℂ) :=
  {v | ∀ P : MvPolynomial (Fin (N + 1)) ℂ, (∀ y ∈ Y, eval y P = 0) → ∑ i, eval x (pderiv i P) * v i = 0}
def w201436.w394446 (f : w201436 ℂ N d) (Y : Set (Fin (N + 1) → ℂ)) : Set (Fin (N + 1) → ℂ) :=
  {x | ∃ a b : ℕ, a < b ∧ (∃ c : ℂ, f.v987712^[b] x = c • f.v987712^[a] x) ∧ Function.Bijective (fderiv ℂ f.v987712^[b] x) ∧
    fderiv ℂ f.v987712^[b] x '' v466447 Y x = fderiv ℂ f.v987712^[a] x '' v466447 Y x}
def w831937 : Prop := ∀ (N d : ℕ) (f : w201436 ℂ N d), 2 ≤ d → ∀ Y, w667230 Y →
  (w486858 (f.w394446 Y) Y ↔ f.v930451 Y ∧ ∀ n, ∃ x ∈ Y, Function.Bijective (fderiv ℂ f.v987712^[n] x))
def w201436.w036484 (f : w201436 ℂ N d) (Y : Set (Fin (N + 1) → ℂ)) : Prop :=
  ∃ (n j M : ℕ) (θ : w201436 ℂ M (d ^ j)) (B : Set (Fin (M + 1) → ℂ)) (H : v178736 θ B) (Γ : Set (Fin (N + 1) ⊕ Fin (M + 1) → ℂ)),
    1 ≤ j ∧ w052667 Γ ∧ (∀ p ∈ Γ, Sum.elim (f.v987712^[j] (p ∘ Sum.inl)) (θ.v987712 (p ∘ Sum.inr)) ∈ Γ) ∧ (· ∘ Sum.inr) '' Γ = B ∧
    dim Γ = dim ((· ∘ Sum.inl) '' Γ) + 1 ∧ f.v987712^[n] '' Y ⊆ (· ∘ Sum.inl) '' Γ ∧ ∀ m > 0, ∀ c : ℂ, H.φ ^ m ≠ c • 1
def w870039 : Prop := ∀ (N d : ℕ) (f : w201436 ℂ N d), 2 ≤ d → ∀ Y, w667230 Y → w486858 f.w946676 Y → f.v930451 Y ∨ f.w036484 Y

end w848704
