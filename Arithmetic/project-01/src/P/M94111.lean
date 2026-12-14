import P.M45727

set_option autoImplicit false
namespace w848704
open MvPolynomial
variable {k : Type} [Field k] {N d : ℕ}

def w201436.v661921 (f : w201436 k N d) : Prop := ∀ (j M : ℕ) (θ : w201436 k M (d ^ j)) (Γ : Set (Fin (N + 1) ⊕ Fin (M + 1) → k)), 1 ≤ j → w052667 Γ →
  (∀ p ∈ Γ, Sum.elim (f.v987712^[j] (p ∘ Sum.inl)) (θ.v987712 (p ∘ Sum.inr)) ∈ Γ) → (· ∘ Sum.inl) '' Γ = {x | x ≠ 0} → dim Γ = N + 2 →
    dim ((· ∘ Sum.inr) '' Γ) = 1 ∨ dim ((· ∘ Sum.inr) '' Γ) = N + 1
def w201436.w256913 (f : w201436 k N d) : Prop := ∀ h : MvPolynomial (Fin (N + 1)) k, h ≠ 0 → ∃ (n e : ℕ) (Q P P' : MvPolynomial (Fin (N + 1)) k),
  Q.IsHomogeneous e ∧ Irreducible Q ∧ Irreducible P ∧ Irreducible P' ∧ ¬ P ∣ h ∧ ¬ P' ∣ h ∧ P' ∣ (bind₁ f.F)^[n] Q ∧
    multiplicity P' ((bind₁ f.F)^[n] Q) < multiplicity P ((bind₁ f.F)^[n] Q)
def w201436.w567051 (f : w201436 k N d) (Y : Set (Fin (N + 1) → k)) : Prop :=
  ∃ (a b : ℕ) (X : Set (Fin (N + 1) → k)), 1 ≤ b ∧ w667230 X ∧ dim X ≤ N ∧ f.v987712^[b] '' X = X ∧ f.v987712^[a] '' Y ⊆ X

def w385674 : Prop := ∀ (N d : ℕ) (f : w201436 ℂ N d), 2 ≤ d → f.v661921 → f.w256913 → ∀ Y, w667230 Y → dim Y ≤ N → w486858 f.w946676 Y → f.w567051 Y

end w848704
