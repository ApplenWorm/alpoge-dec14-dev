import P.M99664
import P.M83346
set_option autoImplicit false
noncomputable section
namespace w419881
open MvPolynomial w848704
section w395860
variable {k : Type} [Field k] {ι : Type} {N d : ℕ}
def v074912 (σ : ℕ) (a : k) : Prop :=
  ∃ p : Polynomial ℤ, p ≠ 0 ∧ p.natDegree ≤ σ ∧ (∀ i, (p.coeff i).natAbs ≤ σ) ∧ Polynomial.aeval a p = 0
def w024526 (σ : ℕ) (A : MvPolynomial ι k) : Prop := A.totalDegree ≤ σ ∧ ∀ m, v074912 σ (A.coeff m)
def v686540 (σ : ℕ) (Y : Set (Fin (N + 1) → k)) : Prop := ∃ W : Set (MvPolynomial (Fin (N + 1)) k),
  (∀ A ∈ W, w024526 σ A ∧ ∃ e, A.IsHomogeneous e) ∧ Y = {x | x ≠ 0 ∧ ∀ A ∈ W, eval x A = 0}
def w658092 (σ : ℕ) (f : w201436 k N d) : Prop := N ≤ σ ∧ 2 ≤ d ∧ ∀ i, w024526 σ (f.F i)
def w149864 (f : w201436 k N d) (n : ℕ) : Set (Fin (N + 1) → k) :=
  {x | ∃ a b : ℕ, a < b ∧ b ≤ n ∧ ∃ c : k, f.v987712^[b] x = c • f.v987712^[a] x}
end w395860
def v690086 : Prop := ∃ G T : ℕ → ℕ, Computable G ∧ Computable T ∧
  ∀ (σ N d : ℕ) (f : w201436 w687479 N d) (Y : Set (Fin (N + 1) → w687479)), w658092 σ f → v686540 σ Y →
    let Z := v954721 (G σ) (Y ∩ w149864 f (T σ))
    v686540 (G σ) Z ∧ Z ⊆ Y ∧ w486858 f.w946676 Z ∧ Y ∩ f.small (1 / (G σ + 1)) ⊆ Z
def v232118 : Prop := ∃ G T : ℕ → ℕ, Computable G ∧ Computable T ∧
  ∀ (σ N d : ℕ) (f g : w201436 w687479 N d) (Y : Set (Fin (N + 1) → w687479)), w658092 σ f → w658092 σ g → v686540 σ Y →
    let Z := v954721 (G σ) (Y ∩ w149864 f (T σ) ∩ w149864 g (T σ))
    Z ⊆ Y ∧ w486858 (f.w946676 ∩ g.w946676) Z ∧ Y ∩ f.small (1 / (G σ + 1)) ∩ g.small (1 / (G σ + 1)) ⊆ Z
def v419420 : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ (σ N d : ℕ) (f : w201436 ℂ N d), w658092 σ f → f.v992012 σ (G σ)
def w209440 : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ (σ : ℕ) (f : w396564.w509195 w687479) (P : w396564.v921748 w687479), (∀ i, w024526 σ (f (X i))) → w024526 σ P →
  w396564.w632861 f → Irreducible P →
    (∃ (s : w396564.w509195 w687479) (l : ℕ), 0 < l ∧ l ≤ G σ ∧ w396564.v957260 s ≤ G σ ∧ s * s = 1 ∧ s * f ^ l * s = (f ^ l)⁻¹ ∧
      Function.fixedPoints (w396564.v089970 s) = w396564.w430761 P) ∨
    ∀ x ∈ w396564.small f (1 / (G σ + 1)) ∩ w396564.w430761 P, ∃ n, 0 < n ∧ n ≤ G σ ∧ (w396564.v089970 f)^[n] x = x
end w419881
