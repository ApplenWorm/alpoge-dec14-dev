import P.M92971
import P.M57616
import P.M90883
import P.M34253
import P.M10333
import P.M26042
import P.M55993
import P.M73753
import P.M07877
set_option autoImplicit false
set_option linter.unusedVariables false
open MvPolynomial IntermediateField w955610 E291425 w930540 w077334.w618655
open Fintype (card)
open scoped ENNReal Classical
noncomputable section
namespace w756626

def v071449 {σ : Type} (g : ℕ) (P : MvPolynomial σ w687479) : Prop := P.totalDegree ≤ g ∧ ∀ m, w536022 g (P.coeff m)
def w020736 {σ : Type} (g : ℕ) (I : Ideal (MvPolynomial σ w687479)) : Prop := I = Ideal.span {P ∈ I | v071449 g P}
def w009786 {σ k : Type} [Field k] (g : ℕ) (I : Ideal (MvPolynomial σ k)) : Prop := I = Ideal.span {P ∈ I | P.totalDegree ≤ g}
def v593690 {Ω τ : Type} [Field Ω] [Algebra w687479 Ω] (y : τ → Ω) (g : ℕ) (a : Ω) : Prop :=
  ∃ P : MvPolynomial (Option τ) w687479, P ≠ 0 ∧ P.totalDegree ≤ g ∧ aeval (fun o => o.elim a y) P = 0
section
variable {σ K K' : Type} [Field K] [Algebra w687479 K] [Field K'] [Algebra w687479 K'] (g : ℕ)
def w179820 [Fintype σ] (a : σ → K) : Prop := card σ ≤ g ∧ w020736 g (w001567 w687479 a)
def v005914 (w : σ → K) (a : K) : Prop := ∃ p q, v071449 g p ∧ v071449 g q ∧ aeval w q ≠ 0 ∧ aeval w q * a = aeval w p
def w943200 (z : σ → K) (z' : σ → K') : Prop := ∀ P, v071449 g P → (aeval z P = 0 ↔ aeval z' P = 0)
def w673381 (S : Set (σ → K)) : Prop := ∀ z z', w943200 g z z' → z ∈ S → z' ∈ S
def w997872 (p : Ideal (MvPolynomial σ w687479)) (z : σ → K) : Prop := p ≤ w001567 w687479 z ∧ ∀ P, v071449 g P → aeval z P = 0 → P ∈ p
end
def w868153 {ι : Type} [Fintype ι] (a : ι → w687479) : ℝ≥0∞ := ENNReal.ofReal (v818239 a)
section
end

end w756626
