import Mathlib

set_option autoImplicit false
noncomputable section
namespace w399838
open MvPolynomial

def w524132 (R : ℕ) : Prop := 65536 ≤ R
def A (k R : ℕ) : ℕ := (ack 6)^[k] R
structure w265480 (F : ℕ → ℕ) : Prop where
  mono : Monotone F
  le : ∀ R, A 9 R ≤ F R
def w733626 (F : ℕ → ℕ) : ℕ → ℕ := F^[99]
def v023688 (F : ℕ → ℕ) (R : ℕ) : ℕ := F^[F R] R

def w123946 {K : Type} [CommRing K] (R : ℕ) (z : K) : Prop :=
  ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ R ∧ (∀ i, |P.coeff i| ≤ R) ∧ Polynomial.aeval z P = 0
def v071449 {σ K : Type} [CommRing K] (R : ℕ) (P : MvPolynomial σ K) : Prop := P.totalDegree ≤ R ∧ ∀ m, w123946 R (P.coeff m)

class v405338 (K α : Type) where
  ι : Type
  [fin : Fintype ι]
  e : α ≃ (ι → K)
attribute [instance] v405338.fin
instance (K : Type) : v405338 K K := ⟨Unit, (Equiv.funUnique Unit K).symm⟩
instance : v405338 ℝ ℂ := ⟨Fin 2, Complex.equivRealProd.trans (finTwoArrowEquiv ℝ).symm⟩
instance (K : Type) : v405338 K Unit := ⟨Empty, Equiv.ofUnique _ _⟩
instance (K α β : Type) [a : v405338 K α] [b : v405338 K β] : v405338 K (α × β) :=
  ⟨a.ι ⊕ b.ι, (a.e.prodCongr b.e).trans (Equiv.sumArrowEquivProdArrow _ _ _).symm⟩
instance (K σ α : Type) [Fintype σ] [a : v405338 K α] : v405338 K (σ → α) :=
  ⟨σ × a.ι, (Equiv.arrowCongr (.refl σ) a.e).trans (Equiv.curry _ _ _).symm⟩
instance (K σ τ α : Type) [Fintype σ] [Fintype τ] [v405338 K α] : v405338 K (Matrix σ τ α) := inferInstanceAs (v405338 K (σ → τ → α))
def v811181 (K α : Type) [v405338 K α] : ℕ := Fintype.card (v405338.ι K α)

structure w385834 (K : Type) where
  W : Type
  r : W → K → K → Prop
def w864701 : w385834 ℂ := ⟨Unit, fun _ x y => x = y⟩
def w309952 : w385834 ℝ := ⟨Unit, fun _ x y => x ≤ y⟩
def w884241 : w385834 ℂ := ⟨{O : ValuationSubring ℂ // O ≠ ⊤}, fun O x y => O.1.valuation x ≤ O.1.valuation y⟩

section
variable {K : Type} [Field K] (T : w385834 K) {α β : Type} [v405338 K α] [v405338 K β] (R : ℕ)
def ev (a : α) (P : MvPolynomial (v405338.ι K α) K) : K := eval (v405338.e a) P
def Eqv (w : T.W) (a : α) (w' : T.W) (a' : α) : Prop :=
  ∀ P Q, v071449 R P → v071449 R Q → (T.r w (ev a P) (ev a Q) ↔ T.r w' (ev a' P) (ev a' Q))
def w108942 (S : T.W → α → Prop) : Prop := ∀ w a w' a', Eqv T R w a w' a' → S w a → S w' a'
variable (K)
def w704041 (f : α → β) : Prop := ∀ j, ∃ P, v071449 R P ∧ ∀ a, v405338.e (K := K) (f a) j = ev a P
def w436018 (b : β) : Prop := ∀ j, w123946 R (v405338.e (K := K) b j)
def w816339 (a : α) (b : β) : Prop := ∀ j, ∃ P : MvPolynomial (v405338.ι K (α × K)) K, v071449 R P ∧
  ev (a, v405338.e (K := K) b j) P = 0 ∧ ∃ t : K, ev (a, t) P ≠ 0
end
abbrev w671894 {α : Type} [v405338 ℂ α] (R : ℕ) (S : α → Prop) : Prop := w108942 w864701 R fun _ => S
abbrev w580425 {α : Type} [v405338 ℝ α] (R : ℕ) (S : α → Prop) : Prop := w108942 w309952 R fun _ => S
abbrev w497769 {α : Type} [v405338 ℂ α] (R : ℕ) (S : ValuationSubring ℂ → α → Prop) : Prop := w108942 w884241 R fun O => S O.1
def Ab (b : ℕ) (P : ℕ → ValuationSubring ℂ → Prop) : Prop :=
  ∀ p : ℕ, p.Prime → b < p → ∀ V : ValuationSubring ℂ, V.valuation p < 1 → P p V
def w357067 {σ : Type} (k : IntermediateField ℚ ℂ) (η : ℝ) (x : σ → ℂ) : Prop := FiniteDimensional ℚ k ∧ 0 ≤ η ∧ ∃ s : ℂ, s ≠ 0 ∧
  ∀ i : Option σ, s * i.elim 1 x ∈ k ∧ IsIntegral ℤ (s * i.elim 1 x) ∧ ∀ τ : ℂ ≃+* ℂ, ‖τ (s * i.elim 1 x)‖ ≤ Real.exp η

end w399838
