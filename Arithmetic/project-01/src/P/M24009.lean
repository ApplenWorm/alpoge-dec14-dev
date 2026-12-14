import P.M36587
import P.M64117
import P.M89957

set_option autoImplicit false
noncomputable section
namespace w258468
open MvPolynomial IntermediateField Set
open w341306.w618655 (w787591 w851393 w686899)
open w803620 (w558999)
open w955610 (w001567)
open w419881.w688233
section w395860
variable {L : Type} {N s r : ℕ}
def v345744 (C : ℕ) (e : ℕ → L) (i : ℕ) (l : Fin C) : L := e (i.pair l)
def w589073 (n m C : ℕ) (e : ℕ → ℂ) (ξ : Fin N → ℂ) (η : ℕ → Fin s ⊕ Fin r → ℂ) (f : ℕ → Option (Fin r) → ℂ) : Prop := let y := pre e n
  ∃ i ≤ n, ¬ w947202 m (v345744 C e i) ξ (η i) (f i) ∨ (∃ A ≠ 0, w201609 n y A ∧ eval (fun l => f i (some l) / f i none) A = 0) ∨ (∃ o, w497977 n y (η i) m (f i o)) ∨ ∃ j ≤ n, j ≠ i ∧
    (∃ a : Fin n → ℂ, (∀ l, w851393 n y (a l)) ∧ ∀ o, w787591 n (Sum.elim a (η i)) (η j o) ∧ w787591 n (Sum.elim a (η j)) (η i o)) ∧ (η i = η j ∨ ∃ P, w201609 n y P ∧ eval (η i) P = 0 ∧ eval (η j) P ≠ 0)
end w395860
def w497402 (P : ℕ → ℕ → ∀ (k L W : Type) [Field k] [Field L] [Field W] [Algebra k L] [Algebra k W] {N : ℕ}, (Fin N → L) → Prop) : Prop := w686899 fun σ C => σ ≤ C ∧ w558999 fun k _ =>
  ∀ (L W : Type) [Field L] [Field W] [Algebra k L] [Algebra k W], ∀ N ≤ σ, ∀ (X : Set (Fin N → k)) (ξ : Fin N → L), w803620.v893965.v468098 σ X → (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) →
    adjoin k (range ξ) = ⊤ → v752461 σ k W → Nonempty (W →ₐ[k] L) → P σ C k L W ξ
def w943917 : Prop := w497402 fun _ C k L W _ _ _ _ _ {N} ξ => ∃ w : Fin C → W, adjoin k (range w) = ⊤ ∧ ∀ j : W →ₐ[k] L, ∃ (a : Fin C → MvPolynomial (Fin N) k) (b : MvPolynomial (Fin N) k),
  (∀ i, (a i).totalDegree ≤ C) ∧ b.totalDegree ≤ C ∧ ∀ i, j (w i) = aeval ξ (a i) / aeval ξ b
def w897396 : Prop := w497402 fun σ C k L W _ _ _ _ _ _ ξ => (⊤ : IntermediateField k W) ≠ ⊥ → ∃ r ≤ σ, ∃ m ≤ σ, ∃ (η : Fin C ⊕ Fin r → W) (f : _), ∀ j : W →ₐ[k] L, ∃ κ : Fin C → k, w811387 m κ ξ j η f
def w914087 (P : ℕ → (ℕ → Prop) → Prop) : Prop := ∀ m C N s r e (ξ : Fin N → ℂ) (η : ℕ → Fin s ⊕ Fin r → ℂ) f, P (m + C + N + s + r) fun n => w589073 n m C e ξ η f
def w846573 : Prop := w914087 fun _ O => ∃ n, O n
def w329173 : Prop := w686899 fun σ c => w914087 fun s O => s ≤ σ → ∃ n ≤ c, O n
def w859687 : Prop := w846573 → w329173
def w693724 (h : ∀ (L : Type) [Field L], Prop) : Prop := w686899 fun σ c => w558999 fun k _ => ∀ (L : Type) [Field L] [Algebra k L] m C N s r (ξ : Fin N → L) (W : Fin (c + 1) → IntermediateField k L)
  (κ : Fin (c + 1) → Fin C → k) (η : ∀ i, Fin s ⊕ Fin r → W i) (f : ∀ i, Option (Fin r) → W i), h L → m + C + N + s + r ≤ σ → (∀ i, w811387 m (κ i) ξ (W i).val (η i) (f i)) →
    ∃ i j, i ≠ j ∧ W i = W j ∧ ((∀ o, (η i o : L) = η j o) ∨ w001567 k (η i) ≠ w001567 k (η j))
def w617897 : Prop := w329173 → w693724 fun L _ => Nonempty (L →+* ℂ)
def w784706 : Prop := (w693724 fun L _ => Nonempty (L →+* ℂ)) → w693724 fun _ _ => True
def w310804 : Prop := w897396 → (w693724 fun _ _ => True) → w978068 ∧ v006515
theorem w390830 (w015032 : w897396) (c : w846573) (s : w859687) (n : w617897) (d : w784706) (t : w310804) : w978068 ∧ v006515 := t w015032 (d (n (s c)))
end w258468
