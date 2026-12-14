import P.M98866
import P.M21158

noncomputable section

namespace w439130.w893729.v234420

open Module w902588 IntermediateField Filter
open scoped Classical

set_option linter.unusedVariables false

section One

variable {k K : Type} [Field k] [Field K] [Algebra k K] (X : Frame k K) {s : ℕ} (b : Fin s → k)

def w473002 (c : k) (ψ : w877358 k K → k) : k := ∑ᶠ (y : w877358 k K) (_ : y.v494659 1 (X.x - algebraMap k K c)), ψ y

def w623496 (L : ℕ) : Set (w877358 k K) := {P | P.v494659 0 X.x ∧ P.val X.x ∉ Set.range b ∧
  ∃ (i j : Fin s) (l : ℕ), l ≤ L ∧ P.val X.x = b i + l * (b j - b i)}

def v307400 : Prop := ∀ i, (∃ n : ℕ, b i = n) ∨ ∃ y : w877358 k K, y.v494659 0 X.x ∧ X.K y ≠ 0 ∧ y.val X.x = b i

def v359387 (w : ℕ) {r : ℕ} (f : Fin r → K) : Prop :=
  LinearIndependent k f ∧ Submodule.span k (.range f) = X.R w 0

def w664351 (z : Fin 2 → K) (J : ℕ × ℕ × ℕ) (φ : K) : k :=
  w473002 X J.1 fun y => y.val φ * y.val (z 0) ^ J.2.1 * y.val (z 1) ^ J.2.2

end One

section w329431

variable {I : Type} (U : Ultrafilter I) {k₀ F₀ k : Type} {F : I → Type} [Field k₀] [Field F₀] [Algebra k₀ F₀]
  [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] (φ : I → k₀ → k) (Φ : ∀ i, F₀ → F i)

structure w977758 : Prop where
  const : w722995 (U : Filter I) (B := fun _ => k) φ
  hom : w722995 (U : Filter I) Φ
  comm : ∀ c, ∀ᶠ i in U, Φ i (algebraMap k₀ F₀ c) = algebraMap k (F i) (φ i c)
  gen : ∃ z : Finset F₀, ∀ᶠ i in U, adjoin k (Φ i '' z) = ⊤

def w714145 (Q : ∀ i, w877358 k (F i)) (P : w877358 k₀ F₀) : Prop := ∀ f, f ∈ P.R ↔ ∀ᶠ i in U, Φ i f ∈ (Q i).R

def v810589 (Q : ∀ i, w877358 k (F i)) : Prop := ∀ f, ∀ᶠ i in U, Φ i f ∈ (Q i).R

structure w238469 (sp : ∀ i, w877358 k₀ F₀ → w877358 k (F i)) : Prop where
  ord : ∀ P f, ∀ᶠ i in U, (sp i P).v121985 (Φ i f) = P.v121985 f
  ge : ∀ P n f, ∀ᶠ i in U, (sp i P).v494659 n (Φ i f) ↔ P.v494659 n f
  val : ∀ P f, ∀ᶠ i in U, (sp i P).val (Φ i f) = φ i (P.val f)
  inj : ∀ P P', P ≠ P' → ∀ᶠ i in U, sp i P ≠ sp i P'
  all : ∀ Q : ∀ i, w877358 k (F i), v810589 U Φ Q ∨ ∃ P, ∀ᶠ i in U, Q i = sp i P
  w069986 : ∀ f, ∀ᶠ i in U, ∀ Q : w877358 k (F i), Q.v121985 (Φ i f) ≠ 0 → ∃ P, P.v121985 f ≠ 0 ∧ Q = sp i P

end w329431

def w075385 (p : ∀ (I : Type) (_ : Ultrafilter I) (k₀ F₀ k : Type) (F : I → Type) [Field k₀] [Field F₀] [Algebra k₀ F₀]
    [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] (_ : I → k₀ → k), (∀ i, F₀ → F i) → Prop) : Prop :=
  ∀ (I : Type) (U : Ultrafilter I) (k₀ F₀ k : Type) (F : I → Type) [Field k₀] [Field F₀] [Algebra k₀ F₀] [Field k]
    [∀ i, Field (F i)] [∀ i, Algebra k (F i)] [w030724 k₀ F₀] [∀ i, w030724 k (F i)] (φ : I → k₀ → k)
    (Φ : ∀ i, F₀ → F i), w977758 U φ Φ → p I U k₀ F₀ k F φ Φ

def w824612 (p : ∀ (I : Type) (_ : Ultrafilter I) (k₀ F₀ k : Type) (F : I → Type) [Field k₀] [Field F₀] [Algebra k₀ F₀]
    [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] (_ : I → k₀ → k) (_ : ∀ i, F₀ → F i) (_ : Frame k₀ F₀)
    (_ : ∀ i, Frame k (F i)), (∀ i, w877358 k₀ F₀ → w877358 k (F i)) → Prop) : Prop :=
  w075385 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ => ∀ (X₀ : Frame k₀ F₀) (X : ∀ i, Frame k (F i))
    (sp : ∀ i, w877358 k₀ F₀ → w877358 k (F i)), (∀ᶠ i in U, (X i).x = Φ i X₀.x) → w238469 U φ Φ sp →
      p I U k₀ F₀ k F φ Φ X₀ X sp

def v687292 : Prop := w075385 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ => ∀ (X₀ : Frame k₀ F₀)
  (D : ∀ i, Derivation k (F i) (F i)) (f : F₀), ∀ᶠ i in U, D i (Φ i f) = Φ i (X₀.D f) * D i (Φ i X₀.x)

def v249888 : Prop := w075385 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ => ∀ X₀ : Frame k₀ F₀,
  ∃ X : ∀ i, Frame k (F i), ∀ᶠ i in U, (X i).x = Φ i X₀.x

def Indep : Prop := w075385 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ => ∀ (r : ℕ) (f : Fin r → F₀), LinearIndependent k₀ f →
  ∀ᶠ i in U, LinearIndependent k fun j => Φ i (f j)

def w786087 : Prop := w075385 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ => ∀ Q : ∀ i, w877358 k (F i),
  (v810589 U Φ Q ∨ ∃ P : w877358 k₀ F₀, w714145 U Φ Q P) ∧ ∀ P : w877358 k₀ F₀, w714145 U Φ Q P → ∀ f, ∀ᶠ i in U,
    0 < (Q i).v121985 (Φ i P.v901826) ∧ (Q i).v121985 (Φ i f) = P.v121985 f * (Q i).v121985 (Φ i P.v901826) ∧
      (Q i).val (Φ i f) = φ i (P.val f)

def w179268 : Prop := w075385 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ => ∀ (x : F₀) (n : ℕ) (e : Fin n → F₀),
  Submodule.span k₀⟮x⟯ (.range e) = ⊤ → ∀ᶠ i in U, Submodule.span k⟮Φ i x⟯ (.range fun j => Φ i (e j)) = ⊤

def v622112 : Prop := w075385 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ => ∀ x : F₀, (∀ c, x ≠ algebraMap k₀ F₀ c) →
  ∀ᶠ i in U, (∀ c, Φ i x ≠ algebraMap k (F i) c) ∧ finrank k⟮Φ i x⟯ (F i) = finrank k₀⟮x⟯ F₀

def v572155 : Prop := w075385 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ => ∀ P : w877358 k₀ F₀, ∃ Q : ∀ i, w877358 k (F i),
  w714145 U Φ Q P ∧ (∀ᶠ i in U, (Q i).v121985 (Φ i P.v901826) = 1) ∧ ∀ Q', w714145 U Φ Q' P → ∀ᶠ i in U, Q' i = Q i

def w262670 : Prop := w075385 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ => ∃ sp, w238469 U φ Φ sp

def w334899 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [w030724 k K] (X : Frame k K) (Q : w877358 k K)
  (n : ℕ) (e : Fin n → K) (a : Fin n → Fin n → k⟮X.x⟯), Q.v494659 0 X.x → Submodule.span k⟮X.x⟯ (.range e) = ⊤ →
  (∀ j, Q.v494659 0 (e j) ∧ X.D (e j) = ∑ l, a j l • e l ∧ ∀ l, Q.v494659 0 (a j l : K)) → X.K Q = 0

def v410370 : Prop := w824612 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ X₀ X sp =>
  (∀ P, ∀ᶠ i in U, (X i).K (sp i P) = X₀.K P) ∧
  (∀ᶠ i in U, ∀ Q, (X i).K Q ≠ 0 → ∃ P, X₀.K P ≠ 0 ∧ Q = sp i P) ∧ ∀ᶠ i in U, w236986 k (F i) = w236986 k₀ F₀

def w964388 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [w030724 k K] (X : Frame k K) (w : ℕ),
  2 ≤ w236986 k K → Module.Finite k (X.R w 0) ∧ (w = 1 → finrank k (X.R w 0) = w236986 k K) ∧
    (2 ≤ w → finrank k (X.R w 0) = dim (w236986 k K) w)

def w738162 : Prop := w824612 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ X₀ X sp => ∀ w : ℕ,
  (∀ q ∈ X₀.R w 0, ∀ᶠ i in U, Φ i q ∈ (X i).R w 0) ∧ (2 ≤ w236986 k₀ F₀ → 0 < w → ∀ (r : ℕ) (f : Fin r → F₀),
    v359387 X₀ w f → ∀ᶠ i in U, v359387 (X i) w fun j => Φ i (f j))

def w735304 : Prop := w824612 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ X₀ X sp => ∀ (s : ℕ) (b : Fin s → k₀),
  (∀ᶠ i in U, v782116 (X i) (fun j => φ i (b j)) ↔ v782116 X₀ b) ∧
    (v307400 X₀ b → ∀ᶠ i in U, v307400 (X i) fun j => φ i (b j))

def w334822 : Prop := w824612 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ X₀ X sp =>
  (∀ (c : k₀) (w652736 : w877358 k₀ F₀ → k₀) (ψ : ∀ i, w877358 k (F i) → k), (∀ P, ∀ᶠ i in U, ψ i (sp i P) = φ i (w652736 P)) →
    ∀ᶠ i in U, w473002 (X i) (φ i c) (ψ i) = φ i (w473002 X₀ c w652736)) ∧
  (∀ z J f, ∀ᶠ i in U, w664351 (X i) (fun j => Φ i (z j)) J (Φ i f) = φ i (w664351 X₀ z J f)) ∧
  ∀ (s : ℕ) (b : Fin s → k₀) (L : ℕ), (w623496 X₀ b L).Finite ∧
    ∀ᶠ i in U, w623496 (X i) (fun j => φ i (b j)) L = sp i '' w623496 X₀ b L

def w206550 : Prop := w824612 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ X₀ X sp => ∀ (s : ℕ) (b u : Fin s → k₀), v782116 X₀ b →
  ∀ η ∈ X₀.R 2 0, ∀ᶠ i in U, v908891 (X i) (fun j => φ i (b j)) (fun j => φ i (u j)) (Φ i η) = φ i (v908891 X₀ b u η)

def v983624 : Prop := ∀ (I : Type) (U : Ultrafilter I) (B : I → Type) [∀ i, Field (B i)],
  ∃ (A : Type) (_ : Field A) (π : (∀ i, B i) →+* A), Function.Surjective π ∧ (∀ a, π a = 0 ↔ ∀ᶠ i in U, a i = 0) ∧
    ((∀ i, IsAlgClosed (B i)) → IsAlgClosed A) ∧ ((∀ i, CharZero (B i)) → CharZero A)

def Exists : Prop := ∀ (I : Type) (U : Ultrafilter I) (k : Type) (F : I → Type) [Field k] [∀ i, Field (F i)]
  [∀ i, Algebra k (F i)] [∀ i, w030724 k (F i)] (z : ∀ i, Fin 2 → F i) (G : I → MvPolynomial (Fin 2) k) (n : ℕ)
  (κ : Type) [Finite κ] (a : κ → I → k),
  (∀ i, adjoin k (Set.range (z i)) = ⊤ ∧ G i ≠ 0 ∧ MvPolynomial.aeval (z i) (G i) = 0 ∧ (G i).totalDegree ≤ n) →
  (∀ m : Fin 2 →₀ ℕ, m 0 ≤ n → m 1 ≤ n → ∃ t, ∀ i, (G i).coeff m = a t i) →
  ∃ (k₀ F₀ : Type) (_ : Field k₀) (_ : Field F₀) (_ : Algebra k₀ F₀) (_ : w030724 k₀ F₀) (_ : CharZero k₀)
    (φ : I → k₀ → k) (Φ : ∀ i, F₀ → F i) (z₀ : Fin 2 → F₀) (a₀ : κ → k₀), w977758 U φ Φ ∧
    adjoin k₀ (Set.range z₀) = ⊤ ∧ (∀ᶠ i in U, (∀ j, Φ i (z₀ j) = z i j) ∧ ∀ t, φ i (a₀ t) = a t i) ∧
    Algebra.IsAlgebraic (adjoin ℚ (Set.range a₀)) k₀

def v651840 : Prop := ∀ (k₀ F₀ : Type) [Field k₀] [Field F₀] [Algebra k₀ F₀] [w030724 k₀ F₀],
  (∀ (k : Type) [Field k] [IsAlgClosed k] (i : k₀ →+* k), ∃ (F : Type) (_ : Field F) (_ : Algebra k F)
    (_ : w030724 k F) (j : F₀ →+* F), w977758 (pure () : Ultrafilter Unit) (F := fun _ => F) (fun _ => i) fun _ => j) ∧
  ∀ (i : k₀ →+* k₀) (j : F₀ ≃+* F₀), (∀ c, j (algebraMap k₀ F₀ c) = algebraMap k₀ F₀ (i c)) →
    w977758 (pure () : Ultrafilter Unit) (F := fun _ => F₀) (fun _ => i) fun _ => j

def w546834 : Prop := w325526 → v687292
def w295280 : Prop := w325526 → v687292 → v249888
def w827898 : Prop := w325526 → v687292 → v249888 → Indep
def w935780 : Prop := w325526 → w786087
def w850346 : Prop := w179268
def w351401 : Prop := w325526 → v249888 → Indep → w786087 → w179268 → v622112
def w005729 : Prop := w325526 → w786087 → v622112 → v572155
def w696108 : Prop := w325526 → w786087 → v572155 → w262670
def w441424 : Prop := w325526 → w984841.w387482 → w334899
def w044679 : Prop := w325526 → v687292 → w179268 → w334899 → v410370
def w791722 : Prop := w325526 → w964388
def w785061 : Prop := w325526 → Indep → v410370 → w964388 → w738162
def w282798 : Prop := w325526 → v410370 → w735304
def w147169 : Prop := w325526 → w334822
def w864754 : Prop := Val.w269124 → Val.v415492 → w738162 → w735304 → w334822 → w206550
def w874261 : Prop := v983624
def w553775 : Prop := w325526 → v983624 → Exists
def w623913 : Prop := w325526 → v651840

structure v602443 : Prop where
  deriv : v687292
  frames : v249888
  degree : v622112
  w683356 : w262670
  canon : v410370
  dim : w964388
  w382262 : w738162
  w064923 : w735304
  w084097 : w334822
  w140197 : w206550
  w701285 : Exists
  extend : v651840

end w439130.w893729.v234420
