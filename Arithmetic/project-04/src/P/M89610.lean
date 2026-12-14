import P.M92971
import P.M33179
import P.M24435
import P.M03006
set_option autoImplicit false
set_option linter.unusedVariables false
open MvPolynomial IntermediateField w955610 E291425 w930540 w077334.w618655
open w744256 (v154339)
open Fintype (card)
open scoped ENNReal Classical
noncomputable section
namespace w756626

def w611093 (K : Type) : w399838.w385834 K := ⟨Unit, fun _ x y => x = y⟩
def w574559 (K : Type) [Field K] : w399838.w385834 K := ⟨{O : ValuationSubring K // O ≠ ⊤}, fun O x y => O.1.valuation x ≤ O.1.valuation y⟩
def w558847 (P : ∀ (K σ κ : Type) [Field K] [Algebra w687479 K] [Fintype σ] [Fintype κ], ℕ → Prop) : Prop :=
  ∀ (K σ κ : Type) [Field K] [Algebra w687479 K] [Fintype σ] [Fintype κ] g, card σ + card κ ≤ g → P K σ κ g
def w046856 (P : ∀ (K σ κ : Type) [Field K] [Algebra w687479 K] [Fintype σ] [Fintype κ], ℕ → Prop) : Prop :=
  w558847 fun K σ κ _ _ _ _ g => IsAlgClosed K → P K σ κ g
def w734571 {σ K K' : Type} [Field K] [Algebra w687479 K] [Field K'] [Algebra w687479 K'] (g : ℕ) (O : ValuationSubring K) (z : σ → K)
    (O' : ValuationSubring K') (z' : σ → K') : Prop :=
  ∀ P Q, v071449 g P → v071449 g Q → (O.valuation (aeval z P) ≤ O.valuation (aeval z Q) ↔ O'.valuation (aeval z' P) ≤ O'.valuation (aeval z' Q))

def w316072 : Prop := w558847 fun K σ κ _ _ _ _ g => (∀ P : MvPolynomial σ w687479, v071449 g P → (∀ e, v071449 g (homogeneousComponent e P)) ∧
    (∀ i, v071449 (U 1 g) (pderiv i P)) ∧ (∀ f : σ → MvPolynomial κ w687479, (∀ i, v071449 g (f i)) → v071449 (U 1 g) (bind₁ f P)) ∧
    (∀ f : σ → MvPolynomial σ w687479, (∀ i, v071449 g (f i)) → ∀ b ≤ g, v071449 (U 1 g) ((bind₁ f)^[b] P)) ∧
    (∀ f : σ → κ, v071449 (U 1 g) (rename f P)) ∧ ∀ c : σ → w687479, (∀ i, w536022 g (c i)) → w536022 (U 1 g) (aeval c P)) ∧
  (∀ f : κ → MvPolynomial σ w687479, (∀ l, v071449 g (f l)) → v071449 (U 1 g) (∑ l, f l) ∧ v071449 (U 1 g) (∏ l, f l)) ∧
  (∀ H : MvPolynomial σ ℤ, v992012 g H → v071449 (g + 2) (map (algebraMap ℤ w687479) H)) ∧ {P : MvPolynomial σ w687479 | v071449 g P}.encard ≤ U 1 g ∧
  {I : Ideal (MvPolynomial σ w687479) | w020736 g I}.encard ≤ U 1 g ∧ (∀ z : σ → K, (∃ P ≠ 0, v071449 g P ∧ aeval z P = 0) → w536890 (U 1 g) z) ∧
  ∀ y : κ → K, AlgebraicIndependent w687479 y → {a | w117227 y g a}.encard ≤ U 1 g ∧ ∀ w : σ → K, (∀ l, w117227 y g (w l)) →
    (∀ a, v005914 g w a → w117227 y (U 1 g) a) ∧ ∀ δ : Derivation w687479 K K, (∀ t, w117227 y g (δ (y t))) → ∀ l, w117227 y (U 1 g) (δ (w l))
def w864303 : Prop := w046856 fun K σ _ _ _ _ _ g => w399838.K.w126738 (w611093 K) ∧ w399838.K.w126738 (w574559 K) ∧ (Uncountable K → w399838.K.w460388 (w611093 K)) ∧
  (∀ c : K, w399838.w123946 g c → ∃ c', w536022 (g + 2) c' ∧ algebraMap w687479 K c' = c) ∧ (∀ c, w536022 g c → w399838.w123946 (U 1 g) (algebraMap w687479 K c)) ∧
  (∀ S : Set (σ → K), (w673381 g S → w399838.w108942 (w611093 K) (U 2 g) fun _ z => z ∈ S) ∧ (w399838.w108942 (w611093 K) g (fun _ z => z ∈ S) → w673381 (U 2 g) S))
def w126738 : Prop := w046856 fun K σ κ _ _ _ _ g => (∀ (L : Type) [Field L] [Algebra w687479 L] (z : σ → L) (z' : σ → K) (w : κ → L), w943200 (U 9 g) z z' →
    ∃ w', w943200 g (Sum.elim z w) (Sum.elim z' w')) ∧ (∀ z : σ → K, ∃ c : σ → w687479, (∀ i, w536022 (U 9 g) (c i)) ∧ w943200 g z c) ∧
  (∀ S : Set (σ → w687479), w673381 g S → S.Finite → S.ncard ≤ U 9 g ∧ ∀ c ∈ S, ∀ i, w536022 (U 9 g) (c i)) ∧
  ∀ (O O' : ValuationSubring K) (z z' : σ → K) (w : κ → K), O ≠ ⊤ → O' ≠ ⊤ → w734571 (U 9 g) O z O' z' → ∃ w', w734571 g O (Sum.elim z w) O' (Sum.elim z' w')
def w710439 : Prop := ∀ (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (_ : IsAlgClosed K) (_ : Algebra Ω K)
  (_ : IsScalarTower k Ω K), Uncountable K ∧ ∀ (σ : Type) [Finite σ], (∀ p : Ideal (MvPolynomial σ k), p.IsPrime → ∃ z : σ → K, w001567 k z = p) ∧
    ∀ p : Ideal (MvPolynomial σ Ω), p.IsPrime → ∃ z : σ → K, w001567 Ω z = p

def w955294 : Prop := w046856 fun K σ κ _ _ _ _ g => (∀ (S : Set (κ ⊕ σ → K)) (a : κ → K), Uncountable K → w673381 g S → let I := vanishingIdeal K {x | Sum.elim a x ∈ S}
    I.minimalPrimes.ncard ≤ U 9 g ∧ ∀ q ∈ insert I I.minimalPrimes, w009786 (U 9 g) q ∧
      (IsEmpty κ → q = Ideal.span {f ∈ q | ∃ P, v071449 (U 15 g) P ∧ map (algebraMap w687479 K) P = f})) ∧
  ∀ V : Submodule w687479 (σ → w687479), w673381 g (V : Set (σ → w687479)) → V = Submodule.span w687479 {c ∈ V | ∀ i, w536022 (U 15 g) (c i)}
def w720146 : Prop := w558847 fun K σ _ _ _ _ _ g => ∀ (S : Set (σ → K)) z, w673381 g S → z ∈ S →
  ∃ p : Ideal (MvPolynomial σ w687479), p.IsPrime ∧ w020736 (U 20 g) p ∧ p ≤ w001567 w687479 z ∧ ∀ z', w997872 g p z' → z' ∈ S
def w314714 : Prop := w558847 fun K σ κ _ _ _ _ g => (∀ (a : σ → K) (b : κ → K), w179820 g a → (∀ l, v005914 g a (b l)) → w179820 (U 35 g) b) ∧
  (∀ I : Ideal (MvPolynomial σ w687479), w020736 g I → ∀ p ∈ I.minimalPrimes, w020736 (U 25 g) p) ∧
  (∀ p : Ideal (MvPolynomial σ w687479), p.IsPrime → (∃ P ∉ p, v071449 (U 2 g) P ∧ ∀ Q ∉ p, v071449 g Q → Q ∣ P) ∧
    ∃ P ∉ p, v071449 (U 2 g) P ∧ (∃ e, P.IsHomogeneous e) ∧ ∀ Q ∉ p, v071449 g Q → (∃ e, Q.IsHomogeneous e) → Q ∣ P) ∧
  (∀ (a : σ → K) (f : κ → σ), w009786 g (w001567 w687479 a) → w009786 (U 20 g) (w001567 w687479 (a ∘ f))) ∧
  ∀ (a : σ → K) (t : K), w179820 g a → Transcendental (adjoin w687479 (Set.range a)) t → w179820 (g + 1) fun o : Option σ => o.elim t a
def w511577 : Prop := w558847 fun K σ κ _ _ _ _ g => ∀ (a : σ → K) (y : κ → K), AlgebraicIndependent w687479 y → ((∀ l, w117227 y g (a l)) → w179820 (U 60 g) a) ∧
  ((∀ l, v593690 y g (a l)) → w009786 (U 40 g) (w001567 w687479 a)) ∧ (w179820 g a → Set.range y ⊆ Set.range a → ∀ l, a l ∈ w884758 (Set.range y) → w117227 y (U 40 g) (a l))
def w013658 : Prop := w558847 fun K σ _ _ _ _ _ g => ∀ a : σ → K, (w179820 g a → ∀ c : σ → w687479, ∑ i, c i • a i = 0 →
    c ∈ Submodule.span w687479 {c' : σ → w687479 | ∑ i, c' i • a i = 0 ∧ ∀ i, w536022 (U 30 g) (c' i)}) ∧
  ∀ P : MvPolynomial σ w687479, P.totalDegree ≤ g → w179820 g (fun o : Option σ => o.elim (aeval a P) a) →
    ∃ P', v071449 (U 70 g) P' ∧ P'.support ⊆ P.support ∧ aeval a P' = aeval a P
def w563564 : Prop := w558847 fun K σ κ _ _ _ _ g => ∀ (a : σ → K) (b : κ → K), w179820 g (Sum.elim a b) →
  (∀ O : ValuationSubring K, Over w687479 O → w874281 O a ≤ w874281 O b) → ∃ N : ℕ, 0 < N ∧ N ≤ U 90 g ∧ ∀ (α : σ → w687479) (β : κ → w687479),
    w001567 w687479 (Sum.elim a b) ≤ w001567 w687479 (Sum.elim α β) → (∀ v : NumberField.InfinitePlace w687479, ⨆ i, v (α i) ≤ N * ⨆ i, v (β i)) ∧
      (∀ q : v286093, q.v N * w874281 q.1 α ≤ w874281 q.1 β) ∧ (α ≠ 0 → v818239 α ≤ v818239 β + U 91 g)
def w318483 : Prop := (∀ g (a : w687479), (minpoly ℚ a).natDegree ≤ g → v154339 a ≤ g → w536022 (U 1 g) a) ∧
  w930540.w662836 fun Ω _ _ _ _ G M => ∀ g, U 1 g ≤ G → (∀ t, M.val (M.y t) ∈ w036667 g) → ∃ E : v896959, Module.finrank ℚ E.F ≤ U 2 g ∧ ∀ a, w117227 M.y g a →
    M.val a ∈ E.F ∧ M.ht a ≤ U 1 g * (∑ t, M.ht (M.y t) + 1)
end w756626
