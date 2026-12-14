import P.M86899
import P.M87876

set_option autoImplicit false
noncomputable section
namespace w258468
open MvPolynomial IntermediateField Set
open Filter hiding map
open w803620 (w046856 w558999 w159674 w220459 ht)
open w341306.w618655 (w686899)
open w955610 (w001567 Over w874281)
open E291425 (w877358 w030724 v957260)
open Fintype (card)
section w395860
variable {k K ι ν τ τ' : Type} [Field k] [Field K] [Algebra k K] [Fintype ι]
def w902116 (O : ValuationSubring K) (F : MvPolynomial τ K) : O.ValueGroup := F.support.sup fun α => O.valuation (F.coeff α)
def w841992 (δ : ℕ) (P : MvPolynomial τ (MvPolynomial ι k)) : Prop := (∀ q, (∀ α, q ∣ P.coeff α) → IsUnit q) ∧ (P.support.sup fun α => (P.coeff α).totalDegree) = δ
def w445233 (y : ι → K) (P : MvPolynomial τ (MvPolynomial ι k)) : MvPolynomial τ K := map (aeval y : MvPolynomial ι k →ₐ[k] K).toRingHom P
def v081207 (c : K) (R : MvPolynomial (Option τ) K) : MvPolynomial τ K := aeval (fun o : Option τ => o.elim (C c) X) R
def w582664 (t : ν → k) (N : MvPolynomial (τ ⊕ ι ⊕ ν) k) : MvPolynomial τ (MvPolynomial ι k) := aeval (Sum.elim X (Sum.elim (C ∘ X) (C ∘ C ∘ t))) N
def w503246 (v : w877358 k K) (α : ν → K) (t : ν → k) : Prop := ∀ j, v.w961495 (α j - algebraMap k K (t j)) 1
def w528174 (X : Set (ν → k)) (x x' : ν → k) : Prop := ∃ (E : Type) (_ : Field E) (_ : Algebra k E) (_ : w030724 k E) (α : ν → E) (v v' : w877358 k E), w503246 v α x ∧ w503246 v' α x' ∧ ∀ w t, w503246 w α t → t ∈ X
variable (k) (y : ι → K)
def w915462 (O : ValuationSubring K) : Prop := Over k O ∧ ∀ (τ : Type) δ (P : MvPolynomial τ (MvPolynomial ι k)), w841992 δ P → w902116 O (w445233 y P) = ht y O ^ δ
def v558972 (F : MvPolynomial τ K) : MvPolynomial τ (AlgebraicClosure K) := ∏ᶠ s : K →ₐ[adjoin k (range y)] AlgebraicClosure K, map s.toRingHom F
def v593690 (δ : ℕ) (F : MvPolynomial τ K) : Prop := ∃ c ≠ (0 : AlgebraicClosure K), ∃ P : MvPolynomial τ (MvPolynomial ι k), w841992 δ P ∧ v558972 k y F = C c * w445233 (algebraMap K _ ∘ y) P
def Le (g : ℕ) (F : MvPolynomial τ K) (G : MvPolynomial τ' K) : Prop := ∃ φ ≠ (0 : K), ∀ O, w915462 k y O → O.valuation φ * w902116 O F ≤ w902116 O G * ht y O ^ g
def w544874 (σ : Type) [Fintype σ] [DecidableEq σ] (O : ValuationSubring K) (b : ι) : Prop := y b ≠ 0 ∧ (∀ l, y l / y b ∈ O) ∧ ∃ (u : σ → K) (i : σ), w220459 k O u i ∧ ∀ j ≠ i, u j ∈ range fun l => y l / y b
end w395860
def w671555 (p : ∀ (k K ι τ : Type) [Field k] [Field K] [Algebra k K] [Fintype ι], (ι → K) → Prop) : Prop :=
  w159674 fun k K ι _ _ _ _ _ => IsAlgClosed k → Nonempty ι → ∀ (τ : Type) (y : ι → K), IsTranscendenceBasis k y → p k K ι τ y

def w485410 : Prop := ∀ (K τ : Type) [Field K] (O : ValuationSubring K) (F G : MvPolynomial τ K), w902116 O (F * G) = w902116 O F * w902116 O G
def w736967 : Prop := w046856 fun k K _ _ _ => ∀ (ι : Type) [Fintype ι] [Nonempty ι] (y : ι → K), AlgebraicIndependent k y → ∀ a ∈ adjoin k (range y), a ≠ 0 → ∀ δ δ' : ℕ,
  (∀ O, w915462 k y O → O.valuation a * ht y O ^ δ' ≤ ht y O ^ δ) → ∃ p : MvPolynomial ι k, a = aeval y p ∧ p.totalDegree + δ' ≤ δ
def w412568 : Prop := w671555 fun k K _ τ _ _ _ _ y => ∀ F : MvPolynomial τ K, (∀ α, (v558972 k y F).coeff α ∈ adjoin k (range (algebraMap K (AlgebraicClosure K) ∘ y))) ∧ (F ≠ 0 ↔ ∃ δ, v593690 k y δ F)
def w114079 : Prop := w671555 fun k K _ τ _ _ _ _ y => (∀ φ ≠ (0 : K), v593690 k y 0 (C φ : MvPolynomial τ K)) ∧ ∀ (F : MvPolynomial τ K) δ δ', v593690 k y δ F → (∀ G, v593690 k y δ' G → v593690 k y (δ + δ') (F * G)) ∧
  ∀ (τ' : Type) (G : MvPolynomial τ' K), v593690 k y δ' G → Le k y 0 F G → δ ≤ δ' ∧ Le k y (δ' - δ) G F
def w792789 : Prop := w671555 fun k K _ τ _ _ _ _ y => ∀ R : MvPolynomial (Option τ) K, (∀ c, v081207 (algebraMap k K c) R ≠ 0) →
  ∃ (δ : ℕ) (B : MvPolynomial (Option τ) K), v593690 k y δ B ∧ (∀ c, Le k y 0 (v081207 (algebraMap k K c) R) B) ∧ ∀ᶠ c in cofinite, v593690 k y δ (v081207 (algebraMap k K c) R)
def w190434 : Prop := w259781.w817750 fun k E _ _ _ ψ => ∀ (ν : Type) [Fintype ν], ∀ α ≠ (0 : ν → E), ∃ R : MvPolynomial (Option ν) k, ∀ c : k, ∃ (v : Fin (v957260 k ψ) → w877358 k E) (t : Fin (v957260 k ψ) → ν → k),
  v081207 c R = ∏ i, ∑ j, C (t i j) * X j ∧ range v = {w | w.w961495 (ψ - algebraMap k E c) 1} ∧ ∀ i, t i ≠ 0 ∧ ∃ e : E, w503246 (v i) (e • α) (t i)
def w525042 : Prop := w671555 fun k K _ τ _ _ _ _ y => ∀ (ν : Type) [Fintype ν] (μ : ν → MvPolynomial τ K) (X : Set (ν → k)) δ x x', (∀ t ∈ X, v593690 k y δ (∑ j, t j • μ j)) → w528174 X x x' →
  ∃ g, ∀ J, Le k y g ((∑ j, x' j • μ j) ^ J) ((∑ j, x j • μ j) ^ J)

def w273120 : Prop := w046856 fun k K _ _ _ => ∀ (ι : Type) [Fintype ι] (ξ : ι → K), ∃ n ≤ card ι, ∃ y : Fin n → K, AlgebraicIndependent k y ∧ (∀ i, y i ∈ w803620.v657442 k ξ) ∧
  (∀ O, Over k O → ht ξ O = ht y O) ∧ ∀ l, IsIntegral (Algebra.adjoin k (range y)) (ξ l)
def w563189 : Prop := w558999 fun k _ => ∀ (K ι ν : Type) [Field K] [Algebra k K] [Fintype ι] [Fintype ν] (ξ : ν → K) (a : ι → ν → k), let y := fun i => ∑ j, a i j • ξ j; let X := {x : ν → k | w001567 k ξ ≤ w001567 k x}
  AlgebraicIndependent k y → (∀ l, IsIntegral (Algebra.adjoin k (range y)) (ξ l)) → ∀ x ∈ X, ∃ s ∈ X, (∀ i, ∑ j, a i j * s j = 0) ∧ (x = s ∨ w528174 X x s)
def w538605 : Prop := w686899 fun σ B => w558999 fun k _ => ∀ N ≤ σ, ∀ X : Set (Fin N → k), w803620.v893965.v468098 σ X → ∃ S : Set (Fin N → k), S.encard ≤ B ∧ ∀ x ∈ X, ∃ s ∈ S, x = s ∨ w528174 X x s
def w013658 : Prop := w558999 fun k _ => ∀ (ι τ : Type) [Fintype ι] δ (P : MvPolynomial τ (MvPolynomial ι k)), w841992 δ P ↔ (∀ α, (P.coeff α).totalDegree ≤ δ) ∧ ∃ (p q : ι → k) (A : (τ →₀ ℕ) → Polynomial k),
  let r := fun α => aeval (fun i => Polynomial.C (p i) + Polynomial.C (q i) * Polynomial.X) (P.coeff α); (∃ α, (r α).coeff δ ≠ 0) ∧ (∀ α, (A α).natDegree ≤ δ) ∧ ∑ α ∈ P.support, A α * r α = 1
def w687109 : Prop := w686899 fun σ B => w558999 fun k _ => ∀ (τ ι ν : Type) [Fintype τ] [Fintype ι] [Fintype ν] (N : MvPolynomial (τ ⊕ ι ⊕ ν) k), card τ + card ι + card ν ≤ σ → N.totalDegree ≤ σ → ∀ δ,
  ∃ M ≤ B, ∃ (X : Set (Fin M → k)) (e : ν ↪ Fin M), w803620.v893965.v468098 B X ∧ (· ∘ e) '' X = {t | ∃ c ≠ (0 : MvPolynomial ι k), ∃ P : MvPolynomial τ (MvPolynomial ι k), w841992 δ P ∧ w582664 t N = C c * P}
def w195365 : Prop := w671555 fun k K ι τ _ _ _ _ y => ∀ (ν : Type) [Fintype ν] (μ : ν → MvPolynomial τ K) (c : ℕ), (∀ j, (μ j).totalDegree ≤ 1 ∧ ∀ O, Over k O → w902116 O (μ j) ≤ ht y O ^ c) →
  ∃ N : MvPolynomial (τ ⊕ ι ⊕ ν) k, N.totalDegree ≤ (c + 2) * Module.finrank (adjoin k (range y)) K ∧ ∀ t, v558972 k y (∑ j, t j • μ j) = w445233 (algebraMap K _ ∘ y) (w582664 t N)
def w518433 : Prop := w159674 fun k K σ _ _ _ _ _ => ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (x : ι → K) (y : κ → K), 1 ∈ range x → IsTranscendenceBasis k y → (∀ O, Over k O → ht x O = ht y O) →
  ∀ O b, w544874 k x σ O b → w915462 k y O
def w442759 : Prop := w686899 fun s B => w159674 fun k K σ _ _ _ _ _ => IsAlgClosed k → ∀ M ≤ s, ∀ x : Fin M → K, 1 ∈ range x → adjoin k (range x) = ⊤ → v667774 k s x → ∀ U : Fin (B + 1) → Fin s → K,
  (∀ i, U i ≠ 0 ∧ ∀ l, U i l ∈ w803620.v657442 k x ^ s) → ∃ i j, i < j ∧ ∃ g, ∀ J, ∃ φ ≠ (0 : K), ∀ O b, w544874 k x σ O b → O.valuation φ * w874281 O (U j) ^ J ≤ w874281 O (U i) ^ J * ht x O ^ g
def w125331 : Prop := w273120 → w195365 → w687109 → w538605 → w525042 → w518433 → w442759
end w258468
