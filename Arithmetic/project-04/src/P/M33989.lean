import P.M55354
import P.M71412
import P.M90400

set_option autoImplicit false
noncomputable section
namespace w258468.W
open MvPolynomial IntermediateField Set GT Module
open w803620 (w046856 w558999 w159674 w558847 w988133 w387038 v021549 w588642 w161820 w927134 w220459 w369767 w746031 w392597 v080436 v775441 ht w296947)
open w955610 (w001567 Over w874281)
open w740347.w196953.J (w707046)
open Fintype (card)
open w848704 (w687479)
open scoped Classical
def w850611 (d : ℕ) (P : ℕ → ℕ → Prop) : Prop := ∃ c : ℕ → ℕ, (∀ s, c s ≤ E (100 ^ d) s) ∧ ∀ s, P s (c s)
section w395860
variable (k : Type) {K ι κ : Type} [Field k] [Field K] [Algebra k K] [Fintype ι] [Fintype κ]
def w806956 (z : ι → K) (c : ℕ) (x : κ → K) : Prop := ∃ φ ≠ (0 : K), ∀ O, Over k O → O.valuation φ * ht x O ≤ ht z O ^ c
def w231743 (A : Finset K) (a : K) : Prop := ∀ O : ValuationSubring K, Over k O → (∀ b ∈ A, b ∈ O) → a ∈ O
def w265173 (F : Set K) (O : ValuationSubring K) : Prop := ∀ δ : Derivation ℤ K K, w746031 δ O F → w746031 δ O univ
variable (σ : Type) [Fintype σ] [DecidableEq σ]
def w563048 (A : Finset K) (O : ValuationSubring K) : Prop := (∀ b ∈ A, b ∈ O) ∧ ∃ (u : σ → K) (i : σ), w220459 k O u i ∧ ∀ j ≠ i, u j ∈ A
variable {σ}
structure w873598 (T : Set K) (A : Finset K) (β : K) (h : σ → K) : Prop where
  mem : β ∈ A ∧ β ≠ 0 ∧ ∀ i, h i ∈ A
  unit : ∀ O : ValuationSubring K, Over k O → (∀ b ∈ A, b ∈ O) → O.valuation β = 1 → ∀ τ ∈ T ∪ range h, O.valuation τ = 1
  w107538 : ∃ D, w387038 (k := k) h D ∧ ∀ i, w231743 k A (h i * D i β / β) ∧ ∀ a, w231743 k A a → w231743 k A (h i * D i a)
variable (σ) in
def w775528 (T Ξ : Set K) : Prop := ∀ O : ValuationSubring K, Over k O → ∃ (A : Finset K) (β : K) (h : σ → K), ↑A ⊆ Ξ ∧ (∀ b ∈ A, b ∈ O) ∧ w873598 k T A β h
def w197049 (x : ι → K) (O : ValuationSubring K) (b : ι) (J : σ → ι) : Prop := let y := fun a => x (J a) / x b; w544874 k x σ O b ∧ (w351783 k O y ∨ range y ⊆ range x ∧ ∃ i, w220459 k O y i)
variable {k}
def w193074 (D : σ → Derivation k K K) (x : ι → K) : Prop := ∀ m g, (∀ O b (J : σ → ι), w197049 k x O b J → w588642 D O m g 1) → g ∈ w392597 D m
end w395860

def w358022 : Prop := w046856 fun k K _ _ _ => ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (z : ι → K) (x : κ → K) c c', (range x ⊆ insert 1 (range z) → w806956 k z 1 x) ∧ (w806956 k z c x → (c ≤ c' → w806956 k z c' x) ∧
  (∀ i, w806956 k z c ![x i]) ∧ ∀ (μ : Type) [Fintype μ] (w : μ → K), w806956 k x c' w → w806956 k z (c * c') w) ∧ ((∀ i, w806956 k z c ![x i]) → w806956 k z (card κ * c) x ∧ w806956 k z (card κ * c) fun I : Finset κ => ∏ i ∈ I, x i) ∧
  ∀ a b, w806956 k z c ![a] → w806956 k z c' ![b] → w806956 k z (c + c') ![a * b] ∧ w806956 k z (c + c') ![a / b] ∧ w806956 k z (c + c') ![a - b] ∧ ∀ p, w806956 k z (p * c) ![a ^ p]
def w560818 : Prop := w558847 fun k K σ _ _ _ _ _ _ _ => ∀ A : Finset K, Algebra.IsAlgebraic (adjoin k (A : Set K)) K → ∀ a, (∀ O, w563048 k σ A O → a ∈ O) → w231743 k A a
def w296086 : Prop := w159674 fun k K σ _ _ _ _ _ => ∀ A O (δ : Derivation k K K), w563048 k σ A O → (∀ R : Subalgebra k K, (∀ b ∈ A, b ∈ R) → adjoin k (R : Set K) = ⊤ → (∀ a ∈ R, a ∈ O ∧ δ a ∈ R) → w746031 δ O univ) ∧
  ∀ β ≠ (0 : K), O.valuation β < 1 → (∀ b ∈ A, δ b ∈ O) → δ β / β ∈ O → ∀ c, O.valuation (δ c) ≤ O.valuation c
def w300620 : Prop := w558847 fun k _ σ _ _ _ _ _ h D => ∀ T A β, w873598 k T A β h → (∀ i, ∀ τ ∈ T, w231743 k A (h i * D i τ / τ)) ∧
  ∀ O, w563048 k σ A O → (O.valuation β = 1 → w351783 k O h) ∧ (O.valuation β < 1 → ∀ i c, O.valuation (h i * D i c) ≤ O.valuation c)
def w928547 : Prop := w988133 fun k F K _ _ _ _ _ _ => ∀ n (t : K) (S : Finset F) (T Ξ : Set F), Transcendental F t → adjoin F {t} = ⊤ → S.Nonempty → (∀ a ∈ S, ∀ a' ∈ S, a ≠ a' → a - a' ∈ T) →
  w775528 k (Fin n) T Ξ → let j := algebraMap F K; let G := insert 1 ((fun a => t - j a) '' S ∪ image2 (fun a a' => j (a - a')) S S)
    w775528 k (Fin (n + 1)) (j '' T ∪ (fun a => t - j a) '' S) {w | ∃ c ∈ insert 1 Ξ, ∃ p ∈ G, ∃ q ∈ G, w = j c * p / q}
def w696546 : Prop := w988133 fun k F K _ _ _ _ _ _ => FiniteDimensional F K → ∀ n (T₀ Ξ : Set F) (T : Set K), w775528 k (Fin n) T₀ Ξ → (∀ O : ValuationSubring K, Over k O →
  (∀ τ ∈ T₀, O.valuation (algebraMap F K τ) = 1) → w265173 (range (algebraMap F K)) O ∧ ∀ τ ∈ T, O.valuation τ = 1) → w775528 k (Fin n) T (algebraMap F K '' Ξ)
def w416029 : Prop := w046856 fun k F _ _ _ => ∀ (d : ℕ) (Δ : Polynomial F), Δ.Monic → Δ.natDegree ≤ d → ∃ (f : Polynomial F) (S : Finset F) (N : ℕ), f.Monic ∧ 0 < f.natDegree ∧ f.natDegree ≤ d.factorial ∧
  S.Nonempty ∧ S.card ≤ d + 1 ∧ Δ * f.derivative ∣ (∏ a ∈ S, (f - Polynomial.C a)) ^ N ∧ ∀ O : ValuationSubring F, Over k O → ∀ γ ≥ 1, (∀ i, O.valuation (Δ.coeff i) ≤ γ) →
    ∀ a ∈ ↑S ∪ range f.coeff, O.valuation a ≤ γ ^ (d + 1) ^ (3 * d)
def w811387 (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ} (s : ℕ) (z : Fin n → K) (θ : K) (T : Finset K) : Prop := n ≤ s ∧ IsTranscendenceBasis k z ∧
  adjoin k (insert θ (range z)) = ⊤ ∧ finrank (adjoin k (range z)) K ≤ s ∧ T.card ≤ s ∧ 0 ∉ T ∧ ∀ τ ∈ insert θ T, w806956 k z s ![τ]
def w364452 : Prop := w046856 fun k K _ _ _ => ∀ n s (z : Fin (n + 1) → K) θ T, w811387 k s z θ T → ∃ p ≠ (0 : MvPolynomial (Fin (n + 1)) k), p.totalDegree ≤ (s + 2) ^ 4 ∧
  ∀ O, Over k O → (∀ i, z i ∈ O) → O.valuation (aeval z p) = 1 → w265173 (adjoin k (range z) : Set K) O ∧ ∀ τ ∈ T, O.valuation τ = 1
def w123946 (n s B : ℕ) : Prop := w046856 fun k K _ _ _ => ∀ (z : Fin n → K) θ T, w811387 k s z θ T → ∃ Ξ : Finset K, Ξ.card ≤ B ∧ (∀ ξ ∈ Ξ, w806956 k z B ![ξ]) ∧ w775528 k (Fin n) (T : Set K) Ξ
def w583614 : Prop := ∀ n s B, w123946 n ((s + 2) ^ (s + 2) ^ 9) B → w123946 (n + 1) s ((B + (s + 2) ^ (s + 2) ^ 9) ^ 2)
def w108480 : Prop := w850611 1 fun s B => ∀ n, w123946 n s B

def w342995 : Prop := w850611 1 fun s C => w189009 fun k _ σ _ _ _ _ _ _ _ D x => card σ ≤ s → ∀ l u, w626960 D s l x u → v667774 k C x
def w943397 : Prop := w189009 fun k K σ _ _ _ _ _ _ _ D x => ∀ s (y : σ → K) i, 1 ∈ range x → v667774 k s x → range y ⊆ range x → {O | w220459 k O y i}.encard ≤ s ∧ ∀ O π, w220459 k O y i → w369767 O π →
  (∀ p ≠ (0 : MvPolynomial σ k), O.valuation π ^ (s * p.totalDegree) ≤ O.valuation (aeval y p)) ∧ (∀ l, x l ≠ 0 → O.valuation π ^ (s * s) ≤ O.valuation (x l)) ∧
    ∀ u : σ → K, (∀ j, u j ∈ O) → O.valuation (π ^ s * w707046 D u) ≤ O.valuation (w707046 D y)
def w938007 : Prop := w558847 fun k K σ _ _ _ _ _ _ D => ∀ O (v h : σ → K) i N, w220459 k O v i → w369767 O (v i) → (∀ j, h j ∈ O ∧ O.valuation (v i) ^ N ≤ O.valuation (h j)) →
  O.valuation (w707046 D h) ≤ O.valuation (w707046 D v * ∏ j, h j) ∨ ∃ (i₀ : σ) (y : σ → K), w220459 k O y i₀ ∧ y i₀ = h i₀ ∧ ∀ j ≠ i₀, ∃ p ≤ N, ∃ q ≤ N, y j = h j ^ p / h i₀ ^ q
def w342439 : Prop := w189009 fun k K σ _ _ _ _ _ _ _ D ξ => ∀ s m g, 1 ∈ range ξ → v667774 k s ξ → w775528 k σ ∅ (range ξ) → (∀ O (u y : σ → K) i, w220459 k O u i →
  ((∀ j ≠ i, u j ∈ range ξ) ∧ range y ⊆ range ξ ∧ w351783 k O y) ∨ (∀ j, ∃ a b, ∃ p ≤ s ^ 4, ∃ q ≤ s ^ 4, u j = ξ a ^ p / ξ b ^ q) → w588642 D O m g 1) → g ∈ w392597 D m
def w032088 : Prop := w850611 1 fun s C => w189009 fun k K σ ι _ _ _ _ _ _ D ξ => card ι ≤ s → 1 ∈ range ξ → v667774 k s ξ → w775528 k σ ∅ (range ξ) →
  ∃ M ≤ C, ∃ x : Fin M → K, range ξ ⊆ range x ∧ w806956 k ξ C x ∧ w193074 D x

def w243048 : Prop := w850611 1 fun σ C => w558999 fun k _ => ∀ N ≤ σ, ∀ (X : Set (Fin N → k)) (L : Type) [Field L] [Algebra k L] (ξ : Fin N → L) (a : Fin σ → MvPolynomial (Fin N) k) (b : MvPolynomial (Fin N) k),
  w803620.v893965.v468098 σ X → (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) → (∀ i, (a i).totalDegree ≤ σ) → b.totalDegree ≤ σ → v667774 k C fun i => aeval ξ (a i) / aeval ξ b
def w989175 : Prop := w850611 1 fun σ c => ∀ N ≤ σ, ∀ m ≤ σ, w558847 fun k K κ _ _ _ _ _ y D => ∀ ξ : Fin N → K, range y ⊆ range ξ → adjoin k (range ξ) = ⊤ →
  (∀ θ ∈ w803620.v657442 k ξ, ∃ P ≠ (0 : MvPolynomial (Option κ) k), P.totalDegree ≤ σ ∧ aeval (Option.elim · θ y) P = 0) →
    ∃ d ≠ 0, ∀ g, w161820 D m (fun O => w803620.ht ξ O ^ (2 * N * m)) g → d * g ∈ Submodule.span k (insert 1 (range ξ)) ^ c
def w720146 : Prop := w850611 2 fun σ B => w558999 fun k _ => Uncountable k → ∀ N ≤ σ, ∀ X : Set (Fin N → k), w803620.v893965.v468098 σ X → ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ ⋃₀ 𝒵 = X ∧ ∀ Z ∈ 𝒵, w848704.w508020 X Z ∧ w803620.v893965.v468098 B Z
def w538605 : Prop := w850611 3 fun σ B => w558999 fun k _ => Uncountable k → ∀ N ≤ σ, ∀ X : Set (Fin N → k), w803620.v893965.v468098 σ X → ∃ S : Set (Fin N → k), S.encard ≤ B ∧ ∀ x ∈ X, ∃ s ∈ S, x = s ∨ w528174 X x s
def w687109 : Prop := w850611 1 fun σ B => w558999 fun k _ => ∀ (τ ι ν : Type) [Fintype τ] [Fintype ι] [Fintype ν] (N : MvPolynomial (τ ⊕ ι ⊕ ν) k), card τ + card ι + card ν ≤ σ → N.totalDegree ≤ σ → ∀ δ,
  ∃ M ≤ B, ∃ (X : Set (Fin M → k)) (e : ν ↪ Fin M), w803620.v893965.v468098 B X ∧ (· ∘ e) '' X = {t | ∃ c ≠ (0 : MvPolynomial ι k), ∃ P : MvPolynomial τ (MvPolynomial ι k), w841992 δ P ∧ w582664 t N = C c * P}
def w442759 : Prop := w850611 4 fun s B => w159674 fun k K σ _ _ _ _ _ => IsAlgClosed k → Uncountable k → ∀ M ≤ s, ∀ x : Fin M → K, 1 ∈ range x → adjoin k (range x) = ⊤ → v667774 k s x → ∀ U : Fin (B + 1) → Fin s → K,
  (∀ i, U i ≠ 0 ∧ ∀ l, U i l ∈ w803620.v657442 k x ^ s) → ∃ i j, i < j ∧ ∃ g, ∀ J, ∃ φ ≠ (0 : K), ∀ O b, w544874 k x σ O b → O.valuation φ * w874281 O (U j) ^ J ≤ w874281 O (U i) ^ J * ht x O ^ g
def w008321 : Prop := w850611 1 fun s a => w558847 fun k K σ _ _ _ _ _ _ D => card σ ≤ s → ∀ (ι : Type) [Fintype ι] (x : ι → K) l u b (J : σ → ι), w626960 D s l x u → let y := fun i => x (J i) / x b
  AlgebraicIndependent k y → ∀ j > 0, ∀ t ∈ w392597 D (l * j), ∀ t' ∈ w392597 D (l * j), ∃ p ≠ (0 : MvPolynomial σ k), p.totalDegree ≤ a * j ∧ ∀ O, Over k O → O.valuation (aeval y p * (t / t')) ≤ ht y O ^ (a * j)
def w944105 (s : ℕ) (p : ∀ (k K σ : Type) [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ], (σ → Derivation k K K) → ∀ M, (Fin M → K) → ℕ → Prop) : Prop :=
  w558847 fun k K σ _ _ _ _ _ _ D => IsAlgClosed k → Uncountable k → Nonempty σ → ∀ M ≤ s, ∀ (x : Fin M → K) l u, 1 ∈ range x → adjoin k (range x) = ⊤ → w193074 D x → v667774 k s x → w626960 D s l x u → w403459 D s x →
    p k K σ D M x l
def w009565 : Prop := w850611 2 fun s e => w944105 s fun k K σ _ _ _ _ _ D M x l => ∀ m > 0, m < l → ∀ O b (J : σ → Fin M) π, w197049 k x O b J → w369767 O π → w915440 D (l * (2 * s + 1)) O π ∨
  ∃ r ≤ e * (2 * s + 1), ((w351783 k O fun a => x (J a) / x b) → r = 0) ∧ ∃ g, w161820 D (m + 2 * e) (fun O => ht x O ^ (s + 4 * card σ * e)) g ∧
    ∀ u : σ → K, (∀ j, u j ∈ O) → O.valuation (π ^ r * x b ^ (s + 4 * card σ * e) * w707046 D u ^ (m + 2 * e)) ≤ O.valuation g
def w303248 : Prop := w850611 2 fun s B => w944105 s fun k K _ _ _ _ _ _ D _ x l => ∀ m < l, ∀ c ≤ s, ∃ ψ ≠ (0 : K), ∃ U : Fin B → K, w803620.v657442 k U = w296947 D m (fun O => ht x O ^ c) ∧ ∀ i, ψ * U i ∈ w803620.v657442 k x ^ B
def w719271 : Prop := ∀ s, w944105 s fun k K σ _ _ _ _ _ D M x l => ∀ j, ∀ f : K, (∀ O b (J : σ → Fin M) π, w197049 k x O b J → w369767 O π → w915440 D (l * j) O π ∨ f ∈ O) → IsAlgebraic k f
def w811879 : Prop := w850611 5 fun s B => w944105 s fun _ _ _ _ _ _ _ _ _ _ _ l => l ≤ B
def w038654 : Prop := w850611 6 fun s B => w357067 s B True ℂ
def w543337 : Prop := w850611 7 fun s B => ∀ (k : Type) [Field k] [Algebra w687479 k], v021549 w687479 k → w357067 s B False k
def w835588 : Prop := ∃ C : ℕ → ℕ → ℕ, (∀ n m, C n m ≤ E 100 (n + m)) ∧ ∀ n, ∀ m > 0, (∀ d < n, w954675 d m) → w558847 fun k K σ _ _ _ _ _ _ D => ∀ [Algebra w687479 k], v021549 w687479 k → v775441 k K → w909576 k K → card σ = n →
  ∀ μ > 0, ∀ w, ∀ b > 0, w ≤ μ * b → b ^ n < finrank k (w392597 D w) → ∃ l > 0, l ≤ C n m * μ ∧ v080436 k K l
def w883580 : Prop := ∃ f : ℕ → ℕ → ℕ, (∀ n m, f n m ≤ E (100 ^ 8) (n + m)) ∧ ∀ n, ∀ m > 0, (∀ d < n, w954675 d m) → 0 < f n m ∧ w954675 n (f n m)
def w424917 : Prop := w883580 → w363232
end w258468.W
