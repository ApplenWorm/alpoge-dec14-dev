import P.M33989
import P.M29818

set_option autoImplicit false
noncomputable section
namespace w258468.P
open MvPolynomial IntermediateField Set Module
open w803620 (w046856 w159674 w558847 w387038 w588642 w141995 w927134 w220459 w369767 ht)
open w258468.W (w806956 w231743 w563048)
open w341306.w618655 (w686899)
open w955610 (w001567 Over)
open w740347.w196953.J (w707046)
open Fintype (card)
open w419881.w688233
section w395860
variable (k : Type) {K ι κ σ : Type} [Field k] [Field K] [Algebra k K] [Fintype ι] [Fintype κ] [Fintype σ] [DecidableEq σ]
def w875373 (O : ValuationSubring K) (a : K) : ℕ := sSup {e | ∀ π, w369767 O π → O.valuation a ≤ O.valuation π ^ e}
def w116281 (A : Finset K) (h : σ → K) : Prop := (∀ i, h i ∈ A) ∧ ∃ D, w387038 (k := k) h D ∧ ∀ i a, w231743 k A a → w231743 k A (D i a)
def Sc (z : ι → K) (p : K) (A : Finset K) (h : σ → K) (η : K) : Prop := w116281 k A h ∧ η ∈ range z ∧ ∀ O : ValuationSubring K, Over k O → (∀ a ∈ A, a ∈ O) →
  O.valuation η = ht z O ∧ ((∀ i, O.valuation (h i) = 1) → O.valuation η = 1 ∧ O.valuation p = 1)
variable (σ) in
def w753068 (z : ι → K) (p : K) (Ξ : Set K) : Prop := ∀ O : ValuationSubring K, Over k O → ∃ (A : Finset K) (h : σ → K) (η : K), ↑A ⊆ Ξ ∧ (∀ a ∈ A, a ∈ O) ∧ Sc k z p A h η
def v904517 (O : ValuationSubring K) (h : σ → K) : Prop := ∃ (i : σ) (y : σ → K), w220459 k O y i ∧ y i = h i ∧ ∀ j ≠ i, y j = h j ^ w875373 O (h i) / h i ^ w875373 O (h j)
def w265480 (n s : ℕ) (Λ : ℕ → Submodule k K) (x : ι → K) : Prop := (∀ i j, Λ i * Λ j ≤ Λ (i + j)) ∧ (∃ u ≠ 0, ∀ i, u * x i ∈ Λ 1) ∧ 1 ∈ Λ 0 ∧ ∀ j > 0, (Λ j).FG ∧ finrank k (Λ j) ≤ (s * j) ^ n
variable {k} (D : σ → Derivation k K K) (μ : ValuationSubring K → ℕ)
def w056814 (O : ValuationSubring K) (m : ℕ) (g : K) (γ : O.ValueGroup) : Prop := ∀ π, w369767 O π → w588642 D O m (g * π ^ (m - m ⌈/⌉ μ O)) γ
def v762676 (z : ι → K) (m c : ℕ) : Submodule k K := Submodule.span k {g | w141995 D μ m (fun O => ht z O ^ c) g}
def w403459 (c : ℕ) (z : ι → K) : Prop := ∀ m > 0, v762676 D μ z m c ≠ ⊥
def w524132 (l : ℕ) (z : ι → K) : Prop := 0 < l ∧ ∃ u ≠ 0, w141995 D μ l (fun O => (ht z O)⁻¹) u
variable (k) in
def w197049 (s : ℕ) (x : ι → K) (O : ValuationSubring K) (b : ι) (J : σ → ι) : Prop := let y := fun a => x (J a) / x b
  w544874 k x σ O b ∧ (w351783 k O y ∧ μ O = 1 ∨ μ O ≤ s ∧ range y ⊆ range x ∧ ∃ i, w220459 k O y i)
def w193074 (s : ℕ) (z : κ → K) (x : ι → K) : Prop := (∀ O, Over k O → ∃ e, O.valuation e * ht z O = ht x O ∧ ∀ O', Over k O' → O'.valuation e * ht z O' ≤ ht x O') ∧
  ∀ m c g, (∀ O b (J : σ → ι), w197049 k μ s x O b J → w056814 D μ O m g (ht z O ^ c)) → g ∈ v762676 D μ z m c
end w395860

def w916509 : Prop := w558847 fun k K σ _ _ _ _ _ _ D => ∀ μ O (h : σ → K) D' m g (e : K), w927134 k O → w387038 (k := k) h D' → (∀ i, h i ∈ O) → e ≠ 0 → let G := g * ((∏ i, h i) / w707046 D h) ^ m / e
  (¬ v904517 k O h → G ∈ O → w056814 D μ O m g (O.valuation e)) ∧ (v904517 k O h → (∀ i c, O.valuation (h i * D' i c) ≤ O.valuation c) ∧
    (w056814 D μ O m g (O.valuation e) ↔ G ∈ O ∧ (G ≠ 0 → m ⌈/⌉ μ O ≤ w875373 O G)))
def w592593 : Prop := w159674 fun k K σ _ _ _ _ _ => ∀ A (h : σ → K) O O' (r r' : ℕ), w116281 k A h → (∀ a ∈ A, a ∈ O ∧ a ∈ O') → v904517 k O h → v904517 k O' h →
  (∀ G, w231743 k A G → O.valuation G < 1 → O'.valuation G < 1) → (∀ i, r * w875373 O (h i) ≤ r' * w875373 O' (h i)) → ∀ G ≠ 0, w231743 k A G → r * w875373 O G ≤ r' * w875373 O' G
def w258227 : Prop := w159674 fun k K σ _ _ _ _ _ => ∀ A (h : σ → K), w116281 k A h →
  ((fun O : ValuationSubring K => {G | w231743 k A G ∧ O.valuation G < 1}) '' {O | (∀ a ∈ A, a ∈ O) ∧ v904517 k O h}).encard ≤ (2 ^ card σ * finrank (adjoin k (range h)) K : ℕ)
def w604552 : Prop := w558847 fun k K σ _ _ _ _ _ _ D => ∀ μ (ι : Type) [Fintype ι] (z : ι → K) p A (h : σ → K) η, Sc k z p A h η → (∀ O, w563048 k σ A O → w351783 k O h ∧ ((∀ i, O.valuation (h i) = 1) ∨ v904517 k O h)) ∧
  ∀ m c g, (∀ O, w563048 k σ A O → w056814 D μ O m g (ht z O ^ c) ∧ ((∀ i, O.valuation (h i) = 1) → μ O = 1)) → w231743 k A (g * ((∏ i, h i) / w707046 D h) ^ m / η ^ c)
def w003514 : Prop := ∀ F : ℕ → ℕ, Computable F → w686899 fun s T => ∀ (ι : Type) (col : ι → Fin s) (v : ι → Fin s → ℕ), ∃ N, s ≤ N ∧ F N ≤ T ∧
  ∀ i, ∑ a, v i a ≤ F N → ∃ j, col j = col i ∧ v j ≤ v i ∧ ∑ a, v j a ≤ N
def w513514 : Prop := w686899 fun s C => w189009 fun k K σ ι _ _ _ _ _ _ D ξ => ∀ μ (κ : Type) [Fintype κ] (z : κ → K) p, card ι + card κ ≤ s → 1 ∈ range z → range z ⊆ range ξ → w753068 k σ z p (range ξ) →
  (∀ A (h : σ → K) η O, ↑A ⊆ range ξ → Sc k z p A h η → (∀ a ∈ A, a ∈ O) → (w563048 k σ A O → (∀ i, O.valuation (h i) = 1) → μ O = 1) ∧ (v904517 k O h → ∀ i, μ O * w875373 O (h i) ≤ s)) →
    ∃ M ≤ C, ∃ x : Fin M → K, range ξ ⊆ range x ∧ w806956 k ξ C x ∧ w193074 D μ s z x

def w228796 : Prop := w686899 fun s a => w558847 fun k K σ _ _ _ _ _ _ _ => ∀ (ι : Type) [Fintype ι] (x : ι → K) Λ, card σ ≤ s → 1 ∈ range x → w265480 k (card σ) s Λ x →
  (∀ b (J : σ → ι), let y := fun i => x (J i) / x b; AlgebraicIndependent k y → ∀ j > 0, ∀ t ∈ Λ j, ∀ t' ∈ Λ j, ∃ p ≠ (0 : MvPolynomial σ k), p.totalDegree ≤ a * j ∧
    ∀ O, Over k O → O.valuation (aeval y p * (t / t')) ≤ ht y O ^ (a * j)) ∧ (adjoin k (range x) = ⊤ → v667774 k a x ∧ (card ι ≤ s → ∀ j ≤ s, 0 < j → ∀ (V : Submodule k K), ∀ φ ≠ (0 : K),
      (∀ g ∈ V, φ * g ∈ Λ j) → ∃ ψ ≠ (0 : K), ∃ U : Fin a → K, w803620.v657442 k U = V ∧ ∀ i, ψ * U i ∈ w803620.v657442 k x ^ a))
def w398191 : Prop := w558847 fun _ K σ _ _ _ _ _ _ D => ∀ μ (ι : Type) [Fintype ι] (x : ι → K) b (y u : σ → K) i m c, x b ≠ 0 → (∀ j, y j ∈ range fun l => x l / x b) → (∀ j ≠ i, u j ∈ range fun l => x l / x b) →
  w707046 D y ≠ 0 → ∀ g ∈ v762676 D μ x m c, x b ^ (c + 4 * card σ) * w707046 D y ^ (m + 1) * w707046 D (Function.update u i (g / (x b ^ c * w707046 D y ^ m))) ∈ v762676 D μ x (m + 2) (c + 4 * card σ)
def w700156 : Prop := w558847 fun k K σ _ _ _ _ _ _ D => ∀ μ (ι : Type) [Fintype ι] (x : ι → K) O b (J : σ → ι) π m c e g, let w := w707046 D fun a => x (J a) / x b
  1 ∈ range x → w544874 k x σ O b → (w351783 k O fun a => x (J a) / x b) → w369767 O π → g ∈ v762676 D μ x m c → O.valuation (π ^ (e + 1) * x b ^ c * w ^ m) ≤ O.valuation g →
    ∃ g' ∈ v762676 D μ x (m + 2) (c + 4 * card σ), O.valuation (π ^ e * x b ^ (c + 4 * card σ) * w ^ (m + 2)) ≤ O.valuation g'
def w944105 (s : ℕ) (p : ∀ (k K σ : Type) [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ], (σ → Derivation k K K) → (ValuationSubring K → ℕ) → ∀ M, (Fin M → K) → ℕ → ℕ →
    (ValuationSubring K → K → Prop) → Prop) : Prop :=
  w558847 fun k K σ _ _ _ _ _ _ D => IsAlgClosed k → Nonempty σ → ∀ μ (κ : Type) [Fintype κ] (z : κ → K), ∀ M ≤ s, ∀ c ≤ s, ∀ (x : Fin M → K) l l', 1 ∈ range x → adjoin k (range x) = ⊤ → w193074 D μ s z x → v667774 k s x →
    w806956 k z c x → w403459 D μ c z → w524132 D μ l' z → (∀ j > 0, (v762676 D μ z (l * j) (2 * c * j)).FG ∧ finrank k (v762676 D μ z (l * j) (2 * c * j)) ≤ (s * j) ^ card σ) → 0 < l →
      p k K σ D μ M x l c fun O π => ∀ j, ∀ t ∈ v762676 D μ z (l * j) (2 * c * j), w056814 D μ O (l * j) t (O.valuation π ^ j * ht z O ^ (2 * c * j))
def w009565 : Prop := w686899 fun s e => w944105 s fun k K σ _ _ _ _ _ D μ M x l c Γ => ∀ m > 0, m < l → ∀ O b (J : σ → Fin M) π, w197049 k μ s x O b J → w369767 O π → Γ O π ∨
  ∃ r ≤ (e + 1) * (2 * s + 3), ((w351783 k O fun a => x (J a) / x b) → μ O = 1 → r = 0) ∧ ∃ g ∈ v762676 D μ x (m + 2 * e) (c + 4 * card σ * e), ∀ u : σ → K, (∀ j, u j ∈ O) →
    O.valuation (π ^ r * x b ^ (c + 4 * card σ * e) * w707046 D u ^ (m + 2 * e)) ≤ O.valuation (g * π ^ (m + 2 * e - (m + 2 * e) ⌈/⌉ μ O))
def w719271 : Prop := ∀ s, w944105 s fun k K σ _ _ _ _ _ _ μ M x _ _ Γ => ∀ f : K, (∀ O b (J : σ → Fin M) π, w197049 k μ s x O b J → w369767 O π → Γ O π ∨ f ∈ O) → IsAlgebraic k f
def w811879 : Prop := w686899 fun s B => w944105 s fun _ _ _ _ _ _ _ _ _ _ _ _ l _ _ => l ≤ B
def w947202 (s l : ℕ) {k K σ ι : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] [Fintype ι] (D : σ → Derivation k K K) (μ : ValuationSubring K → ℕ) (z : ι → K) (p : K) : Prop :=
  w524132 D μ l z ∧ w403459 D μ s z ∧ (∀ j > 0, (v762676 D μ z (l * j) 0).FG ∧ finrank k (v762676 D μ z (l * j) 0) ≤ (s * j) ^ card σ) ∧ ∀ O, (∀ i, z i ∈ O) → O.valuation p = 1 → μ O = 1
def w772303 : Prop := w686899 fun s B => w189009 fun k K σ ι _ _ _ _ _ _ D ξ => IsAlgClosed k → Nonempty σ → ∀ μ (κ : Type) [Fintype κ] (z : κ → K) p l, card ι + card κ ≤ s → 1 ∈ range z → range z ⊆ range ξ →
  (∀ i, ξ i ≠ 0) → w806956 k z s ξ → w753068 k σ z p (range ξ) → w947202 s l D μ z p → l ≤ B

def w823596 {L : Type} [Field L] [Algebra ℂ L] {n M b : ℕ} (r : ℕ) (a : Fin b → Fin b → Fin M) (h : Fin b → Fin n → Fin b) (η : Fin b → Option (Fin (n + 1))) (R : Fin b → Fin b → MvPolynomial (Option (Fin n)) ℂ)
    (V : Fin b → Fin b → Fin n → MvPolynomial (Fin b) ℂ) (Q : (Fin b → Fin b) → Fin b → MvPolynomial (Fin b) ℂ) (z : Fin (n + 1) → L) (p : L) (ξ : Fin M → L) : Prop :=
  (∀ i, ξ i ≠ 0) ∧ (∀ w : Fin b → Fin b, ∑ c, (ξ (a c (w c)))⁻¹ * aeval (fun c => (ξ (a c (w c)))⁻¹) (Q w c) = 1) ∧ ∀ c, let e := (η c).elim 1 z; let β := (∏ i, ξ (a c (h c i))) ^ r
    (∀ o : Option (Fin (n + 1)), ∃ l, ξ (a c l) * e = o.elim 1 z) ∧ (∃ l, ξ (a c l) = β * e) ∧ (∃ l, ξ (a c l) * p = β) ∧ ∀ l, let y := fun o : Option (Fin n) => ξ (a c (o.elim l (h c)))
      aeval y (R c l) = 0 ∧ aeval y (pderiv none (R c l)) ≠ 0 ∧ ∀ i, aeval y (pderiv (some i) (R c l)) + aeval (ξ ∘ a c) (V c l i) * aeval y (pderiv none (R c l)) = 0
def w452652 (b : ℕ) {n : ℕ} (P p : MvPolynomial (Fin (n + 1)) ℂ) : Prop := ∃ M ≤ b, ∃ r ≤ b, ∃ (A : Option (Fin M) → MvPolynomial (Fin (n + 1)) ℂ) (a : Fin b → Fin b → Fin M) (h : _) (η : _) (R : _) (V : _) (Q : _),
  (∀ o, (A o).totalDegree ≤ b) ∧ (∀ c l, (R c l).totalDegree ≤ b ∧ ∀ i, (V c l i).totalDegree ≤ b) ∧ (∀ w c, (Q w c).totalDegree ≤ b) ∧ (∃ z, eval z P = 0 ∧ eval z (A none) ≠ 0) ∧
    ∀ z ξ, eval z P = 0 → eval z (A none) ≠ 0 → (∀ i, eval z (A none) * ξ i = eval z (A (some i))) → w823596 r a h η R V Q z (eval z p) ξ
def w029059 : Prop := w558847 fun k K σ _ _ _ _ _ _ _ => ∀ N (z : Fin N → K) (p : MvPolynomial (Fin N) k), adjoin k (range z) = ⊤ → (∀ i, z i ≠ 0) → aeval z p ≠ 0 → ∃ 𝒜 : Finset (Finset K),
  (∀ O, Over k O → ∃ A ∈ 𝒜, ∀ a ∈ A, a ∈ O) ∧ ∀ A ∈ 𝒜, ∃ (h : σ → K) (D : _) (e : ℕ), ∃ η ∈ insert 1 (range z), w387038 (k := k) h D ∧
    ∀ a ∈ range h ∪ image2 (fun i a => D i a) univ A ∪ (· / η) '' insert 1 (range z) ∪ {(∏ i, h i) ^ e * η, (∏ i, h i) ^ e / aeval z p}, a ∈ Algebra.adjoin k (A : Set K)
def w914087 (q : ∀ {n : ℕ}, MvPolynomial (Fin (n + 1)) ℂ → MvPolynomial (Fin (n + 1)) ℂ → Prop) {n : ℕ} (P p : MvPolynomial (Fin (n + 1)) ℂ) : Prop :=
  Irreducible P → (∃ z, eval z P = 0 ∧ eval z p ≠ 0 ∧ ∀ i, z i ≠ 0) → q P p
def w229264 : Prop := ∀ n (P p : MvPolynomial (Fin (n + 1)) ℂ), ∃ b, w914087 (w452652 b) P p
def w828453 : Prop := ∀ (Γ : w632472) b n (P p : ∀ a, MvPolynomial (Fin (n a + 1)) ℂ), w417231 Γ b → w417231 Γ n → w309431 Γ P → w309431 Γ p → w418122 Γ fun a => w914087 (w452652 (b a)) (P a) (p a)
def w106687 : Prop := w686899 fun s c => ∀ n ≤ s, ∀ P p : MvPolynomial (Fin (n + 1)) ℂ, P.totalDegree ≤ s → p.totalDegree ≤ s → ∃ b ≤ c, w914087 (w452652 b) P p
def w478702 : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] n b (z : Fin (n + 1) → K) P p, IsTranscendenceBasis ℂ (z ∘ Fin.succ) → adjoin ℂ (range z) = ⊤ → w001567 ℂ z = Ideal.span {P} → w452652 b P p →
  ∃ M ≤ b, ∃ ξ : Fin M → K, (∀ i, ξ i ≠ 0) ∧ w806956 ℂ z b ξ ∧ w753068 ℂ (Fin n) (Option.elim · 1 z) (aeval z p) (range ξ)
def w038654 : Prop := w686899 fun s B => ∀ (K : Type) [Field K] [Algebra ℂ K], ∀ n ≤ s, ∀ (z : Fin (n + 1) → K) D μ (p : MvPolynomial (Fin (n + 1)) ℂ) l, 0 < n → w387038 (k := ℂ) (z ∘ Fin.succ) D → z 0 ≠ 0 →
  adjoin ℂ (range z) = ⊤ → (∃ P ≠ (0 : MvPolynomial _ ℂ), P.totalDegree ≤ s ∧ aeval z P = 0) → p.totalDegree ≤ s → aeval z p ≠ 0 → w947202 s l D μ z (aeval z p) → l ≤ B
end w258468.P
