import P.M17130
set_option autoImplicit false
noncomputable section
namespace w810138.w527224
open Matrix Complex
open w810138.w250134 (w455416 w377109 v436134 val w059768 v827334 v405171 v795985 w357067 w418758)
open w810138.w645496 (w870640 w231743 v489348)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def w098449 : Prop := ∀ g (l : ℕ), l.Prime → Odd l → ∀ τ ∈ w499241 g, ∀ (s κ : ℂ) (O : ValuationSubring ℂ) (a b : v460876 g ℤ),
  O.valuation (2 * l : ℂ) = 1 → O.valuation κ = 1 → w767388 O.valuation l (fun x => s * w259060 (2 * l) τ x) →
  w508730 32 a → w508730 32 b → w217070 (32 * l ^ 2) (aᵀ * J (Fin g) ℤ * a) (J (Fin g) ℤ) →
  w217070 (32 * l ^ 2) (bᵀ * J (Fin g) ℤ * b) (J (Fin g) ℤ) →
  (∀ x, O.valuation (s * w259060 (2 * l) τ (a *ᵥ x) - κ * (s * w259060 (2 * l) τ (b *ᵥ x))) < 1) →
  w217070 (32 * l) a b ∨ w217070 (32 * l) a (-b)
def w800042 : Prop := ∀ g σ (τ : w300491 g) u (𝔥 : Lie g) N₀ v, w180751 σ τ τ u → w508730 4 (u 4) → w261936 𝔥 τ → v547096 𝔥 N₀ v →
  ∀ N : ℕ, 0 < N → ∀ A B : v460876 g ℤ, w217070 N (u N * A) (B * u N) → w217070 N (u N * v987712 v A) (v987712 v B * u N)
def w401313 : Prop := ∀ g M m, v080436 g M → ∀ (I : v167553 g M m) c₀ a τ τ' (S : Fin m → ℂ) X (𝔥 : Lie g) N₀ v (l : ℕ),
  w588642 I c₀ τ τ' S → Is I X S (.inl a) → (∀ i, IsAlgebraic ℚ (S i)) → w261936 𝔥 τ → v547096 𝔥 N₀ v → l.Prime → Odd l →
  ∃ v', ∀ (O : ValuationSubring ℂ) σ, O.valuation (M * l : ℂ) = 1 → (∀ i, S i ∈ O) → w521768 O σ →
    (∀ c, σ (S (I.u c)) = S (I.u' c)) → w902096 l v v' (S I.ζ) (S I.z) (v482476 l c₀ τ) (v482476 l c₀ τ') O (.inl a : w568236 g M)
def w845030 : Prop := ∀ g M, v080436 g M → ∀ (c₀ : w529675 g M) (τ : w300491 g) (k : w870640) (𝔥 : Lie g) N₀ v (l a₁ : ℕ)
  (O : ValuationSubring ℂ) (z π : ℂ), w231743 M k τ → w814753 M τ c₀ ≠ 0 → w261936 𝔥 τ → v547096 𝔥 N₀ v → l.Prime → M + 2 * g < l →
  O.valuation (M * l : ℂ) = 1 → π ∈ k → π ≠ 0 → O.valuation π < 1 →
  (∀ x ∈ k, O.valuation x < 1 → O.valuation x ≤ O.valuation π) → O.valuation z = O.valuation π ^ a₁ → ¬ l ∣ a₁ →
  ∃ N s, ¬ (l : ℤ) ∣ s ∧ w685173 l v N ∧ ∀ a η D j, w812906 l z (v482476 l c₀ τ) O a η D j → w993658 l N s a D j
def w818717 : Prop := ∀ g M m n, v080436 g M → ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : v167553 g M m) c₀ t τ τ' S X Z (T : Fin (n + 1) → L) ξ ev N
  (l : ℕ) (G : v893965 g L) v v' (w : ValuationSubring ℂ) (O : ValuationSubring L), w704127 I c₀ t τ τ' S X Z T ξ ev N →
  l.Prime → Odd l → G.v364617 I c₀ l ξ → G.w186797 c₀ l (val ev) τ τ' → S I.z ≠ 0 → w.valuation (2 * N : ℂ) = 1 → (∀ i, S i ∈ w) →
  w902096 l v v' (S I.ζ) (S I.z) (v482476 l c₀ τ) (v482476 l c₀ τ') w t → w250134.Over (w059768 T) (MvPolynomial.X 0) O →
  O.valuation (ξ I.z) < 1 → w688599 T (G.K T ξ) ev w O → (t.isLeft → w870515 (ξ I.ζ) G.U G.U' O) →
  v747052 l v v' (ξ I.ζ) (ξ I.z) G.U G.U' O t
def w642110 : Prop := ∀ m n (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (S : Fin m → ℂ) X Z (T : Fin (n + 1) → L) ξ ev N (i₀ : Fin m) (Q : MvPolynomial (Fin m) ℤ)
  (E : IntermediateField (v436134 T) L) [FiniteDimensional (v436134 T) E] (O : ValuationSubring L) (w : ValuationSubring ℂ)
  (ψ : L) (M₀ : ℕ), v827334 S X Z T ξ ev N → T 0 = ξ i₀ * MvPolynomial.aeval ξ Q → ξ i₀ ∈ E → ψ ∈ E → ψ ∈ w455416 T →
  w250134.Over (w059768 T) (MvPolynomial.X 0) O → w.valuation (N : ℂ) = 1 → (∀ i, S i ∈ w) →
  (∀ σ : L ≃ₐ[v436134 T] L, O.valuation (σ (ξ i₀)) < 1 → w688599 T E ev w (v132842 O σ) →
    O.valuation (σ ψ) ≤ O.valuation (T 0) ^ M₀) → w.valuation (val ev ψ) ≤ w.valuation (S i₀) ^ M₀
def w895880 : Prop := ∀ (k : w870640) [NumberField k] (κ : Type) [Fintype κ] (y : κ → k) (z : k) (x : ℂ) (D M₀ : ℕ) (B : ℝ)
  (𝒬 : Finset ℕ), x ≠ 0 → IsAlgebraic ℚ x → 1 ≤ B →
  (∀ (O : ValuationSubring ℂ) (γ : O.ValueGroup), 1 ≤ γ → (∀ i, O.valuation (y i : ℂ) ≤ γ) → O.valuation x ≤ γ ^ D) →
  (∀ (σ : ℂ ≃+* ℂ) (ρ : ℝ), 1 ≤ ρ → (∀ i, ‖σ (y i)‖ ≤ ρ) → ‖σ x‖ ≤ B * ρ ^ D) →
  (∀ p ∈ 𝒬, p.Prime ∧ ∃ w : ValuationSubring k, w.valuation (p : k) < 1 ∧ w.valuation z < 1 ∧
    ∀ O : ValuationSubring ℂ, O.comap (algebraMap k ℂ) = w → O.valuation x ≤ O.valuation (z : ℂ) ^ M₀) →
  M₀ * ∑ p ∈ 𝒬, Real.log p ≤ Module.finrank ℚ k * Real.log B + D * Height.logHeight fun o : Option κ => o.elim 1 y
def w026662 : Prop := ∀ m (σ : Type) [Fintype σ] (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (S : Fin m → ℂ) X Z (T : σ → L) ξ ev N (ψ : L) (D : ℕ) (B : ℝ),
  v827334 S X Z T ξ ev N → 1 ≤ B → w357067 T ψ D B → ((∀ i, IsAlgebraic ℚ (S i)) → IsAlgebraic ℚ (val ev ψ)) ∧
  (∀ (O : ValuationSubring ℂ) (γ : O.ValueGroup), 1 ≤ γ → (∀ i, O.valuation (S i) ≤ γ) →
    O.valuation (val ev ψ) ≤ γ ^ (X * D)) ∧
  ∀ (s : ℂ ≃+* ℂ) (ρ : ℝ), 1 ≤ ρ → (∀ i, ‖s (S i)‖ ≤ ρ) → ‖s (val ev ψ)‖ ≤ B * 2 ^ (X * D) * ρ ^ (X * D)
def w687109 : Prop := ∃ c : ℕ, ∀ Y w219439 : ℕ, 2 ≤ Y → 0 < w219439 → w219439 ≤ 2 ^ Y → ∃ l : ℕ, l.Prime ∧ Y < l ∧ l ≤ Y ^ c ∧ ¬ l ∣ w219439
def w164138 : Prop := ∃ c : ℕ, ∀ (k : Type) [Field k] [NumberField k], Real.log |(NumberField.discr k : ℝ)| ≤
  (Module.finrank ℚ k : ℝ) ^ c * ∑ p ∈ (NumberField.discr k).natAbs.primeFactors, Real.log p
def w248785 : Prop := ∀ (k : w870640) [NumberField k] (p : ℕ), p.Prime → (p : ℤ) ∣ NumberField.discr k →
  ∃ O σ, O.valuation (p : ℂ) < 1 ∧ w521768 O σ ∧ ∃ a ∈ k, σ a ≠ a
def w102575 : Prop := ∀ (k : w870640) [NumberField k] (O O' : ValuationSubring ℂ) σ,
  O.comap (algebraMap k ℂ) = O'.comap (algebraMap k ℂ) → w521768 O σ →
  ∃ σ', w521768 O' σ' ∧ ∀ a ∈ k, σ a ∈ k → σ' a = σ a
def w710439 : Prop := ∀ (k : Type) [Field k] [NumberField k] (x : k) (A : ℕ) (𝒬 : Finset ℕ), x ≠ 0 →
  (∀ p ∈ 𝒬, p.Prime ∧ ∃ (w : ValuationSubring k) (π : k), w.valuation (p : k) < 1 ∧ w.valuation π < 1 ∧
    w.valuation x ≤ w.valuation π ^ A) → A * ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight₁ x
def w064731 : Prop := ∀ (k k' : Type) [Field k] [NumberField k] [Field k'] [NumberField k'] (κ : Type) [Fintype κ]
  (y : κ → k), (∀ φ : k →+* k', Height.logHeight (φ ∘ y) ≤ Module.finrank ℚ k' * Height.logHeight y) ∧
  (∀ i j, Height.logHeight₁ (y i / y j) ≤ Height.logHeight y) ∧
  (Height.logHeight fun o : Option κ => o.elim 1 y) ≤ ∑ i, Height.logHeight₁ (y i)

def w805224 : Prop := w797647 → w696546 → w837616 → w805687 → w865545 → w296086 → w964849 → w840114 → w547983 → w969794 → w120049 → w630782 → w719631 → w947552 → w837773 →
  w550012 → w435401 → w505611 → w468798.w153466 → w468798.w490032 → w468798.w106873 → w249175
def w875239 : Prop := w250134.w197067 → w250134.w092639 → w250134.w907405 → w315647 → w249175 → w805687 → w969794 → w818717 → w642110 → w026662 → w895880 → w687109 → w447711
def w807701 : Prop := w447711 → w401313 → w845030 → w102575 → w710439 → w064731 → w744651 → w311857 → w777587 → w460792
def w196864 : Prop := w543337 → w496287 → w645496.v116446 → w621237 → w164138 → w248785 → w460792 → w230523.w931733 → w814132 → w645496.w527224
end w810138.w527224
