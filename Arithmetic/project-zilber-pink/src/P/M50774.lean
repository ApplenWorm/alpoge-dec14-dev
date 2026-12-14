import P.M40798
import P.M87527

noncomputable section
namespace w439130.v274497
open w357961 w357961.w560388.w846893 MvPolynomial NumberField Module w439130.V w439130.V.v817492 w439130.w966260.v542217 v896959
open w439130.w906888 w439130.w906888.w487073
open w351061 (ht)
open w439130.V.v801307 (specialize v861911 w094033 v810589 v834387 w807485)
open w439130.V.w618655 (v992012 w332159)
open Fintype (card)

def w882362 : Prop := ∀ (a : ℕ) (G G' : ℕ → ℕ), v155653 a G G' → ∀ s n k c N : ℕ, n ≤ a → k ≤ s → c ≤ s →
  N ≤ G (w618655.v477383.w467986.w241222 G (s + a) + (s + a) + n * k) →
  G (G (G (s + n * k) + (s + a)) + N + (s + a + 1) ^ 4 + G (s + n * k) + 8 * (s + a + 1) ^ 2) +
    (c + 3 + (4 * N + 1) * s + 1) ≤ G' s

def w726592 : Prop := w155274 → w053831 →
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
    (𝒜 : v748001 γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (n k e k' K B B' N : ℕ)
    (den cof : MvPolynomial (Option γ ⊕ v810589 (σ ⊕ ν) φ) ℤ)
    (num : v834387 ζ φ → MvPolynomial (Option γ ⊕ v810589 (σ ⊕ ν) φ) ℤ) (δ C H r ρ ρ' : ℝ),
  w807485 𝒜 (n * k) e den cof num →
  (∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c, w094771 I c → w393499 𝒜 p n k e c) →
  (Nonempty φ → ∀ (p : ℕ) [Fact p.Prime] (c' : Option γ → WittVector p (w080701.w702044 p))
    (c : γ → WittVector p (w080701.w702044 p)), (∀ g, c' (some g) = c' none * c g) → w393499 𝒜 p n k e c →
    ∀ (τ : v810589 (σ ⊕ ν) φ ⊕ v834387 ζ φ → ℝ) (s s' : ℝ), 0 ≤ s → (∀ f, τ (.inl (v810589.v796865 f true)) ≤ s ∧
      τ (.inl (.inr (.inl (f, 2)))) ≤ s' ∧ ∀ i, τ (.inr (some (f, true, i))) ≤ s) →
    ∀ k'' ≥ K, v861911 p _ n (specialize c' den) (fun l => specialize c' (num l)) v810589.v412643 (.inr (.inr 0)) τ
      (τ (.inl (.inr (.inr 1))) + s' + (n * k : ℕ) * s) e k'') →
  (∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), w697787 F ≤ J → (∀ f i, ht (z f i) ≤ H * J) →
    (∀ f, β f ≠ 0 ∧ ht (β f) ≤ H * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) →
    ∃ (n' : φ → Bool → 𝓞 F) (w : φ → Bool → ζ → 𝓞 F) (y g : φ → 𝓞 F) (U M μ : 𝓞 F) (w366876 ν₁ : ℝ),
      (∀ f s, n' f s ≠ 0 ∧ w168457 (n' f s) ≤ w366876 ∧ ∀ i, (w f s i : F) = n' f s * z f i ∧ w168457 (w f s i) ≤ w366876) ∧
      (∀ f, w168457 (y f) ≤ ν₁ ∧ w168457 (g f) ≤ N * J) ∧ w366876 ≤ N * J ∧ ν₁ ≤ N * J ∧ U ≠ 0 ∧ w168457 U ≤ N * J ∧ M ≠ 0 ∧
      w168457 M ≤ N * w697787 F ∧ w168457 μ ≤ N * J ∧ ∑ f, (y f : F) * n' f true ^ (n * k) / β f ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n' f true ^ (n * k) / β f =
        U * (∑ f, (g f : F) * n' f false ^ (n * k) / β f + μ * ∑ f, (y f : F) * n' f true ^ (n * k) / β f) ∧
      ν₁ + (n * k : ℕ) * w366876 + w136331 β a b / finrank ℚ F ≤ w370835 U + N * w697787 F) →
  (∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : Option γ → 𝓞 F) z τ M,
    w505932 den num k' B ρ' J c z τ M → 0 ≤ γ' → (γ' + 1 / k') * J ≤ w370835 (z (.inl (.inr (.inr 0)))) →
    (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* v608917 p), k' < p → IsUnit (s M) →
      v861911 p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) v810589.v412643 (.inr (.inr 0))
        τ γ' e k') →
    w094033 e (r * J) fun i => z (.inl (v810589.v412643 i))) →
  (∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (c : γ → F) (t : σ ⊕ ν → F) (ϑ : F), 1 ≤ J →
    (∀ g, ht (c g) ≤ J) → (∀ l, ht (t l) ≤ C * J) → ht ϑ ≤ C * J →
    (∀ f i, ht (w930919 c t ϑ (𝒜.z f i) / w021680 c t 𝒜.D) ≤ H * J) ∧
      ∀ f, ht (w930919 c t ϑ (𝒜.β f) / w021680 c t 𝒜.D) ≤ H * J) →
  0 < B' → B ≤ B' → K ≤ k' → k + 1 ≤ k' → N ≤ k' → (card (σ ⊕ ν) : ℝ) * C + 2 ≤ k' → card γ + 2 ≤ k' → 2 ≤ k' * δ →
  0 < ρ → ρ ≤ 1 → (card γ + 2) * ρ ≤ ρ' → 4 * N * ρ ≤ δ →
  w451509.w649349 𝒜 I e B' δ C r ρ

def w068078 : Prop := w882362 → w726592 → w100131

theorem w062011 (levels : w882362) (conclusion : w726592)
    (parts : w068078) : w100131 :=
  parts levels conclusion

end w439130.v274497
