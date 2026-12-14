import P.M36243

open scoped BigOperators
noncomputable section
namespace w439130.w906888.w735106
open w357961 w357961.w560388.w846893 MvPolynomial NumberField
open w439130.v896959 (w168457)
open w439130.E.w735106 (w056039 w844196 w568198 w147868 w582906 w927159 w093005 w885182 w029735 w232697 w451514 w024830 w529005)

def v200100 (F : Type) [Field F] [NumberField F] : ℝ := 2 * (Module.finrank ℚ F : ℝ) ^ 2 * Real.exp (w836812 F)

def w620208 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a u : 𝓞 F), u ≠ 0 →
    ∃ c : 𝓞 F, ∀ w : InfinitePlace F, w ((a - c * u : 𝓞 F) : F) ≤ v200100 F * w (u : F)

def w118186 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Fintype ι] (n s k : ℕ),
  Fintype.card ι ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), 0 < J →
    (∀ l, w168457 (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (w370835 (z (u j)) / J)) →
    M ≠ 0 → w370835 M ≤ k * J →
  (∀ l, 0 ≤ τ l) ∧ (∀ l, 0 ≤ w716883 (s := s) n k τ u l ∧ w716883 (s := s) n k τ u l ≤ 1 / 4) ∧
  (∀ j < s, g j ≤ w093005 k ∧ z (u j) ≠ 0 ∧ z (u j) ∣ w744622 s z u M ∧ w370835 (z (u j)) ≤ w885182 k * J / 4 ∧
    0 ≤ w451514 k γ j ∧ w451514 k γ j + 1 / (w093005 k : ℝ) ≤ g j * (w370835 (z (u j)) / (w885182 k * J)) ∧ γ j ≤ (k : ℝ) ^ 2 / 4) ∧
  w744622 s z u M ≠ 0 ∧ w370835 (w744622 s z u M) ≤ w093005 k * (w885182 k * J)

def w148616 : Prop := w249830 → ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Fintype ι] (n s k : ℕ),
  Fintype.card ι ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F),
    v088870 ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) F ≤ J → (∀ l, w168457 (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ j < s, z (u j) ≠ 0 ∧ ∀ φ : F →+* ℂ, house (z (u j) : F) ≤ 3 * ‖φ (z (u j))‖) →
    q.Prime → (q : ℝ) ≤ 2 * (w885182 k * J) ^ 10 →
    (∀ j < s, ∀ w : InfinitePlace F,
      w (((q : 𝓞 F) ^ (w529005 n k q J + w986759 q (z (u j)) + 1) - c j * z (u j) : 𝓞 F) : F) ≤ v200100 F * w (z (u j) : F)) →
  (∀ l : w056039 ι Unit s, w859413 n k q J τ z u l * Real.log q ≤ w716883 n k τ u l * (w885182 k * J) ∧
    Q' * (w168457 (w696057 n k q J z u c l) - w859413 n k q J τ z u l * Real.log q) ≤ w885182 k * J) ∧
  (w093005 k : ℝ) * (Q' + 1) * Real.log q ≤ w885182 k * J

def w316820 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (w993658 Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ)
    (c : ℕ → 𝓞 F), 0 < J → Q' + 1 ≤ w993658 → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ i, w837088 k w993658 J (ρ i) ∧ eval z (ρ i) = 0) → q.Prime →
  (∀ i : w844196 κ Unit s, w837088 (w093005 k) Q' (w885182 k * J) (w126728 n k τ (w479713 n k τ ρ) ρ u i) ∧
    aeval (fun l => (w696057 n k q J z u c l : F) / (q : F) ^ w859413 n k q J τ z u l) (w126728 n k τ (w479713 n k τ ρ) ρ u i) = 0) ∧
  ∀ j < s, w696057 n k q J z u c (w829441 (ι := ι) s j) = z (u j)

def w380016 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ)
  (τ : ι → ℝ) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (R : Type) [CommRing R] (σ : 𝓞 F →+* R),
  (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ i, (ρ i).totalDegree ≤ k) →
  (∀ i : w844196 κ Unit s, MvPolynomial.map σ (w126728 n k τ (w479713 n k τ ρ) ρ u i) =
      w126728 n k τ (w479713 n k τ ρ) (fun i => MvPolynomial.map σ (ρ i)) u i) ∧
  ∀ i, (MvPolynomial.map σ (ρ i)).totalDegree ≤ k ∧
    (∀ a ∈ (MvPolynomial.map σ (ρ i)).support, Finsupp.weight (w927159 n k τ) a ≤ w479713 n k τ ρ i) ∧
    w479713 n k τ ρ i ≤ (n + 1) * k ^ 3

end w439130.w906888.w735106
