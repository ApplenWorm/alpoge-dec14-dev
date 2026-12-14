import P.M72632

open scoped BigOperators
noncomputable section
namespace w439130.w906888.w735106
open w357961 w357961.w560388.w846893 MvPolynomial NumberField
open w439130.v896959 (w168457)
open w439130.E.w735106 (w056039 w844196 w568198 w147868 w582906 w455204 w927159 w093005 w885182 w029735 w232697 w451514 w024830 w529005)

def w291650 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F),
  (x ≠ 0 → 1 ≤ house (x : F)) ∧ (∀ w : InfinitePlace F, w (x : F) ≤ house (x : F)) ∧
  (∃ w : InfinitePlace F, house (x : F) = w (x : F)) ∧
  0 ≤ w370835 x ∧ w370835 x ≤ w168457 x ∧ w370835 (x * y) ≤ w370835 x + w370835 y

def w399559 : Prop := ∀ (ι : Type) (n s k : ℕ) (τ : ι → ℝ) (u : ℕ → ι), 0 < n → n ≤ k →
  (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  (∀ l, (w582906 n k : ℝ) * τ l ≤ w927159 n k τ l ∧ w927159 n k τ l ≤ (n + 1) * k ^ 2) ∧
  (∀ l : w056039 ι Unit s, 0 ≤ w716883 (s := s) n k τ u l ∧ w716883 (s := s) n k τ u l ≤ 1 / 4) ∧
  ∀ j : Fin s, w716883 (s := s) n k τ u (w147868 j () 1) = w927159 n k τ (u j) * w029735 n k

def w816906 : Prop := w291650 → ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (n s k : ℕ), 0 < n → n ≤ k → s ≤ k →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), 0 < J →
    (∀ l, w168457 (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (w370835 (z (u j)) / J)) →
    M ≠ 0 → w370835 M ≤ k * J →
  (∀ j < s, g j ≤ w093005 k ∧ z (u j) ≠ 0 ∧ z (u j) ∣ w744622 s z u M ∧ w370835 (z (u j)) ≤ w885182 k * J / 4 ∧
    0 ≤ w451514 k γ j ∧ w451514 k γ j + 1 / (w093005 k : ℝ) ≤ g j * (w370835 (z (u j)) / (w885182 k * J)) ∧ γ j ≤ (k : ℝ) ^ 2 / 4) ∧
  w744622 s z u M ≠ 0 ∧ w370835 (w744622 s z u M) ≤ w093005 k * (w885182 k * J)

def w780754 : Prop := w249830 → ∀ (F : Type) [Field F] [NumberField F] (k Q' q : ℕ) (J : ℝ), 1 ≤ k →
  v088870 ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) F ≤ J → q.Prime → (q : ℝ) ≤ 2 * (w885182 k * J) ^ 10 →
  0 < J ∧ 0 < Real.log q ∧ (w093005 k : ℝ) * (Q' + 1) * Real.log q ≤ w885182 k * J ∧ Real.log q ≤ w455204 k * J ∧
    Q' * Real.log q ≤ w885182 k * J ∧ Q' * Real.log (3 + v200100 F) ≤ w885182 k * J

def w289893 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (n s k : ℕ), 0 < n → n ≤ k →
  ∀ (Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F), 0 < J → q.Prime →
    Real.log q ≤ w455204 k * J → (∀ l, w168457 (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  (∀ l : ι, w859413 (s := s) n k q J τ z u (Sum.inl l) * Real.log q ≤ w716883 (s := s) n k τ u (Sum.inl l) * (w885182 k * J) ∧
    Q' * (w168457 (w696057 (s := s) n k q J z u c (Sum.inl l)) - w859413 (s := s) n k q J τ z u (Sum.inl l) * Real.log q) ≤
      w885182 k * J) ∧
  w859413 (s := s) n k q J τ z u w568198 * Real.log q ≤ w716883 (s := s) n k τ u w568198 * (w885182 k * J) ∧
    Q' * (w168457 (w696057 (s := s) n k q J z u c w568198) - w859413 (s := s) n k q J τ z u w568198 * Real.log q) ≤ w885182 k * J

def w827347 : Prop := w291650 → ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (n s k : ℕ), 0 < n → n ≤ k →
  ∀ (Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F), 0 < J → q.Prime →
    Real.log q ≤ w455204 k * J → Q' * Real.log q ≤ w885182 k * J → (∀ l, w168457 (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j : Fin s, z (u j) ≠ 0) →
  ∀ j : Fin s, ∀ a : Fin 4, a = 0 ∨ a = 1 →
    w859413 (s := s) n k q J τ z u (w147868 j () a) * Real.log q ≤ w716883 (s := s) n k τ u (w147868 j () a) * (w885182 k * J) ∧
    Q' * (w168457 (w696057 (s := s) n k q J z u c (w147868 j () a)) - w859413 (s := s) n k q J τ z u (w147868 j () a) * Real.log q) ≤
      w885182 k * J

def w280023 : Prop := w291650 → ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (n s k : ℕ), 0 < n → n ≤ k →
  ∀ (Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F), 0 < J → q.Prime →
    Real.log q ≤ w455204 k * J → Q' * Real.log q ≤ w885182 k * J → Q' * Real.log (3 + v200100 F) ≤ w885182 k * J →
    (∀ l, w168457 (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j : Fin s, z (u j) ≠ 0 ∧ ∀ φ : F →+* ℂ, house (z (u j) : F) ≤ 3 * ‖φ (z (u j))‖) →
    (∀ j : Fin s, ∀ w : InfinitePlace F,
      w (((q : 𝓞 F) ^ (w529005 n k q J + w986759 q (z (u j)) + 1) - c j * z (u j) : 𝓞 F) : F) ≤ v200100 F * w (z (u j) : F)) →
  ∀ j : Fin s, ∀ a : Fin 4, a = 2 ∨ a = 3 →
    w859413 (s := s) n k q J τ z u (w147868 j () a) * Real.log q ≤ w716883 (s := s) n k τ u (w147868 j () a) * (w885182 k * J) ∧
    Q' * (w168457 (w696057 (s := s) n k q J z u c (w147868 j () a)) - w859413 (s := s) n k q J τ z u (w147868 j () a) * Real.log q) ≤
      w885182 k * J

def w879171 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) (n s k : ℕ), 0 < n → n ≤ k →
  ∀ (w993658 Q' : ℕ) (J : ℝ) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (τ : ι → ℝ), 0 < J → Q' + 1 ≤ w993658 →
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ i, w837088 k w993658 J (ρ i)) →
  ∀ i : w844196 κ Unit s, w837088 (w093005 k) Q' (w885182 k * J) (w126728 n k τ (w479713 n k τ ρ) ρ u i)

def w084592 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) (n s k : ℕ)
  (J : ℝ) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F), q.Prime →
    (∀ i, eval z (ρ i) = 0) →
  (∀ i : w844196 κ Unit s,
    aeval (fun l => (w696057 n k q J z u c l : F) / (q : F) ^ w859413 n k q J τ z u l) (w126728 n k τ (w479713 n k τ ρ) ρ u i) = 0) ∧
  ∀ j < s, w696057 n k q J z u c (w829441 (ι := ι) s j) = z (u j)

def w885836 : Prop := ∀ (ι : Type) (s : ℕ) (R R' : Type) [CommRing R] [CommRing R'] (σ : R →+* R') (w : ι → ℕ) (E : ℕ)
  (U : MvPolynomial ι R), MvPolynomial.map σ (w195741 (s := s) w E U) = w195741 (s := s) w E (MvPolynomial.map σ U)

def w744728 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) (n k : ℕ)
  (τ : ι → ℝ) (ρ : κ → MvPolynomial ι (𝓞 F)) (R : Type) [CommRing R] (σ : 𝓞 F →+* R),
  (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ i, (ρ i).totalDegree ≤ k) →
  ∀ i, (MvPolynomial.map σ (ρ i)).totalDegree ≤ k ∧
    (∀ a ∈ (MvPolynomial.map σ (ρ i)).support, Finsupp.weight (w927159 n k τ) a ≤ w479713 n k τ ρ i) ∧
    w479713 n k τ ρ i ≤ (n + 1) * k ^ 3

end w439130.w906888.w735106
