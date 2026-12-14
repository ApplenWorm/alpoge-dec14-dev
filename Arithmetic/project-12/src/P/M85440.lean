import P.M20795

noncomputable section
namespace w439130.w242815
open NumberField IsDedekindDomain Height Module w439130.w559789 w439130.w559789.Field w439130.w057554 w439130.w208215

def w487288 : Prop := ∀ (F : Type) [Field F] [NumberField F] (s : Fin 4 → F), v774258 s →
  (w619517 fun i => algebraMap F (AlgebraicClosure F) (s i)) ∨
    logHeight s ≤ ack 13 28 * w611714 s + ack 13 (finrank ℚ F + 28) * (1 + Real.log |(discr F : ℝ)|)

def v810778 : Prop := ∀ (F : Type) [Field F] [NumberField F] (N : ℕ), 7 ≤ N → N ≠ 8 → ∀ c x : Fin 4 → F,
  (v774258 fun i => c i * x i ^ N) → w493557 28 N c x

def w135607 : Prop := ∀ (k L : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field L] [Algebra k L], w030724 k L →
  w236986 k L ≤ 1 → w583915 k L

def w189391 : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L], w030724 k L →
  FiniteDimensional k (w097822 k L)

def w014167 : Prop := ∀ (K : Type) [Field K] (u : Fin 4 → K), w619517 u → w978455 u

def w465779 : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (u : Fin 4 → K), ∑ i, u i = 0 →
  w978455 u → w619517 u

def w565876 : Prop := w446596 → w465779

def v633830 : Prop := ∀ (F : Type) [Field F] [CharZero F],
  {u : Fin 4 → F | u 3 = -32 ∧ ∑ i, u i = 0 ∧ w016495 u = 0 ∧ u ∉ v477196 '' w686491 F}.Finite

def w631774 : Prop := w446596 → v405209 → v633830

def w603119 : Prop := w487288 → w014167 → v605873

def w211238 : Prop := v605873 → v633830 → w944804

def w575965 : Prop := v605873 → v633830 → w711115

def w863832 : Prop := v810778 → w356692

def v748001 : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (f : Polynomial k), Squarefree f →
  0 < f.natDegree → ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (t y : L), w030724 k L ∧ v645675 f t y

def w030404 : Prop := w446596 → v748001 → w603879

def w062329 (k : Type) [Field k] : Prop := ∀ (L : Type) [Field L] [Algebra k L] (N : ℕ) (a : Fin 4 → L), 7 ≤ N →
  w030724 k L → w236986 k L ≤ 1 → w345138 k a → (v774258 fun i => a i ^ N) → w978455 fun i => a i ^ N

def w001466 : Prop := w165290.w598138 → w014167 → w062329 ℂ

def w042021 : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k], w062329 k

def w424799 : Prop := w135607 → w113691 → v748001 → w062329 ℂ → w042021

def w060531 : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] (P : L × L) (τ : L) (c : k)
  (m n : ℕ), w030724 k L → P ∈ w686491 L → Transcendental k P.1 → c ≠ 0 → 0 < m → 2 * m < n →
    τ ^ n = c • (P.1 + 1) ^ m → 2 ≤ w236986 k L

def w760080 : Prop := w189391 → w060531

def w258757 : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] (N : ℕ) (a : Fin 4 → L), 7 ≤ N →
  w030724 k L → w236986 k L ≤ 1 → w345138 k a → ∑ i, a i ^ N = 0 → (w978455 fun i => a i ^ N) →
    N = 8 ∧ ∀ i j, i ≠ j → Transcendental k (a i / a j)

def w500461 : Prop := w446596 → v405209 → w060531 → w258757

def v645707 : Prop := ∀ (k L : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field L] [Algebra k L] (a : Fin 4 → L),
  (w619517 fun i => algebraMap L (AlgebraicClosure L) (a i ^ 8)) →
    ∃ (j : Fin 3) (δ β γ : k), δ ^ 2 = -2 ∧ β ^ 8 = 4 ∧ γ ^ 8 = 4 ∧ w479730 δ β γ (a ∘ v137121 j)

def w268449 : Prop := ∀ (k L : Type) [Field k] [Field L] [Algebra k L] (ζ η : k) (a : Fin 4 → L),
  w345138 k a → w124057 ζ η a → v439092 k a = {x | w124057 ζ η x}

def w979801 : Prop := ∀ (k L : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field L] [Algebra k L] (δ β γ : k)
  (a : Fin 4 → L), δ ^ 2 = -2 → β ^ 8 = 4 → γ ^ 8 = 4 → w345138 k a → w479730 δ β γ a →
    v439092 k a = {x | w479730 δ β γ x}

def w863305 : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (δ β γ : k), δ ^ 2 = -2 → β ^ 8 = 4 →
  γ ^ 8 = 4 → ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (a : Fin 4 → L), w030724 k L ∧ w236986 k L = 1 ∧
    w345138 k a ∧ w479730 δ β γ a ∧ ∑ i, a i ^ 8 = 0

def w798144 : Prop := w113691 → v748001 → w863305

def w454583 : Prop := w042021 → w258757 → w465779 → v645707 → w268449 → w979801 → w863305 → w691468

end w439130.w242815
