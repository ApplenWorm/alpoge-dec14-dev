import P.M26770

noncomputable section
namespace w439130.v262029.w945044
open w357961 w357961.w560388.w846893 MvPolynomial NumberField Module w439130.V w439130.w966260.v542217 v896959 w439130.w906888
  w439130.w906888.w487073
open w351061 (ht)
open w439130.V.v801307 (w363468)

def w369845 : Prop := ∀ (μ : Type) [Fintype μ] [DecidableEq μ],
  ∀ (F : Type) [Field F] [NumberField F] (y : μ → 𝓞 F) (w : ℕ) (L Y : ℝ), 0 ≤ L → (∀ i, w168457 (y i) ≤ Y) →
    L + Y + 20 * (Fintype.card μ + 1) * w697787 F ≤ Real.log w →
    (∀ c : μ → 𝓞 F, (∀ i, w168457 (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) →
    ∃ (t : μ → 𝓞 F) (v : μ → μ → 𝓞 F), (Matrix.of fun b i => t b * y i + (w : 𝓞 F) * v b i).det ≠ 0 ∧ ∀ b i,
      w168457 (t b * y i + (w : 𝓞 F) * v b i) ≤ Real.log w - L + 20 * (Fintype.card μ + 1) * w697787 F ∧
      w168457 (t b) ≤ 2 * Real.log w ∧ w168457 (v b i) ≤ 2 * Real.log w

def w615660 : Prop := ∀ (N n k a a' κ E : ℕ), 0 < n → ∀ G k' : ℕ,
  16 * (a + a' + κ + E + k + N + G + 4) ^ 3 ≤ k' →
  ∀ (p : ℕ) [Fact p.Prime] (α β σ μ : Type) [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ]
    (den : MvPolynomial α (v608917 p)) (num : β → MvPolynomial α (v608917 p)) (e : σ → α) (u : α) (mon : μ → σ →₀ ℕ)
    (τ : v409706 α β μ → ℝ) (γ' t s : ℝ) (γ : ℕ → ℝ), den.totalDegree ≤ N → Function.Injective mon →
    (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) → (∀ l, 0 ≤ τ l) → (∀ l, τ (.inl l) ≤ t) →
    (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) → w363468 p _ n den num e u (τ ∘ .inl) γ' a a' κ E k →
    ((E + 1) * (N + 1) * (κ + 1) * (a' + 1) : ℕ) * t ≤ γ 0 → γ' ≤ γ 1 →
    ((E + 1) * (N + 1) * (κ + 1) * (a' + 1) : ℕ) * t + (a' + G) * s ≤ γ 2 → ∀ x : v409706 α β μ → v608917 p,
      w546075 p n 3 k' x (w101214 den num e E mon) (w632513 u) (w001111 a G) τ γ →
      (eval (fun l => x (.inl (.inl l))) den * (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det).coeff 0 = 0

def w565547 (ζ φ : Type) [Fintype ζ] [Fintype φ] (A : ℕ) (C : ℝ) : ℕ :=
  ⌈100 * (A + 2) * ((Fintype.card ζ + Fintype.card φ + 2 : ℕ) : ℝ) ^ 2 * (max C 0 + 1)⌉₊

def w583528 : Prop := ∀ (ζ φ : Type) [Fintype ζ] [Fintype φ] (A : ℕ) (C : ℝ),
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), w697787 F ≤ J → (∀ f i, ht (z f i) ≤ C * J) →
    (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) →
    ∃ (n : φ → Bool → 𝓞 F) (w : φ → Bool → ζ → 𝓞 F) (y g : φ → 𝓞 F) (U M μ : 𝓞 F) (ν ν' : ℝ),
      (∀ f s, n f s ≠ 0 ∧ w168457 (n f s) ≤ ν ∧ ∀ i, (w f s i : F) = n f s * z f i ∧ w168457 (w f s i) ≤ ν) ∧
      (∀ f, w168457 (y f) ≤ ν' ∧ w168457 (g f) ≤ w565547 ζ φ A C * J) ∧ ν ≤ w565547 ζ φ A C * J ∧
      ν' ≤ w565547 ζ φ A C * J ∧ U ≠ 0 ∧ w168457 U ≤ w565547 ζ φ A C * J ∧ M ≠ 0 ∧
      w168457 M ≤ w565547 ζ φ A C * w697787 F ∧ w168457 μ ≤ w565547 ζ φ A C * J ∧
      ∑ f, (y f : F) * n f true ^ A / β f ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n f true ^ A / β f =
        U * (∑ f, (g f : F) * n f false ^ A / β f + μ * ∑ f, (y f : F) * n f true ^ A / β f) ∧
      ν' + A * ν + w136331 β a b / finrank ℚ F ≤ w370835 U + w565547 ζ φ A C * w697787 F

def w451143 : Prop := w643609 → w407550 → w369845
def w487287 : Prop := v483322 → w615660
def w546717 : Prop := w610532 → w224522 → w017911 → w583528

end w439130.v262029.w945044
