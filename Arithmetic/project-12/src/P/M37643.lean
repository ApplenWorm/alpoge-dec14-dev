import P.M44363

namespace w439130.E.w541061
open w357961
open w357961.w560388 (w689164 w816080)
open w357961.w560388.w779380 (w756867)

def w746893 : Prop := ∀ (T : w439130.w673368), T.v855993 → ∀ k' : ℕ, T.k ≤ k' → ∀ r ∈ T.rules,
  r.S.v783589 (w439130.w667447.v364617 k') ∧ (r.K T.o).v783589 (w439130.w667447.v364617 k') ∧ w756867 (r.K T.o) ≤ T.k ∧
  0 ≤ r.γ ∧ r.γ ≤ T.k ∧ r.pl.length ≤ T.k ∧
  ∀ f ∈ r.pl, 0 ≤ f.g ∧ f.g ≤ T.k ∧ f.P.v783589 (w439130.w667447.v364617 k') ∧ w756867 f.P ≤ T.k ∧
    (w689164.atom (w439130.w667447.t r.z {f.ϖ} r.θ) : w689164 (w439130.w667447 T.ι T.V)).v783589 (w439130.w667447.v364617 k')

def w072156 : Prop := ∀ (T : w439130.w673368) (Q : ℕ) (J : ℝ) (q : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ),
  T.v855993 → 1 ≤ Q → 0 < J → w439130.E.w077423 T Q J q y e → ∀ v l, 0 ≤ w439130.v023688 (y v l) / J ∧ w439130.v023688 (y v l) / J ≤ 3

def w272501 : Prop := ∀ (T : w439130.w673368) (Q Q' : ℕ) (J : ℝ) (q : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ),
  Q ≤ Q' → 0 ≤ J → w439130.E.w077423 T Q' J q y e → w439130.E.w077423 T Q J q y e

def w667266 : Prop := ∀ {α : Type} (pl : List α) (c a b a' b' : α → ℝ) (γ R D l₀ η e : ℝ),
  0 < l₀ → 0 ≤ η → (∀ f ∈ pl, 0 ≤ c f) → |R - l₀ * D| ≤ η * l₀ →
  (∀ f ∈ pl, |a f - l₀ * a' f| ≤ η * l₀ ∧ |b f - l₀ * b' f| ≤ η * l₀) →
  ((pl.map c).sum - γ) * R ≤ (pl.map fun f => c f * (a f + b f)).sum + e →
  ((pl.map c).sum - γ) * D ≤ (pl.map fun f => c f * (a' f + b' f)).sum +
    ((|(pl.map c).sum - γ| + 2 * (pl.map c).sum) * η + e / l₀)

def w814446 : Prop := ∀ {α : Type} (pl : List α) (c : α → ℝ) (k : ℕ) (b : ℝ),
  pl.length ≤ k → 0 ≤ b → (∀ f ∈ pl, 0 ≤ c f ∧ c f ≤ b) → 0 ≤ (pl.map c).sum ∧ (pl.map c).sum ≤ k * b

def w708331 : Prop := ∀ (k F m : ℕ) (C γ l₀ : ℝ), 1 ≤ k → m = 2 * k * F → 1 ≤ F * l₀ → 0 ≤ C → C ≤ k * (3 * k) →
  0 ≤ γ → γ ≤ k → (|C - γ| + 2 * C) * (1 / ((20 * k ^ 4 : ℕ) : ℝ)) + 1 / (m : ℝ) / l₀ ≤ 1 / (k : ℝ)

def w008461 : Prop := ∀ (k F m : ℕ) (A w114542 : ℝ), 1 ≤ k → m = 2 * k * F → A ≤ F → w114542 ≤ 1 → 1 ≤ F * w114542 →
  k + 1 ≤ 20 * k ^ 4 ∧ k ≤ m ∧ A ≤ m ∧ 1 ≤ (m : ℝ) * w114542

def w714845 : Prop := ∀ (k F m p : ℕ) (w114542 σ : ℝ), 1 ≤ k → m = 2 * k * F → 1 ≤ F * w114542 → w114542 ≤ 1 → (m : ℝ) ≤ σ →
  σ ^ 3 ≤ p → (k : ℝ) ≤ w114542 * σ ∧ (w114542 * σ) ^ 3 ≤ p ∧ k < p ∧ (F : ℝ) ≤ σ

def w938636 : Prop := ∀ w406886 FP : ℕ → ℕ, Computable w406886 → Computable FP → Monotone w406886 → Monotone FP →
  Computable (fun k => FP (2 * k * w406886 (20 * k ^ 4)) + 1) ∧ Monotone (fun k => FP (2 * k * w406886 (20 * k ^ 4)) + 1)

end w439130.E.w541061
