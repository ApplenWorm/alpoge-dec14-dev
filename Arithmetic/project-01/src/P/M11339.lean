import Mathlib
import P.M22590

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.A

open Complex Metric

noncomputable section

def w214664 (μ : ℕ) (κ ρ : ℝ) (f : ℂ → ℂ) (ζ : ℂ) : Prop :=
  1 ≤ κ ∧ DifferentiableOn ℂ f (ball ζ (2 * ρ)) ∧
    ∃ l ≤ μ, w046811 l f ζ ≠ 0 ∧ ∀ t ∈ closedBall ζ ρ, ‖f t‖ ≤ κ * ‖w046811 l f ζ‖ * ρ ^ l

def v384309 (μ : ℕ) (κ : ℝ) : ℝ := 1 / (16 * κ * 8 ^ (μ + 1))

def sig (μ : ℕ) : ℝ := ((4 * ((μ : ℝ) + 1)) ^ (3 * (μ + 1) ^ 2))⁻¹ / 2

def w767388 {I : Type} (b : I → ℝ) (N : I → ℤ) (L s : ℝ) : Prop :=
  ∃ k, ∀ l, l ≠ k → L * b l * Real.exp ((N l : ℝ) * s) ≤ b k * Real.exp ((N k : ℝ) * s)

def w806145 {N δ : ℕ} (g : Fin N → ℂ → ℂ) (w : Fin (δ + 1) → Fin N → ℂ) (u : ℂ) : ℂ :=
  ∑ i : Fin (δ + 1), u ^ (i : ℕ) * ∑ j, w i j * g j (w221971 u)

def w765278 : Set ℂ := {u | -1 ≤ u.re ∧ u.re ≤ 2 ∧ 3 / 4 ≤ u.im}

def w835996 : Prop :=
  ∀ (f : ℂ → ℂ) (ζ : ℂ) (ρ M : ℝ), 0 < ρ → DiffContOnCl ℂ f (ball ζ ρ) →
    (∀ t ∈ closedBall ζ ρ, ‖f t‖ ≤ M) → ∀ l : ℕ, ‖w046811 l f ζ‖ * ρ ^ l ≤ M

def w646102 : Prop :=
  ∀ (f : ℂ → ℂ) (ζ : ℂ) (ρ M : ℝ), 0 < ρ → DiffContOnCl ℂ f (ball ζ ρ) →
    (∀ t ∈ closedBall ζ ρ, ‖f t‖ ≤ M) → ∀ (n : ℕ) (t : ℂ), ‖t - ζ‖ ≤ ρ / 2 →
      ‖f t - ∑ j ∈ Finset.range n, w046811 j f ζ * (t - ζ) ^ j‖ ≤ 2 * M * (‖t - ζ‖ / ρ) ^ n

def w190505 : Prop :=
  ∀ (μ : ℕ) (κ ρ : ℝ) (f : ℂ → ℂ) (ζ : ℂ), 0 < ρ → w214664 μ κ ρ f ζ → ∀ t : ℂ, ‖t - ζ‖ ≤ ρ / 2 →
    ∃ l ≤ μ, ‖f t - ∑ j ∈ Finset.range (μ + 1), w046811 j f ζ * (t - ζ) ^ j‖ ≤
      2 * κ * (‖t - ζ‖ / ρ) * (‖w046811 l f ζ‖ * ‖t - ζ‖ ^ l)

def w405998 : Prop :=
  ∀ f : ℂ → ℂ, DifferentiableOn ℂ f v017302 → (∃ u ∈ v017302, f u ≠ 0) → {u | u ∈ v017302 ∧ f u = 0}.Countable

def w542447 : Prop :=
  ∀ (N : ℕ) (g : Fin N → ℂ → ℂ) (Ω K : Set ℂ) (ρ : ℝ), IsOpen Ω → IsConnected Ω →
    (∀ j, DifferentiableOn ℂ (g j) Ω) → IsCompact K → 0 < ρ → ρ ≤ 1 →
    (∀ ζ ∈ K, ball ζ (2 * ρ) ⊆ Ω) →
    ∃ (μ : ℕ) (κ : ℝ), ∀ v : Fin N → ℂ, (∃ u ∈ Ω, ∑ j, v j * g j u ≠ 0) →
      ∀ ζ ∈ K, w214664 μ κ ρ (fun u => ∑ j, v j * g j u) ζ

def w344513 : Prop :=
  ∀ (N : ℕ) (g : Fin N → ℂ → ℂ) (Ω K : Set ℂ) (ρ : ℝ), IsOpen Ω → IsConnected Ω →
    (∀ j, DifferentiableOn ℂ (g j) Ω) → IsCompact K → 0 < ρ → ρ ≤ 1 →
    (∀ ζ ∈ K, ball ζ (2 * ρ) ⊆ Ω) → LinearIndependent ℂ (fun j => fun u : Ω => g j u) →
    ∃ (μ : ℕ) (κ : ℝ), ∀ v : Fin N → ℂ, ∀ ζ ∈ K,
      (v ≠ 0 → w214664 μ κ ρ (fun u => ∑ j, v j * g j u) ζ) ∧
        ∃ l ≤ μ, ‖v‖ ≤ κ * ‖w046811 l (fun u => ∑ j, v j * g j u) ζ‖

def w206145 : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] (b : I → ℝ) (N : I → ℤ) (L : ℝ),
    (∀ i, 0 ≤ b i) → Function.Injective N → 1 < L →
    ∃ c : Fin (Fintype.card I ^ 2) → ℝ, ∀ s : ℝ, ¬ w767388 b N L s → ∃ j, |s - c j| < Real.log L

def w078340 : Prop :=
  ∀ (J : Type) [Fintype J] (I : J → Type) [∀ j, Fintype (I j)] [∀ j, Nonempty (I j)]
    (b : ∀ j, I j → ℝ) (N : ∀ j, I j → ℤ) (L : ℝ) (P : ℕ) (s0 : ℝ),
    (∀ j i, 0 ≤ b j i) → (∀ j, Function.Injective (N j)) → 1 < L →
    ∑ j, Fintype.card (I j) ^ 2 ≤ P →
    ∃ i : ℕ, i ≤ P ∧ ∀ j, w767388 (b j) (N j) L (s0 + 3 * (i : ℝ) * Real.log L)

def w800264 : Prop :=
  ∀ (μ : ℕ) (κ ρ : ℝ) (f : ℂ → ℂ) (ζ : ℂ), 0 < ρ → w214664 μ κ ρ f ζ →
    {z | z ∈ ball ζ (v384309 μ κ * ρ) ∧ f z = 0}.encard ≤ μ

def w029086 : Prop :=
  ∀ (μ : ℕ) (κ ρ : ℝ) (f : ℂ → ℂ) (t : ℂ) (s : ℝ), 0 < ρ → w214664 μ κ ρ f t → 0 < s →
    s ≤ v384309 μ κ * ρ → (∀ z ∈ ball t s, f z ≠ 0) →
    ∀ z ∈ ball t (sig μ * s), ‖f z‖ ≤ 2 * ‖f t‖

def w771673 : Prop :=
  ∀ (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)] (c F : ∀ a, ℂ → J a → ℂ)
    (U : Set ℂ) (ζ : ℂ) (h σ r η : ℝ), 0 < h → 0 < σ → 0 < r → 0 ≤ η → U ⊆ ball ζ (2 * h) →
    (∀ u0 ∈ U, ∀ a, DifferentiableOn ℂ (F a) (ball u0 (σ * h)) ∧ F a u0 ≠ 0 ∧
      ∀ z ∈ ball u0 (σ * h), ‖F a z‖ ≤ 2 * ‖F a u0‖) →
    (∀ u ∈ U, ∀ u0 ∈ U, ∀ a, ∃ lam : ℂ, ‖lam • c a u - F a u‖ ≤ η * ‖F a u0‖) →
    w310941 c r η U ((8 / (r * σ) + 2) ^ 2)

def w456837 : Prop :=
  ∀ (μ : ℕ) (κ : ℝ) (m p : ℕ), ∃ C : ℝ,
    ∀ (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)] (c : ∀ a, ℂ → J a → ℂ)
      (w065344 : ℂ) (ρ r η : ℝ), Fintype.card ι ≤ p → (∀ a, Fintype.card (J a) ≤ m) → 0 < ρ →
      (∀ a α, (∀ z ∈ ball w065344 (3 * ρ), c a z α = 0) ∨
        ∀ ζ ∈ ball w065344 (v384309 μ κ * ρ), w214664 μ κ ρ (fun z => c a z α) ζ) →
      (∀ a, ∃ α, ∃ z ∈ ball w065344 (3 * ρ), c a z α ≠ 0) →
      0 < r → r ≤ 1 / 4 → 0 < η → η ≤ 1 / 4 →
      w310941 c r η (ball w065344 (v384309 μ κ * ρ / 2)) (C * r⁻¹ ^ 2 * Real.log (1 / η))

def w648967 : Prop :=
  ∀ (δ : ℕ) (φ : Fin (δ + 1) → ℂ → ℂ), (∀ u ∈ v017302, ∑ i : Fin (δ + 1), u ^ (i : ℕ) * φ i (w221971 u) = 0) →
    ∀ i, ∀ u ∈ v017302, φ i (w221971 u) = 0

def w791640 : Prop :=
  ∀ (N δ : ℕ) (g : Fin N → ℂ → ℂ), (∀ j, DifferentiableOn ℂ (g j) (ball 0 1)) →
    ∃ (μ : ℕ) (κ : ℝ), ∀ w : Fin (δ + 1) → Fin N → ℂ, (∃ u ∈ v017302, w806145 g w u ≠ 0) →
      ∀ ζ ∈ w765278, w214664 μ κ (1 / 4) (w806145 g w) ζ

def w907187 : Prop :=
  ∀ (N : ℕ) (g : Fin N → ℂ → ℂ) (m p : ℕ), (∀ j, DifferentiableOn ℂ (g j) (ball 0 1)) →
    ∃ C : ℝ, ∀ (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)]
      (c : ∀ a, ℂ → J a → ℂ) (w : ∀ a, J a → Fin N → ℂ) (r η : ℝ),
      Fintype.card ι ≤ p → (∀ a, Fintype.card (J a) ≤ m) →
      (∀ a α, ∀ q ∈ ball (0 : ℂ) 1, c a q α = ∑ j, w a α j * g j q) →
      (∀ a, ∃ α, ∃ q ∈ ball (0 : ℂ) 1, c a q α ≠ 0) →
      0 < r → r ≤ 1 / 4 → 0 < η → η ≤ 1 / 4 →
      w310941 c r η (closedBall 0 (1 / 4)) (C * r⁻¹ ^ 2 * Real.log (1 / η))

def w466414 : Prop :=
  ∀ (N δ : ℕ) (g : Fin N → ℂ → ℂ) (m p : ℕ), (∀ j, DifferentiableOn ℂ (g j) (ball 0 1)) →
    ∃ C : ℝ, ∀ (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)]
      (c : ∀ a, ℂ → J a → ℂ) (w : ∀ a, J a → Fin (δ + 1) → Fin N → ℂ) (r η Y : ℝ),
      Fintype.card ι ≤ p → (∀ a, Fintype.card (J a) ≤ m) →
      (∀ a α, ∀ u ∈ v017302, c a u α = w806145 g (w a α) u) →
      (∀ a, ∃ α, ∃ u ∈ v017302, c a u α ≠ 0) →
      0 < r → r ≤ 1 / 4 → 0 < η → η ≤ 1 / 4 → 2 ≤ Y →
      w310941 c r η (R ∩ {u | u.im ≤ Y}) (C * r⁻¹ ^ 2 * Real.log (Y / η) ^ 2)

abbrev w475372 : Prop := w466414

theorem w311934 : w214664 0 1 1 (fun _ => (1 : ℂ)) 0 := by
  refine ⟨le_rfl, differentiableOn_const _, 0, le_rfl, ?_, ?_⟩
  · simp [w046811]
  · intro t _
    simp [w046811]

theorem w843976 (μ : ℕ) (κ ρ : ℝ) (ζ : ℂ) : ¬ w214664 μ κ ρ (fun _ => (0 : ℂ)) ζ := by
  rintro ⟨-, -, l, -, hl, -⟩
  apply hl
  simp [w046811]

theorem w578760 (b : Unit → ℝ) (N : Unit → ℤ) (L s : ℝ) : w767388 b N L s :=
  ⟨(), fun l hl => absurd (Subsingleton.elim l ()) hl⟩

theorem w809135 :
    ¬ w767388 (fun _ : Bool => (1 : ℝ)) (fun i => if i then 1 else 0) 2 0 := by
  rintro ⟨k, hk⟩
  have h := hk (!k) (by cases k <;> simp)
  norm_num at h

theorem w341088 (μ : ℕ) (κ : ℝ) (hκ : 1 ≤ κ) : 0 < v384309 μ κ := by
  unfold v384309
  have : 0 < κ := by linarith
  positivity

end

end w099071.A
