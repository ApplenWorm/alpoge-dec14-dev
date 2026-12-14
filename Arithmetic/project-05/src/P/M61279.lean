module
public import P.M56484

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open w357961 w357961.w560388.w846893 MvPolynomial

def w945959 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ : Type} (d m k : ℕ)
    (r : w300491 p (κ × Fin d) (v129527 K fun _ : ι × Fin d => m + 1)) (w031609 : ℕ → ι) (τ : ι → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ) :
    ℕ → Submodule K (v129527 K fun _ : ι × Fin d => m + 1) :=
  null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p K (m + 1) k r (fun x => τ x.1) γ
    (fun j _ => (∏ i, w199037 p _ K (X (w031609 j, i))) ^ g j)

def w478309 (d κ : ℕ) (G : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => d * κ
  | j + 2 => w478309 d κ G (j + 1) + κ + (d - 1) * G (j + 2)

def w294331 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] (d m k w219224 w568087 kY : ℕ)
    (r : w300491 p (κ × Fin d) (v129527 (w080701.w702044 p) fun _ : ι × Fin d => m + 1)) (w031609 : ℕ → ι) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (g G : ℕ → ℕ) (a cc s₀ t₀ : ι) (M₀ : ℤ) (Y : v129527 (w080701.w702044 p) fun _ : ι × Fin d => m + 1)
    (w410238 : ℝ) (h : Fin d → MvPolynomial (Fin 2) (w080701.w702044 p)) (δ : Fin d → ℕ),
    1 ≤ d → a ≠ cc → ¬ (p : ℤ) ∣ M₀ → (∀ x, 0 ≤ τ x) →
    (∀ j, 1 ≤ j → j ≤ d → w031609 j = cc ∧ g j = G (j + 1) ∧
      w410238 + max (τ a) (τ cc) * w478309 d w568087 G (j + 1) ≤ γ j) →
    kY + 4 * (w478309 d w568087 G (d + 1) + G (d + 1) + w568087 + 2) ≤ w219224 → 2 * w219224 ≤ k →
    (∀ i, w199037 p _ (w080701.w702044 p) (X (s₀, i) * X (a, i) + X (t₀, i) * X (cc, i) - C (M₀ : w080701.w702044 p)) ∈
      w783971 p (w080701.w702044 p) (m + 1) k r) →
    (∀ i, h i ≠ 0 ∧ (h i).IsHomogeneous (δ i) ∧ δ i ≤ w568087) →
    Y ∈ w271546 p (fun _ : ι × Fin d => m + 1) (w080701.w702044 p) 1 kY →
    Y ∈ w271546 p (fun _ : ι × Fin d => m + 1) (w080701.w702044 p) (fun x => τ x.1) w410238 →
    Y * w199037 p _ (w080701.w702044 p) (∏ i, aeval ![X (a, i), X (cc, i)] (h i)) ∈
      (w945959 p (w080701.w702044 p) d m k r w031609 τ γ g 1 ⊔ w783971 p (w080701.w702044 p) (m + 1) k r) *
        w271546 p (fun _ : ι × Fin d => m + 1) (w080701.w702044 p) 1 w219224 →
    ∃ e : Fin d → ℕ, Y * w199037 p _ (w080701.w702044 p) (∏ i, X (cc, i) ^ e i) ∈
      w945959 p (w080701.w702044 p) d m k r w031609 τ γ g (d + 1)

end w439130.v447140.v804606
