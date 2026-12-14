import P.M94773

set_option autoImplicit false
noncomputable section
namespace w810138
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def w131941 (u : w300491 g → ℂ) : Prop :=
  DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => u (Matrix.of τ)) {τ | Matrix.of τ ∈ w499241 g}
structure w429824 (M b : ℕ) (u : w300491 g → ℂ) : Prop where
  w499379 : w131941 u
  inv : ∀ τ ∈ w499241 g, ∀ τ' ∈ w499241 g, ∀ s : ℂ, w814753 M τ' = s • w814753 M τ → u τ' = s ^ b * u τ
  bdd : ∃ C : ℝ, ∀ τ ∈ w499241 g, ‖u τ‖ ≤ C * ‖w814753 M τ‖ ^ b
def w344779 (M : ℕ) (T : Finset (w529675 g M)) (τ : w300491 g) : ℂ := ∏ i ∈ T, w814753 M τ i
def v977017 (g : ℕ) (c c' η : ℝ) : Prop := ∀ (U : Submodule ℝ (v460876 g ℝ)) (J₀ : v460876 g ℝ), ∃ R : ℝ,
  ∀ τ : w300491 g, v354052 c τ → w040329 τ - J₀ ∈ U → R ≤ w893002 τ → ∃ S : Matrix (Fin g) (Fin g) ℝ,
    v509967 S ∈ U ∧ η * w893002 τ ≤ S.trace ∧ ∀ z : ℂ, -η ≤ z.im → ∃ B : Matrix (Fin g) (Fin g) ℤ,
      B.IsSymm ∧ v354052 c' (τ + z • S.map ofReal + B.map (Int.cast : ℤ → ℂ))
def w816164 (g M : ℕ) (𝒯 : Finset (Finset (w529675 g M))) : Prop := 0 < M ∧ 4 ∣ M ∧ ∃ c c' η : ℝ,
  0 < c' ∧ c' ≤ c ∧ 0 < η ∧ (∀ τ ∈ w499241 g, ∃ γ : w467740 g, v354052 c (v089970 γ.1 τ)) ∧ v977017 g c c' η ∧ Base g M c' 𝒯
def w089537 : Prop := ∀ g, w143928 fun M => ∃ 𝒯, w816164 g M 𝒯
structure w289150 (X : Set (w300491 g)) (τ₀ : w300491 g) (m : ℕ) (D : Set (Fin m → ℂ)) (Φ : (Fin m → ℂ) → w300491 g) : Prop where
  op : IsOpen D
  conv : Convex ℝ D
  zero : (0 : Fin m → ℂ) ∈ D
  val : Φ 0 = τ₀
  w499379 : DifferentiableOn ℂ (fun w i j => Φ w i j) D
  w373349 : Φ '' D = X
  inv : ∃ Ψ : w300491 g → Fin m → ℂ, ContinuousOn Ψ (w499241 g) ∧ ∀ w ∈ D, Ψ (Φ w) = w
  w729444 : Function.Injective (fderiv ℂ (fun w i j => Φ w i j) 0)
def v439092 {κ : Type} (b : κ → ℕ) (u : κ → w300491 g → ℂ) (X : Set (w300491 g)) : Set (κ → ℂ) :=
  {x | ∃ s : ℂ, s ≠ 0 ∧ ∃ τ ∈ X, ∀ i, x i = s ^ b i * u i τ}

def w905866 : Prop := ∀ (n : ℕ) (κ : Type) [Fintype κ] (f : (Fin n → ℂ) → κ → ℂ) (D : Set (Fin n → ℂ)),
  IsOpen D → DifferentiableOn ℂ f D → ContDiffOn ℂ 1 f D
def w078699 : Prop := w905866 → w666576
def v191352 : Prop := ∀ g (c : ℝ), 0 < c → ∃ c' η : ℝ, 0 < c' ∧ c' ≤ c ∧ 0 < η ∧ v977017 g c c' η
def w716995 : Prop := w006228 → w883958 → v191352 → w089537
def v011509 : Prop := ∀ g M 𝒯, w816164 g M 𝒯 →
  (∀ γ : w467740 g, γ ∈ w006465 g M ↔ ∀ τ ∈ w499241 g, w478944 (w814753 M τ) (w814753 M (v089970 γ.1 τ))) ∧
  (w006465 g M).Normal ∧ (w006465 g M).FiniteIndex ∧ (∀ τ ∈ w499241 g, w814753 M τ ≠ 0) ∧
  (∀ (γ : w467740 g) W, v556251 (w500648 M) W → v556251 (w500648 M) (v089970 γ.1 '' W)) ∧
  (∀ W, v556251 (w500648 M) W → w059429 (w006465 g M) W = W) ∧
  (∀ (γ : w467740 g), ∀ τ ∈ w499241 g, ‖w814753 M (v089970 γ.1 τ)‖ ^ 2 = ‖(den γ.1 τ).det‖ * ‖w814753 M τ‖ ^ 2) ∧
  ∀ k (P : MvPolynomial (w529675 g M) ℂ), P.IsHomogeneous k → w429824 M k fun τ => eval (w814753 M τ) P
def w800264 : Prop := ∀ g (𝔩 : Lie g) τ₀, w496948 𝔩 τ₀ → ∃ D Φ, w289150 (v460018 𝔩 τ₀) τ₀ (w457948 𝔩 τ₀) D Φ
def w029086 : Prop := ∀ (m : ℕ) (D : Set (Fin m → ℂ)) (f : (Fin m → ℂ) → ℂ), IsOpen D → Convex ℝ D →
  DifferentiableOn ℂ f D → (∀ w ∈ D, (∀ᶠ w' in nhds w, f w' = 0) → ∀ w' ∈ D, f w' = 0) ∧
  ∀ f', DifferentiableOn ℂ f' D → (∀ w ∈ D, f w * f' w = 0) → (∀ w ∈ D, f w = 0) ∨ ∀ w ∈ D, f' w = 0
def w771673 : Prop := ∀ g M 𝒯, w816164 g M 𝒯 → ∀ (𝔩 : Lie g) τ₀, w496948 𝔩 τ₀ → ∀ T ∈ 𝒯, ∃ K ⊆ v460018 𝔩 τ₀, IsCompact K ∧
  ∀ (k : ℕ) (u : w300491 g → ℂ) (s : ℝ), w429824 M k u → 0 ≤ s →
    (∀ τ ∈ v460018 𝔩 τ₀, ‖w344779 M T τ ^ (k + 1) * u τ‖ ≤ s * ‖w814753 M τ‖ ^ (4 ^ g * (k + 1) + k)) →
    ∀ τ ∈ v460018 𝔩 τ₀, τ ∈ w059429 (w006465 g M) K ∨
      ‖w344779 M T τ ^ (k + 1) * u τ‖ ≤ s / 2 * ‖w814753 M τ‖ ^ (4 ^ g * (k + 1) + k)
def w345465 : Prop := ∀ (f : ℂ → ℂ) (L : ℕ) (ρ s ε : ℝ), 0 < L → 0 < ρ → ρ ≤ 1 / 2 →
  DifferentiableOn ℂ f (Metric.ball 0 2) → (∀ z ∈ Metric.ball (0 : ℂ) 2, ‖f z‖ ≤ s) →
  (∀ l : Fin L, ‖f (ρ * ex ((l : ℕ) / L))‖ ≤ ε) → ∀ z : ℂ, ‖z‖ ≤ ρ → ‖f z‖ ≤ 5 * L * ε + 4 * ρ ^ L * s
def w456837 : Prop := ∀ (m : ℕ) (D K : Set (Fin m → ℂ)) (w : (Fin m → ℂ) → ℝ), IsOpen D → IsCompact K → K ⊆ D →
  ContinuousOn w D → (∀ x ∈ D, 0 < w x) → ∃ C : ℕ, ∀ n : ℕ, ∃ E : Finset (Fin m → ℂ), ↑E ⊆ D ∧
    E.card ≤ C * (n + 1) ^ m ∧ ∀ (f : (Fin m → ℂ) → ℂ) (s : ℝ), DifferentiableOn ℂ f D → (∀ x ∈ E, f x = 0) →
      (∀ x ∈ D, ‖f x‖ ≤ s * w x ^ n) → ∀ x ∈ K, ‖f x‖ ≤ s / 2 * w x ^ n
def w711017 : Prop := ∀ g M 𝒯, w816164 g M 𝒯 → ∀ (𝔩 : Lie g) τ₀, w496948 𝔩 τ₀ → ∃ C : ℕ, ∀ k : ℕ,
  ∃ E : Finset (w300491 g), ↑E ⊆ v460018 𝔩 τ₀ ∧ E.card ≤ C * (k + 1) ^ w457948 𝔩 τ₀ ∧
    ∀ u, w429824 M k u → (∀ τ ∈ E, u τ = 0) → ∀ τ ∈ v460018 𝔩 τ₀, u τ = 0
def w945029 : Prop := ∀ g M 𝒯, w816164 g M 𝒯 → ∀ (𝔩 : Lie g) τ₀, w496948 𝔩 τ₀ → ∀ (κ : Type) [Fintype κ] (b : κ → ℕ)
  (u : κ → w300491 g → ℂ), (∀ i, w429824 M (b i) (u i)) → (vanishingIdeal ℂ (v439092 b u (v460018 𝔩 τ₀))).IsPrime ∧
    ∀ q : Fin (w457948 𝔩 τ₀ + 1 + 1) → MvPolynomial κ ℂ, ∃ R : MvPolynomial (Fin (w457948 𝔩 τ₀ + 1 + 1)) ℂ,
      R ≠ 0 ∧ aeval q R ∈ vanishingIdeal ℂ (v439092 b u (v460018 𝔩 τ₀))
def w025473 : Prop := ∀ g M 𝒯, w816164 g M 𝒯 → ∀ ε : ℝ, 0 < ε → ∃ K ⊆ w499241 g, IsCompact K ∧
  ∀ T ∈ 𝒯, ∀ τ ∈ w499241 g, ε * ‖w814753 M τ‖ ^ 4 ^ g ≤ ‖w344779 M T τ‖ → τ ∈ w059429 (w006465 g M) K
def w879315 : Prop := ∀ g M 𝒯, w816164 g M 𝒯 → ∀ (X : Set (w300491 g)) τ₀ m D Φ, X ⊆ w499241 g → w289150 X τ₀ m D Φ →
  (∀ u, w131941 u → DifferentiableOn ℂ (fun w => u (Φ w)) D) ∧ ∀ s : ℂ, s ≠ 0 → Function.Injective
    (fderiv ℂ (fun w : Fin (m + 1) → ℂ => (s + w 0) • w814753 M (Φ (Fin.tail w))) 0)
def w731612 : Prop := ∀ g M 𝒯, w816164 g M 𝒯 → ∀ (𝔩 : Lie g) τ₀, w496948 𝔩 τ₀ → ∀ (κ : Type) [Fintype κ] (b : κ → ℕ)
  (u : κ → w300491 g → ℂ), (∀ i, w429824 M (b i) (u i)) →
  let A := v439092 (Sum.elim (fun _ => 1) b) (Sum.elim (fun i τ => w814753 M τ i) u) (v460018 𝔩 τ₀)
  ∀ x ∈ zeroLocus ℂ (vanishingIdeal ℂ A), (∃ T ∈ 𝒯, ∏ i ∈ T, x (.inl i) ≠ 0) → x ∈ A
def w325207 : Prop := ∀ (m : ℕ) (κ : Type) [Fintype κ] (f : (Fin m → ℂ) → κ → ℂ) (r : ℝ), 0 < r →
  DifferentiableOn ℂ f (Metric.ball 0 r) → Function.Injective (fderiv ℂ f 0) → ∃ j : Fin m → κ,
    ∀ P : MvPolynomial (Fin m) ℂ, (∀ w ∈ Metric.ball (0 : Fin m → ℂ) r, eval (fun i => f w (j i)) P = 0) → P = 0

end w810138
