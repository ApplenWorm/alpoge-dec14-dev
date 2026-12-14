module
public import P.M39483
public import P.M38560
public import P.M37677
public import P.M38174
public import P.M46673
public import P.M60445
public import P.M49949
public import P.M10795

@[expose] public section

noncomputable section

namespace w439130.w611278.w960567

open MvPolynomial Matrix

def w780766 (g M : ℕ) : Prop :=
  ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), w137641 τ → ∃ ε : ℝ, 0 < ε ∧
    (∀ t : w574215 g → ℂ, ‖t‖ < ε → w137641 (w730529 τ t)) ∧
    ContDiffOn ℂ 1 (w184533 M τ) (Metric.ball 0 ε ×ˢ Set.univ) ∧
    Function.Injective (fderiv ℂ (w184533 M τ) (0, z₀, 1, 1))

def w023332 (g M : ℕ) : Prop :=
  ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), w137641 τ →
    (∃ c, w304546 M τ z₀ c ≠ 0) →
    ∀ U ∈ nhds ((0, z₀, 1, 1) : (w574215 g → ℂ) × (Fin g → ℂ) × ℂ × ℂ),
      ∃ O ∈ nhds (w200916 M τ z₀),
        zeroLocus ℂ (w211493 g M) ∩ O ⊆ w184533 M τ '' U

def w997356 (g M : ℕ) : Prop :=
  ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), w137641 τ →
    (∃ c, w304546 M τ z₀ c ≠ 0) →
    ∃ K : Set (Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ), IsCompact K ∧
      (∀ p ∈ K, w137641 p.1) ∧ ∃ O ∈ nhds (w200916 M τ z₀),
        ∀ (τ' : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s r : ℂ), w137641 τ' →
          w011706 M τ' z s r ∈ O →
          ∃ p ∈ K, w011706 M p.1 p.2.1 p.2.2.1 p.2.2.2 = w011706 M τ' z s r

def w686321 (g M : ℕ) : Prop :=
  ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), w137641 τ →
    (∃ c, w304546 M τ z₀ c ≠ 0) →
    ∀ p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ, w137641 p.1 →
      w011706 M p.1 p.2.1 p.2.2.1 p.2.2.2 = w200916 M τ z₀ →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ q in nhds p, w137641 q.1 →
        ∃ (τ'' : Matrix (Fin g) (Fin g) ℂ) (z' : Fin g → ℂ) (s' r' : ℂ), w137641 τ'' ∧
          w011706 M τ'' z' s' r' = w011706 M q.1 q.2.1 q.2.2.1 q.2.2.2 ∧
          (∀ i j, ‖τ'' i j - τ i j‖ < ε) ∧ (∀ j, ‖z' j - z₀ j‖ < ε) ∧
          ‖s' - 1‖ < ε ∧ ‖r' - 1‖ < ε

def w546666 (g : ℕ) (c : ℝ) (M₁ : ℕ) : Prop :=
  ∀ M : ℕ, M₁ ≤ M → ∃ C δ : ℝ, 0 < δ ∧
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ → w700251 c τ →
      (∃ c' : w935068 g M, δ ≤ ‖w667951 M τ c'‖) ∧
      (∀ c' : w935068 g M, ‖w667951 M τ c'‖ ≤ C) ∧
      ∀ T : Finset (w935068 g M), w699993 M T →
        ‖eval (w453003 M τ) (w787330 T)‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im))

def w756363 (g N K : ℕ) : Prop :=
  ∀ M : ℕ, 0 < M → K ∣ M →
    ∀ τ τ' : Matrix (Fin g) (Fin g) ℂ, w137641 τ → w137641 τ' →
      (∀ p q, w807951 N τ τ' (w030968 τ M p q) (w030968 τ' M p q)) →
        ∀ z, ∃ z', w807951 N τ τ' z z'

def w696750 (g N K : ℕ) : Prop :=
  ∀ M : ℕ, 0 < M → K ∣ M → N ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      w823174 (M * N) γ → ∃ ε : w935068 g M → ℂ,
        (∀ c c', w244907 M N c c' → ε c = ε c') ∧
        ∀ τ, w137641 τ → ∃ (A : Matrix (Fin g) (Fin g) ℂ) (h : (Fin g → ℂ) → ℂ), (∀ z, h z ≠ 0) ∧
          ∀ z c, w304546 M (w004090 γ τ) (A *ᵥ z) c = h z * ε c * w304546 M τ z c

def w302767 (g N K : ℕ) : Prop :=
  ∀ M : ℕ, 0 < M → K ∣ M → N ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      w823174 (M * N) γ →
      ∃ (ε : w935068 g M → ℂ) (A : Matrix (Fin g) (Fin g) ℂ → Matrix (Fin g) (Fin g) ℂ)
        (h : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) → ℂ),
        (∀ c c', w244907 M N c c' → ε c = ε c') ∧ ContinuousOn A {τ | w137641 τ} ∧
        ContinuousOn h {x | w137641 x.1} ∧
        ∀ τ, w137641 τ → ∀ z, h (τ, z) ≠ 0 ∧
          ∀ c, w304546 M (w004090 γ τ) (A τ *ᵥ z) c =
            h (τ, z) * ε c * w304546 M τ z c

def w277538 (g K : ℕ) : Prop :=
  ∀ M : ℕ, 0 < M → K ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      w823174 M γ → ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
        ∀ (A : Matrix (Fin g) (Fin g) ℂ) (h : (Fin g → ℂ) → ℂ),
          (∀ z c, w304546 M (w004090 γ τ) (A *ᵥ z) c = h z * w304546 M τ z c) →
            h 0 ^ 2 * A.det = 1

def w244711 : Prop :=
  (∀ g M : ℕ, w257018 g M) →
    ∀ g M : ℕ, 0 < M → w961956 g M → w219415 g M

def w326411 : Prop :=
  (∀ (g M : ℕ) (hM : 0 < M), w818856 g M hM) → w583392 → w098569 →
    w238015 → w493425 → w947692 → w521969 →
    w006846 → w446931 →
    ∀ (g M : ℕ) (hM : 0 < M), 4 ∣ M → w219415 g M → w062723 g M →
      w028479 g M → w762149 g M hM

def w757306 : Prop :=
  w446931 → w454185 → w411949 →
    ∀ g M : ℕ, 0 < M → 4 ∣ M → w780766 g M → w023332 g M →
      w145131 g M

def w023524 : Prop :=
  w639254 → ∀ g M : ℕ, 0 < M → w679792 g M →
    w028479 g M → w780766 g M

def w045610 : Prop :=
  w446931 → ∀ g M : ℕ, 0 < M → 4 ∣ M → w406385 g M →
    w100777 g M → w023332 g M

def w010445 : Prop :=
  w533465 → ∀ g M : ℕ, 0 < M → w997356 g M →
    w686321 g M → w100777 g M

def w442564 : Prop :=
  w533465 → w346288 → w252866 →
    ∀ (g : ℕ) (c : ℝ), 0 < c → w994254 g c → ∀ M₁ : ℕ, w546666 g c M₁ →
      ∀ M : ℕ, 0 < M → 4 ∣ M → M₁ ≤ M → w997356 g M

def w597697 : Prop :=
  w906586 → w262013 → w637888 → w861045 → w533293 →
    w364802 → w712227 →
    ∀ g K K₂ : ℕ, 0 < K → 0 < K₂ → w756363 g 2 K →
      w302767 g 2 K₂ →
      ∀ M : ℕ, 0 < M → 2 * K * K₂ ∣ M → w686321 g M

def w493625 : Prop :=
  w906586 → w262013 → w637888 → w861045 → w533293 →
    w364802 → w712227 → w343133 →
    ∀ g K₁ K₂ K₃ : ℕ, 0 < K₁ → 0 < K₂ → 0 < K₃ → w756363 g 2 K₁ →
      w696750 g 2 K₂ → w277538 g K₃ →
      ∀ M : ℕ, 0 < M → 2 * K₁ * K₂ * K₃ ∣ M → w100988 g M

end w439130.w611278.w960567
