module
public import P.M94780
public import P.M41247
public import P.M48005

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex MvPolynomial Filter Topology

variable {g : ℕ}

def w912210 (τ : Matrix (Fin g) (Fin g) ℂ) (α β : Fin g → ℝ) : ℂ :=
  ∑' n : Fin g → ℤ, exp (Real.pi * I * ((fun j => (n j : ℂ) + α j) ⬝ᵥ τ *ᵥ
      fun j => (n j : ℂ) + α j) +
    2 * Real.pi * I * ((fun j => (n j : ℂ) + α j) ⬝ᵥ fun j => (β j : ℂ)))

def w167748 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    w935068 g M ⊕ Frame g M → ℂ :=
  Sum.elim (w667951 M τ) (w593078 M τ)

def w098135 (g M : ℕ) : w935068 g M ⊕ Frame g M → ℕ :=
  Sum.elim (fun _ => 1) (fun _ => w277345 g)

def w268219 : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), w137641 τ → ∃ h : ℂ, h ^ 2 = (-(I • τ)).det ∧
    ∀ ξ : Fin g → ℝ,
      ∫ x : Fin g → ℝ, exp (Real.pi * I * ((fun j => (x j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (x j : ℂ)) -
          2 * Real.pi * I * ((fun j => (x j : ℂ)) ⬝ᵥ fun j => (ξ j : ℂ))) =
        h⁻¹ * exp (-(Real.pi * I * ((fun j => (ξ j : ℂ)) ⬝ᵥ τ⁻¹ *ᵥ fun j => (ξ j : ℂ))))

def w306996 : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), w137641 τ → ∀ α β : Fin g → ℝ,
    w912210 τ α β = ∑' m : Fin g → ℤ, ∫ x : Fin g → ℝ,
      exp (Real.pi * I * ((fun j => (x j : ℂ) + α j) ⬝ᵥ τ *ᵥ fun j => (x j : ℂ) + α j) +
        2 * Real.pi * I * ((fun j => (x j : ℂ) + α j) ⬝ᵥ fun j => (β j : ℂ)) -
        2 * Real.pi * I * ((fun j => (m j : ℂ)) ⬝ᵥ fun j => (x j : ℂ)))

def w790342 : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), w137641 τ → ∃ h : ℂ, h ^ 2 = (-(I • τ)).det ∧
    ∀ α β : Fin g → ℝ, w912210 (-τ⁻¹) α β =
      h * exp (2 * Real.pi * I * (α ⬝ᵥ β : ℝ)) * w912210 τ β (-α)

def w301118 : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), w137641 τ → ∀ B : Matrix (Fin g) (Fin g) ℤ, B.IsSymm →
    ∀ α β : Fin g → ℝ, w912210 (τ + B.map (Int.cast : ℤ → ℂ)) α β =
      exp (-(Real.pi * I * ((α ⬝ᵥ B.map (Int.cast : ℤ → ℝ) *ᵥ α : ℝ) +
          (α ⬝ᵥ fun j => (B j j : ℝ) : ℝ)))) *
        w912210 τ α (β + B.map (Int.cast : ℤ → ℝ) *ᵥ α + fun j => (B j j : ℝ) / 2)

def w697323 : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), w137641 τ → ∀ U : Matrix (Fin g) (Fin g) ℤ,
    IsUnit U.det → ∀ α β : Fin g → ℝ,
      w912210 (U.map (Int.cast : ℤ → ℂ) * τ * (U.map (Int.cast : ℤ → ℂ))ᵀ) α β =
        w912210 τ ((U.map (Int.cast : ℤ → ℝ))ᵀ *ᵥ α) ((U.map (Int.cast : ℤ → ℝ))⁻¹ *ᵥ β)

def w623742 : Prop :=
  ∀ g : ℕ, (∀ (τ : Matrix (Fin g) (Fin g) ℂ) (α β : Fin g → ℝ) (k : Fin g → ℤ),
      w912210 τ (α + fun j => (k j : ℝ)) β = w912210 τ α β ∧
        w912210 τ α (β + fun j => (k j : ℝ)) =
          exp (2 * Real.pi * I * (α ⬝ᵥ fun j => (k j : ℝ) : ℝ)) * w912210 τ α β) ∧
    (∀ (τ : Matrix (Fin g) (Fin g) ℂ) (α β : Fin g → ℝ), w912210 τ (-α) (-β) = w912210 τ α β) ∧
    ∀ (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : w935068 g M),
      w667951 M τ c =
        w912210 τ (fun j => ((c.1 j : ℕ) : ℝ) / M) (fun j => ((c.2 j : ℕ) : ℝ) / M)

def w198501 : Prop :=
  ∀ g : ℕ, Subgroup.closure {γ : symplecticGroup (Fin g) ℤ | γ.1 = J (Fin g) ℤ ∨
      (∃ B : Matrix (Fin g) (Fin g) ℤ, B.IsSymm ∧ γ.1 = fromBlocks 1 B 0 1) ∨
      ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧ γ.1 = fromBlocks U 0 0 (U⁻¹)ᵀ} = ⊤

def w479026 : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∀ γ ∈ symplecticGroup (Fin g) ℤ,
    ∃ (σ : w935068 g M ≃ w935068 g M) (ζ : w935068 g M → ℂ),
      (∀ c, ‖ζ c‖ = 1) ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
        ∃ h : ℂ, h ^ 2 = (w072645 γ τ).det ∧
          ∀ c, w667951 M (w078386 γ τ) c = h * ζ c * w667951 M τ (σ c)

def w796597 : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∀ γ ∈ symplecticGroup (Fin g) ℤ,
    ∃ (σ : w935068 g M ≃ w935068 g M) (ζ : w935068 g M → ℂ),
      (∀ c, ‖ζ c‖ = 1) ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
        ∃ h : ℂ, h ^ 2 = (w072645 γ τ).det ∧
          (∀ c, w667951 M (w078386 γ τ) c = h * ζ c * w667951 M τ (σ c)) ∧
          ∀ f : Frame g M, w593078 M (w078386 γ τ) f =
            h ^ w277345 g * (∏ s, ζ (f s)) * w593078 M τ (fun s => σ (f s))

def w384133 : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∃ L : ℕ, 0 < L ∧ ∀ C : Matrix (Fin g) (Fin g) ℤ, C.IsSymm →
    (∀ i j, (L : ℤ) ∣ C i j) → ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
      IsUnit (C.map (Int.cast : ℤ → ℂ) * τ + 1).det ∧
        w137641 (τ * (C.map (Int.cast : ℤ → ℂ) * τ + 1)⁻¹) ∧
        ∃ κ : ℂ, κ ^ 2 = (C.map (Int.cast : ℤ → ℂ) * τ + 1).det ∧ ∀ c : w935068 g M,
          w667951 M (τ * (C.map (Int.cast : ℤ → ℂ) * τ + 1)⁻¹) c = κ * w667951 M τ c

def w935845 : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∃ L : ℕ, 0 < L ∧ ∀ C : Matrix (Fin g) (Fin g) ℤ, C.IsSymm →
    (∀ i j, (L : ℤ) ∣ C i j) → ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
      IsUnit (C.map (Int.cast : ℤ → ℂ) * τ + 1).det ∧
        w137641 (τ * (C.map (Int.cast : ℤ → ℂ) * τ + 1)⁻¹) ∧
        ∃ κ : ℂ, κ ^ 2 = (C.map (Int.cast : ℤ → ℂ) * τ + 1).det ∧
          (∀ c : w935068 g M,
            w667951 M (τ * (C.map (Int.cast : ℤ → ℂ) * τ + 1)⁻¹) c =
              κ * w667951 M τ c) ∧
          ∀ f : Frame g M, w593078 M (τ * (C.map (Int.cast : ℤ → ℂ) * τ + 1)⁻¹) f =
            κ ^ w277345 g * w593078 M τ f

def w014670 : Prop :=
  ∀ g M : ℕ, 1 ≤ g → 2 ∣ M → 0 < M → ∀ G : MvPolynomial (w935068 g M ⊕ Frame g M) ℂ,
    (∀ τ, w137641 τ → aeval (w167748 M τ) G = 0) →
      ∀ m τ, w137641 τ →
        aeval (w167748 M τ) (weightedHomogeneousComponent (w098135 g M) m G) = 0

def w047314 : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    ∃ c : w935068 g M, w667951 M τ c ≠ 0

def w793265 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → ∃ K : ℝ,
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ → ∀ f : Frame g M,
      ∃ c : w935068 g M, ‖w593078 M τ f‖ ≤ K * ‖w667951 M τ c‖ ^ w277345 g

def w045130 : Prop := w268219 → w306996 → w790342

def w441796 : Prop :=
  w790342 → w301118 → w697323 → w623742 →
    w198501 → w826121 → w479026

def w258116 : Prop :=
  w479026 → w091291 → w889558 → w826121 →
    w047314 → w796597

def w334181 : Prop :=
  w790342 → w301118 → w623742 → w384133

def w883355 : Prop :=
  w384133 → w091291 → w889558 → w047314 →
    w935845

def w168658 : Prop := w935845 → w014670

def w169880 : Prop :=
  w796597 → w826121 → w676422 → w189456 →
    w889558 → w793265

end w439130.w611278
