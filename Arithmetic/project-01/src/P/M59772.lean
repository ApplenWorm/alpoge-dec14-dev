module
public import P.M45764
public import P.M72983
public import P.M23358
public import P.M94829
public import P.M07032
public import P.M38630
public import P.M61820

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

structure w564514 (g M : ℕ) extends w398124 g M where
  matrix : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ
  w392055 : matrix ∈ symplecticGroup (Fin g) ℤ
  w411693 : ∀ τ, w137641 τ → act τ = w412481 matrix τ

def w564514.v419109 (g M : ℕ) : w564514 g M :=
  { w398124.v419109 g M with
    matrix := 1
    w392055 := one_mem _
    w411693 := fun τ _ => by
      show τ = _
      rw [w412481, w834333,
        show (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) = fromBlocks 1 0 0 1 from fromBlocks_one.symm]
      simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
      simp }

def w564514.comp {M : ℕ} (Γ₂ Γ₁ : w564514 g M) : w564514 g M :=
  { Γ₂.tow398124.comp Γ₁.tow398124 with
    matrix := Γ₂.matrix * Γ₁.matrix
    w392055 := mul_mem Γ₂.w392055 Γ₁.w392055
    w411693 := fun τ hτ => by
      show Γ₂.act (Γ₁.act τ) = _
      rw [Γ₁.w411693 τ hτ, Γ₂.w411693 _ (w707137 Γ₁.w392055 hτ), w699896 Γ₁.w392055 _ hτ] }

theorem w564514.w368680 {M : ℕ} (Γ₂ Γ₁ : w564514 g M) (τ : Matrix (Fin g) (Fin g) ℂ) :
    (Γ₂.comp Γ₁).act τ = Γ₂.act (Γ₁.act τ) := rfl

theorem w564514.w474190 {M : ℕ} (Γ : w564514 g M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : w137641 τ) : w137641 (Γ.act τ) := by
  rw [Γ.w411693 τ hτ]
  exact w707137 Γ.w392055 hτ

theorem w137641.w835164 {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : w137641 τ) : τ 0 0 ≠ 0 := by
  intro h
  have hpos : 0 < (τ.map Complex.im) 0 0 := hτ.2.diag_pos
  simp [h] at hpos

theorem w831402 {M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) (k : ℤ) :
    ∃ Γ : w564514 (g + 1) M, ∀ τ, w137641 τ → Γ.act τ = τ + Matrix.single 0 0 (k : ℂ) := by
  obtain ⟨Θ, hΘ⟩ := w223591 (g := g) hM h4 k
  exact ⟨{ Θ with
    matrix := w886277 g k
    w392055 := w341056 k
    w411693 := fun τ _ => by rw [hΘ, w375037] }, fun τ _ => hΘ τ⟩

theorem w092695 {M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) {U : Matrix (Fin g) (Fin g) ℤ}
    (hU : IsUnit U.det) :
    ∃ Γ : w564514 g M, ∀ τ, w137641 τ → Γ.act τ = (U.map ((↑) : ℤ → ℂ))ᵀ * τ * (U.map ((↑) : ℤ → ℂ)) := by
  obtain ⟨Θ, hΘ⟩ := w855759 hM h4 hU
  exact ⟨{ Θ with
    matrix := w223074 U
    w392055 := w134398 hU
    w411693 := fun τ _ => by rw [hΘ, w591880 hU] }, fun τ _ => hΘ τ⟩

theorem w280658 {M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) :
    ∃ Γ : w564514 (g + 1) M, ∀ τ, w137641 τ → Γ.act τ = w452761 τ ∧
      ((Γ.act τ).map Complex.im).det * ‖τ 0 0‖ ^ 2 = (τ.map Complex.im).det := by
  obtain ⟨Θ, hΘ⟩ := w872834 (g := g) hM h4
  refine ⟨{ Θ with
    matrix := w648755 g
    w392055 := w245621
    w411693 := fun τ hτ => by rw [hΘ, w991188 hτ.w835164] }, fun τ hτ => ?_⟩
  refine ⟨hΘ τ, ?_⟩
  have h := w084149 w245621 hτ
  rw [w274844, w991188 hτ.w835164] at h
  rw [show Θ.act τ = w452761 τ from hΘ τ]
  exact h

theorem w564514.w437184 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) :
    BddAbove (Set.range fun Γ : w564514 g M => ((Γ.act τ).map Complex.im).det) := by
  obtain ⟨κ, hκ, hle⟩ := w654754 hτ
  refine ⟨(τ.map Complex.im).det / κ ^ 2, ?_⟩
  rintro _ ⟨Γ, rfl⟩
  show ((Γ.act τ).map Complex.im).det ≤ _
  have hd := hle Γ.matrix Γ.w392055
  have hpos : 0 < ‖(w834333 Γ.matrix τ).det‖ ^ 2 := pow_pos (hκ.trans_le hd) 2
  have h := w084149 Γ.w392055 hτ
  rw [← Γ.w411693 τ hτ] at h
  rw [eq_div_of_mul_eq hpos.ne' h]
  exact div_le_div_of_nonneg_left hτ.2.det_pos.le (pow_pos hκ 2) (pow_le_pow_left₀ hκ.le hd 2)

end w439130.w611278
