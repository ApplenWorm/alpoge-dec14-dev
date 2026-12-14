module

public import P.M50626
import P.M91956

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

private lemma w932723 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h : w823174 4 γ) : w823174 2 γ := fun i j =>
  dvd_trans ⟨2, by norm_num⟩ (h i j)

private lemma w881122 (hC : w728083) (hV : w992650)
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    (h4 : w823174 4 γ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) {s : ℂ}
    (hs : w201275 γ τ s) : s ^ 2 = (w105714 γ τ).det := by
  obtain ⟨c, hc⟩ := hC g γ hγ (w932723 h4)
  obtain ⟨τ₀, w242663, s₀, hs₀, w948124⟩ := hV g γ hγ h4
  have w557112 : (w105714 γ τ₀).det ≠ 0 :=
    (w998996 g γ hγ τ₀ w242663).1.ne_zero
  have hc₀ := hc τ₀ w242663 s₀ hs₀
  rw [w948124] at hc₀
  have hc1 : c = 1 := by
    have h0 : (c - 1) * (w105714 γ τ₀).det = 0 := by linear_combination -hc₀
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right w557112)
  rw [hc τ hτ s hs, hc1, one_mul]

theorem w033852 : w397195 := by
  intro hC hV g γ hγ h4 τ hτ z
  obtain ⟨s, -, hs⟩ := w497556 hγ (w932723 h4) hτ
  have hsq := w881122 hC hV hγ h4 hτ hs
  set q := z ⬝ᵥ ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ᵀ * (w105714 γ τ)⁻¹ᵀ) *ᵥ z
  have hθ : w365219 (w004090 γ τ) 0 0 ((w105714 γ τ)⁻¹ᵀ *ᵥ z) =
      s * w365219 τ 0 0 z * Complex.exp (Real.pi * I * q) := by
    rw [← hs z, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have w354342 : Complex.exp (2 * Real.pi * I * q) = Complex.exp (Real.pi * I * q) ^ 2 := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hθ, ← hsq, w354342]
  ring

end w439130.w611278
