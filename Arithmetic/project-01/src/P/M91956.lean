module
public import P.M49157
public import P.M65156
public import P.M48801
public import P.M08474
public import P.M50149

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

private lemma w066071 {u : Fin g → ℤ} (hu : ∀ i, 2 ∣ u i) :
    (fun i => ((u i : ℤ) : ℂ) / 2) = w905737 (fun i => u i / 2) := by
  ext i
  obtain ⟨k, hk⟩ := hu i
  simp only [w905737, hk, Int.mul_ediv_cancel_left k two_ne_zero]
  push_cast
  ring

private lemma w021825 (τ : Matrix (Fin g) (Fin g) ℂ) (u v : Fin g → ℤ)
    (z : Fin g → ℂ) : w365219 τ (w905737 u) (w905737 v) z = w365219 τ 0 0 z := by
  have h1 := w232108 τ 0 (w905737 v) z u
  have h2 := w640359 τ 0 0 z v
  rw [zero_add] at h1 h2
  rw [h1, h2, zero_dotProduct, mul_zero, Complex.exp_zero, one_mul]

private lemma w337306 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h : w823174 2 γ) (i j : Fin g) : 2 ∣ γ.toBlocks₂₁ i j := by
  have := h (Sum.inr i) (Sum.inl j)
  simpa [toBlocks₂₁] using this

private lemma w371461 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h : w823174 2 γ) (i j : Fin g) : 2 ∣ γ.toBlocks₁₂ i j := by
  have := h (Sum.inl i) (Sum.inr j)
  simpa [toBlocks₁₂] using this

private lemma w400276 {n m : ℕ} {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h : w823174 (n * m) γ) : w823174 m γ := fun i j =>
  dvd_trans (by exact_mod_cast Dvd.intro_left n rfl) (h i j)

theorem w497556 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (h2 : w823174 2 γ) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : w137641 τ) : ∃ s : ℂ, s ≠ 0 ∧ w201275 γ τ s := by
  obtain ⟨s, hs0, hs⟩ := w602105 w998996
    w847109 w982218 hγ hτ
  have hCD : ∀ i, 2 ∣ (γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i := fun i => by
    rw [Matrix.mul_apply]
    exact Finset.dvd_sum fun k _ => (w337306 h2 i k).mul_right _
  have hAB : ∀ i, 2 ∣ (γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i := fun i => by
    rw [Matrix.mul_apply]
    exact Finset.dvd_sum fun k _ => by
      simpa [transpose_apply] using (w371461 h2 i k).mul_left (γ.toBlocks₁₁ i k)
  have e1 : (fun i => (((γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i : ℤ) : ℂ) / 2) =
      w905737 (fun i => (γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i / 2) := w066071 hCD
  have e2 : (fun i => (((γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i : ℤ) : ℂ) / 2) =
      w905737 (fun i => (γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i / 2) := w066071 hAB
  refine ⟨s, hs0, fun z => ?_⟩
  have hz := hs z
  rw [e1, e2, w021825] at hz
  exact hz

theorem w538074 (hF : w038381) :
    w982179 := by
  intro g
  obtain ⟨K, hK, hF'⟩ := hF g
  refine ⟨2 * K, by omega, fun γ hγ hcong τ hτ z => ?_⟩
  have hK' : w823174 K γ := w400276 hcong
  have h2 : w823174 2 γ := w400276 (by rwa [mul_comm] at hcong)
  obtain ⟨s, -, hs⟩ := w497556 hγ h2 hτ
  have hsq := hF' γ hγ hK' τ hτ s hs
  set q := z ⬝ᵥ ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ᵀ * (w105714 γ τ)⁻¹ᵀ) *ᵥ z with hq
  have hθ : w365219 (w004090 γ τ) 0 0 ((w105714 γ τ)⁻¹ᵀ *ᵥ z) =
      s * w365219 τ 0 0 z * exp (Real.pi * I * q) := by
    rw [← hs z, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have w354342 : exp (2 * Real.pi * I * q) = exp (Real.pi * I * q) ^ 2 := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hθ, ← hsq, w354342]
  ring

theorem w748608 : w839591 := by
  intro hC hV g
  obtain ⟨K, hK, hV'⟩ := hV g
  refine ⟨2 * K, by omega, fun γ hγ hcong τ hτ s hs => ?_⟩
  have hK' : w823174 K γ := w400276 hcong
  have h2 : w823174 2 γ := w400276 (by rwa [mul_comm] at hcong)
  obtain ⟨c, hc⟩ := hC g γ hγ h2
  obtain ⟨τ₀, w242663, s₀, hs₀, w948124⟩ := hV' γ hγ hK'
  have w557112 : (w105714 γ τ₀).det ≠ 0 :=
    (w998996 g γ hγ τ₀ w242663).1.ne_zero
  have hc₀ := hc τ₀ w242663 s₀ hs₀
  rw [w948124] at hc₀
  have hc1 : c = 1 := by
    have h0 : (c - 1) * (w105714 γ τ₀).det = 0 := by linear_combination -hc₀
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right w557112)
  rw [hc τ hτ s hs, hc1, one_mul]

end w439130.w611278

