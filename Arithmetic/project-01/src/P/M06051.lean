import P.M61294

noncomputable section
namespace w439130.w078010
open MvPolynomial w439130.V w439130.V.w618655 w545473

namespace w462424

variable {σ : Type}

theorem w586498 (hL : w450958) {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : v992012 g P) : v992012 g' P :=
  (hL σ σ g g' P 0).1 h hP

theorem w721313 (hL : w450958) (i : σ) : v992012 1 (X i : MvPolynomial σ ℤ) :=
  (hL σ σ 0 0 0 0).2.2.1 i

theorem w248387 (hL : w450958) {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : v992012 g P)
    (hQ : v992012 g' Q) : v992012 (g + g') (P * Q) := by
  obtain ⟨-, -, -, -, -, -, hmul, -⟩ := hL σ σ g g' P Q
  exact hmul hP hQ

theorem w266155 (hL : w450958) {g : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 g P) (k : ℕ) :
    v992012 (k * g) (P ^ k) := by
  obtain ⟨-, -, -, -, -, -, -, w462571, -⟩ := hL σ σ g 0 P 0
  exact w462571 hP k

theorem w524220 {τ : Type} (hL : w450958) (t : Finset τ) (F : τ → MvPolynomial σ ℤ)
    {n : ℕ} (ht : t.card ≤ n) (hF : ∀ i ∈ t, v992012 1 (F i)) : v992012 n (∏ i ∈ t, F i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, w217862, -⟩ := hL σ τ 1 1 0 0
  have h := (w217862 t F hF).2
  rw [mul_one] at h
  exact w586498 hL ht h

theorem w988879 {s r D T y g : ℕ} (h : s + r + D + T ≤ g) :
    D * (s + r) + (T - 2 * y - 1) * (s + r) ≤ (g + 2) ^ 4 := by
  have hT : T - 2 * y - 1 ≤ T := by omega
  calc D * (s + r) + (T - 2 * y - 1) * (s + r) ≤ D * (s + r) + T * (s + r) := by gcongr
    _ = (D + T) * (s + r) := by ring
    _ ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
    _ ≤ (g + 2) ^ 2 := by nlinarith
    _ ≤ (g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)

end w462424

open w462424 in
theorem w751087 : w462424 := by
  intro hL s r D W T θ e t g φ _ _ P 𝓛 hS j f
  obtain ⟨-, -, hg⟩ := hS
  have hc : v992012 (s + r) (∏ l, v724479 (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) l) :=
    w524220 hL Finset.univ _ (by simp) fun l _ => w721313 hL _
  have hd : v992012 (s + r)
      (∏ i : Fin (s + r) with j.val ≤ i.val, w907641 (γ := 𝓛.γ) (s := s) (r := r) j f (i, i)) :=
    w524220 hL _ _ ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin _)) fun i _ => by
      simp only [w907641, le_refl, ↓reduceIte]
      exact w721313 hL _
  unfold w698790
  exact w586498 hL (w988879 (s := s) (r := r) (D := D) (T := T) (y := P.y j) (by omega))
    (w248387 hL (w266155 hL hc D) (w266155 hL hd _))

end w439130.w078010
