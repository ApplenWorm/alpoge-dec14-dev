module

public import P.M13618
public import P.M75976
public import P.M85447
public import P.M04468
public import P.M52840

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v173046.w721785

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter w920300.v477383 w920300.v173046 w920300.v173046.w811983

variable {w : w883580.w178017}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

theorem w481112 {sc : w816080} (w890153 : w648824.w841544 sc) (v : v617641) (w573381 : ∀ u : ℤ, v = some u → |u| ≤ 2)
    (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.w514595 sc (Q α) (g α))
    (hst : ∀ α, w849085 sc.n (g α)) (hg : ∀ α m μ, g α m μ ≤ 1)
    (hQ : ∀ α β, 3 ^ r * (r + 1) * (Q' β : ℝ) * sc.T ^ 10 ≤ Q α)
    (hQ' : ∀ α, 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' α)
    (w463900 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (X : w131897 → ∀ α, ZMod (Q' α)) (A₁ A₂ : w131897 → ∀ α, ZMod (Q α)) (h₁ : w369767 (v908891 X A₁))
    (h₂ : w369767 (v908891 X A₂)) {I I₁ : Finset v642603} (hd : Disjoint I I₁)
    (hI : DependsOn (v908891 X A₁) (I : Set v642603)) (hI₁ : DependsOn A₂ (I₁ : Set v642603)) :
    sc.ω.w953472 (w648824.v670591 sc 5 / 2) fun P =>
      ∀ E : w131897 → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n), w369767 E →
        (∀ α, v780494 (fun o => E o α ≠ w398963 _ (fun o' => ((X o' α).val : ℤ)) o) ≤ sc.τ / sc.T) →
        dist (w667609 v ρ₀ (w122678 ρ₀ J) (v908891 X A₁)) (w667609 v ρ₀ (w122678 ρ₀ J) (v908891 X A₂)) ≤
          Real.sqrt 2 * w225675 (w922794 (w := w) P ρ₀ A₁) + 4 * w648824.v670591 sc 3 := by
  have hP1 := w519231.w352704 w890153 v w573381 ρ₀ hρ J hst hg hQ hQ' w463900 hnm X A₁ h₁
  have hP2 := w519231.w352704 w890153 v w573381 ρ₀ hρ J hst hg hQ hQ' w463900 hnm X A₂ h₂
  have hT := w618544.w792913 w890153
    (w618544.w443023 w890153 v ρ₀ hρ J w463900 hnm X A₁ h₁)
    (w618544.w443023 w890153 v ρ₀ hρ J w463900 hnm X A₂ h₂)
  have w531659 : w648824.v670591 sc 5 / 8 + w648824.v670591 sc 5 / 8 + w648824.v670591 sc 5 / 4 ≤ w648824.v670591 sc 5 / 2 := by linarith
  refine v052466.w953472.mono sc.ω (v052466.w953472.v873474 sc.ω (v052466.w953472.v873474 sc.ω hP1 hP2) hT) w531659 ?_
  rintro P - ⟨⟨h1, h2⟩, h3⟩ E hE w669738
  have d1 := h1 E hE w669738
  have d2 := h2 E hE w669738
  have w484628 := w618544.w151713 (w := w) P ρ₀ X A₁ A₂ h₁ h₂ hd hI hI₁
  have w059894 : dist ((w.core P).v133105 (w334957 P sc.n (w210353 ρ₀ g) E v ⊞₂ w922794 P ρ₀ A₁))
      ((w.core P).v133105 (w334957 P sc.n (w210353 ρ₀ g) E v ⊞₂ w922794 P ρ₀ A₂)) ≤
      dist (w922794 (w := w) P ρ₀ A₁) (w922794 (w := w) P ρ₀ A₂) := by
    rw [(w.core P).w188693.dist_eq]
    calc _ ≤ dist (w334957 (w := w) P sc.n (w210353 ρ₀ g) E v) (w334957 (w := w) P sc.n (w210353 ρ₀ g) E v) +
          dist (w922794 (w := w) P ρ₀ A₁) (w922794 (w := w) P ρ₀ A₂) := w933315 _ _ _ _
      _ = _ := by rw [dist_self, zero_add]
  have h4 := dist_triangle4 (w.A.w420401 P (w667609 v ρ₀ (w122678 ρ₀ J) (v908891 X A₁)))
    ((w.core P).v133105 (w334957 P sc.n (w210353 ρ₀ g) E v ⊞₂ w922794 P ρ₀ A₁))
    ((w.core P).v133105 (w334957 P sc.n (w210353 ρ₀ g) E v ⊞₂ w922794 P ρ₀ A₂))
    (w.A.w420401 P (w667609 v ρ₀ (w122678 ρ₀ J) (v908891 X A₂)))
  rw [dist_comm ((w.core P).v133105 (w334957 P sc.n (w210353 ρ₀ g) E v ⊞₂ w922794 P ρ₀ A₂))] at h4
  linarith

end w920300.v173046.w721785
