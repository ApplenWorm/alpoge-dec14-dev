module

public import P.M19271
public import P.M81768

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v476208.w192588

open w883580 w357961 w357961.w080701 w357961.w080701.w063112 w903466 v767560

variable (A : v746865) {Γ Δ Θ w223361 : Type}

private theorem w301130 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Indep Z Z') (hZ' : Loc Z') {y : A.M.F}
    (hy : y.v463997 = 0) (hfix : v050344 Z y) : w530770 y (w851296 A.tow058570 Z') = 0 := by
  have w595136 : w521195 (0 : A.M.F) := fun p _ => by simp
  have h' := (w986775 h (w518011 hy) w595136 (by rw [w360789]; exact w518011 hy) hfix (w140289 Z).1.zero
    (w140289 Z').1.zero (w866599 (W := A.tow058570) hZ')).2.1
  rw [w360789, w305512, w087532, w468558, add_zero] at h'
  exact h'

theorem w503223 {X₀ : w131897 → Γ} {D : w131897 → Δ} {B' : w131897 → Θ} {B'' : w131897 → w223361}
    (w640087 : Loc X₀) (hD : Loc D) (hB' : Loc B') (w975661 : Loc B'')
    (hi₁ : Indep (v908891 X₀ D) B') (hi₂ : Indep X₀ (v908891 B'' D))
    (hf₁ : w704569 (v908891 B'' X₀) (v908891 B' X₀)) (hf₂ : w704569 (v908891 B' X₀) (v908891 B'' X₀))
    {H₀ : ℝ} (w004413 : H X₀ ≤ H₀) (hH₁ : H B' ≤ H₀) (hH₂ : H B'' ≤ H₀)
    {x f : A.M.F} (hx₀ : x.v463997 = 0) (w254376 : w521195 x) (hx : v050344 (v908891 X₀ D) x)
    (hf₀ : f.v463997 = 0) (hf : v050344 (v908891 B'' D) f)
    {e₁ e' Λ : ℝ} (he₁ : 0 ≤ e₁) (w681963 : 0 ≤ e') (hΛ : 1 ≤ Λ)
    (hd : dist (x ⊞₂ w851296 A.tow058570 B') (f ⊞₂ w851296 A.tow058570 B') ≤ e₁)
    (hfB : w530770 f (w851296 A.tow058570 B'') ≤ e') :
    ∀ u : A.M.F, u.v463997 = 0 → v050344 X₀ u →
      w530770 x u ≤ (e₁ + Real.sqrt (2 * (2 * Λ * e' + H₀ / (2 * Λ) + e₁ * (1 + Λ) * Real.sqrt H₀) +
        2 * e₁ * Real.sqrt H₀)) * w225675 u := by
  intro u w407711 hu
  have w334555 : 0 ≤ H₀ := le_trans (w763856 X₀) w004413
  have w494859 : 0 ≤ Real.sqrt H₀ := Real.sqrt_nonneg _
  have hXD : Loc (v908891 X₀ D) := v724198.w863886 w640087 hD Prod.mk
  have w551584 : Indep X₀ B' := Indep.mono hi₁ (w918754 X₀ D) (w656511 B')
  have w034021 : Indep B'' X₀ := Indep.mono (Indep.symm hi₂) (w918754 B'' D) (w656511 X₀)
  have hB'X : Indep B' X₀ := Indep.symm w551584
  have w974196 : Indep (v908891 (v908891 X₀ D) X₀) B' :=
    Indep.mono hi₁ (fun ω ω' h => by simp only [v908891, Prod.mk.injEq] at h ⊢; tauto) (w656511 B')
  have w595136 : w521195 (0 : A.M.F) := fun p _ => by simp
  have hPN : w521195 (w851296 A.tow058570 X₀) := w386961 w640087
  have w339080 : w521195 (w851296 A.tow058570 B'') := w386961 w975661
  have w005573 : v050344 (v908891 X₀ D) (w851296 A.tow058570 X₀) := v050344.mono (w866599 w640087) (w918754 X₀ D)
  have w210892 : v050344 (v908891 B'' D) (w851296 A.tow058570 B'') := v050344.mono (w866599 w975661) (w918754 B'' D)
  have hfN : w521195 f := w518011 hf₀
  have w131547 : w521195 (f ⊞₂ w851296 A.tow058570 B'') := w518011 (by rw [w560912.w115079, hf₀, w339080.v463997, add_zero])
  have w883006 : w521195 (x ⊞₂ w851296 A.tow058570 X₀) := w518011 (by rw [w560912.w115079, w254376.v463997, hPN.v463997, add_zero])
  have hfP : w530770 f (w851296 A.tow058570 X₀) = 0 := w301130 A (Indep.symm hi₂) w640087 hf₀ hf
  have w839783 : w851296 A.tow058570 (v908891 B' X₀) = w851296 A.tow058570 B'' ⊞₂ w851296 A.tow058570 X₀ := by
    rw [w715882 (W := A.tow058570) hf₂ hf₁]; exact (w878789 w034021).1
  have hswap : w851296 A.tow058570 (v908891 X₀ B') = w851296 A.tow058570 (v908891 B' X₀) :=
    w715882 (fun ω ω' h => by simp only [v908891, Prod.mk.injEq] at h ⊢; tauto)
      (fun ω ω' h => by simp only [v908891, Prod.mk.injEq] at h ⊢; tauto)
  have w705356 := w986775 (Indep.symm hi₂) hfN w339080 w131547 hf w210892 (w140289 X₀).1.zero
    (w866599 (W := A.tow058570) w640087)
  have w286148 : w530770 f (w851296 A.tow058570 (v908891 X₀ B')) ≤ e' := by
    rw [hswap, w839783]
    have h := w705356.2.1
    rw [w360789, w468558, add_zero] at h
    rw [h]; exact hfB
  have w800715 : 0 ≤ w530770 f (w851296 A.tow058570 X₀) + e' := by rw [hfP]; linarith
  have w751357 := w775251 A.tow058570 w640087 hB' hXD w551584 w974196 hf₀ w254376 hx hΛ w681963 w004413 hH₁
    ((dist_comm _ _).trans_le hd) w286148 w800715
  have w953724 := w986775 hi₁ w254376 hPN w883006 hx w005573 (w866599 (W := A.tow058570) hB') (w140289 B').1.zero
  have w883883 : w530770 (x ⊞₂ w851296 A.tow058570 B') (w851296 A.tow058570 X₀) = w530770 x (w851296 A.tow058570 X₀) := by
    have h := w953724.2.1
    rw [w360789, w087532, add_zero] at h
    exact h
  have w683593 : w225675 (w851296 A.tow058570 X₀) ≤ Real.sqrt H₀ :=
    le_trans (le_abs_self _) (Real.abs_le_sqrt (by rw [w761826 w640087]; exact w004413))
  have w220496 : w530770 (f ⊞₂ w851296 A.tow058570 B') (w851296 A.tow058570 X₀) ≤ (2 * Λ * e' + H₀ / (2 * Λ) + e₁ * (1 + Λ) * Real.sqrt H₀) + e₁ * Real.sqrt H₀ := by
    have h1 := w000746 (w851296 A.tow058570 X₀) (f ⊞₂ w851296 A.tow058570 B') (x ⊞₂ w851296 A.tow058570 B')
    have h2 : w225675 (w851296 A.tow058570 X₀) * dist (f ⊞₂ w851296 A.tow058570 B') (x ⊞₂ w851296 A.tow058570 B') ≤ Real.sqrt H₀ * e₁ :=
      mul_le_mul w683593 ((dist_comm _ _).trans_le hd) dist_nonneg w494859
    have c1 := w044525 (f ⊞₂ w851296 A.tow058570 B') (w851296 A.tow058570 X₀)
    have c2 := w044525 (x ⊞₂ w851296 A.tow058570 B') (w851296 A.tow058570 X₀)
    linarith
  have w812489 : f ⊞₂ (w851296 A.tow058570 B'' ⊞₂ w851296 A.tow058570 X₀) = (f ⊞₂ w851296 A.tow058570 B'') ⊞₂ w851296 A.tow058570 X₀ := by
    have h := w705356.2.2
    rw [w360789, w305512] at h
    exact h
  have w999074 := w834809.w076614 A hB'X f
  rw [w839783, w812489, hfP] at w999074
  have w502324 : dist ((f ⊞₂ w851296 A.tow058570 B') ⊞₂ w851296 A.tow058570 X₀) ((f ⊞₂ w851296 A.tow058570 B'') ⊞₂ w851296 A.tow058570 X₀) ^ 2 ≤ 2 * (2 * Λ * e' + H₀ / (2 * Λ) + e₁ * (1 + Λ) * Real.sqrt H₀) + 2 * e₁ * Real.sqrt H₀ := by
    linarith
  have hdist : dist ((f ⊞₂ w851296 A.tow058570 B') ⊞₂ w851296 A.tow058570 X₀) ((f ⊞₂ w851296 A.tow058570 B'') ⊞₂ w851296 A.tow058570 X₀) ≤ Real.sqrt (2 * (2 * Λ * e' + H₀ / (2 * Λ) + e₁ * (1 + Λ) * Real.sqrt H₀) + 2 * e₁ * Real.sqrt H₀) :=
    le_trans (le_abs_self _) (Real.abs_le_sqrt w502324)
  have w679984 := w986775 (Indep.symm hi₂) w131547 w595136 (by rw [w360789]; exact w131547)
    ((w140289 (v908891 B'' D)).1.box _ hf _ w210892) (w140289 (v908891 B'' D)).1.zero
    (w866599 (W := A.tow058570) w640087) hu
  have hfu : w530770 ((f ⊞₂ w851296 A.tow058570 B'') ⊞₂ w851296 A.tow058570 X₀) u = w530770 (w851296 A.tow058570 X₀) u := by
    have h := w679984.2.1
    rw [w305512, w087532, zero_add] at h
    exact h
  have w690464 : w530770 u (w851296 A.tow058570 B') = 0 := w301130 A w551584 hB' w407711 hu
  have c1 := w828581 u x (w851296 A.tow058570 B')
  have c2 := w828581 u (x ⊞₂ w851296 A.tow058570 B') (w851296 A.tow058570 X₀)
  have w915672 := w000746 u ((x ⊞₂ w851296 A.tow058570 B') ⊞₂ w851296 A.tow058570 X₀) ((f ⊞₂ w851296 A.tow058570 B') ⊞₂ w851296 A.tow058570 X₀)
  have w688658 : dist ((x ⊞₂ w851296 A.tow058570 B') ⊞₂ w851296 A.tow058570 X₀) ((f ⊞₂ w851296 A.tow058570 B') ⊞₂ w851296 A.tow058570 X₀) ≤ e₁ := by
    have h := w933315 (x ⊞₂ w851296 A.tow058570 B') (w851296 A.tow058570 X₀) (f ⊞₂ w851296 A.tow058570 B') (w851296 A.tow058570 X₀)
    rw [dist_self, add_zero] at h
    linarith
  have w905775 := w000746 u ((f ⊞₂ w851296 A.tow058570 B') ⊞₂ w851296 A.tow058570 X₀) ((f ⊞₂ w851296 A.tow058570 B'') ⊞₂ w851296 A.tow058570 X₀)
  have w247376 := w603083 u
  have w383179 := mul_le_mul_of_nonneg_left w688658 w247376
  have w550517 := mul_le_mul_of_nonneg_left hdist w247376
  have w548892 := w044525 x u
  have w421463 := w044525 ((f ⊞₂ w851296 A.tow058570 B'') ⊞₂ w851296 A.tow058570 X₀) u
  have w858088 := w044525 (w851296 A.tow058570 X₀) u
  rw [add_mul]
  linarith

end w920300.v476208.w192588
