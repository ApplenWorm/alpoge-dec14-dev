module
public import P.M08298

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v477383.w641980

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {w : w883580.w178017}

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

private theorem w688170 {act : Γ → Δ → Γ} (hb : ∀ d, Function.Bijective fun a => act a d) {A : w131897 → Γ}
    {X : w131897 → Δ} (h : w369767 fun o => (A o, X o)) : w369767 fun o => (act (A o) (X o), X o) := by
  have hg : Function.Bijective fun p : Γ × Δ => (act p.1 p.2, p.2) := by
    constructor
    · rintro ⟨a, d⟩ ⟨a', d'⟩ he
      simp only [Prod.mk.injEq] at he
      obtain ⟨h1, rfl⟩ := he
      simp only [Prod.mk.injEq, and_true]
      exact (hb d).1 h1
    · rintro ⟨c, d⟩
      obtain ⟨a, ha⟩ := (hb d).2 c
      exact ⟨(a, d), by simp only at ha ⊢; rw [ha]⟩
  exact w369767.comp h (w546029 (Equiv.ofBijective _ hg))

private theorem w338897 {A : w131897 → Γ} {X : w131897 → Δ} (h : w369767 fun o => (A o, X o)) (ξ w005195 : w889322 w Γ)
    (y y' : w889322 w Δ) :
    (ξ.Y A ⊞₂ w005195.Y A) ⊞₂ (y.Y X ⊞₂ y'.Y X) = (ξ.Y A ⊞₂ y.Y X) ⊞₂ (w005195.Y A ⊞₂ y'.Y X) := by
  obtain ⟨hA, hX, hi⟩ := w250976.1 h
  have hm : (ξ.Y A ⊞₂ w005195.Y A).v463997 = 0 := by rw [w560912.w115079, ξ.mean A hA, w005195.mean A hA, add_zero]
  exact ((w986775 (W := w.A.tow058570) hi (w518011 (ξ.mean A hA)) (w518011 (w005195.mean A hA))
    (w518011 hm) (ξ.fix A hA) (w005195.fix A hA) (y.fix X hX) (y'.fix X hX)).2.2).symm

private theorem w623778 {A : w131897 → Γ} {X : w131897 → Δ} (h : w369767 fun o => (A o, X o)) (ξ : w889322 w Γ)
    (y p : w889322 w Δ) : ξ.Y A ⊞₂ (y.Y X ⊞₂ p.Y X) = (ξ.Y A ⊞₂ y.Y X) ⊞₂ p.Y X := by
  obtain ⟨hA, hX, hi⟩ := w250976.1 h
  exact (w408906 (W := w.A.tow058570) hi (w518011 (ξ.mean A hA)) (ξ.fix A hA) (y.fix X hX)
    (p.fix X hX)).2

theorem v637389 {act : Γ → Δ → Γ} {ξ w005195 : w889322 w Γ} {y y' : w889322 w Δ} {δ δ' : ℝ} (h : Le act ξ y δ)
    (h' : Le act w005195 y' δ') : Le act (add ξ w005195) (add y y') (δ + δ') := by
  refine ⟨h.1, fun A X w611673 => ?_⟩
  have w671918 := w688170 h.1 w611673
  show dist ((ξ.Y A ⊞₂ w005195.Y A) ⊞₂ (y.Y X ⊞₂ y'.Y X))
    ((ξ.Y (fun o => act (A o) (X o)) ⊞₂ w005195.Y (fun o => act (A o) (X o))) ⊞₂ (y.Y X ⊞₂ y'.Y X)) ≤ δ + δ'
  rw [w338897 w611673, w338897 w671918]
  exact (w933315 _ _ _ _).trans (add_le_add (h.2 A X w611673) (h'.2 A X w611673))

theorem v455543 {act : Γ → Δ → Γ} {ξ : w889322 w Γ} {y : w889322 w Δ} {δ : ℝ} (h : Le act ξ y δ)
    (p : w889322 w Δ) : Le act ξ (add y p) δ := by
  refine ⟨h.1, fun A X w611673 => ?_⟩
  have w671918 := w688170 h.1 w611673
  show dist (ξ.Y A ⊞₂ (y.Y X ⊞₂ p.Y X)) (ξ.Y (fun o => act (A o) (X o)) ⊞₂ (y.Y X ⊞₂ p.Y X)) ≤ δ
  rw [w623778 w611673, w623778 w671918]
  have h1 := w933315 (ξ.Y A ⊞₂ y.Y X) (p.Y X) (ξ.Y (fun o => act (A o) (X o)) ⊞₂ y.Y X) (p.Y X)
  rw [dist_self, add_zero] at h1
  exact h1.trans (h.2 A X w611673)

end w920300.v477383.w641980
