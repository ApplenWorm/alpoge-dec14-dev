module

public import P.M13618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v173046.w689896

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter w920300.v477383 w920300.v173046 w920300.v173046.w811983

variable {w : w883580.w178017}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

theorem w685442 (v : v617641) (ρ₀ : ℝ≥0) (Y : w889322 w (∀ α, ZMod (Q α))) (X : w131897 → ∀ α, ZMod (Q' α))
    (A₁ A₂ : w131897 → ∀ α, ZMod (Q α)) (h₁ : w369767 (v908891 X A₁)) (h₂ : w369767 (v908891 X A₂)) {I I₁ : Finset v642603}
    (hd : Disjoint I I₁) (hI : DependsOn (v908891 X A₁) (I : Set v642603)) (hI₁ : DependsOn A₂ (I₁ : Set v642603)) :
    dist (w667609 v ρ₀ Y (v908891 X A₁)) ((v493246 Q' v ρ₀ Y).Y X) ^ 2 ≤
      dist (w667609 v ρ₀ Y (v908891 X A₁)) (w667609 v ρ₀ Y (v908891 X A₂)) ^ 2 / 2 := by
  have hX : DependsOn X (I : Set v642603) := fun x y h => congrArg Prod.fst (hI h)
  set y₁ := w667609 v ρ₀ Y (v908891 X A₁) with hy₁
  set y₂ := w667609 v ρ₀ Y (v908891 X A₂) with hy₂
  have hz₁ : (v493246 Q' v ρ₀ Y).Y X = w831599 X y₁ := w870069 (w822288 v ρ₀ Y) X A₁ h₁
  have hz₂ : (v493246 Q' v ρ₀ Y).Y X = w831599 X y₂ := w870069 (w822288 v ρ₀ Y) X A₂ h₂
  set z := (v493246 Q' v ρ₀ Y).Y X with hz
  have hb : w497544 I y₂ = z := by
    rw [hz₂]; exact w149863 hd hX hI₁ (w079248 v ρ₀ Y (v908891 X A₂) h₂)
  have hL : w964890 I y₁ := v050344.w658189 (w079248 v ρ₀ Y (v908891 X A₁) h₁) hI
  have hK₁ := w304560 (w070183 (X := w.A.M.F) I).1 (w070183 (X := w.A.M.F) I).2 y₂
  have hK := w304560 (w140289 (X := w.A.M.F) X).1 (w140289 (X := w.A.M.F) X).2 y₁
  have e1 : w530770 y₂ y₁ ≤ w530770 z y₁ := by
    have : w530770 y₂ y₁ ≤ w530770 (w497544 I y₂) y₁ := hK₁.2.2.1 y₁ hL
    rwa [hb] at this
  have e2 : w530770 y₁ z = w225675 z ^ 2 := by
    have : w530770 y₁ (w831599 X y₁) = w225675 (w831599 X y₁) ^ 2 := hK.2.1
    rwa [← hz₁] at this
  have hn : w225675 y₁ = w225675 y₂ := w414997 (w822288 v ρ₀ Y) (v908891 X A₁) (v908891 X A₂) h₁ h₂
  have hs : ∀ a b : w.A.M.F, w530770 a b = w530770 b a := by
    intro a b; unfold w530770; rw [dist_comm]; ring
  have d1 : dist y₁ z ^ 2 = w225675 y₁ ^ 2 + w225675 z ^ 2 - 2 * w530770 y₁ z := by unfold w530770; ring
  have d2 : dist y₁ y₂ ^ 2 = w225675 y₁ ^ 2 + w225675 y₂ ^ 2 - 2 * w530770 y₁ y₂ := by unfold w530770; ring
  rw [d1, d2, e2, ← hn]
  have := hs y₁ y₂
  have := hs z y₁
  nlinarith [e1, e2]

end w920300.v173046.w689896
