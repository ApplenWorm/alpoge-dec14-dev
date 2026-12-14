module

public import P.M37888
public import P.M10674
public import P.M19347

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w964170
open w357961 w903466 v767560 w080701 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : v166225 L} {c : v916385 h.toExt} {p : v921748 L}

theorem w917336 (S : w379801 h c p) (x y : h.W.M.F) : w530770 x y ≤ w530770 (S.v040221 x) (S.v040221 y) := by
  have hd := w920300.w379801.w704844.w167573 S x y
  have h0 : 0 ≤ dist (S.v040221 x) (S.v040221 y) := dist_nonneg
  have hsq : dist (S.v040221 x) (S.v040221 y) ^ 2 ≤ dist x y ^ 2 := pow_le_pow_left₀ h0 hd 2
  simp only [w530770, w920300.w379801.w704844.w659298 S x, w920300.w379801.w704844.w659298 S y]
  linarith

theorem w049843 (S : w379801 h c p) (u v : h.W.M.F) :
    w225675 u ^ 2 + w530770 u v ≤ w530770 (S.v040221 (u ⊞₂ v)) (S.v040221 u) := by
  have h1 := w917336 S (u ⊞₂ v) u
  rw [w357961.w903466.w044525 (u ⊞₂ v) u, w357961.w903466.w539883.w319931] at h1
  exact h1

end w920300.w541013.w964170

end
