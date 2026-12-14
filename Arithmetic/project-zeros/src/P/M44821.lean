module

public import P.M98069
public import P.M86188

@[expose] public section

noncomputable section

namespace w920300.w196431

open w357961 w357961.w903466 w357961.w080701 w883580.Field w920300.w196431.v556251
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def w094200 (h : Ext L) (r' : ℝ) : Set h.W.M.F :=
  {z | w106374 z ∧ w636320 z ∧ w225675 z ≤ r' ∧ ∃ I : Finset v642603, w518530 I ∧ w964890 I z}

structure v232698 (h : v166225 L) (p : v921748 L) {ι : Type} (ℓ : ι → h.W.M.F × h.W.M.F) (A : ℝ≥0) (ρ o : ℝ) where
  w336998 : ι → h.W.M.F × h.W.M.F
  I₀ : Finset v642603
  w119464 : ∀ i, w964890 I₀ (w336998 i).1 ∧ w964890 I₀ (w336998 i).2
  θ : ℝ
  w890118 : 0 < θ
  w305471 : ∀ i, o + dist (w336998 i).1 (ℓ i).1 ≤ θ ∧ o + dist (w336998 i).2 (ℓ i).2 ≤ θ
  norm_le : ∀ i, w225675 (w336998 i).1 ≤ ρ ∧ w225675 (w336998 i).2 ≤ ρ
  s : v750023 h p
  Y : Finset h.W.M.F
  w682678 : Finset (h.W.M.F × h.W.M.F)
  mem : ∀ i, (w590413 h.toExt).φ (w336998 i).1 ∈ Y ∧ A • (w590413 h.toExt).φ (w336998 i).2 ∈ Y ∧
    ((w590413 h.toExt).φ (w336998 i).1, A • (w590413 h.toExt).φ (w336998 i).2) ∈ w682678 ∧
    ((w590413 h.toExt).φ (w336998 i).1, 0) ∈ w682678
  e : ℝ
  ε : ℝ
  κ : ℝ
  r : ℝ
  r' : ℝ
  t : ℝ≥0
  w439389 : w026761 Y w682678 r
  adm : w600472 Y r' κ (w094200 h.toExt r')
  w050415 : (v640539.w435195 (h.w683382 p)).v240138 (w094200 h.toExt r') Y w682678 e ε s.v749107
  w963999 : 0 ≤ κ
  w174030 : e + 2 * κ ≤ 1
  w162176 : 0 < t
  w318159 : t * (ρ + θ) ≤ r'
  w904357 : 1 ≤ A
  w349825 : A * (ρ + θ) ≤ r'
  one_le : 1 ≤ r'

end w920300.w196431
