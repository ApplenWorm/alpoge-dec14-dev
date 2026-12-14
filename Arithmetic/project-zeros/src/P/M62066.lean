module

public import P.M08298
public import P.M04517
public import P.M50030

@[expose] public section

open scoped NNReal

noncomputable section

namespace w920300.w648824.w523470

open w357961 w357961.w080701 w903466

variable {K : Type} [Field K] {W : w058570 K} [W.IsDense] {Γ Δ : Type} {Z : w131897 → Γ} {Z' : w131897 → Δ}

theorem w993020 (h : Indep Z Z') {x u : W.M.F} (hN : w521195 x) (hx : v050344 Z x) (hu : v050344 Z' u) :
    w530770 x u = 0 := by
  have := w352282.w437832 h hN hx ((w140289 Z').1.zero) hu
  rwa [w360789, w468558] at this

theorem w901145 (h : Indep Z Z') {x y z : W.M.F} (hN : w521195 x) (hx : v050344 Z x) (hy : v050344 Z' y)
    (hz : v050344 Z' z) : (x ⊞₂ y) ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  have hxz := w993020 h hN hx hz
  have hxy := w993020 h hN hx hy
  have w519003 := w993020 h hN hx ((w140289 Z').1.box _ hz _ hy)
  have hzxy : w530770 z (x ⊞₂ y) = w530770 z y := by
    rw [w044525, w352282.w437832 h hN hx hy hz, w044525]
  rw [w661912 (x ⊞₂ y) z, Top.w865419 (by rw [hzxy, w044525 z x, hxz, zero_add])
    (by rw [w519003, hxz, hxy, add_zero]), w661912 z y]

end w920300.w648824.w523470
