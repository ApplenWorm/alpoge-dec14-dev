module

public import P.M35781
public import P.M65867

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w856741
open w903466 v767560 v287062
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : w322504.{0} K} {a : w696799 (w921064 p) M} {X Y Z : v287062 a}

theorem w080019 : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
theorem zero_ne_one' : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ (1 : ZMod p) := OnePoint.coe_injective.ne zero_ne_one
theorem w918328 : OnePoint.infty ≠ ((1 : ZMod p) : OnePoint (ZMod p)) := OnePoint.infty_ne_coe _
theorem w066559 : w924615 ((0 : ZMod p) : OnePoint (ZMod p)) = e p 0 := by
  change e p 0 + (0 : ZMod p) • e p 1 = _
  rw [_root_.zero_smul, add_zero]
theorem w609196 : w924615 ((1 : ZMod p) : OnePoint (ZMod p)) = e p 0 + e p 1 := by
  change e p 0 + (1 : ZMod p) • e p 1 = _
  rw [_root_.one_smul]
theorem w232867 : w953457 ((1 : ZMod p) : OnePoint (ZMod p)) = w864331 p 0 - w864331 p 1 := by
  change (1 : ZMod p) • w864331 p 0 - w864331 p 1 = _
  rw [_root_.one_smul]
theorem w063900 (X : v287062 a) : X.H (w953457 ((0 : ZMod p) : OnePoint (ZMod p))) = X.h 1 := by
  change X.H ((0 : ZMod p) • w864331 p 0 - w864331 p 1) = _
  rw [_root_.zero_smul, zero_sub, ← neg_one_smul (ZMod p), X.w524043 _ _ (neg_ne_zero.2 one_ne_zero)]

theorem w029645 {s t u s' t' u' : OnePoint (ZMod p)} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u)
    (h₁' : s' ≠ t') (h₂' : s' ≠ u') (h₃' : t' ≠ u') : ∃ g : w921064 p, ∀ X : v287062 a,
      a.w392085 g (X.w803705 s) = X.w803705 s' ∧ a.w392085 g (X.w803705 t) = X.w803705 t' ∧ a.w392085 g (X.w803705 u) = X.w803705 u' := by
  obtain ⟨g, -, π, hs, ht, hu, -, -, h⟩ := w921064.w042195 h₁ h₂ h₃ h₁' h₂' h₃'
  have move : ∀ (X : v287062 a) c, a.w392085 g (X.w803705 c) = X.w803705 (π c) := fun X c => by
    obtain ⟨⟨r, hr, e⟩, r', hr', e'⟩ := h c
    rw [w890334, e, e', X.w306921 r _ hr, X.w524043 r' _ hr', w803705]
  exact ⟨g, fun X => by simp only [move, hs, ht, hu, and_self]⟩
theorem w939713 (g : w921064 p) (x y : M.F) : a.w392085 g (x ⊞₂ y) = a.w392085 g x ⊞₂ a.w392085 g y := w127528 _ _ x y
theorem w175292 (g : w921064 p) (x y : M.F) : w530770 (a.w392085 g x) (a.w392085 g y) = w530770 x y := w314965 _ _ x y

theorem w973705 (h : v874542 X Y) {s t} (hst : s ≠ t) : w530770 (X.w803705 s) (Y.w803705 t) = -w087324 X Y / 2 := by
  classical
  rw [h.w320822, ite_eq_right hst]
theorem w623530 (h : v874542 X Y) {s t} (hst : s ≠ t) : w478944 (Y.w803705 s) (Y.w803705 t) (X.w803705 s) :=
  (Y.w447189 hst).w083920.1 (h.w781298 hst).1
theorem w901073 (h : v874542 X Y) {s t} (hst : s ≠ t) : w478944 (Y.w803705 s) (Y.w803705 t) (X.w803705 t) :=
  (Y.w447189 hst).w083920.1 (h.w781298 hst).2
theorem w248883 (h : v874542 Z X) {s t} (hst : s ≠ t) : Z.w803705 s ⊞₂ X.w803705 t ⊞₂ X.w803705 s = Z.w803705 s :=
  w478944.v193183 (X.w447189 hst.symm) (w623530 h hst).symm
theorem w915463 (h : v874542 Z X) {s t} (hst : s ≠ t) :
    w530770 (Z.w803705 s ⊞₂ X.w803705 t) (X.w803705 s) = (w087324 Z X - w087324 X X) / 2 := by
  rw [w044525, w478944.w828581 (X.w447189 hst.symm) (w623530 h hst).symm (w623530 X.w863753 hst).symm,
    w973705 X.w863753 hst, w044525, h.w236224]
  ring

def w118442 (Z X : v287062 a) : Prop := ∀ s t u, s ≠ t → s ≠ u → Z.w803705 s ⊞₂ X.w803705 t = Z.w803705 s ⊞₂ X.w803705 u

theorem w696005 (h : v874542 Z X) {s t u} (hst : s ≠ t) (w905690 : s ≠ u)
    (hN : -w530770 (X.w803705 u) (Z.w803705 s ⊞₂ X.w803705 t) ≤ (w087324 Z X - w087324 X X) / 2) :
    Z.w803705 s ⊞₂ X.w803705 t = Z.w803705 s ⊞₂ X.w803705 u := by
  have w224517 := X.w447189 w905690
  refine w224517.v193183 ((w224517.w584887 _).2 (le_antisymm (w224517.w572674 _) ?_))
    (w224517.w867545 (h.w781298 w905690).1 w224517.w190929) ?_
  · rw [w915463 h hst, w044525]
    linarith
  · rw [w248883 h hst, w248883 h w905690]

theorem w118442.v757872 (h : w118442 Z X) : w118442 Z.v757872 X.v757872 := by
  obtain ⟨γ, hγ⟩ := w687337 (K := K) (p := p)
  intro s t u hst w905690
  simp only [hγ]
  exact h _ _ _ ((MulAction.injective γ).ne hst) ((MulAction.injective γ).ne w905690)

end w357961.w080701.w856741
