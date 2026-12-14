module
public import P.M35781
public import P.M65867
@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w856741
open w903466 v767560 v287062
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : w322504.{0} K} {a : w696799 (w921064 p) M}
  {X Y Z : v287062 a}

theorem w080019 : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ OnePoint.infty :=
  OnePoint.coe_ne_infty _
theorem zero_ne_one' : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ (1 : ZMod p) :=
  fun h => zero_ne_one (OnePoint.coe_injective h)
theorem w918328 : OnePoint.infty ≠ ((1 : ZMod p) : OnePoint (ZMod p)) :=
  (OnePoint.coe_ne_infty _).symm
theorem w066559 : w924615 ((0 : ZMod p) : OnePoint (ZMod p)) = e p 0 := by simp [w924615]
theorem w609196 : w924615 ((1 : ZMod p) : OnePoint (ZMod p)) = e p 0 + e p 1 := by simp [w924615]
theorem w232867 : w953457 ((1 : ZMod p) : OnePoint (ZMod p)) = w864331 p 0 - w864331 p 1 := by
  simp [w953457]
theorem w063900 (X : v287062 a) :
    X.H (w953457 ((0 : ZMod p) : OnePoint (ZMod p))) = X.h 1 := by
  simpa [w953457] using X.w524043 (-1) (w864331 p 1) (neg_ne_zero.2 one_ne_zero)
theorem w029645 {s t u s' t' u' : OnePoint (ZMod p)} (h₁ : s ≠ t) (h₂ : s ≠ u)
    (h₃ : t ≠ u) (h₁' : s' ≠ t') (h₂' : s' ≠ u') (h₃' : t' ≠ u') : ∃ g : w921064 p, ∀ X : v287062 a,
      a.w392085 g (X.w803705 s) = X.w803705 s' ∧ a.w392085 g (X.w803705 t) = X.w803705 t' ∧
        a.w392085 g (X.w803705 u) = X.w803705 u' := by
  obtain ⟨g, -, π, hs, ht, hu, -, -, hg⟩ := w921064.w042195 h₁ h₂ h₃ h₁' h₂' h₃'
  have mv : ∀ (X : v287062 a) c, a.w392085 g (X.w803705 c) = X.w803705 (π c) := fun X c => by
    obtain ⟨⟨r, hr, w573381⟩, r', hr', hφ⟩ := hg c
    rw [X.w890334, w573381, hφ, X.w306921 r _ hr, X.w524043 r' _ hr', w803705]
  exact ⟨g, fun X => ⟨by rw [mv, hs], by rw [mv, ht], by rw [mv, hu]⟩⟩
theorem w939713 (g : w921064 p) (x y : M.F) : a.w392085 g (x ⊞₂ y) = a.w392085 g x ⊞₂ a.w392085 g y :=
  w127528 _ _ x y
theorem w175292 (g : w921064 p) (x y : M.F) : w530770 (a.w392085 g x) (a.w392085 g y) = w530770 x y := w314965 _ _ x y

theorem w973705 (h : v874542 X Y) {s t} (hst : s ≠ t) : w530770 (X.w803705 s) (Y.w803705 t) = -w087324 X Y / 2 := by
  classical
  simp [h.w320822, hst]
theorem w623530 (h : v874542 X Y) {s t} (hst : s ≠ t) : w478944 (Y.w803705 s) (Y.w803705 t) (X.w803705 s) :=
  (Y.w447189 hst).w083920.1 (h.w781298 hst).1
theorem w901073 (h : v874542 X Y) {s t} (hst : s ≠ t) : w478944 (Y.w803705 s) (Y.w803705 t) (X.w803705 t) :=
  (Y.w447189 hst).w083920.1 (h.w781298 hst).2
theorem w248883 (h : v874542 Z X) {s t} (hst : s ≠ t) :
    Z.w803705 s ⊞₂ X.w803705 t ⊞₂ X.w803705 s = Z.w803705 s :=
  w478944.v193183 (X.w447189 hst.symm) (w901073 h hst.symm)
theorem w915463 (h : v874542 Z X) {s t} (hst : s ≠ t) :
    w530770 (Z.w803705 s ⊞₂ X.w803705 t) (X.w803705 s) = (w087324 Z X - w087324 X X) / 2 := by
  rw [w044525, w478944.w828581 (X.w447189 hst.symm) (w901073 h hst.symm)
    (w216329 (X.w447189 hst)).symm, w044525 (X.w803705 s) (Z.w803705 s), h.w236224,
    w973705 X.w863753 hst]
  ring
def w118442 (Z X : v287062 a) : Prop :=
  ∀ s t u, s ≠ t → s ≠ u → Z.w803705 s ⊞₂ X.w803705 t = Z.w803705 s ⊞₂ X.w803705 u
theorem w696005 (h : v874542 Z X) {s t u} (hst : s ≠ t) (w905690 : s ≠ u)
    (hN : -w530770 (X.w803705 u) (Z.w803705 s ⊞₂ X.w803705 t) ≤ (w087324 Z X - w087324 X X) / 2) :
    Z.w803705 s ⊞₂ X.w803705 t = Z.w803705 s ⊞₂ X.w803705 u := by
  have hp : w478944 (X.w803705 s) (X.w803705 u) (Z.w803705 s ⊞₂ X.w803705 t) := show _ + _ = 0 by
    linarith [w677269 (X.w447189 w905690) (Z.w803705 s ⊞₂ X.w803705 t), w915463 h hst,
      w044525 (X.w803705 u) (Z.w803705 s ⊞₂ X.w803705 t)]
  rw [← w478944.v193183 (X.w447189 w905690) hp, w248883 h hst]
theorem w118442.v757872 (h : w118442 Z X) : w118442 Z.v757872 X.v757872 := fun s t u hst w905690 => by
  obtain ⟨γ, hγ⟩ := w687337 (K := K) (p := p)
  simpa only [hγ] using h _ _ _ ((MulAction.injective γ).ne hst) ((MulAction.injective γ).ne w905690)
end w357961.w080701.w856741
