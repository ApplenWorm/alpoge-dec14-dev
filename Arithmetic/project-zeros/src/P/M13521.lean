module

public import P.M08298
import P.M26407
import P.M62551
import P.M88747
import P.M28661
import P.M68071
import P.M31879
import P.M50030
import P.M30734
import P.M94947
import P.M19375
import P.M10674
import P.M65838

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300

open w883580 w357961 w357961.w080701 w903466

variable {w : w883580.w178017}

namespace v477383

variable {Γ Θ w223361 : Type} [Fintype Γ] [Fintype Θ] [Fintype w223361]

private theorem w094420 (Z : w131897 → Γ) (c : ℝ≥0) (z : w.A.M.F) : w831599 Z (c • z) = c • w831599 Z z := by
  have hp := w304560 (w140289 Z).1 (w140289 Z).2 z
  have hp1 : v050344 Z (w831599 Z z) := hp.1
  have hp2 : w530770 z (w831599 Z z) = w225675 (w831599 Z z) ^ 2 := hp.2.1
  have hp3 : ∀ u, v050344 Z u → w530770 z u ≤ w530770 (w831599 Z z) u := fun u hu => hp.2.2.1 u hu
  refine w894829.w340780 (w140289 Z).1 (w140289 Z).2 ((w140289 Z).1.smul c _ hp1)
    (fun v w573381 => ?_) ?_
  · rw [w903466.w126598, w903466.w126598]
    exact mul_le_mul_of_nonneg_left (hp3 v w573381) (NNReal.coe_nonneg c)
  · rw [w903466.w889675, w903466.w335579, hp2]
    exact le_of_eq (by ring)

private theorem w339030 {X : w131897 → Γ} (hX : w369767 X) {u : w.A.M.F} (hu : v050344 X u) (θ c : ℝ≥0) :
    v036057 w.A.tow058570 (c * θ) (c • u) = c • v036057 w.A.tow058570 θ u := by
  obtain ⟨B, hB⟩ := w368836.w763413 hX
  have hcu : v050344 X (c • u) := (w140289 X).1.smul c _ hu
  rw [w705388 hB hcu (c * θ), w705388 hB hu θ, mul_smul, ← w903466.w658576, w094420]

private theorem w503720 (θ : ℝ≥0) {X : w131897 → Γ} (hX : w369767 X) {v : w.A.M.F} (w573381 : v050344 X v) :
    v036057 w.A.tow058570 θ (v ⊞₂ θ • w851296 w.A.tow058570 X) = v := by
  obtain ⟨B, hB⟩ := w368836.w763413 hX
  have w369937 : v050344 X (θ • w851296 w.A.tow058570 X) := (w140289 X).1.smul θ _ (w866599 hX.1)
  have hu : v050344 X (v ⊞₂ θ • w851296 w.A.tow058570 X) := (w140289 X).1.box _ w573381 _ w369937
  rw [w705388 hB hu θ, ← w036615.Is.top (W := w.A.tow058570) hB]
  have w825371 : B.top w.A.tow058570 ⊞₂ B.v480196 w.A.tow058570 = 0 := w036615.w224517 B
  have hp : w478944 (B.top w.A.tow058570) (B.v480196 w.A.tow058570) v :=
    w352282.w044284 (w352282.w576648 hB w573381)
  have h1 := (w478944.w920465 w825371 hp 0 θ).2
  rw [zero_add, w903466.v720974, w903466.w360789] at h1
  rw [h1]
  exact w894829.w340780 (w140289 X).1 (w140289 X).2 w573381 (fun v _ => le_rfl) (w206583 _).ge

private theorem w252518 {φ : Γ → Θ} {ψ : Γ → w223361} (hinj : Function.Injective fun a => (φ a, ψ a))
    (X : w131897 → Γ) (hI : Indep (fun o => φ (X o)) (fun o => ψ (X o))) :
    w851296 w.A.tow058570 (fun o => φ (X o)) ⊞₂ w851296 w.A.tow058570 (fun o => ψ (X o)) =
      w851296 w.A.tow058570 X := by
  rw [← (w878789 (W := w.A.tow058570) hI).1]
  exact w715882
    (fun ω ω' e => by
      show (φ (X ω), ψ (X ω)) = (φ (X ω'), ψ (X ω'))
      rw [e])
    (fun ω ω' e => hinj e)

theorem w725601 (ρ : ℝ≥0) {φ : Γ → Θ} {ψ : Γ → w223361} (hinj : Function.Injective fun a => (φ a, ψ a))
    (y : w889322 w Γ) (X : w131897 → Γ) (hX : w369767 X) (hI : Indep (fun o => φ (X o)) (fun o => ψ (X o)))
    {x x' : w.A.M.F} (hx : v050344 (fun o => φ (X o)) x) (hx' : v050344 (fun o => ψ (X o)) x') (hm : x.v463997 = 0)
    (hm' : x'.v463997 = 0) (hy : y.Y X = x ⊞₂ x') : (v815277 ρ φ ψ y).Y X = y.Y X := by
  have w512847 := hI.1
  have hZ' := hI.2.1
  have hF : v050344 (fun o => φ (X o)) (ρ • w851296 w.A.tow058570 fun o => φ (X o)) :=
    (w140289 _).1.smul ρ _ (w866599 w512847)
  have hF' : v050344 (fun o => ψ (X o)) (ρ • w851296 w.A.tow058570 fun o => ψ (X o)) :=
    (w140289 _).1.smul ρ _ (w866599 hZ')
  have w118301 : w521195 (ρ • w851296 w.A.tow058570 fun o => φ (X o)) :=
    (w755866 w.A.prod (w521421 _ w512847)).smul ρ
  have hnx : w521195 x := w755866 w.A.prod hm
  have w112222 : w521195 (x ⊞₂ ρ • w851296 w.A.tow058570 fun o => φ (X o)) :=
    w755866 w.A.prod (by rw [w560912.w115079, hm, w118301.v463997, add_zero])
  have w143865 : w521195 (0 : w.A.M.F) := w755866 w.A.prod w133885
  have w552249 : w521195 ((x ⊞₂ ρ • w851296 w.A.tow058570 fun o => φ (X o)) ⊞₂ 0) := by
    rw [w903466.w360789]; exact w112222
  have e1 := (w986775 hI hnx w118301 w112222 hx hF hx' (w140289 _).1.zero).2.2
  simp only [w903466.w360789] at e1
  have e2 := (w986775 hI w112222 w143865 w552249 ((w140289 _).1.box _ hx _ hF) (w140289 _).1.zero hx'
    hF').2.2
  simp only [w903466.w305512, w903466.w360789] at e2
  have w694113 := (w986775 hI hnx w118301 w112222 hx hF hx' hF').2.2
  have w573381 : v050344 X (x ⊞₂ x') := by rw [← hy]; exact y.fix X hX
  show v036057 w.A.tow058570 ρ ((y.Y X ⊞₂ ρ • w851296 w.A.tow058570 fun o => φ (X o)) ⊞₂
    ρ • w851296 w.A.tow058570 fun o => ψ (X o)) = y.Y X
  rw [hy, e1, e2, ← w694113, ← w903466.w658576, w252518 hinj X hI]
  exact w503720 ρ hX w573381

theorem w864687 (ρ : ℝ≥0) (φ : Γ → Θ) (ψ : Γ → w223361) (hinj : Function.Injective fun a => (φ a, ψ a))
    (X : w131897 → Γ) (hX : w369767 X) (hI : Indep (fun o => φ (X o)) (fun o => ψ (X o))) :
    (v815277 ρ φ ψ (v665726 : w889322 w Γ)).Y X = 0 := by
  show v036057 w.A.tow058570 ρ (((0 : w.A.M.F) ⊞₂ ρ • w851296 w.A.tow058570 fun o => φ (X o)) ⊞₂
    ρ • w851296 w.A.tow058570 fun o => ψ (X o)) = 0
  rw [w903466.w305512, ← w903466.w658576, w252518 hinj X hI]
  have h := w503720 ρ hX ((w140289 X).1.zero : v050344 X (0 : w.A.M.F))
  rwa [w903466.w305512] at h

theorem w083398 (ρ : ℝ≥0) (φ : Γ → Θ) (ψ : Γ → w223361) (hinj : Function.Injective fun a => (φ a, ψ a))
    (y : w889322 w Γ) (X : w131897 → Γ) (hX : w369767 X) (hI : Indep (fun o => φ (X o)) (fun o => ψ (X o))) :
    w225675 ((v815277 ρ φ ψ y).Y X) ≤ w225675 (y.Y X) := by
  set a := ρ • w851296 w.A.tow058570 fun o => φ (X o)
  set b := ρ • w851296 w.A.tow058570 fun o => ψ (X o)
  have hu : v050344 X ((y.Y X ⊞₂ a) ⊞₂ b) := (w062687 ρ ψ (w062687 ρ φ y)).fix X hX
  have hu0 : v050344 X (((0 : w.A.M.F) ⊞₂ a) ⊞₂ b) := (w062687 ρ ψ (w062687 ρ φ (v665726 : w889322 w Γ))).fix X hX
  have h0 : v036057 w.A.tow058570 ρ (((0 : w.A.M.F) ⊞₂ a) ⊞₂ b) = 0 := w864687 ρ φ ψ hinj X hX hI
  have hl := w538842 (W := w.A.tow058570) (hu.w982659 hX.1) (hu0.w982659 hX.1) ρ
  rw [h0] at hl
  have w110546 := w903466.w933315 (y.Y X ⊞₂ a) b ((0 : w.A.M.F) ⊞₂ a) b
  have w469865 := w903466.w933315 (y.Y X) a 0 a
  rw [dist_self, add_zero] at w110546 w469865
  exact hl.trans (w110546.trans w469865)

theorem w592160 (ρ c : ℝ≥0) (hc : 0 < c) (φ : Γ → Θ) (ψ : Γ → w223361) (y : w889322 w Γ) (X : w131897 → Γ)
    (hX : w369767 X) : (v815277 (c * ρ) φ ψ (y.smul c)).Y X = c • (v815277 ρ φ ψ y).Y X := by
  show v036057 w.A.tow058570 (c * ρ) ((c • y.Y X ⊞₂ (c * ρ) • w851296 w.A.tow058570 fun o => φ (X o)) ⊞₂
      (c * ρ) • w851296 w.A.tow058570 fun o => ψ (X o)) =
    c • v036057 w.A.tow058570 ρ ((y.Y X ⊞₂ ρ • w851296 w.A.tow058570 fun o => φ (X o)) ⊞₂
      ρ • w851296 w.A.tow058570 fun o => ψ (X o))
  rw [mul_smul, mul_smul, ← w903466.w658576, ← w903466.w658576]
  exact w339030 hX ((w062687 ρ ψ (w062687 ρ φ y)).fix X hX) ρ c

end v477383

end w920300
