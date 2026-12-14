module

public import P.M99512
import P.M11474
import P.M98951

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560 w856741

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : w322504.{0} K} {a : w696799 (w921064 p) M} {b : w696799 (w921064 p) N}
namespace v287062
def w219913 (A B Y : v287062 a) : ℝ :=
  -w530770 (Y.w803705 (1 : ZMod p)) (A.w803705 (0 : ZMod p) ⊞₂ B.w803705 OnePoint.infty)
variable {X Y Z L A B : v287062 a}
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
theorem v874542.w190131 (h : v874542 X Y) : 0 ≤ w087324 X Y := by
  have := (Y.w447189 w080019).w572674 (X.w803705 (1 : ZMod p))
  rw [w973705 h zero_ne_one'.symm, w973705 h w918328.symm] at this
  linarith
theorem Le.w064953 (h : Le X Y) (hX : v874542 X Z) (hY : v874542 Y Z) : w087324 X Z ≤ w087324 Y Z := by
  obtain ⟨W, hW⟩ := h
  have w067157 := hW.w748853 hX hY
  rw [hW.w087324 hX w067157]
  exact le_add_of_nonneg_right w067157.w190131
theorem w829998 (A B Y : v287062 a) {s t u} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u) :
    w219913 A B Y = -w530770 (Y.w803705 u) (A.w803705 s ⊞₂ B.w803705 t) := by
  obtain ⟨g, hg⟩ := w029645 (a := a) w080019 zero_ne_one' w918328 h₁ h₂ h₃
  rw [w219913, ← w175292 (a := a) g, w939713, (hg A).1, (hg B).2.1, (hg Y).2.2]
theorem w340639 (A B Y : v287062 a) : w219913 A B Y = w219913 B A Y := by
  rw [w829998 B A Y w080019.symm w918328 zero_ne_one', w661912, w219913]
theorem w342969 {A' B' C : v287062 a} (hA : w499469 A C A') (hB : w499469 B C B') (hAB : v874542 A B) (Y) :
    w219913 A' B' Y = w219913 A B Y := by
  rw [w219913, hA.w803705, hB.w803705, w478944.w865593 (C.w447189 w080019) (w623530 hA.1 w080019)
    (w901073 hB.1 w080019), w219913]
theorem w520721 (s t : ℝ≥0) (A B Y : v287062 a) : w219913 (s • A) (s • B) (t • Y) = s * t * w219913 A B Y := by
  rw [w219913, w219913, w789660, w789660, w789660, ← w658576, w335579]
  ring
theorem w818368 (h : w499469 B Z A) (w512847 : v874542 Z Y) : w219913 A B Y = w087324 Z Y / 2 := by
  rw [w219913, h.symm.w803705, w478944.v193183 (B.w447189 w080019) (w623530 h.1.symm w080019), w044525,
    w973705 w512847 zero_ne_one']
  ring
theorem w378000 {A₁ A₂ B₁ B₂} (hA : w499469 A₁ A₂ A) (hB : w499469 B₁ B₂ B) (h₁₁ : v874542 A₁ B₁)
    (h₁₂ : v874542 A₁ B₂) (h₂₁ : v874542 A₂ B₁) (h₂₂ : v874542 A₂ B₂) (Y) :
    w219913 A B Y ≤ w219913 A₁ B₁ Y + w219913 A₂ B₂ Y := by
  have ne := w080019 (p := p)
  rw [w219913, w219913, w219913, hA.w803705, hB.w803705, w478944.w593003 (A₂.w447189 ne) (B₂.w447189 ne.symm) (w623530 hA.1 ne)
    (w901073 h₂₁.symm ne) (w901073 h₁₂ ne.symm) (w623530 hB.1 ne.symm) (w901073 h₂₂ ne.symm)]
  linarith [w828581 (Y.w803705 (1 : ZMod p)) (A₁.w803705 (0 : ZMod p) ⊞₂ B₁.w803705 OnePoint.infty)
    (A₂.w803705 (0 : ZMod p) ⊞₂ B₂.w803705 OnePoint.infty)]
theorem w914247 {Y₁ Y₂} (h : w499469 Y₁ Y₂ Y) (A B) : w219913 A B Y ≤ w219913 A B Y₁ + w219913 A B Y₂ := by
  rw [w219913, w219913, w219913, h.w803705, w044525, w044525 (Y₁.w803705 _), w044525 (Y₂.w803705 _)]
  linarith [w828581 (A.w803705 (0 : ZMod p) ⊞₂ B.w803705 OnePoint.infty) (Y₁.w803705 (1 : ZMod p)) (Y₂.w803705 (1 : ZMod p))]
theorem w618679 (h : v874542 X Z) (hN : w219913 Z X X ≤ (w087324 Z X - w087324 X X) / 2) : Le X Z := by
  refine w118442.le (fun s t u hst w905690 => ?_) h.symm
  rcases eq_or_ne t u with rfl | htu
  · rfl
  · exact w696005 h.symm hst w905690 (w829998 Z X X hst w905690 htu ▸ hN)
variable [IsAlgClosed K] (hM : M.v296260 = 1)
include hM
theorem w970258.le {P : v287062 a} (h : w970258 X P) : Le X P ∧ Le P ((p : ℝ≥0) • X) := by
  refine ⟨w618679 h.compat (w524341 hM h w080019 _), ?_⟩
  have hp : (p : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have e : (p : ℝ≥0) • (p : ℝ≥0)⁻¹ • P = P := by rw [v287062.v464683, mul_inv_cancel₀ hp, v287062.v660773]
  have hc : v874542 ((p : ℝ≥0)⁻¹ • P) X := by simpa only [v287062.v660773] using h.compat.symm.smul (p : ℝ≥0)⁻¹ 1
  simpa only [e] using (w618679 hc (w926048 hM (e.symm ▸ h) hc w080019 _)).smul p
end v287062

end w357961.w080701
