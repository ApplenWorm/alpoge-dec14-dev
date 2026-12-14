module

public import P.M79179
public import P.M27058
public import P.M70436
import P.M50030
import P.M30734
import P.M31879
import P.M99325
import P.M68071
import P.M26203

@[expose] public section

open scoped NNReal
noncomputable section
namespace w920300.v795985
open w357961 w357961.w080701 w903466 v767560

variable {K : Type} [Field K] {W : w058570 K} [W.IsDense] {Γ : Type}

private theorem w187807 {B : w036615} {X : w131897 → Γ} (hB : B.Is X) : w851296 W X ⊞₂ B.v480196 W = 0 := by
  rw [← w036615.Is.top (W := W) hB, w661912]
  exact w352282.v431133 B

theorem w804533 {B : w036615} {X : w131897 → Γ} (hB : B.Is X) {y : W.M.F} (hy : v050344 X y) :
    w478944 (w851296 W X) (B.v480196 W) y := by
  have h := w352282.w044284 (W := W) (w352282.w576648 hB hy)
  rwa [w036615.Is.top (W := W) hB] at h

theorem w133913 {B : w036615} {X : w131897 → Γ} (hB : B.Is X) {y : W.M.F} (hy : B.w932892 W y) :
    w478944 (w851296 W X) (B.v480196 W) y := by
  have h := (w560912.w880964.w083920 (w036615.w224517 (W := W) B)).1 (w036615.w043260 hy)
  rwa [w036615.Is.top (W := W) hB] at h

theorem w506898 {B : w036615} {X : w131897 → Γ} (hB : B.Is X) (hX : Loc X) {α β : W.M.F}
    (hα : w478944 (w851296 W X) (B.v480196 W) α) (hβ : w478944 (w851296 W X) (B.v480196 W) β) :
    w478944 (w851296 W X) (B.v480196 W) (α ⊞₂ β) := by
  exact w478944.box (w187807 hB) hα hβ

theorem w878805 {B : w036615} {X : w131897 → Γ} (hB : B.Is X) (hX : Loc X) {α β : W.M.F}
    (hα : w478944 (w851296 W X) (B.v480196 W) α) (hβ : w478944 (w851296 W X) (B.v480196 W) β) (t : ℝ≥0) :
    w530770 α (β ⊞₂ t • w851296 W X) = w530770 α β + t * w530770 α (w851296 W X) := by
  exact w478944.w740600 (w187807 hB) hβ hα t

theorem w422298 {B : w036615} {X : w131897 → Γ} (hB : B.Is X) (hX : Loc X) {α β : W.M.F}
    (hα : w478944 (w851296 W X) (B.v480196 W) α) (hβ : w478944 (w851296 W X) (B.v480196 W) β) (t : ℝ≥0) :
    dist (α ⊞₂ t • w851296 W X) (β ⊞₂ t • w851296 W X) = dist α β := by
  exact w478944.w933315 (w586972 (w187807 hB) t) (hα.v391426 t) (hβ.v391426 t)

end w920300.v795985
