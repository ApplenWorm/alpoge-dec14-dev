module

public import P.M30320
public import P.M01722
public import P.M19347
public import P.M81169
public import P.M10674

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v476208.w834809

open w883580 w357961 w357961.w080701 w357961.w080701.w063112 w903466 v767560

variable (A : v746865) {Γ Δ : Type}

theorem w076614 {U : w131897 → Γ} {V : w131897 → Δ} (hUV : Indep U V) (f : A.M.F) :
    dist ((f ⊞₂ w851296 A.tow058570 U) ⊞₂ w851296 A.tow058570 V) (f ⊞₂ w851296 A.tow058570 (v908891 U V)) ^ 2 ≤
      2 * w530770 (f ⊞₂ w851296 A.tow058570 U) (w851296 A.tow058570 V) - 2 * w530770 f (w851296 A.tow058570 V) := by
  have hU : Loc U := hUV.1
  have hV : Loc V := hUV.2.1
  have w854186 : Loc (v908891 U V) := v724198.w863886 hU hV Prod.mk
  obtain ⟨hP, hP0⟩ := w878789 (W := A.tow058570) hUV
  have w773064 : w225675 (w851296 A.tow058570 (v908891 U V)) ^ 2 = H U + H V := by
    rw [hP, w909958, w761826 hU, w761826 hV, hP0]; ring
  have w654338 : w530770 (w851296 A.tow058570 U) (w851296 A.tow058570 (v908891 U V)) = H U := by
    rw [w044525]; exact w040912 w854186 (w918754 _ _)
  have w161318 : w530770 (w851296 A.tow058570 V) (w851296 A.tow058570 (v908891 U V)) = H V := by
    rw [w044525]; exact w040912 w854186 (w240671 _ _)
  have e1 := v758105 ((f ⊞₂ w851296 A.tow058570 U) ⊞₂ w851296 A.tow058570 V)
    (f ⊞₂ w851296 A.tow058570 (v908891 U V))
  have e2 := w909958 (f ⊞₂ w851296 A.tow058570 U) (w851296 A.tow058570 V)
  have w694113 := w909958 f (w851296 A.tow058570 U)
  have w033666 := w909958 f (w851296 A.tow058570 (v908891 U V))
  have w727708 := w761826 (W := A.tow058570) hU
  have w586233 := w761826 (W := A.tow058570) hV
  have w674330 := w828581 (f ⊞₂ w851296 A.tow058570 (v908891 U V)) (f ⊞₂ w851296 A.tow058570 U) (w851296 A.tow058570 V)
  have w399631 := w828581 (f ⊞₂ w851296 A.tow058570 (v908891 U V)) f (w851296 A.tow058570 U)
  have w514551 := w828581 (w851296 A.tow058570 U) f (w851296 A.tow058570 (v908891 U V))
  have w532452 := w828581 (w851296 A.tow058570 V) f (w851296 A.tow058570 (v908891 U V))
  have w760360 := w357961.w903466.w539883.w319931 f (w851296 A.tow058570 (v908891 U V))
  have c1 := w044525 ((f ⊞₂ w851296 A.tow058570 U) ⊞₂ w851296 A.tow058570 V) (f ⊞₂ w851296 A.tow058570 (v908891 U V))
  have c2 := w044525 (f ⊞₂ w851296 A.tow058570 (v908891 U V)) f
  have w915672 := w044525 (f ⊞₂ w851296 A.tow058570 (v908891 U V)) (w851296 A.tow058570 U)
  have w905775 := w044525 (f ⊞₂ w851296 A.tow058570 (v908891 U V)) (w851296 A.tow058570 V)
  have w383179 := w044525 (f ⊞₂ w851296 A.tow058570 U) (w851296 A.tow058570 V)
  have w550517 := w044525 f (w851296 A.tow058570 U)
  have w548892 := w044525 f (w851296 A.tow058570 V)
  have w421463 := w044525 f (w851296 A.tow058570 (v908891 U V))
  nlinarith

end w920300.v476208.w834809
