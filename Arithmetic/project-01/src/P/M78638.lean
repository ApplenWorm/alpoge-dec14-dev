module
public import P.M52789

@[expose] public section

noncomputable section

namespace w439130.w611278.v100749

open MvPolynomial

variable (B : Type*) [CommRing B]

def w078497 : w768258 (Fin 1) B where
  rank j := if j ≤ 1 then 1 else 0
  twist j _ := j
  diff j := Matrix.of fun _ _ => if j = 0 then X 0 else 0
  homogeneous j k l h := by
    by_cases hj : j = 0
    · subst hj
      exact ⟨1, by simp, by simpa using isHomogeneous_X B (0 : Fin 1)⟩
    · exact absurd (by simp [hj]) h
  diff_mul_diff j := Matrix.ext fun k l => by
    simp only [Matrix.mul_apply, Matrix.of_apply]
    simp

theorem w616592 [Nontrivial B] :
    (w078497 B).diff 0 ≠ 0 := by
  intro h
  have := congrFun (congrFun h ⟨0, by simp [w078497]⟩)
    ⟨0, by simp [w078497]⟩
  simp [w078497, X_ne_zero] at this

def w514004 : Finset (Fin 1) → Unit → w529999 (Fin 1) B :=
  fun J _ => if J = {0} then AddMonoidAlgebra.single (fun _ => -1) 1 else 0

theorem w720114 [Nontrivial B] :
    w496534 1 (w514004 B) ∧ w514004 B {0} () ≠ 0 := by
  refine ⟨⟨fun J w513829 => ?_, fun J l a ha i hi => ?_⟩, by simp [w514004]⟩
  · by_contra hc
    exact w513829 (funext fun _ => by simp [w514004, show J ≠ {0} from
      fun h => hc (by simp [h])])
  · have w513829 : J = {0} := by
      by_contra w513829
      simp [w514004, w513829] at ha
    exact absurd (by fin_cases i; simp [w513829]) hi

end w439130.w611278.v100749
