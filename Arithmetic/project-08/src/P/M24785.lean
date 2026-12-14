module
public import P.M77255
public import P.M77909
public import P.M06258

@[expose] public section

noncomputable section
namespace w387988.w233111
open MvPolynomial w439130.V.w618655

namespace w890905

theorem w533231 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 g P) (l : List σ) :
    v992012 (2 ^ l.length * g) (l.foldr (fun i Q => pderiv i Q) P) := by
  induction l with
  | nil => simpa using hP
  | cons i l ih =>
    have h := w450958.w954167 ih i
    rw [List.length_cons, pow_succ, mul_comm (2 ^ l.length) 2, mul_assoc]
    exact h

end w890905

open w890905 in
theorem w470933 : w890905 := by
  intro g Z F _ _ _ _ U H z hH hE hX
  obtain ⟨P, hP0, hPb, hPz⟩ := hX
  have hinj : Function.Injective (map (algebraMap ℤ F) : MvPolynomial U ℤ → MvPolynomial U F) :=
    map_injective _ (algebraMap ℤ F).injective_int
  obtain ⟨l, j, hl, w745764⟩ := w439130.V.w618655.v633830.v036057 Z ℤ F U H z P hE
    (fun h0 => hP0 (hinj (by rw [h0, map_zero]))) hPz
  have hg : g ≤ 2 ^ g * g := Nat.le_mul_of_pos_left g (Nat.two_pow_pos g)
  refine ⟨j, j.2, _, fun i => ?_, w745764⟩
  by_cases hi : i = j
  · subst hi
    rw [Function.update_self]
    refine w450958.w903527 (w450958.w586498 ?_ (w533231 hPb l)) _
    exact Nat.mul_le_mul_right g (Nat.pow_le_pow_right two_pos (hl.trans hPb.1))
  · rw [Function.update_of_ne hi]
    exact w450958.w586498 hg (hH i)

end w387988.w233111
