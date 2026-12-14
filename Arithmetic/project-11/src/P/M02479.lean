import P.M10391
import P.M79108

section

noncomputable section
namespace w403962.w926509
open w439130 w439130.v447140 MvPolynomial

theorem w634796 {d k Q : ℕ} {J : ℝ} {F : MvPolynomial (Fin 2) ℤ} (hF :
    F.IsHomogeneous d)
    (hdk : d ≤ k) (hk : 1 ≤ k) (hL : 1 ≤ w859874 F) (hQ : (Q : ℝ) * Real.log (w859874 F) ≤ J) (j : Unit) :
    v665907 k Q J (w192940 F j) := by
  refine ⟨?_, fun a => ?_⟩
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · rw [totalDegree_X]
      exact hk
    · exact (totalDegree_rename_le _ _).trans (hF.totalDegree_le.trans hdk)
  · have h1 := w965034.Liouville.w406082 hL
      (w965034.Liouville.w131919 F hL a j)
    have h2 : (Q : ℝ) * v023688 ((w192940 F j).coeff a) ≤ Q * Real.log (w859874 F) :=
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    linarith

theorem w828195 (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ) (j : Unit) : eval (w041377 F x y) (w192940 F j)
    = 0 := by
  simp only [w192940, map_sub, eval_X, eval_rename]
  have w100591 : (w041377 F x y ∘ Fin.castSucc : Fin 2 → ℤ) = ![x, y] := by
    funext i
    fin_cases i <;> rfl
  rw [w100591]
  exact sub_self _

theorem w369099 {k Q : ℕ} {J : ℝ} (hk : 1 ≤ k) (w513829 : 0 ≤ J) (j : ℕ) (f : Fin 2) :
    v665907 k Q J (w793855 j f) := by
  have key : ∀ P : MvPolynomial (Fin 3) ℤ, P.totalDegree ≤ 1 → (∀ a, |P.coeff a| ≤ 1) → v665907 k Q J P
      :=
    fun P hP hc => ⟨hP.trans hk, fun a => by
      rw [w965034.Liouville.w805544 (hc a), mul_zero]
      exact w513829⟩
  have hX : ∀ i : Fin 3, v665907 k Q J (X i) := fun i =>
    key _ (totalDegree_X i).le fun a => by
      rw [coeff_X']
      split_ifs <;> simp
  have h1 : v665907 k Q J (1 : MvPolynomial (Fin 3) ℤ) :=
    key _ (by rw [totalDegree_one]; omega) fun a => by
      rw [coeff_one]
      split_ifs <;> simp
  rcases j with _ | j <;> fin_cases f
  · exact hX 1
  · exact h1
  · exact hX 0
  · exact hX 1

theorem w330974 (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ) (f : Fin 2) :
    eval (w041377 F x y) (w793855 0 f) = ![y, 1] f := by
  fin_cases f <;> simp [w793855, w041377]

theorem w325914 (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ) (j : ℕ) (f : Fin 2) :
    eval (w041377 F x y) (w793855 (j + 1) f) = ![x, y] f := by
  fin_cases f <;> simp [w793855, w041377]

end w403962.w926509
