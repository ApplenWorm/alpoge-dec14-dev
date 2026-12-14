import P.M12227

open scoped BigOperators
noncomputable section
namespace w439130.w906888.v602443.w514021
open w357961 NumberField w439130.w906888 w439130.w906888.w682013 w357961.w904492 Polynomial

namespace w511547

variable {K : Type} [Field K]

def w139599 (e : ℕ) : Fin (e + 1) ≃ Unit ⊕ Fin e where
  toFun i := Fin.cases (Sum.inl ()) Sum.inr i
  invFun := Sum.elim (fun _ => 0) Fin.succ
  left_inv i := by cases i using Fin.cases <;> simp
  right_inv x := by rcases x with _ | j <;> simp

theorem w989395 (e : ℕ) : w223589 K (w139599 e).symm * w223589 K (w139599 e) = 1 := by
  ext i j
  simp [Matrix.mul_apply, w223589, Matrix.one_apply, eq_comm]

theorem w863662 (e : ℕ) : w223589 K (w139599 e) * w223589 K (w139599 e).symm = 1 := by
  ext i j
  simp [Matrix.mul_apply, w223589, Matrix.one_apply, eq_comm]

theorem w426700 (e : ℕ) :
    w837720 K (w179921 Unit (Fin e)) * w223589 K (w139599 e) = w781849 ((0 : K), 1) (e + 1) := by
  ext u i
  cases i using Fin.cases <;> simp [Matrix.mul_apply, w179921, w223589, w139599, w781849, w837720]

theorem w036713 (e : ℕ) :
    w223589 K (w139599 e).symm * w837720 K (w788089 Unit (Fin e)) = w271316 (1 : K) 0 e := by
  ext i j
  simp [Matrix.mul_apply, w788089, w223589, w139599, w271316, w837720, Fin.ext_iff, eq_comm]
  split_ifs <;> simp_all

theorem w314182 (a : K) (n : ℕ) (i j : Fin n) :
    w741098 (w453264 a) n i j = ((X + C a) ^ (j : ℕ)).coeff i := by
  simp [w741098, w881701, w453264]

theorem w167430 (a : K) (n : ℕ) :
    w741098 (w453264 a) n * w741098 (w453264 (-a)) n = 1 := by
  rw [← w582074, ← w593872 n]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [w453264]

theorem w820034 (a : K) (n : ℕ) :
    w741098 (w453264 (-a)) n * w741098 (w453264 a) n = 1 := by
  simpa using w167430 (-a) n

theorem w972376 (a : K) (e : ℕ) :
    w741098 (w453264 a) (e + 1) * w271316 (1 : K) 0 e = w271316 1 a e * w741098 (w453264 a) e := by
  ext i j
  have w795580 : ((X + C a) ^ (j : ℕ)).natDegree < e := by
    rw [natDegree_pow, natDegree_X_add_C]
    simp
  have lhs : (w741098 (w453264 a) (e + 1) * w271316 (1 : K) 0 e) i j = ((X + C a) ^ ((j : ℕ) + 1)).coeff i := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j.succ]
    · simp [w314182, w271316]
    · intro k _ hk
      have : (k : ℕ) ≠ j + 1 := fun h => hk (Fin.ext (by simpa using h))
      simp [w271316, this]
    · simp
  rw [lhs, pow_succ', Matrix.mul_apply]
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' ((X + C a) ^ (j : ℕ)) w795580, Finset.mul_sum, finsetSum_coeff]
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [w314182, w132857, w165934, mul_left_comm, coeff_C_mul, mul_comm]
  simp

end w511547

open w511547

theorem w581462 : w511547 := by
  intro A k E s hs e
  have hσ : ∀ n, v341367 (w741098 (w453264 s) n) = w741098 (w453264 (s : A.F)) n := by
    intro n
    rw [v341367, w902598]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [w453264]
  have w640338 : ∀ n, A.B.tow058570.v968609 (E.w915440 n) := fun n => (E.w686196 (fun v => (E.fin v).2) n n).2
  have w815498 : A.B.tow058570.v968609 (w903616 E s (e + 1)) := v747052.v968609.map _ (w640338 _)
  have w696054 : A.B.tow058570.v968609 ((w903616 E s (e + 1)).map (w223589 A.F (w139599 e))) :=
    v747052.v968609.map _ w815498
  have w469651 := A.dg.cut _ w696054
  have w795422 := A.dg.reindex (w139599 e) _ w815498
  have w240723 : 0 ≤ A.B.v918804 (w179921 Unit (Fin e)) ((w903616 E s (e + 1)).map (w223589 A.F (w139599 e))) :=
    tsum_nonneg fun _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have w770440 : ((w903616 E s (e + 1)).map (w223589 A.F (w139599 e))).map (w837720 A.F (w179921 Unit (Fin e))) =
      (E.w915440 (e + 1)).map (w781849 ((s : A.F), 1) (e + 1)) := by
    rw [w903616, hσ, v747052.Sub.v708928, v747052.Sub.v708928, w426700, w911748]
    simp [w453264]
  have hoff : E.w932892 (-(s : A.F), -1) := by
    refine ⟨fun h => by simpa using congrArg Prod.snd h, fun v => ?_⟩
    have h := hs.2 v
    simp only [w904492.v999155.v957874] at h ⊢
    intro h'
    exact h (by linear_combination -h')
  have w947021 : ((w903616 E s (e + 1)).map (w223589 A.F (w139599 e))).v663963 (w837720 A.F (w788089 Unit (Fin e))) =
      w903616 E s e := by
    rw [v747052.Sub.w922803 (w863662 e) (w989395 e), v747052.Sub.v915491,
      w036713, w903616, w903616, hσ, hσ,
      v747052.Sub.w922803 (w167430 _ _) (w820034 _ _),
      v747052.Sub.w922803 (w167430 _ _) (w820034 _ _),
      v747052.Sub.v915491, w972376, ← v747052.Sub.v915491, w904492.v999155.w933833 _ hoff]
  have hcard : ((Fintype.card (Unit ⊕ Fin e) : ℕ) : ℝ) = e + 1 := by simp [add_comm]
  rw [w795422, w770440, w947021, hcard] at w469651
  unfold v166225.v957260
  linarith

end w439130.w906888.v602443.w514021
