module
public import P.M54810

@[expose] public section

namespace w862880

private lemma w357599 {p : ℕ} (M N : Matrix (Fin 2) (Fin 2) ℤ) :
    (M * N).map (Int.cast : ℤ → ZMod p) = M.map Int.cast * N.map Int.cast :=
  Matrix.map_mul (f := Int.castRingHom (ZMod p))

private lemma w048705 {p : ℕ} :
    (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ZMod p) = !![0, -1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma w567906 {p : ℕ} :
    (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) (ZMod p)) *
      (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ).map Int.cast = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma w503798 :
    (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) * !![0, 1; -1, 0] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma w923580 :
    (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ) * !![0, -1; 1, 0] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem w260289 (p : ℕ) (g : Matrix (Fin 2) (Fin 2) (ZMod p)) (T : ℕ) :
    v655071 p (g * !![0, -1; 1, 0]) T = v655071 p g T := by
  classical
  unfold v655071
  refine Finset.card_nbij' (fun M => Matrix.of.symm (Matrix.of M * !![0, 1; -1, 0]))
    (fun M => Matrix.of.symm (Matrix.of M * !![0, -1; 1, 0])) ?_ ?_ ?_ ?_
  · intro M hM
    simp only [Finset.coe_filter, Fintype.mem_piFinset, Finset.mem_Icc, Set.mem_ofPred_eq] at hM ⊢
    obtain ⟨hb, w557112, w428092⟩ := hM
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hb i 0, hb i 1, neg_le, le_neg]
    · simp [Matrix.det_mul, w557112]
    · simp only [Equiv.apply_symm_apply, w357599, w428092, mul_assoc, w567906]
      exact mul_one g
  · intro M hM
    simp only [Finset.coe_filter, Fintype.mem_piFinset, Finset.mem_Icc, Set.mem_ofPred_eq] at hM ⊢
    obtain ⟨hb, w557112, w428092⟩ := hM
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hb i 0, hb i 1, neg_le, le_neg]
    · simp [Matrix.det_mul, w557112]
    · simp only [Equiv.apply_symm_apply, w357599, w428092, w048705]
  · intro M _
    simp only [Equiv.apply_symm_apply, Matrix.mul_assoc, w923580, Matrix.mul_one,
      Equiv.symm_apply_apply]
  · intro M _
    simp only [Equiv.apply_symm_apply, Matrix.mul_assoc, w503798, Matrix.mul_one,
      Equiv.symm_apply_apply]

end w862880
