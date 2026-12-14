import P.M53953

namespace w439130.v917244

open Matrix

namespace v516805

variable {F : Type} [Field F] {m s : ℕ}

lemma w911019 (b : Fin s) (i : Fin m) : Fin.natAdd m b ≠ Fin.castAdd s i := by
  intro h
  have h' := congrArg Fin.val h
  simp only [Fin.coe_natAdd, Fin.coe_castAdd] at h'
  have := i.isLt
  omega

def v716576 (k : Fin m) (c : Fin s → F) : Fin (m + s) → F :=
  Fin.addCases (fun i => if i = k then 1 else 0) c

lemma w145114 (k : Fin m) (c : Fin s → F) (M : Matrix (Fin (m + s)) (Fin (m + s)) F) :
    ∑ j, v716576 k c j • M j = M (Fin.castAdd s k) + ∑ a, c a • M (Fin.natAdd m a) := by
  rw [Fin.sum_univ_add]
  simp [v716576, ite_smul, Finset.sum_ite_eq']

lemma w472173 (k : Fin m) (c : Fin s → F) : v716576 k c (Fin.castAdd s k) = 1 := by
  simp [v716576]

lemma w014919 (k : Fin m) (c : Fin s → F) (M : Matrix (Fin (m + s)) (Fin (m + s)) F) :
    (M.updateRow (Fin.castAdd s k) (M (Fin.castAdd s k) + ∑ a, c a • M (Fin.natAdd m a))).det = M.det := by
  rw [← w145114, det_updateRow_sum, w472173, one_smul]

lemma w457954 {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n F) (i : n)
    (h : ∀ j, j ≠ i → M i j = 0) : M.det = M i i * (M.updateCol i (Pi.single i 1)).det := by
  set v : n → F := fun r => if r = i then 0 else M r i
  have hM : M.det = (M.updateCol i (Pi.single i (M i i) + v)).det := by
    congr 1
    ext r j
    by_cases hj : j = i
    · subst hj
      by_cases hr : r = j
      · subst hr; simp [v]
      · simp [v, hr, Pi.single_apply]
    · simp [updateCol_ne hj]
  have h0 : (M.updateCol i v).det = 0 := by
    refine det_eq_zero_of_row_eq_zero i fun j => ?_
    by_cases hj : j = i
    · subst hj; simp [v]
    · simp [updateCol_ne hj, h j hj]
  have hs : Pi.single i (M i i) = M i i • (Pi.single i 1 : n → F) := by
    ext r; by_cases hr : r = i <;> simp [Pi.single_apply, hr]
  rw [hM, det_updateCol_add, h0, add_zero, hs, det_updateCol_smul]

end v516805

open v516805 in
theorem w550163 : v516805 := by
  intro F _ m s k d M c hd w908846
  set w292559 := Fin.castAdd s k
  set M' := M.updateRow w292559 (M w292559 + ∑ a, c a • M (Fin.natAdd m a))
  have hcol : ∀ i ≠ k, ∀ r, M' r (Fin.castAdd s i) = if r = Fin.castAdd s i then d i else 0 := by
    intro i hi r
    by_cases hr : r = w292559
    · subst hr
      have w713276 : w292559 ≠ Fin.castAdd s i := fun h => hi (Fin.castAdd_injective _ _ h).symm
      simp only [M', updateRow_self, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hd i hi, w713276,
        if_false]
      simp [w911019]
    · simp [M', updateRow_ne hr, hd i hi]
  have w696653 : ∀ j, j ≠ w292559 → M' w292559 j = 0 := by
    intro j hj
    refine Fin.addCases (fun i hi => ?_) (fun b _ => ?_) j hj
    · have hik : i ≠ k := fun h => hi (by rw [h])
      rw [hcol i hik, if_neg hi.symm]
    · simpa [M', Finset.sum_apply] using w908846 b
  have w058584 : M' w292559 w292559 = M w292559 w292559 + ∑ a, c a * M (Fin.natAdd m a) w292559 := by
    simp [M', Finset.sum_apply]
  rw [← w014919 k c M, w457954 M' w292559 w696653, w058584]
  set M'' := M'.updateCol w292559 (Pi.single w292559 1)
  rw [← det_submatrix_equiv_self finSumFinEquiv M'', ← fromBlocks_toBlocks (M''.submatrix _ _)]
  have h21 : (M''.submatrix finSumFinEquiv finSumFinEquiv).toBlocks₂₁ = 0 := by
    ext b i
    by_cases hi : i = k
    · subst hi; simp [M'', toBlocks₂₁, w292559, Pi.single_apply, w911019]
    · have w713276 : Fin.castAdd s i ≠ w292559 := fun h => hi (Fin.castAdd_injective _ _ h)
      simp [M'', toBlocks₂₁, updateCol_ne w713276, hcol i hi, w911019]
  have w206190 : (M''.submatrix finSumFinEquiv finSumFinEquiv).toBlocks₁₁ =
      diagonal fun i => if i = k then 1 else d i := by
    ext r i
    by_cases hi : i = k
    · subst hi; by_cases hr : r = i <;> simp [M'', toBlocks₁₁, w292559, Pi.single_apply, hr, diagonal_apply]
    · have w713276 : Fin.castAdd s i ≠ w292559 := fun h => hi (Fin.castAdd_injective _ _ h)
      by_cases hr : r = i
      · subst hr; simp [M'', toBlocks₁₁, updateCol_ne w713276, hcol r hi, diagonal_apply, hi]
      · simp [M'', toBlocks₁₁, updateCol_ne w713276, hcol i hi, diagonal_apply, hr]
  have w209487 : (M''.submatrix finSumFinEquiv finSumFinEquiv).toBlocks₂₂ = M.submatrix (Fin.natAdd m) (Fin.natAdd m) := by
    ext a b
    have hb : Fin.natAdd m b ≠ w292559 := w911019 _ _
    have ha : Fin.natAdd m a ≠ w292559 := w911019 _ _
    simp [M'', M', toBlocks₂₂, updateCol_ne hb, updateRow_ne ha]
  rw [h21, det_fromBlocks_zero₂₁, w206190, w209487, det_diagonal,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), if_pos rfl, one_mul,
    Finset.prod_congr rfl fun i hi => if_neg (Finset.ne_of_mem_erase hi)]
  ring

end w439130.v917244
