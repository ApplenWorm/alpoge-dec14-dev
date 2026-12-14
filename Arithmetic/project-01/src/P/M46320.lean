import P.M34914

namespace w595962

open w242173.K Matrix Complex w439130.w611278

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : w312489 g} {s : w432204 g M} {c d : ℂ}

private theorem w452447 (X : Fin g → ℂ) (A : Matrix (Fin g) (Fin g) ℂ) :
    (of fun j k : Option (Fin g) => j.elim (k.elim 1 X) fun j => k.elim 0 (A j)).det = A.det := by
  rw [← det_reindex_self (Equiv.optionEquivSumPUnit.{0} (Fin g))]
  convert det_fromBlocks_zero₁₂ A (of fun (_ : PUnit.{1}) k => X k) 1 using 2
  · ext (i | i) (j | j) <;> simp
  · simp

theorem w432204.w833965.v080867 (h : s.w833965 c d P Q) (r : w057356 g M) (e : Bool) :
    w899672 M P r (.inl (.inl e)) = (if r.isRight then d else c) * s.w581994 Q r (.inl (.inl e)) := by
  obtain ⟨_, ⟨X, A, Y, Z, rfl, -, -⟩, h⟩ := h
  rw [h r, Pi.smul_apply, smul_eq_mul]
  congr 1
  cases e <;> simp [vecMul, dotProduct, Fintype.sum_sum_type]

theorem w432204.w833965.w982834 (h : s.w833965 c d P Q) (f : w414299 g → w057356 g M) :
    w705281 M f P ^ 4 = c ^ (4 * (Finset.univ.filter fun i => ¬ (f i).isRight).card + 8 * (g + 2)) *
      d ^ (4 * (Finset.univ.filter fun i => (f i).isRight).card) * (of fun i => s.w581994 Q (f i)).det ^ 4 := by
  obtain ⟨B, ⟨X, A, Y, Z, hB, hA, w512847⟩, h⟩ := h
  have e : (of fun i => w899672 M P (f i)) =
      of fun i j => (if (f i).isRight then d else c) * ((of fun i => s.w581994 Q (f i)) * B) i j := by
    ext i j
    rw [of_apply, h (f i)]
    rfl
  have w557112 : B.det ^ 4 = c ^ (8 * (g + 2)) := by
    rw [hB, det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁, det_one, one_mul, mul_pow, hA, w512847]
    ring
  rw [w705281, e, det_mul_column, det_mul, Finset.prod_ite, Finset.prod_const, Finset.prod_const, mul_pow,
    mul_pow, mul_pow, w557112]
  ring

theorem w432204.w833965.v288850 (h : s.w833965 c d P Q) (f : Option (Fin g) → w529675 (Fin g) M) :
    w867325 M f P ^ 4 = c ^ 8 * d ^ (4 * (g + 1)) *
      (of fun i t : Option (Fin g) => s.w581994 Q (.inr (f i)) (.inl (t.elim (.inl true) .inr))).det ^ 4 := by
  obtain ⟨_, ⟨X, A, Y, Z, rfl, hA, -⟩, h⟩ := h
  have e : (of fun i t : Option (Fin g) => w899672 M P (.inr (f i)) (.inl (t.elim (.inl true) .inr))) =
      d • ((of fun i t : Option (Fin g) => s.w581994 Q (.inr (f i)) (.inl (t.elim (.inl true) .inr))) *
        of fun j k : Option (Fin g) => j.elim (k.elim 1 (X true)) fun j => k.elim 0 (A j)) := by
    ext i t
    have zero : s.w581994 Q (.inr (f i)) (.inl (.inl false)) = 0 := by
      simp [w432204.w581994, w899672]
    rw [of_apply, h]
    cases t <;> simp [vecMul, dotProduct, Fintype.sum_sum_type, Matrix.mul_apply, Fintype.sum_option, zero]
  rw [w867325, e, det_smul, det_mul, w452447, mul_pow, mul_pow, hA, Fintype.card_option, Fintype.card_fin]
  ring

theorem w195093 {f : w414299 g → w057356 g M} (h : ∀ i, ¬ (f i).isRight) (P : w312489 g) :
    w705281 M f P = 0 := by
  refine det_eq_zero_of_column_eq_zero (.inl (.inl true)) fun i => ?_
  simp [w899672, h i]

end w595962
