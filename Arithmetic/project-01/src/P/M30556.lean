import P.M47764
import P.M16173

noncomputable section
namespace w439130.w078010
open NumberField Matrix

namespace w979689

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

omit [NumberField F] in
theorem w429287 (d : F) (B : Matrix (Fin n) (Fin n) F) :
    (w053625 d B).det = d * B.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp only [w053625, Fin.succAbove_zero, of_apply, Fin.cons_zero, Fin.cons_succ,
    Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero,
    one_mul]
  congr 1

theorem w403801 (w : FinitePlace F) {A B : Matrix (Fin n) (Fin n) F}
    (hA : ∀ i k, w (A i k) ≤ 1) (hB : ∀ i k, w (B i k) ≤ 1) (i k : Fin n) :
    w ((A * B) i k) ≤ 1 := by
  rw [Matrix.mul_apply]
  refine w231041.w393526 w _ _ fun j _ => ?_
  rw [map_mul]
  simpa using mul_le_mul (hA i j) (hB j k) (apply_nonneg w _) zero_le_one

theorem w040541 (w : FinitePlace F) (B : Matrix (Fin 0) (Fin 0) F) :
    w180521 w B = 1 := by
  rw [w180521, AddSubgroup.index_eq_one, AddSubgroup.addSubgroupOf_eq_top]
  intro a _ k
  exact k.elim0

end w979689

open w979689 in
theorem w268591 : w979689 := by
  intro hP hU hB hE F _ _ n
  induction n with
  | zero =>
    intro w B _ _
    simp [w040541, Matrix.det_isEmpty]
  | succ n ih =>
    intro w B w557112 hint
    obtain ⟨U, V, d, B', hU', hV', heq, hB'⟩ := hE F n w B hint
    have hidx : w180521 w B = w180521 w (U * B * V) := by
      rw [(hU F _ w V (U * B) hV').2, (hU F _ w U B hU').1]
    have w517771 : (U * B * V).det = U.det * B.det * V.det := by
      rw [Matrix.det_mul, Matrix.det_mul]
    have w416294 : U.det ≠ 0 := fun h => by simpa [h] using hU'.2
    have hV0 : V.det ≠ 0 := fun h => by simpa [h] using hV'.2
    have w085086 : d * B'.det = U.det * B.det * V.det := by
      rw [← w429287, ← heq, w517771]
    have w728137 : d * B'.det ≠ 0 := by
      rw [w085086]; exact mul_ne_zero (mul_ne_zero w416294 w557112) hV0
    have hd : d ≠ 0 := left_ne_zero_of_mul w728137
    have w031107 : B'.det ≠ 0 := right_ne_zero_of_mul w728137
    have hint' : ∀ i k, w ((U * B * V) i k) ≤ 1 :=
      w403801 w (w403801 w hU'.1 hint) hV'.1
    have w959680 : w d ≤ 1 := by
      have := hint' 0 0
      rwa [heq] at this
    have w905461 : w B.det = w d * w B'.det := by
      rw [← map_mul, w085086, map_mul, map_mul, hU'.2, hV'.2, one_mul, mul_one]
    rw [hidx, heq, hB, Nat.cast_mul, hP F w d hd w959680, ih w B' w031107 hB', w905461, mul_inv]
