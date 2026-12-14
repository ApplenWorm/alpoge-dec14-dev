module

public import P.M62262
public import P.M49423

@[expose] public section

noncomputable section

namespace w387988.w206840

open MvPolynomial w804548 w000119

theorem w132131 : w032136 := by
  intro F _ d f β i hd h
  have hpos : d ^ i ≠ 0 := pow_ne_zero _ (by omega)
  have hc := w514345 f β i
  rw [h, isCoprime_zero_left] at hc
  obtain ⟨r, -, hr⟩ := Polynomial.isUnit_iff.mp hc
  have hA : w754557 (f.w014778 i 0) = Polynomial.C β * w754557 (f.w014778 i 1) := by
    rw [← sub_eq_zero, ← h]
    simp [w754557, w633258, Polynomial.C_eq_algebraMap]
  have h1 : eval ![1, 0] (f.w014778 i 1) = 0 := by
    rw [← w257766 (w151026 f i 1), ← hr,
      Polynomial.coeff_C_of_ne_zero hpos]
  have h0 : eval ![1, 0] (f.w014778 i 0) = 0 := by
    rw [← w257766 (w151026 f i 0), hA, ← hr,
      ← Polynomial.C_mul, Polynomial.coeff_C_of_ne_zero hpos]
  have hx : (![1, 0] : Fin 2 → F) ≠ 0 := fun h => by simpa using congrFun h 0
  apply f.w364578 hx i
  rw [w824592]
  funext e
  fin_cases e <;> simp [h0, h1]

end w387988.w206840
