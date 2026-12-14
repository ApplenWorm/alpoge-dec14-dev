module
public import P.M39924

@[expose] public section

namespace w387988.v622112

open Matrix
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {J : Matrix (Fin 2) (Fin 2) (ZMod p)}

theorem w903213.v806608 (w513829 : w903213 J) : J * J = (-J.det) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
  have ht : J 0 0 + J 1 1 = 0 := by simpa [Matrix.trace_fin_two] using w513829.1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two]
  · linear_combination J 0 0 * ht
  · linear_combination J 0 1 * ht
  · linear_combination J 1 0 * ht
  · linear_combination J 1 1 * ht

theorem w903213.v121621 (w513829 : w903213 J) : J.det ≠ 0 := by
  simpa using w513829.2 0

theorem w903213.w387197 (w513829 : w903213 J) (a : ZMod p) : a ^ 2 ≠ -J.det := by
  intro h
  exact w513829.2 a (by rw [h]; ring)

theorem w903213.w225021 (w513829 : w903213 J) : J 0 1 * J 1 0 ≠ 0 := by
  intro h
  have ht : J 0 0 + J 1 1 = 0 := by simpa [Matrix.trace_fin_two] using w513829.1
  apply w513829.2 (J 0 0)
  rw [Matrix.det_fin_two]
  linear_combination J 0 0 * ht - h

theorem w903213.w839059 (w513829 : w903213 J) (hp : p ≠ 2) : ¬ w503992 J := by
  rintro ⟨c, hc⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h')
  have hc0 : c = 0 := by
    have ht := w513829.1
    rw [hc] at ht
    have ht' : c = 0 ∨ (2 : ZMod p) = 0 := by simpa [Matrix.trace_fin_two] using ht
    exact ht'.resolve_right h2
  apply w903213.v121621 w513829
  rw [hc, hc0]
  simp

end w387988.v622112
