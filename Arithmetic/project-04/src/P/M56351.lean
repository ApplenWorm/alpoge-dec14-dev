module
public import P.M55143

@[expose] public section

namespace w387988.v622112

open Matrix
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {J : Matrix (Fin 2) (Fin 2) (ZMod p)}

private theorem w136504 {c : ZMod p} (hc : c ≠ 0) (A : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    w503992 (c • A) ↔ w503992 A := by
  constructor
  · rintro ⟨e, he⟩
    refine ⟨c⁻¹ * e, ?_⟩
    rw [← smul_smul, ← he, smul_smul, inv_mul_cancel₀ hc, one_smul]
  · rintro ⟨e, he⟩
    exact ⟨c * e, by rw [he, smul_smul]⟩

private theorem w991264 (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h')

theorem w903213.w910776 (w513829 : w903213 J) (hp : p ≠ 2) {t : ZMod p} (ht : t ≠ 0) :
    ((-J.det) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + t • J).det ≠ 0 ∧ ((-J.det) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + t • J).trace ≠ 0 ∧
      ¬ w503992 ((-J.det) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + t • J) := by
  have w592256 : J 0 0 + J 1 1 = 0 := by simpa [Matrix.trace_fin_two] using w513829.1
  have hd : -J.det ≠ 0 := neg_ne_zero.mpr (w903213.v121621 w513829)
  have hsq : -J.det - t ^ 2 ≠ 0 := sub_ne_zero.mpr (w903213.w387197 w513829 t).symm
  refine ⟨?_, ?_, ?_⟩
  · have e : ((-J.det) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + t • J).det = -J.det * (-J.det - t ^ 2) := by
      simp only [Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
        Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), smul_eq_mul, mul_one, mul_zero, zero_add]
      linear_combination (-(J 0 0 * J 1 1 - J 0 1 * J 1 0) * t) * w592256
    rw [e]
    exact mul_ne_zero hd hsq
  · have e : ((-J.det) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + t • J).trace = 2 * -J.det := by
      simp only [Matrix.trace_fin_two, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one]
      linear_combination t * w592256
    rw [e]
    exact mul_ne_zero (w991264 hp) hd
  · rintro ⟨c, hc⟩
    apply w903213.w839059 w513829 hp
    refine (w136504 ht J).mp ⟨c - -J.det, ?_⟩
    rw [sub_smul, ← hc]
    abel_nf

theorem w903213.w919375 (w513829 : w903213 J) {x y : ZMod p} (hy : y ≠ 0) :
    ((x • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + y • J).adjugate * ((-J.det) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + (x / y) • J)).trace = 0 := by
  have ht : J 0 0 + J 1 1 = 0 := by simpa [Matrix.trace_fin_two] using w513829.1
  have hu : y * (x / y) = x := by field_simp
  simp only [Matrix.adjugate_fin_two, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), smul_eq_mul, mul_one, mul_zero, zero_add,
    Matrix.det_fin_two]
  linear_combination (x * (x / y) + y * (J 0 1 * J 1 0 - J 0 0 * J 1 1)) * ht
    - 2 * (J 0 1 * J 1 0 - J 0 0 * J 1 1) * hu

theorem w903213.w745249 {x y : ZMod p} (hy : y ≠ 0) (k : ℕ) :
    w503992 ((x • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + y • J) ^ k) ↔ w503992 (((x / y) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + J) ^ k) := by
  have e : x • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + y • J = y • ((x / y) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + J) := by
    rw [smul_add, smul_smul, mul_div_cancel₀ x hy]
  rw [e, smul_pow]
  exact w136504 (pow_ne_zero k hy) _

end w387988.v622112
