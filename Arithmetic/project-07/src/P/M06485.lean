module

public import Mathlib

@[expose] public section

namespace w387988

private theorem w918138 {R : Type*} [CommRing R]
    (N : Matrix (Fin 2) (Fin 2) R) : N * N = N.trace • N - N.det • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.det_fin_two, Matrix.trace_fin_two, Fin.sum_univ_two] <;> ring

private theorem w704507 {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    {N : Matrix n n R} (hN : N * N = 0) (s : R) (m : ℕ) :
    (s • 1 + N) ^ (m + 1) = s ^ (m + 1) • 1 + ((m + 1 : R) * s ^ m) • N := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one, hN,
      smul_zero, add_zero]
    push_cast
    module

private theorem w845987 {K n : Type*} [Field K] [Fintype n]
    [DecidableEq n]
    {N : Matrix n n K} (hN : N * N = 0) (w595136 : N ≠ 0) {s c : K} (hc : c ≠ 0) {m : ℕ}
    (h : (s • 1 + N) ^ (m + 1) = c • 1) : ((m + 1 : ℕ) : K) = 0 := by
  rw [w704507 hN] at h
  have w890153 : s ^ (m + 1) = c := by
    have h' := congrArg (· * N) h
    simp only [add_mul, smul_mul_assoc, Matrix.one_mul, hN, smul_zero, add_zero] at h'
    rw [← sub_eq_zero, ← sub_smul, smul_eq_zero] at h'
    exact sub_eq_zero.mp (h'.resolve_right w595136)
  have hs : s ≠ 0 := by
    rintro rfl
    simp at w890153
    exact hc w890153.symm
  rw [w890153, add_eq_left, smul_eq_zero] at h
  push_cast
  exact (mul_eq_zero.mp (h.resolve_right w595136)).resolve_right (pow_ne_zero _ hs)

variable {p : ℕ} [Fact p.Prime]

theorem w504939 {g : GL (Fin 2) (ZMod p)}
    (hg : g ∉ Subgroup.center (GL (Fin 2) (ZMod p))) (hp : ¬ p ∣ orderOf g) :
    (2 • (g : Matrix (Fin 2) (Fin 2) (ZMod p)) -
      Matrix.trace (g : Matrix (Fin 2) (Fin 2) (ZMod p)) •
        (1 : Matrix (Fin 2) (Fin 2) (ZMod p))).det ≠ 0 := by
  set M : Matrix (Fin 2) (Fin 2) (ZMod p) := (↑g : Matrix (Fin 2) (Fin 2) (ZMod p)) with hM
  intro w557112
  have w462571 : M ^ orderOf g = 1 := by
    rw [hM, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]
  obtain ⟨m, hm⟩ : ∃ m, orderOf g = m + 1 := Nat.exists_eq_succ_of_ne_zero (orderOf_pos g).ne'
  have hk : ((m + 1 : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, ← hm]
    exact hp
  rw [hm] at w462571
  have w562429 : ∀ c : ZMod p, M ≠ c • 1 := by
    intro c hc
    apply hg
    rw [Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
    exact ⟨c, by rw [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal]; exact hc.symm⟩
  rw [two_nsmul, ← two_smul (ZMod p) M] at w557112
  by_cases h2 : (2 : ZMod p) = 0
  · have hp2 : p = 2 := by
      have h2' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h2
      rw [ZMod.natCast_eq_zero_iff] at h2'
      exact (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h2'
    have hsq : M.det ^ 2 = M.det := by
      rw [← congrArg (M.det ^ ·) hp2]
      exact ZMod.pow_card M.det
    have ht : M 0 0 + M 1 1 = 0 := by
      rw [Matrix.det_fin_two] at w557112
      simp only [Matrix.trace_fin_two, Fin.isValue, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul,
        Matrix.one_apply_eq, mul_one, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne,
        mul_zero, sub_zero, one_ne_zero] at w557112
      have : (M 0 0 + M 1 1) ^ 2 = 0 := by
        linear_combination w557112 + (M 0 0 ^ 2 + M 1 1 ^ 2 + 2 * M 0 1 * M 1 0) * h2
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    set N := M - M.det • 1 with hN
    have hNN : N * N = 0 := by
      rw [w918138]
      have w592256 : N.trace = 0 := by
        simp [hN, Matrix.trace_fin_two]
        linear_combination ht - M.det * h2
      have hdt : N.det = 0 := by
        rw [Matrix.det_fin_two] at hsq ⊢
        simp [hN, Matrix.det_fin_two]
        linear_combination (-(M 0 0 * M 1 1 - M 0 1 * M 1 0)) * ht +
          (M 0 0 * M 1 1 - M 0 1 * M 1 0) * h2 + hsq
      simp [w592256, hdt]
    have w595136 : N ≠ 0 := fun h0 => w562429 M.det (sub_eq_zero.mp h0)
    refine hk (w845987 hNN w595136 one_ne_zero (s := M.det) ?_)
    rw [hN, add_sub_cancel, w462571, one_smul]
  · set N := (2 : ZMod p) • M - M.trace • 1 with hN
    have hNN : N * N = 0 := by
      rw [w918138, w557112]
      have w592256 : N.trace = 0 := by
        simp [hN, Matrix.trace_smul]
        ring
      simp [w592256]
    have w595136 : N ≠ 0 := by
      intro h0
      apply w562429 ((2 : ZMod p)⁻¹ * M.trace)
      rw [← smul_smul, ← sub_eq_zero.mp h0, smul_smul, inv_mul_cancel₀ h2, one_smul]
    refine hk (w845987 hNN w595136 (pow_ne_zero (m + 1) h2)
      (s := M.trace) ?_)
    rw [hN, add_sub_cancel, smul_pow, w462571]

end w387988
