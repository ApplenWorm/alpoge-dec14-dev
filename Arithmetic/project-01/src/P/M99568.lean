import Mathlib
set_option autoImplicit false
noncomputable section
namespace w249175.P.w538980
open Matrix
variable {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]

open scoped MatrixOrder in
theorem w098123 {Q b M : Matrix ι ι ℝ} (hQ : Q.PosDef) (e : bᵀ * Q * b = Q * M) (x : ι → ℝ) :
    (b *ᵥ x) ⬝ᵥ Q *ᵥ (b *ᵥ x) ≤ M.trace * (x ⬝ᵥ Q *ᵥ x) := by
  obtain ⟨S, hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hQ.posSemidef.nonneg
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hS
  have d : IsUnit S.det := by
    have := hQ.det_pos.ne'
    rw [hS, det_mul] at this
    exact isUnit_iff_ne_zero.2 (right_ne_zero_of_mul this)
  have h1 := nonsing_inv_mul S d
  have h3 : S⁻¹ᵀ * Sᵀ = 1 := by rw [← transpose_mul, mul_nonsing_inv S d, transpose_one]
  generalize S⁻¹ = S' at h1 h3
  have key : ∀ v, v ⬝ᵥ Q *ᵥ v = (S *ᵥ v) ⬝ᵥ (S *ᵥ v) := fun v => by
    rw [hS, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have t1 : S *ᵥ (b *ᵥ x) = (S * b * S') *ᵥ (S *ᵥ x) := by
    rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc _ S', h1, Matrix.mul_one]
  have t2 : ((S * b * S')ᵀ * (S * b * S')).trace = M.trace := by
    have : (S * b * S')ᵀ * (S * b * S') = S'ᵀ * (bᵀ * Q * b) * S' := by
      simp only [hS, transpose_mul, Matrix.mul_assoc]
    rw [this, e, hS, Matrix.mul_assoc Sᵀ, ← Matrix.mul_assoc S'ᵀ, h3, Matrix.one_mul, trace_mul_cycle, h1, Matrix.one_mul]
  rw [key, key, t1, ← t2]
  generalize S * b * S' = T
  generalize S *ᵥ x = z
  have w823203 : (Tᵀ * T).trace = ∑ i, ∑ k, T i k ^ 2 := by
    simp only [trace, diag, mul_apply, transpose_apply, pow_two]
    exact Finset.sum_comm
  rw [w823203, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  simpa [mulVec, dotProduct, pow_two] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (T i) z

omit [DecidableEq ι] [Fintype n] [DecidableEq n] in
theorem v508012 (A : Matrix n ι ℝ) (x : ι → ℝ) : (fun i => ((A *ᵥ x) i : ℂ)) = A.map Complex.ofReal *ᵥ fun i => (x i : ℂ) := by
  ext i
  simp [mulVec, dotProduct]

omit [DecidableEq ι] in
theorem w873203 {P : Matrix n ι ℂ} {j b : Matrix ι ι ℝ} {S : Matrix ι n ℝ} (l : P * j.map Complex.ofReal = Complex.I • P)
    (inj : Function.Injective fun x : ι → ℝ => P *ᵥ fun i => (x i : ℂ)) (hS : P * S.map Complex.ofReal = 1)
    (c : b * j = j * b) : ∃ N : Matrix n n ℂ, ∀ x : ι → ℝ,
      (P *ᵥ fun i => ((b *ᵥ x) i : ℂ)) = N *ᵥ P *ᵥ fun i => (x i : ℂ) := by
  have add : ∀ x y : ι → ℝ, (fun i => ((x + y) i : ℂ)) = (fun i => (x i : ℂ)) + fun i => (y i : ℂ) := fun x y => by
    ext i
    simp
  have w526082 : ∀ x : ι → ℝ, (P *ᵥ fun i => ((j *ᵥ x) i : ℂ)) = Complex.I • P *ᵥ fun i => (x i : ℂ) := fun x => by
    rw [v508012, mulVec_mulVec, l, smul_mulVec]
  refine ⟨P * b.map Complex.ofReal * S.map Complex.ofReal, fun x => ?_⟩
  obtain ⟨u, v, hz⟩ : ∃ u v : n → ℝ, (P *ᵥ fun i => (x i : ℂ)) = (fun i => (u i : ℂ)) + Complex.I • fun i => (v i : ℂ) :=
    ⟨fun k => ((P *ᵥ fun i => (x i : ℂ)) k).re, fun k => ((P *ᵥ fun i => (x i : ℂ)) k).im, funext fun k => by
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm, Complex.re_add_im]⟩
  have hx : x = S *ᵥ u + j *ᵥ S *ᵥ v := inj (by
    show (P *ᵥ fun i => (x i : ℂ)) = P *ᵥ fun i => ((S *ᵥ u + j *ᵥ S *ᵥ v) i : ℂ)
    rw [add, mulVec_add, w526082, v508012, v508012, mulVec_mulVec, mulVec_mulVec, hS, one_mulVec, one_mulVec, hz])
  have hb : b *ᵥ x = b *ᵥ S *ᵥ u + j *ᵥ b *ᵥ S *ᵥ v := by
    rw [hx, mulVec_add, mulVec_mulVec _ b j, c, ← mulVec_mulVec]
  rw [hz, hb, add, mulVec_add, w526082, v508012, v508012, v508012, v508012, mulVec_add, mulVec_smul]
  simp only [mulVec_mulVec, Matrix.mul_assoc]

theorem v952775 (m n d : ℕ) (hm : 3 ≤ m) (hd : 0 < d) :
    (ack (m + 1) (n + 9) * d) ^ ack (m + 1) (n + 9) ≤ (2 * d) ^ ack (m + 2) (n + 1) := by
  have h1 : n + 9 + 1 ≤ ack (m + 2) n := by
    have h := ack_add_one_sq_lt_ack_add_three 2 n
    rw [ack_two] at h
    exact le_trans (by nlinarith) (h.trans (ack_le_ack (by omega) le_rfl))
  have h2 : ack m (ack (m + 1) (n + 9)) ≤ ack (m + 2) (n + 1) := by
    rw [← ack_succ_succ, ack_succ_succ (m + 1) n]
    exact ack_le_ack le_rfl h1
  have h0 := ack_pos (m + 1) (n + 9)
  generalize ack (m + 1) (n + 9) = A at h2 h0
  have h3 : A * A ≤ ack m A := by
    have h := ack_add_one_sq_lt_ack_add_three 0 A
    rw [ack_zero] at h
    exact le_trans (by nlinarith) (h.trans (ack_le_ack (by omega) le_rfl))
  refine le_trans ?_ (Nat.pow_le_pow_right (by omega) (h3.trans h2))
  rw [pow_mul, mul_pow 2]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.le_self_pow h0.ne' d)) A

end w249175.P.w538980
