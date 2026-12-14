module
public import P.M95733

@[expose] public section

noncomputable section
namespace w439130.V.w121505
open Matrix w439130.V.w564828
open Fintype (card)

namespace w627491

def w768701 (n : ℕ) (w : Option Nat.Primes) : ℝ := w.elim (n.factorial : ℝ) fun _ => 1

theorem w279051 (n : ℕ) (w : Option Nat.Primes) : 0 < w768701 n w := by
  cases w <;> simp [w768701, Nat.factorial_pos]

theorem w320353 (n : ℕ) (q : Nat.Primes) : Real.log (w768701 n (some q)) = 0 := by
  simp [w768701]

theorem w333612 {β : Type} [Fintype β] [DecidableEq β] {A : AbsoluteValue ℚ ℝ}
    (hA : IsNonarchimedean A) {M : Matrix β β ℚ} {X : ℝ} (hX : ∀ i j, A (M i j) ≤ X) :
    A M.det ≤ X ^ card β := by
  rw [Matrix.det_apply]
  obtain ⟨σ, -, hσ⟩ := hA.finset_image_add_of_nonempty
    (fun σ : Equiv.Perm β => Equiv.Perm.sign σ • ∏ i, M (σ i) i) Finset.univ_nonempty
  refine hσ.trans ?_
  rw [A.map_units_int_smul, A.map_prod]
  calc ∏ i, A (M (σ i) i) ≤ ∏ _i : β, X := by
        gcongr with i
        exact hX _ _
    _ = X ^ card β := by simp

theorem w545565 (hP : v131027.w110534) {β : Type} [Fintype β] [DecidableEq β] (w : Option Nat.Primes)
    {M : Matrix β β ℚ} {X : ℝ} (hX : ∀ i j, w440787 w (M i j) ≤ X) :
    w440787 w M.det ≤ w768701 (card β) w * X ^ card β := by
  have hX' : ∀ i j, v131027.v485645 w (M i j) ≤ X := fun i j => by rw [hP.1]; exact hX i j
  rw [← hP.1]
  cases w with
  | none => simpa [w768701, nsmul_eq_mul] using Matrix.det_le hX'
  | some q => simpa [w768701] using w333612 (hP.2.1 q) hX'

theorem w118432 {ι κ β : Type} [Fintype κ] [Fintype β] (V : Matrix κ ι ℚ) (U : Matrix β ι ℚ)
    (C' : Matrix β κ ℚ) (C : Matrix β β ℚ) (a : β) : (C' * V + C * U) a = C' a ᵥ* V + C a ᵥ* U := by
  ext l; simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]

theorem w043187 {β : Type} [Fintype β] (C B : Matrix β β ℚ) (a a' : β) :
    (C * B * Cᵀ) a a' = C a ⬝ᵥ B *ᵥ C a' := by
  simp only [Matrix.mul_apply, transpose_apply, dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

theorem w804735 (hP : v131027.w110534) {ι κ β : Type} [Fintype κ] [Fintype β] [DecidableEq β] {x : ι → ℚ}
    {V : Matrix κ ι ℚ} {U : Matrix β ι ℚ} {B : Matrix β β ℚ} {w : Option Nat.Primes} {s : ℝ}
    (hs : ∀ c c' y y', w403795 w 1 x (c ᵥ* V + y ᵥ* U) → w403795 w 1 x (c' ᵥ* V + y' ᵥ* U) →
      w440787 w (y ⬝ᵥ B *ᵥ y') ≤ Real.exp s)
    {C' : Matrix β κ ℚ} {C : Matrix β β ℚ} (hC : ∀ a, w403795 w 1 x ((C' * V + C * U) a)) :
    w440787 w C.det ^ 2 * w440787 w B.det ≤ w768701 (card β) w * Real.exp (card β * s) := by
  have hM : ∀ a a', w440787 w ((C * B * Cᵀ) a a') ≤ Real.exp s := fun a a' => by
    rw [w043187]
    exact hs _ _ _ _ (w118432 V U C' C a ▸ hC a) (w118432 V U C' C a' ▸ hC a')
  have h := w545565 hP w hM
  rw [det_mul, det_mul, det_transpose, ← Real.exp_nat_mul] at h
  simpa [← hP.1, map_mul, sq, mul_comm, mul_left_comm, mul_assoc] using h

end w627491

open w627491 in
theorem w849089 : w627491 := by
  intro hP ι κ β _ _ _ x V U B b hB hb hbound
  set n := card β
  obtain ⟨hL, w262360, -⟩ := hP.2.2 _ hB
  set L : Option Nat.Primes → ℝ := fun w => Real.log (w440787 w B.det)
  set K : Option Nat.Primes → ℝ := fun w => Real.log (w768701 n w)
  have hK : (Function.support K).Finite := (Set.finite_singleton none).subset fun w hw => by
    cases w with
    | none => rfl
    | some q => exact absurd (w320353 n q) hw
  have w818227 : ∑ᶠ w, K w = Real.log n.factorial := by
    rw [finsum_eq_single K none fun w hw => by
      cases w with
      | none => exact absurd rfl hw
      | some q => exact w320353 n q]
    simp [K, w768701]
  have w618006 : Real.log n.factorial ≤ 2 * n ^ 2 := by
    calc Real.log n.factorial ≤ Real.log ((n : ℝ) ^ n) :=
          Real.log_le_log (by exact_mod_cast n.factorial_pos) (by exact_mod_cast n.factorial_le_pow)
      _ = n * Real.log n := Real.log_pow _ _
      _ ≤ n * n := mul_le_mul_of_nonneg_left (Real.log_le_self n.cast_nonneg) n.cast_nonneg
      _ ≤ 2 * n ^ 2 := by nlinarith [sq_nonneg (n : ℝ)]
  refine ⟨fun w => -1 / 2 * (n * b w - L w + K w), ?_, ?_, ?_⟩
  · refine ((hb.union hL).union hK).subset fun w hw => ?_
    by_contra h
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at h
    exact hw (by simp [L, h.1.1, h.1.2, h.2])
  · have hnb : (Function.support fun w => (n : ℝ) * b w).Finite :=
      hb.subset fun w hw => by
        simp only [Function.mem_support] at hw ⊢
        exact right_ne_zero_of_mul hw
    have w953997 : (Function.support fun w => (n : ℝ) * b w - L w).Finite :=
      (hnb.union hL).subset (Function.support_sub _ _)
    rw [← mul_finsum, finsum_add_distrib w953997 hK, finsum_sub_distrib hnb hL, ← mul_finsum, w262360, w818227]
    nlinarith
  · intro w C' C hC
    show w440787 w C.det ≤ Real.exp (-(-1 / 2 * (n * b w - Real.log (w440787 w B.det) + Real.log (w768701 n w))))
    by_cases w819175 : C.det = 0
    · rw [w819175, ← hP.1, map_zero]
      exact (Real.exp_pos _).le
    have hD : 0 < w440787 w C.det := by rw [← hP.1]; exact (v131027.v485645 w).pos w819175
    have hE : 0 < w440787 w B.det := by rw [← hP.1]; exact (v131027.v485645 w).pos hB
    have hk := w279051 n w
    have w463900 := Real.log_le_log (by positivity) (w804735 hP (hbound w) hC)
    rw [Real.log_mul (by positivity) hE.ne', Real.log_pow, Real.log_mul hk.ne' (Real.exp_pos _).ne',
      Real.log_exp] at w463900
    have hn : ((card β : ℕ) : ℝ) = n := rfl
    rw [hn] at w463900
    calc w440787 w C.det = Real.exp (Real.log (w440787 w C.det)) := (Real.exp_log hD).symm
      _ ≤ _ := Real.exp_le_exp.2 (by push_cast at w463900 ⊢; linarith)

end w439130.V.w121505
