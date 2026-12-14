import P.M99131

noncomputable section
namespace w439130.v262029.v819083.w891367
open NumberField Module Finset

namespace w551210

theorem w011253 {M t : ℝ} (hM : 0 ≤ M) (ht : 2 * M ≤ t) (n : ℕ) :
    ∑ k ∈ range n, M ^ (n - k) * t ^ k ≤ t ^ n - M ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs : ∑ k ∈ range n, M ^ (n + 1 - k) * t ^ k = M * ∑ k ∈ range n, M ^ (n - k) * t ^ k := by
      rw [mul_sum]
      refine sum_congr rfl fun k hk => ?_
      rw [show n + 1 - k = n - k + 1 by have := mem_range.1 hk; omega, pow_succ']
      ring
    have h₁ := mul_le_mul_of_nonneg_left ih hM
    have w846707 : 0 ≤ t := by linarith
    have h₂ := mul_le_mul_of_nonneg_right ht (pow_nonneg w846707 n)
    rw [sum_range_succ, hs, Nat.add_sub_cancel_left, pow_one, pow_succ, pow_succ]
    nlinarith

theorem w702865 {n : ℕ} (a : Fin n → ℂ) (x : ℂ) {M : ℝ} (hM : 0 ≤ M)
    (ha : ∀ k, ‖a k‖ ≤ M ^ (n - k : ℕ)) (h : x ^ n + ∑ k, a k * x ^ (k : ℕ) = 0) : ‖x‖ ≤ 2 * M := by
  rcases le_or_gt ‖x‖ (2 * M) with hx | hx
  · exact hx
  exfalso
  have h₁ : ‖x‖ ^ n ≤ ∑ k : Fin n, M ^ (n - k : ℕ) * ‖x‖ ^ (k : ℕ) := by
    rw [← norm_pow, eq_neg_of_add_eq_zero_left h, norm_neg]
    refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (ha k) (pow_nonneg (norm_nonneg _) _)
  rw [Fin.sum_univ_eq_sum_range (fun k => M ^ (n - k) * ‖x‖ ^ k)] at h₁
  have h₂ := w011253 hM hx.le n
  have hp : 0 < ‖x‖ ^ n := pow_pos (by linarith) n
  rcases hM.eq_or_lt with rfl | hM'
  · have h₀ : ∑ k ∈ range n, (0 : ℝ) ^ (n - k) * ‖x‖ ^ k = 0 :=
      sum_eq_zero fun k hk => by rw [zero_pow (by have := mem_range.1 hk; omega), zero_mul]
    linarith
  · have := pow_pos hM' n
    linarith

end w551210

open w551210 in
theorem w824267 : w551210 := by
  intro F E _ _ _ _ _ _ w n x ω C M R hM hτ hx
  let _ : Algebra F ℂ := w.embedding.toAlgebra
  have hσ : ∀ σ : E →ₐ[F] ℂ, ‖σ (ω * x)‖ ≤ R * (2 * M) := by
    intro σ
    have w062960 : InfinitePlace.mk ((σ : E →+* ℂ).comp (algebraMap F E)) = w := by
      have he : (σ : E →+* ℂ).comp (algebraMap F E) = w.embedding := by
        ext a
        exact σ.commutes a
      rw [he, InfinitePlace.mk_embedding]
    obtain ⟨hC, hω⟩ := hτ σ w062960
    have w507174 : σ x ^ n + ∑ k, σ (C k) * σ x ^ (k : ℕ) = 0 := by
      have := congrArg σ hx
      simpa only [map_add, map_pow, map_sum, map_mul, map_zero] using this
    have w755455 := w702865 (fun k => σ (C k)) (σ x) hM (fun k => hC k) w507174
    rw [map_mul, norm_mul]
    exact mul_le_mul hω w755455 (norm_nonneg _) ((norm_nonneg _).trans hω)
  have hsum := trace_eq_sum_embeddings ℂ (K := F) (L := E) (x := ω * x)
  have hw : w (Algebra.trace F E (ω * x)) = ‖algebraMap F ℂ (Algebra.trace F E (ω * x))‖ :=
    (InfinitePlace.norm_embedding_eq w _).symm
  rw [hw, hsum, ← AlgHom.card F E ℂ]
  refine (norm_sum_le _ _).trans ?_
  simpa using sum_le_sum fun σ (_ : σ ∈ univ) => hσ σ

end w439130.v262029.v819083.w891367
