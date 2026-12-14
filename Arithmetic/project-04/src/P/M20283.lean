import P.M22012

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857
open w772194 (v506607 w142498)

namespace w591438

private def w689960 {X : Type} {n : ℕ} (U : w166840 X n) (g : X → ℝ) : Ideal (MvPolynomial (Fin n) ℂ) where
  carrier := {Q | ∃ (a : ℕ) (C : ℝ), ∀ x ∈ U.Ω,
    v455516 U.Δ (U.p x) ^ a * ‖MvPolynomial.eval (U.p x) Q‖ ≤ C * g x}
  zero_mem' := ⟨0, 0, fun x _ => by simp⟩
  add_mem' := by
    rintro Q Q' ⟨a, C, h⟩ ⟨a', C', h'⟩
    obtain ⟨K, hK, k⟩ := w571811 U.Δ (Nat.le_add_right a a')
    obtain ⟨K', hK', k'⟩ := w571811 U.Δ (Nat.le_add_left a' a)
    refine ⟨a + a', K * C + K' * C', fun x hx => ?_⟩
    have h₀ := pow_nonneg (w622393 U.Δ (U.p x)) (a + a')
    calc _ ≤ v455516 U.Δ (U.p x) ^ (a + a') *
          (‖MvPolynomial.eval (U.p x) Q‖ + ‖MvPolynomial.eval (U.p x) Q'‖) := by
          rw [map_add]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) h₀
      _ ≤ K * v455516 U.Δ (U.p x) ^ a * ‖MvPolynomial.eval (U.p x) Q‖ +
          K' * v455516 U.Δ (U.p x) ^ a' * ‖MvPolynomial.eval (U.p x) Q'‖ := by
          rw [mul_add]; gcongr; exacts [k _, k' _]
      _ ≤ K * (C * g x) + K' * (C' * g x) := by
          rw [mul_assoc, mul_assoc]; gcongr K * ?_ + K' * ?_; exacts [h x hx, h' x hx]
      _ = _ := by ring
  smul_mem' := by
    rintro P Q ⟨a, C, h⟩
    obtain ⟨B, hB, b⟩ := w111741 P
    obtain ⟨K, hK, k⟩ := w160078 U.Δ
    refine ⟨a + P.totalDegree, B * K ^ P.totalDegree * C, fun x hx => ?_⟩
    have h₀ := w622393 U.Δ (U.p x)
    have h₁ := (w754003 (U.p x)).le
    calc _ = v455516 U.Δ (U.p x) ^ P.totalDegree * ‖MvPolynomial.eval (U.p x) P‖ *
          (v455516 U.Δ (U.p x) ^ a * ‖MvPolynomial.eval (U.p x) Q‖) := by
          rw [smul_eq_mul, map_mul, norm_mul]; ring
      _ ≤ v455516 U.Δ (U.p x) ^ P.totalDegree * (B * (1 + w142498 (U.p x)) ^ P.totalDegree) *
          (v455516 U.Δ (U.p x) ^ a * ‖MvPolynomial.eval (U.p x) Q‖) := by gcongr; exact b _
      _ = B * (v455516 U.Δ (U.p x) * (1 + w142498 (U.p x))) ^ P.totalDegree *
          (v455516 U.Δ (U.p x) ^ a * ‖MvPolynomial.eval (U.p x) Q‖) := by rw [mul_pow]; ring
      _ ≤ B * K ^ P.totalDegree * (C * g x) := by gcongr B * ?_ ^ _ * ?_; exacts [k _, h x hx]
      _ = _ := by ring

theorem w330590 {X : Type} {n : ℕ} (U : w166840 X n) {g : X → ℝ}
    (h : ∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 → ∃ (Q : MvPolynomial (Fin n) ℂ) (a : ℕ) (C : ℝ),
      MvPolynomial.eval ξ Q ≠ 0 ∧ ∀ x ∈ U.Ω, v455516 U.Δ (U.p x) ^ a * ‖MvPolynomial.eval (U.p x) Q‖ ≤ C * g x) :
    ∃ (a : ℕ) (C : ℝ), ∀ x ∈ U.Ω, v455516 U.Δ (U.p x) ^ a ≤ C * g x := by
  have hΔ : U.Δ ∈ (w689960 U g).radical := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    intro ξ hξ
    by_contra w713276
    obtain ⟨Q, a, C, hQ, hC⟩ := h ξ w713276
    exact hQ (hξ Q ⟨a, C, hC⟩)
  obtain ⟨k, a, C, hC⟩ := hΔ
  refine ⟨a + k, C, fun x hx => le_trans ?_ (hC x hx)⟩
  have h₀ := w622393 U.Δ (U.p x)
  rw [pow_add, map_pow, norm_pow]
  gcongr
  exact w342226 _ _

end w591438

end w439130.w705092.v776857
