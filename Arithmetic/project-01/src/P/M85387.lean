import Mathlib

set_option autoImplicit false
open MvPolynomial
namespace w341306.w493630
variable {k K ι : Type} [Field k] [Field K] {O : ValuationSubring K}
theorem den [Algebra k K] {τ : ι → K} {a : AlgebraicClosure K} (h : IsAlgebraic (IntermediateField.adjoin k (Set.range fun i => algebraMap K (AlgebraicClosure K) (τ i))) a) :
    ∃ Q : Polynomial (MvPolynomial ι k), aeval τ Q.leadingCoeff ≠ 0 ∧ Q.eval₂ ((algebraMap K (AlgebraicClosure K)).comp (aeval τ : MvPolynomial ι k →ₐ[k] K).toRingHom) a = 0 := by
  obtain ⟨p, p0, e⟩ := IntermediateField.isAlgebraic_adjoin_iff.1 h
  have r := Algebra.adjoin_range_eq_range_aeval k fun i => algebraMap K (AlgebraicClosure K) (τ i)
  obtain ⟨φ, hφ⟩ : ∃ φ : MvPolynomial ι k →+* Algebra.adjoin k (Set.range fun i => algebraMap K (AlgebraicClosure K) (τ i)), ∀ P, (φ P).1 = algebraMap K _ (aeval τ P) :=
    ⟨RingHom.codRestrict _ _ fun P => r.ge ⟨P, rfl⟩, fun P => aeval_algebraMap_apply _ τ P⟩
  obtain ⟨Q, rfl, d⟩ := Polynomial.exists_degree_eq_of_mem_lifts (f := φ) (Polynomial.map_surjective φ (fun c => (r.le c.2).imp fun P u =>
    Subtype.ext ((hφ P).trans ((aeval_algebraMap_apply _ τ P).symm.trans u))) p)
  refine ⟨Q, fun z => Polynomial.leadingCoeff_ne_zero.2 p0 (Subtype.ext ?_), ?_⟩
  · rw [Polynomial.leadingCoeff, ← Polynomial.natDegree_eq_of_degree_eq d, Polynomial.coeff_map, hφ, Polynomial.coeff_natDegree, z, map_zero]
    rfl
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map] at e
    exact (congrArg (Q.eval₂ · a) (RingHom.ext fun P => (hφ P).symm)).trans e
theorem w654060 {a : K} : O.valuation a = 1 ↔ a ≠ 0 ∧ a ∈ O ∧ a⁻¹ ∈ O := by
  rw [← O.valuation_le_one_iff, ← O.valuation_le_one_iff, map_inv₀]
  exact ⟨fun h => ⟨fun z => by simp [z] at h, h.le, by simp [h]⟩, fun h => h.2.1.antisymm ((inv_le_one₀ (O.valuation.pos_iff.2 h.1)).1 h.2.2)⟩
theorem w951490 {a b : ℕ} (h : O.valuation ((a * b : ℕ) : K) = 1) : O.valuation (a : K) = 1 := by
  rw [Nat.cast_mul, map_mul] at h
  exact ((O.valuation_le_one_iff _).2 (natCast_mem O a)).antisymm (h.ge.trans (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (natCast_mem O b))))
theorem v509008 [Algebra k K] (o : ∀ a : k, algebraMap k K a ∈ O) {x : ι → K} (h : ∀ i, x i ∈ O) (P : MvPolynomial ι k) : aeval x P ∈ O := eval₂_mem (fun _ _ => o _) h
theorem v325187 {A : Type} [CommRing A] {s : Finset (ι →₀ ℕ)} (y : s → A) (β : s) : (∑ α : s, monomial α.1 (y α)).coeff β.1 = y β := by
  classical
  simp [coeff_monomial]
theorem v888293 {s : Finset (ι →₀ ℕ)} {y : s → K} : (∀ β, (∑ α : s, monomial α.1 (y α)).coeff β ∈ O) ↔ ∀ α, y α ∈ O := by
  classical
  refine ⟨fun h α => v325187 y α ▸ h α, fun h β => ?_⟩
  rw [coeff_sum]
  exact sum_mem fun α _ => by rw [coeff_monomial]; split_ifs; exacts [h α, zero_mem _]
theorem hom {A : Type} [CommRing A] {n d : ℕ} (y : Finset.finsuppAntidiag (Finset.univ : Finset (Fin n)) d → A) : (∑ α, monomial α.1 (y α)).IsHomogeneous d :=
  IsHomogeneous.sum _ _ _ fun α _ => isHomogeneous_monomial _ ((Finsupp.degree_eq_sum _).trans (Finset.mem_finsuppAntidiag.1 α.2).1)
theorem v952775 (a : ℝ) {d : ℕ} (d0 : 0 < d) (b : ℕ) : ∃ c : ℕ, b ≤ c ∧ ∀ (N : ℕ) (D : ℝ), 0 < N → 1 ≤ D → ∃ H ≥ (1 : ℝ),
    (∀ h ≤ a * (1 + Real.log (N * d : ℕ) + Real.log D), Real.exp h ≤ H) ∧ b * H ^ b ≤ c * (N * D) ^ c := by
  obtain ⟨m, hm⟩ := exists_nat_ge a
  refine ⟨b * (3 * d) ^ (m * b) + m * b + b, by omega, fun N D w314287 D1 => ?_⟩
  have n1 : (1 : ℝ) ≤ N := by exact_mod_cast w314287
  have d1 : (1 : ℝ) ≤ d := by exact_mod_cast d0
  have p := one_le_mul_of_one_le_of_one_le n1 D1
  refine ⟨(3 * d * (N * D)) ^ m, one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by linarith) p), fun h l => ?_, ?_⟩
  · refine (Real.exp_le_exp.2 (l.trans (mul_le_mul_of_nonneg_right hm (add_nonneg (by positivity) (Real.log_nonneg D1))))).trans ?_
    rw [Real.exp_nat_mul, Real.exp_add, Real.exp_add, Real.exp_log (by positivity), Real.exp_log (by positivity)]
    refine pow_le_pow_left₀ (by positivity) ?_ m
    push_cast
    nlinarith [Real.exp_one_lt_three, mul_pos (mul_pos (one_pos.trans_le n1) (one_pos.trans_le d1)) (one_pos.trans_le D1)]
  · rw [← pow_mul, mul_pow, ← mul_assoc]
    exact mul_le_mul (by exact_mod_cast (by omega)) (pow_le_pow_right₀ p (by omega)) (by positivity) (by positivity)
end w341306.w493630
