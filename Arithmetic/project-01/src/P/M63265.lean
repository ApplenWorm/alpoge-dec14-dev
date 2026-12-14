import P.M78846

open KaehlerDifferential

namespace w439130.w733592.w701558

variable {k E : Type} [Field k] [Field E] [Algebra k E]

theorem w183267 {K : Type} [Field K] [Algebra K E] [FiniteDimensional K E] (O : ValuationSubring E)
    {y : E} (hy : y ≠ 0) : ∃ (e : ℕ) (a b : K), 0 < e ∧ a ≠ 0 ∧ b ≠ 0 ∧
      O.valuation (algebraMap K E b * y ^ e) = O.valuation (algebraMap K E a) := by
  classical
  set v := O.valuation
  have hint : IsIntegral K y := Algebra.IsIntegral.isIntegral y
  set P := minpoly K y
  have w295639 : P.Monic := minpoly.monic hint
  set n := P.natDegree
  set t : ℕ → E := fun i => algebraMap K E (P.coeff i) * y ^ i with ht
  have hsum : ∑ i ∈ Finset.range (n + 1), t i = 0 := by
    have h0 := minpoly.aeval K y
    rw [Polynomial.aeval_eq_sum_range] at h0
    simpa [ht, Algebra.smul_def] using h0
  obtain ⟨i, hi, w009008⟩ := Finset.exists_max_image (Finset.range (n + 1)) (fun j => v (t j))
    ⟨n, Finset.self_mem_range_succ n⟩
  have w147913 : v (t n) ≠ 0 := by
    have hc : P.coeff n = 1 := w295639.coeff_natDegree
    simp [ht, hc, hy]
  have hti : v (t i) ≠ 0 := by
    intro h0
    have := w009008 n (Finset.self_mem_range_succ n)
    exact w147913 (le_antisymm (h0 ▸ this) zero_le)
  have hj : ∃ j ∈ Finset.range (n + 1), j ≠ i ∧ v (t j) = v (t i) := by
    by_contra w713276
    push Not at w713276
    have hlt : ∀ j ∈ (Finset.range (n + 1)).erase i, v (t j) < v (t i) := by
      intro j hj
      obtain ⟨hji, hjs⟩ := Finset.mem_erase.mp hj
      exact lt_of_le_of_ne (w009008 j hjs) (w713276 j hjs hji)
    have w220781 := v.map_sum_lt hti hlt
    have w264725 : v (t i + ∑ j ∈ (Finset.range (n + 1)).erase i, t j) = v (t i) :=
      v.map_add_eq_of_lt_left w220781
    rw [Finset.add_sum_erase _ _ hi, hsum, map_zero] at w264725
    exact hti w264725.symm
  obtain ⟨j, -, hji, w361038⟩ := hj
  have hcoeff : ∀ m, v (t m) ≠ 0 → P.coeff m ≠ 0 := by
    intro m hm hc
    apply hm
    simp [ht, hc]
  have hvy : ∀ m : ℕ, v (y ^ m) ≠ 0 := fun m => by simp [hy]
  have key : ∀ p q : ℕ, p < q → v (t p) = v (t q) → v (t p) ≠ 0 →
      ∃ (e : ℕ) (a b : K), 0 < e ∧ a ≠ 0 ∧ b ≠ 0 ∧
        v (algebraMap K E b * y ^ e) = v (algebraMap K E a) := by
    intro p q hpq w107972 hp
    refine ⟨q - p, P.coeff p, P.coeff q, Nat.sub_pos_of_lt hpq, hcoeff p hp,
      hcoeff q (w107972 ▸ hp), ?_⟩
    apply mul_right_cancel₀ (hvy p)
    rw [← map_mul, ← map_mul, mul_assoc, ← pow_add, Nat.sub_add_cancel hpq.le]
    exact w107972.symm
  rcases lt_or_gt_of_ne hji with h | h
  · exact key j i h w361038 (w361038 ▸ hti)
  · exact key i j h w361038.symm hti

end w439130.w733592.w701558
