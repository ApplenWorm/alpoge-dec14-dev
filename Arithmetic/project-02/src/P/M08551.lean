import P.M08963

noncomputable section

namespace w439130.w034418.v610620

open w902588 IntermediateField Module Set
open scoped NNReal Classical

theorem w700175.v054060 {f : ℝ → ℝ} (hf : Continuous f) {θ : ℝ} (h : f 0 < θ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, (0 : ℝ) < n ∧ f (n : ℝ)⁻¹ < θ := by
  have h1 := ((hf.tendsto 0).comp (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))).eventually (gt_mem_nhds h)
  obtain ⟨n₀, h2⟩ := Filter.eventually_atTop.1 h1
  exact ⟨n₀ + 1, fun n hn => ⟨by exact_mod_cast (by omega : 0 < n), h2 n (by omega)⟩⟩

theorem w129941 : w175367 := by
  intro m d α h
  by_contra! hc
  obtain ⟨n₀, h1⟩ := w700175.v054060 (f := fun x => α * (1 + m * x) ^ m) (by fun_prop)
    (θ := (m.factorial * d : ℕ)) (by simpa only [mul_zero, add_zero, one_pow, mul_one, Nat.cast_lt] using hc)
  obtain ⟨p, hp, h2⟩ := h n₀
  obtain ⟨h3, h4⟩ := h1 p hp
  have h5 : m.factorial * d * p ^ m ≤ α * (p + m) ^ m := by
    have := Nat.descFactorial_le_pow (p + m) m
    rw [Nat.descFactorial_eq_factorial_mul_choose] at this
    nlinarith [Nat.mul_le_mul_left m.factorial h2, Nat.mul_le_mul_left α this]
  have w911673 : (1 + m * (p : ℝ)⁻¹) = (p + m) / p := by field_simp
  rw [w911673, div_pow, ← mul_div_assoc, div_lt_iff₀ (pow_pos h3 m)] at h4
  exact absurd h5 (not_le.2 (by exact_mod_cast h4))

end w439130.w034418.v610620
