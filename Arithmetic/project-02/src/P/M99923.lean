import P.M09847

noncomputable section

namespace w439130.w893729.v010040

open Module w902588 NumberField w848704 Polynomial Val
open scoped NNReal Classical

theorem w460509 : w888355 := by
  intro T K _ _ _ X s b hb β N w hN h1 c ρ hρ μ hμ θ φ ψ a a' w010263 hθ p1 p2 w042049 w182631
  obtain ⟨f, rfl⟩ : ∃ f, φ = f * θ ^ w := ⟨_, (div_mul_cancel₀ φ (pow_ne_zero _ w010263)).symm⟩
  obtain ⟨f', rfl⟩ : ∃ f, ψ = f * θ ^ w := ⟨_, (div_mul_cancel₀ ψ (pow_ne_zero _ w010263)).symm⟩
  rw [mul_div_cancel_right₀ _ (pow_ne_zero _ w010263)] at p1 p2 w042049 w182631
  lift ρ to ℝ≥0 using hρ.le
  have key : ∀ f f' a, μ f ≤ 1 → μ (f' - algebraMap w687479 K a) < 1 → μ (f * X.D f') < ρ⁻¹ := fun f f' a h h' => by
    have := T.w050328 w687479 K X s b hb β N hN c ρ hρ μ hμ (f' - algebraMap w687479 K a)
    rw [h1, map_sub, X.D.map_algebraMap, sub_zero, NNReal.coe_one, one_pow, one_mul] at this
    rw [map_mul, ← one_mul ρ⁻¹]
    exact (mul_le_of_le_one_left' h).trans_lt ((lt_mul_inv_iff₀ hρ).mpr (lt_of_le_of_lt (mod_cast this) h'))
  have h2 := μ.map_sub_lt (key f f' a' p1 w182631) (key f' f a p2 w042049)
  rw [← one_mul ρ⁻¹, lt_mul_inv_iff₀ (show 0 < ρ from hρ)] at h2
  have e : f * θ ^ w * X.D (f' * θ ^ w) - f' * θ ^ w * X.D (f * θ ^ w) = θ ^ (2 * w) * (f * X.D f' - f' * X.D f) := by
    simp only [X.D.leibniz, smul_eq_mul]
    ring
  have h3 : (μ θ * ρ) ^ (2 * w) ≤ 1 := pow_le_one' (mod_cast hθ) _
  rw [e, map_mul, map_pow]
  exact_mod_cast lt_of_eq_of_lt (by ring) ((mul_le_of_le_one_left' h3).trans_lt h2)

end w439130.w893729.v010040
