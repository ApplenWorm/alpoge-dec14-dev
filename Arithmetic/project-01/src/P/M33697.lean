module
public import P.M53709

@[expose] public section

noncomputable section
namespace w439130.v875870.w370858
open w439130.v875870 w439130.v875870.w667230 w439130.V Module

variable {k : Type} [Field k] {V : w667230 k}

variable (A : V.v211053)

theorem w759254 (hC : w478902) {ι : Type} (U : ι → V.X.affineOpens) (hU : ∀ x, ∃ i, x ∈ (U i).1)
    (a : ι → V.K) (ha : ∀ i, A.w660656 (U i) (a i)) (y : V.K) {m j : ℕ} (hj : j ≤ m) {f : V.K}
    (hf : A.w884518 m f) :
    w738815 k (Sum.elim (fun i => (a i)⁻¹) fun _ : Unit => y) (2 * m) (y ^ j * f) := by
  intro O hO B hB hb
  obtain ⟨x, hx⟩ := hC k V O hO
  obtain ⟨i, hi⟩ := hU x
  have hu := ha i x hi
  have hai : a i ≠ 0 := fun h => hu.1 (by rw [h, zero_div])
  have hreg : f * A.eqn x ^ m * (a i / A.eqn x) ^ m ∈ w461946 x :=
    (w461946 x).mul_mem (hf x) ((w461946 x).pow_mem hu.2.1 m)
  have heq : f * A.eqn x ^ m * (a i / A.eqn x) ^ m = f * a i ^ m := by
    rw [div_pow, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero m (A.w707000 x))]
  rw [heq] at hreg
  have h1 : O.valuation (f * a i ^ m) ≤ 1 := (O.valuation_le_one_iff _).2 (hx _ hreg)
  have w457028 : O.valuation (a i)⁻¹ ≤ B := hb (Sum.inl i)
  have hy : O.valuation y ≤ B := hb (Sum.inr ())
  have hfB : O.valuation f ≤ B ^ m := by
    have hf' : f = f * a i ^ m * ((a i)⁻¹) ^ m := by
      rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hai, one_pow, mul_one]
    rw [hf', map_mul, map_pow]
    calc O.valuation (f * a i ^ m) * O.valuation (a i)⁻¹ ^ m ≤ 1 * B ^ m :=
          mul_le_mul' h1 (pow_le_pow_left₀ zero_le w457028 m)
      _ = B ^ m := one_mul _
  rw [map_mul, map_pow, two_mul, pow_add]
  exact mul_le_mul' ((pow_le_pow_left₀ zero_le hy j).trans (pow_le_pow_right₀ hB hj)) hfB

end w439130.v875870.w370858
