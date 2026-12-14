import Mathlib
set_option autoImplicit false
noncomputable section
namespace w581521.w243304.w339835

theorem w501802 {G B ι : Type} [Group G] [Fintype G] [DecidableEq G] [CommRing B] [MulSemiringAction G B] [Fintype ι] {a b : ι → B} {μ : B}
    (h : ∀ g : G, ∑ i, a i * g • b i = if g = 1 then μ else 0) (f : B) : ∃ t : ι × ι → B, (∀ (g : G) i, g • t i = t i) ∧
      ∀ (L : Type) [CommRing L] (φ ψ : B →+* L), (∀ i, ψ (t i) = φ (t i)) → ψ μ = φ μ →
        φ μ * (∑ i, ψ (a i) * φ (b i)) * (ψ f - φ f) = 0 := by
  have k : ∀ {a b : ι → B}, (∀ g : G, ∑ i, a i * g • b i = if g = 1 then μ else 0) → ∀ u, μ * u = ∑ j, a j * ∑ g : G, g • (b j * u) :=
    fun h u => by
      simp only [Finset.mul_sum, smul_mul', ← mul_assoc]
      rw [Finset.sum_comm]
      simp [← Finset.sum_mul, h]
  have h' : ∀ g : G, ∑ i, b i * g • a i = if g = 1 then μ else 0 := fun g => by
    have := congrArg (g • ·) (h g⁻¹)
    simp only [Finset.smul_sum, smul_mul', smul_inv_smul, inv_eq_one] at this
    simp only [mul_comm (b _), this]
    split_ifs with e <;> simp [e]
  refine ⟨fun i => ∑ g : G, g • (a i.1 * b i.2 * f), fun g i => ?_, fun L _ φ ψ e m => ?_⟩
  · rw [Finset.smul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun _ => (mul_smul ..).symm
  have e1 : ∀ i, φ μ * (ψ (a i) * φ (b i)) * ψ f = ∑ j, ψ (a j) * φ (b i) * φ (∑ g : G, g • (a i * b j * f)) := fun i => by
    have := congrArg (ψ · * φ (b i)) (k h (a i * f))
    simp only [map_mul, map_sum ψ _ (Finset.univ (α := ι)), m, Finset.sum_mul] at this
    refine .trans (by ring) (this.trans (Finset.sum_congr rfl fun j _ => ?_))
    rw [← e (i, j), mul_right_comm, mul_left_comm (b j), ← mul_assoc (a i)]
  have e2 : ∀ j, φ μ * (ψ (a j) * φ (b j)) * φ f = ∑ i, ψ (a j) * φ (b i) * φ (∑ g : G, g • (a i * b j * f)) := fun j => by
    have := congrArg (ψ (a j) * φ ·) (k h' (b j * f))
    simp only [map_mul, map_sum φ _ (Finset.univ (α := ι)), Finset.mul_sum (Finset.univ (α := ι))] at this
    refine .trans (by ring) (this.trans (Finset.sum_congr rfl fun i _ => ?_))
    rw [mul_assoc, mul_assoc]
  rw [mul_sub, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_congr rfl fun i _ => e1 i, Finset.sum_congr rfl fun i _ => e2 i,
    Finset.sum_comm, sub_self]

theorem den {L : Type} [Field L] [CharZero L] {c : L} (h : IsAlgebraic ℚ c) : ∃ N : ℕ, 0 < N ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N →
    ∀ V : ValuationSubring L, V.valuation p < 1 → c ∈ V := by
  obtain ⟨n, n0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ L).2 h).exists_integral_multiple
  refine ⟨n.natAbs, Int.natAbs_pos.2 n0, fun p hp d V l => ?_⟩
  obtain ⟨u, e⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (i.tower_top (A := V))
  obtain ⟨x, y, b⟩ := (Nat.prime_iff_prime_int.1 hp).irreducible.coprime_iff_not_dvd.2 (mt Int.natCast_dvd.1 d)
  have b' : (x * p + y * n : L) = 1 := by exact_mod_cast b
  have : V.valuation (1 - p * x) = 1 := V.valuation.map_one_sub_of_lt ((map_mul ..).trans_lt
    (mul_lt_one_of_lt_of_le l ((V.valuation_le_one_iff _).2 (intCast_mem V x))))
  rw [← V.valuation_le_one_iff, ← one_mul (V.valuation c), ← this, ← map_mul, this, V.valuation_le_one_iff,
    show (1 - p * x) * c = y * u by rw [show (u : L) = _ from e, zsmul_eq_mul, ← b']; ring]
  exact mul_mem (intCast_mem V y) u.2

end w581521.w243304.w339835
