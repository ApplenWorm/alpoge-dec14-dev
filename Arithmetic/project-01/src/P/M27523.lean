import P.M98206
import P.M05632
import P.M58490
import P.M93614
import P.M46760
import P.M74613
import P.M39862
import P.M62061
import P.M95339

namespace w217432.w554128

open v791991
variable {p : ℕ} [Fact p.Prime]

theorem w057040 (n : ℕ) : ‖(n : PadicAlgCl p)‖ = ‖(n : ℚ_[p])‖ := by
  rw [← PadicAlgCl.norm_extends]; simp

theorem w832729 {M : Type} [Field M] [NumberField M] (z : M) :
    ∃ m, ∀ (q : ℕ) [Fact q.Prime], m < q → ∀ ι : M →+* PadicAlgCl q, ‖ι z‖ ≤ 1 := by
  obtain ⟨d, hd, h⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ M).2
    (Algebra.IsAlgebraic.isAlgebraic z)).exists_integral_multiple
  refine ⟨d.natAbs, fun q _ hq ι => ?_⟩
  have h1 : IsIntegral (Valued.v : Valuation (PadicAlgCl q) NNReal).integer (ι (d • z)) :=
    (map_isIntegral_int ι h).tower_top
  have h2 : ‖ι (d • z)‖₊ ≤ 1 := (Valuation.integer.integers _).mem_of_integral h1
  have h3 : ‖(d : PadicAlgCl q)‖ = 1 := by
    have : ‖(d.natAbs : PadicAlgCl q)‖ = 1 := by
      rw [w057040, Padic.norm_natCast_eq_one_iff]
      exact Nat.coprime_of_lt_prime (by simpa using hd) hq Fact.out
    rcases Int.natAbs_eq d with e | e <;> rw [e] <;> simpa using this
  have h4 : ‖ι (d • z)‖ ≤ 1 := h2
  rwa [zsmul_eq_mul, map_mul, map_intCast, norm_mul, h3, one_mul] at h4

theorem w095017 {M : Type} [Field M] [NumberField M] {z : M} (hz : z ≠ 0) :
    ∃ m, ∀ (q : ℕ) [Fact q.Prime], m < q → w117724 q z := by
  obtain ⟨a, ha⟩ := w832729 z
  obtain ⟨b, hb⟩ := w832729 z⁻¹
  refine ⟨a + b, fun q _ hq ι => v241572 (ha q (by omega) ι) (hb q (by omega) ι) ?_⟩
  rw [← map_mul, mul_inv_cancel₀ hz, map_one, norm_one]

end w217432.w554128
