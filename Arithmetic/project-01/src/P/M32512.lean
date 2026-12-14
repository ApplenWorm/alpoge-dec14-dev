import Mathlib

namespace w217432.w759631

open Filter Height

theorem w529315 {F : Type*} [NormedField F] [IsUltrametricDist F] {x : F}
    (hx : IsIntegral ℤ x) : ‖x‖ ≤ 1 := by
  have := (Valuation.integer.integers (NormedField.valuation (K := F))).mem_of_integral
    (hx.tower_top)
  exact_mod_cast (Valuation.mem_integer_iff _ _).1 this

theorem w445565 (p : ℕ) [hp : Fact p.Prime] {d : ℤ} (h0 : d ≠ 0) (h : d.natAbs < p) :
    ‖(d : PadicAlgCl p)‖ = 1 := by
  rw [← map_intCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap',
    Padic.norm_intCast_eq_one_iff, Int.isCoprime_iff_gcd_eq_one]
  exact ((Nat.Prime.coprime_iff_not_dvd hp.out).2
    (Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.2 h0) h)).symm

theorem w785717 {M : Type} [Field M] [NumberField M] (z : M) :
    ∀ᶠ m in atTop, ∀ (q : ℕ) [Fact q.Prime], m < q → ∀ ι : M →+* PadicAlgCl q, ‖ι z‖ ≤ 1 := by
  have hz : IsAlgebraic ℤ z :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ M).2 (Algebra.IsAlgebraic.isAlgebraic z)
  obtain ⟨d, hd, hi⟩ := hz.exists_integral_multiple
  filter_upwards [eventually_ge_atTop d.natAbs] with m hm q _ hq ι
  have := w529315 (hi.map ι.toIntAlgHom)
  rw [map_zsmul, zsmul_eq_mul, norm_mul, w445565 q hd (by omega), one_mul] at this
  exact this

end w217432.w759631
