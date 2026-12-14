module
public import P.M18146

@[expose] public section

namespace w387988

private theorem w991348 (W : WeierstrassCurve ℤ)
    (h : IsCoprime W.Δ W.c₄) : w445573 W = ∏ q ∈ W.Δ.natAbs.primeFactors, q := by
  unfold w445573 w537826
  refine Finset.prod_congr rfl fun q hq => ?_
  obtain ⟨hprime, hdvd, -⟩ := Nat.mem_primeFactors.mp hq
  have hnot : ¬ (q : ℤ) ∣ W.c₄ := fun hc => by
    have hunit : IsUnit (q : ℤ) := h.isUnit_of_dvd' (Int.natCast_dvd.mpr hdvd) hc
    have w313712 : q = 1 := by simpa using Int.isUnit_iff_natAbs_eq.mp hunit
    exact hprime.one_lt.ne' w313712
  simp [hnot]

theorem w608798 : w444308 := by
  intro w703397 K hK w188020 W p hΔ hcop hN hp w692786
  have w500537 : 3 ^ 350 * K ^ 7 ≤ w445573 W := by
    rwa [w991348 W hcop]
  obtain ⟨e, ⟨hinj, hrange⟩, w779677⟩ := w703397.2 K hK w188020 W p hΔ hcop w500537 hp w692786
  refine ⟨e, hinj, hrange, fun g => ?_⟩
  obtain ⟨σ, hσ⟩ := w779677 g
  refine ⟨σ.toRingEquiv, fun v => ?_⟩
  rw [← hσ v]
  rfl

end w387988
