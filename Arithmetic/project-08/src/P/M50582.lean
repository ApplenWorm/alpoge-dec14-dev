module
public import P.M24373

@[expose] public section

namespace w387988.w875162.w287950

theorem w187639 : w106238 := by
  intro hS hC Λ Λ' p t z hmem hdist hz
  rw [← (hS Λ' z hz).tsum_eq, tsum_mul_left, hC Λ Λ' p t z hmem hdist, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have w579332 : z - k * t ∉ Λ.lattice := fun h => hz ((hmem z).2 ⟨k, Finset.mem_range.1 hk, h⟩)
  rw [← (hS Λ (z - k * t) w579332).tsum_eq, tsum_mul_left]

end w387988.w875162.w287950
