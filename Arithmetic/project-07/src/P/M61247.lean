module
public import P.M42268
public import P.M90381

@[expose] public section

namespace w387988

variable {L L' : PeriodPair} {s : Finset ℂ}

private lemma w067015 (hs : w464293 L L' s) {t : ℂ} (ht : t ∈ s) :
    -t ∉ L.lattice := fun h ↦ (hs.2.1 t ht).2 (by simpa using neg_mem h)

theorem w110336 (hs : w464293 L L' s) :
    L'.g₂ = L.g₂ + ∑ t ∈ s, (60 * L.weierstrassP t ^ 2 - 5 * L.g₂) := by
  have hsum : ∑ t ∈ s, L.sumInvPow (-t) 4 = ∑ t ∈ s, (L.weierstrassP t ^ 2 - L.g₂ / 12) :=
    Finset.sum_congr rfl fun t ht ↦ by
      rw [w172121 L (w067015 hs ht), L.weierstrassP_neg]
  rw [PeriodPair.g₂, w187428 hs (by norm_num), hsum, mul_add, Finset.mul_sum,
    PeriodPair.g₂]
  congr 1
  exact Finset.sum_congr rfl fun t _ ↦ by ring

theorem w143140 (hs : w464293 L L' s) :
    L'.g₃ = L.g₃ + ∑ t ∈ s, (140 * L.weierstrassP t ^ 3 - 21 * L.g₂ * L.weierstrassP t -
      14 * L.g₃) := by
  have hsum : ∑ t ∈ s, L.sumInvPow (-t) 6 =
      ∑ t ∈ s, (L.weierstrassP t ^ 3 - 3 / 20 * L.g₂ * L.weierstrassP t - L.g₃ / 10) :=
    Finset.sum_congr rfl fun t ht ↦ by
      rw [w978601 L (w067015 hs ht), L.weierstrassP_neg]
  rw [PeriodPair.g₃, w187428 hs (by norm_num), hsum, mul_add, Finset.mul_sum,
    PeriodPair.g₃]
  congr 1
  exact Finset.sum_congr rfl fun t _ ↦ by ring

end w387988
