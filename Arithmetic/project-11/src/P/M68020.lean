import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic

section

noncomputable section

namespace w403962.w179356.w735150
open Polynomial

theorem w239249 {p q : ℚ[X]} (hp : p.Monic) (hq : q.Monic) (hd : p.natDegree = q.natDegree)
    (h : ∀ i < p.natDegree, p.coeff i = q.coeff i) : p = q := by
  ext i
  rcases lt_trichotomy i p.natDegree with hi | rfl | hi
  · exact h i hi
  · rw [hp.coeff_natDegree, hd, hq.coeff_natDegree]
  · rw [coeff_eq_zero_of_natDegree_lt hi, coeff_eq_zero_of_natDegree_lt (hd ▸ hi)]

theorem w498293 (p : ℚ[X]) : (p.aroots ℂ).toFinset.card ≤ p.natDegree :=
  (Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_map_le)

end w403962.w179356.w735150

end

end
