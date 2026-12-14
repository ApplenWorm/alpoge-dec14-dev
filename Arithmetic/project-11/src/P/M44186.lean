import P.M74285
import P.M94947

open scoped NNReal
noncomputable section
namespace w439130.E.w999802
open w357961 w357961.w080701 w903466 v767560

namespace w682060

variable {p : ℕ} [Fact p.Prime] [NeZero p] {w103826 : w630197 p} {n : ℕ} {lam η : ℝ}

theorem w263715 (S : w379801 w103826 n lam η) (r : w103826.M.F) {e : ℝ} {y : S.W.M.F}
    (hy : dist r (S.v133105 y) ≤ e) : w248633 {v : S.W.M.F | dist r (S.v133105 v) ≤ e} := by
  have iso : Isometry S.v133105 := w322504.w483992 S.φ S.w553964
  refine ⟨isClosed_le (continuous_const.dist iso.continuous) continuous_const, ?_, y, hy⟩
  intro a ha b hb t ht
  simp only [Set.mem_ofPred_eq] at ha hb ⊢
  rw [w318740 iso a b ht]
  have cn := w773463 (S.v133105 a) (S.v133105 b) r ht
  have e0 : 0 ≤ e := dist_nonneg.trans ha
  have sq : dist r (w281695 (S.v133105 a) (S.v133105 b) t) ^ 2 ≤ e ^ 2 := by
    have w537118 := pow_le_pow_left₀ dist_nonneg ha 2
    have w582664 := pow_le_pow_left₀ dist_nonneg hb 2
    have cross : 0 ≤ t * (1 - t) * dist (S.v133105 a) (S.v133105 b) ^ 2 :=
      mul_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) (sq_nonneg _)
    nlinarith [ht.1, ht.2]
  exact (pow_le_pow_iff_left₀ dist_nonneg e0 two_ne_zero).1 sq

end w682060

theorem w368183 : w682060 := by
  intro p _ _ w103826 n lam η e Γ Δ S Z T y r w512847 hT hy h
  obtain ⟨I, hI⟩ := w512847
  obtain ⟨J, w513829⟩ := hT
  have one : dist r (S.v133105 y) ≤ e := by simpa using h 1 rfl
  exact w894829.w485007 (I₀ := ∅) (Finset.disjoint_empty_right (I ∪ J))
    (hI.mono (by simp)) ((hy.w658189 w513829).mono Finset.subset_union_right)
    (w682060.w263715 S r one) fun g _ hg _ _ => h g hg

end w439130.E.w999802
