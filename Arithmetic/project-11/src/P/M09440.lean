import P.M53904

open MvPolynomial w357961.w560388.w846893

namespace w439130.w286904

theorem w199531 {σ : Type*} (s : ℤ) (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => s * (w v : ℤ)) a = s * Finsupp.weight w a := by
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_left_comm]

theorem w603836 (p : ℕ) {m : ℕ} (b : v174850 (w158898 2 (m + 1))) :
    w731930 p b 0 + w731930 p b 1 = w295993.wt p b := by
  simp only [w731930, w295993.wt, Finsupp.weight_apply, Finsupp.sum, ← Finset.sum_add_distrib,
    ← smul_add]
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 1
  rcases Fin.exists_fin_two.mp ⟨v.1.1, rfl⟩ with h | h <;> simp [h]

variable {p : ℕ} {K : Type} [Field K] {m : ℕ}

theorem w275981 {u ω : v973332 (w158898 2 (m + 1)) → ℤ}
    {z : w300491 p (Fin 2) (v129527 K (w158898 2 (m + 1)))}
    (hz : ∀ v : v973332 (w158898 2 (m + 1)), (z v.1.1).coeff v.1.2 ∈ (w548559.w178168 K u).F (ω v))
    (a : v174850 (w158898 2 (m + 1))) :
    ∀ b ∈ (ev K _ z (monomial a 1)).support, Finsupp.weight u b ≤ Finsupp.weight ω a := by
  refine w548559.w731466.1 (w548559.w560912.v912193 _ (fun r => ?_) ω _ _ _ (fun v _ => hz v) fun b hb => ?_)
  · rw [algebraMap_eq]
    exact w548559.w789809 u r
  · rw [Finset.mem_singleton.1 (support_monomial_subset hb)]

theorem w706232 {ι : Type} {dep : ι → ℕ} (l : ι) {u : v973332 dep → ℤ} {c : ℕ → ℤ}
    (hc : 0 ≤ c 0) (hle : ∀ j (hj : j < dep l), 0 < j → u ⟨(l, j), hj⟩ ≤ c j) (j : ℕ) :
    (w548559.w261492 p (w317477 p dep K l).coeff).coeff j ∈ (w548559.w178168 K u).F (c j) := by
  simp only [w548559.w261492, w317477, WittVector.coeff_mk]
  split_ifs with w095346 hj
  · subst w095346
    exact w548559.w957124 u hc (w548559.w178168 K u).one
  · exact w548559.w957124 u (hle j hj (Nat.pos_of_ne_zero w095346)) (w548559.w901833 u _)
  · exact zero_mem _

end w439130.w286904
