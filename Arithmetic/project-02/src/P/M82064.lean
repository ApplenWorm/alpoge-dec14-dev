import P.M83199

noncomputable section

open NumberField MvPolynomial Module
open scoped LaurentSeries

namespace w439130.w705092.w151119.w719750
open w541206

theorem w587709 {δ : ℕ} {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (hΔ : w900539 δ Δ) {K : Type} [Field K]
    (a : K) (G : w042895 K) : v080867 Δ (C a * G) = a ^ (3 * (δ - 1) ^ 2) * v080867 Δ G := by
  unfold v080867
  have hc : (fun m => (C a * G).coeff m) = fun m => a * G.coeff m := by
    funext m; simp [coeff_C_mul]
  rw [hc]
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have w795580 := hΔ.1 (mem_support_iff.mp hd)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← w795580]
  simp [Finsupp.weight_apply, Finsupp.sum]
  ring

theorem w658568 {δ : ℕ} {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (hδ : 1 ≤ δ) (hΔ : w900539 δ Δ)
    {K : Type} [Field K] [CharZero K] (G : w042895 K) (hG : G.IsHomogeneous δ) (hs : w209013 G) :
    v080867 Δ G ≠ 0 := by
  intro h0
  set L := AlgebraicClosure K
  have w428092 : v080867 Δ (map (algebraMap K L) G) = algebraMap K L (v080867 Δ G) := by
    unfold v080867
    rw [← MvPolynomial.aeval_algebraMap_apply]
    congr 1
  obtain ⟨x, hx, w564680⟩ := ((hΔ.2.2 L (map (algebraMap K L) G) (hG.map _)).1 (by rw [w428092, h0, map_zero]))
  have hpd : ∀ i, (pderiv i G).eval₂ (algebraMap K L) x = 0 := by
    intro i
    have := congrFun w564680 i
    simp only [w466165, Pi.zero_apply] at this
    rw [pderiv_map, aeval_map_algebraMap] at this
    simpa [aeval_def] using this
  apply hx
  refine hs L (algebraMap K L) x ?_ hpd
  have he := congrArg (eval₂ (algebraMap K L) x) hG.sum_X_mul_pderiv
  simp only [eval₂_sum, eval₂_mul, eval₂_X, hpd, mul_zero, Finset.sum_const_zero, nsmul_eq_mul, eval₂_natCast] at he
  have w522544 : (δ : L) ≠ 0 := by exact_mod_cast (show δ ≠ 0 by omega)
  exact (mul_eq_zero.mp he.symm).resolve_left w522544

end w439130.w705092.w151119.w719750
