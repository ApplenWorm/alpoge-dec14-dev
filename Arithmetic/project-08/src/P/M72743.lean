module
public import P.M49856

@[expose] public section

namespace w387988

open IsDedekindDomain NumberField PowerSeries

private lemma w927629 {K : Type} [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) {f g : K⟦X⟧} (hf : ∀ n, w.valuation K (coeff n f) ≤ 1)
    (hg : ∀ n, w.valuation K (coeff n g) ≤ 1) (n : ℕ) :
    w.valuation K (coeff n (f * g)) ≤ 1 := by
  rw [coeff_mul]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [map_mul]
  exact mul_le_one' (hf _) (hg _)

private lemma w883729 {K : Type} [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) {f : K⟦X⟧} (hf : ∀ n, w.valuation K (coeff n f) ≤ 1)
    (m n : ℕ) : w.valuation K (coeff n (f ^ m)) ≤ 1 := by
  induction m generalizing n with
  | zero =>
    rw [pow_zero, coeff_one]
    split_ifs <;> simp
  | succ m ih =>
    rw [pow_succ]
    exact w927629 w ih hf n

private lemma w780516 {K : Type} [Field K] (k : ℕ) (U F : K⟦X⟧) (n : ℕ) :
    coeff (k * n) (Polynomial.aeval (X ^ k * U) (trunc (n + 1) F)) =
      ∑ m ∈ Finset.range n, coeff m F * coeff (k * n - k * m) (U ^ m) +
        coeff n F * constantCoeff U ^ n := by
  rw [Polynomial.aeval_eq_sum_range' (natDegree_trunc_lt F n), map_sum, Finset.sum_range_succ]
  congr 1
  · refine Finset.sum_congr rfl fun m hm => ?_
    have hm' : m < n := Finset.mem_range.mp hm
    rw [coeff_trunc, ite_eq_left (by omega), coeff_smul, mul_pow, ← pow_mul, coeff_X_pow_mul',
      ite_eq_left (Nat.mul_le_mul_left k hm'.le), smul_eq_mul]
  · rw [coeff_trunc, ite_eq_left (by omega), coeff_smul, mul_pow, ← pow_mul, coeff_X_pow_mul',
      ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff_apply, map_pow, smul_eq_mul]

theorem w865281 {K : Type} [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) {k : ℕ} (hk : 0 < k) {S U F G : K⟦X⟧} (hS : S = X ^ k * U)
    (hU : ∀ n, w.valuation K (coeff n U) ≤ 1) (w416294 : w.valuation K (constantCoeff U) = 1)
    (hG : ∀ n, w.valuation K (coeff n G) ≤ 1)
    (hdvd : ∀ μ, X ^ (k * μ) ∣ G - Polynomial.aeval S (trunc μ F)) :
    ∀ n, w.valuation K (coeff n F) ≤ 1 := by
  subst hS
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h0 : coeff (k * n) (G - Polynomial.aeval (X ^ k * U) (trunc (n + 1) F)) = 0 :=
      X_pow_dvd_iff.mp (hdvd (n + 1)) _ (by rw [mul_add_one]; omega)
    rw [map_sub, w780516 k] at h0
    have w036682 : coeff n F * constantCoeff U ^ n =
        coeff (k * n) G - ∑ m ∈ Finset.range n, coeff m F * coeff (k * n - k * m) (U ^ m) := by
      linear_combination (-1 : K) * h0
    have hle : w.valuation K (coeff n F * constantCoeff U ^ n) ≤ 1 := by
      rw [w036682]
      refine Valuation.map_sub_le _ (hG _) (Valuation.map_sum_le _ fun m hm => ?_)
      rw [map_mul]
      exact mul_le_one' (ih m (Finset.mem_range.mp hm)) (w883729 w hU m _)
    rwa [map_mul, map_pow, w416294, one_pow, mul_one] at hle

theorem w659740 {K : Type} [Field K] {S F G : K⟦X⟧}
    (hS : constantCoeff S = 0) (h : PowerSeries.subst S F = G) (μ : ℕ) :
    X ^ μ ∣ G - Polynomial.aeval S (trunc μ F) := by
  have hsub : HasSubst S := HasSubst.of_constantCoeff_zero' hS
  obtain ⟨H, hH⟩ : X ^ μ ∣ F - (trunc μ F : K⟦X⟧) := by
    refine X_pow_dvd_iff.mpr fun m hm => ?_
    rw [map_sub, Polynomial.coeff_coe, coeff_trunc, ite_eq_left hm, sub_self]
  have w356625 : (X : K⟦X⟧) ∣ S := X_dvd_iff.mpr hS
  rw [← h, ← subst_coe hsub, ← subst_sub hsub, hH, subst_mul hsub, subst_pow hsub, subst_X hsub]
  exact Dvd.dvd.mul_right (pow_dvd_pow_of_dvd w356625 μ) _

end w387988
