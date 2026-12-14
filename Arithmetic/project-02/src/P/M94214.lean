module
public import P.M51105

@[expose] public section

noncomputable section
namespace w387988.w607049.w782690
open MvPolynomial w439130.V.w618655

private lemma w799126 {F : Type} [Field F] (v : AbsoluteValue F ℝ) (c : ℤ) :
    v (c : F) ≤ (c.natAbs : ℝ) := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg c <;> simpa using v.apply_nat_le_self n

private lemma w459181 {σ F : Type} [Field F] (v : AbsoluteValue F ℝ) (u : σ → F) {R : ℝ}
    (hR : 1 ≤ R) (hu : ∀ i, v (u i) ≤ R) {g : ℕ} (d : σ →₀ ℕ) (hd : (d.sum fun _ e => e) ≤ g) :
    v (∏ i ∈ d.support, u i ^ d i) ≤ R ^ g := by
  rw [map_prod]
  calc ∏ i ∈ d.support, v (u i ^ d i) ≤ ∏ i ∈ d.support, R ^ d i :=
        Finset.prod_le_prod₀ (fun i _ => v.nonneg _)
          (fun i _ => by rw [map_pow]; exact pow_le_pow_left₀ (v.nonneg _) (hu i) _)
    _ = R ^ (d.sum fun _ e => e) := by rw [Finset.prod_pow_eq_pow_sum]; rfl
    _ ≤ R ^ g := pow_le_pow_right₀ hR hd

theorem w908925 {σ F : Type} [Field F] (v : AbsoluteValue F ℝ) {g : ℕ} {P : MvPolynomial σ ℤ}
    (hP : v992012 g P) (u : σ → F) {R : ℝ} (hR : 1 ≤ R) (hu : ∀ i, v (u i) ≤ R) :
    v (aeval u P) ≤ 2 ^ g * R ^ g := by
  rw [aeval_def, eval₂_eq]
  calc v (∑ d ∈ P.support, algebraMap ℤ F (P.coeff d) * ∏ i ∈ d.support, u i ^ d i)
        ≤ ∑ d ∈ P.support, v (algebraMap ℤ F (P.coeff d) * ∏ i ∈ d.support, u i ^ d i) :=
          v.sum_le _ _
    _ ≤ ∑ d ∈ P.support, ((P.coeff d).natAbs : ℝ) * R ^ g := by
        refine Finset.sum_le_sum fun d hd => ?_
        rw [map_mul, algebraMap_int_eq, eq_intCast]
        exact mul_le_mul (w799126 v _)
          (w459181 v u hR hu d ((le_totalDegree hd).trans hP.1)) (v.nonneg _)
          (Nat.cast_nonneg _)
    _ = ((∑ d ∈ P.support, (P.coeff d).natAbs : ℕ) : ℝ) * R ^ g := by
        rw [← Finset.sum_mul]
        push_cast
        rfl
    _ ≤ 2 ^ g * R ^ g := by
        gcongr
        exact_mod_cast hP.2

theorem w843095 {σ F : Type} [Field F] (v : AbsoluteValue F ℝ)
    (w573381 : IsNonarchimedean v) {g : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 g P) (u : σ → F) {R : ℝ}
    (hR : 1 ≤ R) (hu : ∀ i, v (u i) ≤ R) :
    v (aeval u P) ≤ R ^ g := by
  rw [aeval_def, eval₂_eq]
  refine Finset.sum_induction _ (fun x => v x ≤ R ^ g)
    (fun a b ha hb => (w573381 a b).trans (max_le ha hb))
    (by simp [pow_nonneg (zero_le_one.trans hR)]) ?_
  intro d hd
  rw [map_mul, algebraMap_int_eq, eq_intCast]
  calc v (P.coeff d : F) * v (∏ i ∈ d.support, u i ^ d i) ≤ 1 * R ^ g :=
        mul_le_mul (w573381.apply_intCast_le_one (by simp) (by simp) (by simp))
          (w459181 v u hR hu d ((le_totalDegree hd).trans hP.1)) (v.nonneg _) zero_le_one
    _ = R ^ g := one_mul _

end w387988.w607049.w782690
