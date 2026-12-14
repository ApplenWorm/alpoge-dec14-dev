module
public import P.M44444

@[expose] public section

noncomputable section
namespace w439130.w611278.w960669.w774522
open MvPolynomial w439130.V.w618655

private def w650267 {κ ι : Type} (φ : κ → ι) (a : ι) (N : ℕ) (P : MvPolynomial κ ℤ) : MvPolynomial ι ℤ :=
  ∑ m ∈ P.support, X a ^ (N - m.degree) * rename φ (monomial m (P.coeff m))

private lemma w566088 {κ ι : Type} (φ : κ → ι) (a : ι) (P : MvPolynomial κ ℤ) :
    (w650267 φ a P.totalDegree P).IsHomogeneous P.totalDegree := by
  refine IsHomogeneous.sum _ _ _ fun m hm => ?_
  have hd : m.degree ≤ P.totalDegree := le_totalDegree hm
  have h := ((isHomogeneous_X ℤ a).pow (P.totalDegree - m.degree)).mul
    (IsHomogeneous.rename_isHomogeneous (f := φ) (isHomogeneous_monomial (d := m) (P.coeff m) rfl))
  convert h using 1
  omega

private lemma w919804 {κ ι : Type} (φ : κ → ι) (a : ι) (e : ℕ) (m : κ →₀ ℕ) (c : ℤ)
    (m' : ι →₀ ℕ) : ((X a ^ e * rename φ (monomial m c)).coeff m').natAbs ≤ c.natAbs := by
  classical
  rw [rename_monomial, X_pow_eq_monomial, monomial_mul, one_mul, coeff_monomial]
  split_ifs <;> simp

private lemma w454814 {κ ι : Type} [DecidableEq ι] (φ : κ → ι) (a : ι) (N : ℕ)
    (P : MvPolynomial κ ℤ) : ∀ j ∈ (w650267 φ a N P).vars, j = a ∨ j ∈ Set.range φ := by
  intro j hj
  obtain ⟨m, -, hm⟩ := Finset.mem_biUnion.mp (vars_sum_subset _ _ hj)
  rcases Finset.mem_union.mp (vars_mul _ _ hm) with h | h
  · left
    have := vars_pow (X a : MvPolynomial ι ℤ) _ h
    rwa [vars_X, Finset.mem_singleton] at this
  · right
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp (vars_rename _ _ h)
    exact ⟨k, rfl⟩

private lemma w197166 {κ ι : Type} (φ : κ → ι) (a : ι) (N : ℕ) (P : MvPolynomial κ ℤ)
    {A : Type} [CommRing A] (z : ι → A) (hz : z a = 1) :
    aeval z (w650267 φ a N P) = aeval (z ∘ φ) P := by
  conv_rhs => rw [← P.support_sum_monomial_coeff]
  simp only [w650267, map_sum, map_mul, map_pow, aeval_X, hz, one_pow, one_mul, aeval_rename]

private lemma w710492 {κ ι : Type} (φ : κ → ι) (hφ : Function.Injective φ) (a : ι)
    (ha : ∀ k, φ k ≠ a) (N : ℕ) (P : MvPolynomial κ ℤ) {A : Type} [CommRing A] (z : ι → A) (hz : z a = 1)
    (k : κ) : aeval z (pderiv (φ k) (w650267 φ a N P)) = aeval (z ∘ φ) (pderiv k P) := by
  conv_rhs => rw [← P.support_sum_monomial_coeff]
  have h0 : pderiv (φ k) (X a : MvPolynomial ι ℤ) = 0 := pderiv_X_of_ne (ha k).symm
  have hp : ∀ n : ℕ, pderiv (φ k) (X a ^ n : MvPolynomial ι ℤ) = 0 := fun n => by
    rw [Derivation.leibniz_pow, h0, smul_zero, smul_zero]
  simp only [w650267, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Derivation.leibniz, hp, smul_zero, add_zero, pderiv_rename hφ, smul_eq_mul, map_mul, map_pow, aeval_X, hz,
    one_pow, one_mul, aeval_rename]

public theorem w000605 : w089526 := by
  intro κ ι _ φ a hφ ha g P hP
  refine ⟨w650267 φ a P.totalDegree P, ⟨_, w566088 φ a P⟩,
    (w566088 φ a P).totalDegree_le.trans hP.1, fun m' => ?_, w454814 φ a _ P,
    fun A _ z hz => ⟨w197166 φ a _ P z hz, w710492 φ hφ a ha _ P z hz⟩⟩
  calc ((w650267 φ a P.totalDegree P).coeff m').natAbs
      ≤ ∑ m ∈ P.support, ((X a ^ (P.totalDegree - m.degree) * rename φ
          (monomial m (P.coeff m))).coeff m').natAbs := by
        rw [w650267, coeff_sum]; exact Int.natAbs_sum_le _ _
    _ ≤ ∑ m ∈ P.support, (P.coeff m).natAbs :=
        Finset.sum_le_sum (f := fun m => ((X a ^ (P.totalDegree - m.degree) * rename φ
          (monomial m (P.coeff m))).coeff m').natAbs) fun m _ => w919804 φ a _ m _ m'
    _ ≤ 2 ^ g := hP.2

end w439130.w611278.w960669.w774522
