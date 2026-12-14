module

public import P.M14729
public import P.M29584

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace w357961.w080701
namespace w097391
open w903466 v767560 w904492 v747052.Sub w322504
variable {K : Type} [Field K] {M : w322504.{0} K} {n : ℕ}

abbrev w239076 (K : Type) [Field K] : Type := MvPolynomial (Fin 3) K
def v957874 (l : Fin 3 → K) : w239076 K := ∑ i, MvPolynomial.C (l i) * MvPolynomial.X i
def w340779 (g : Matrix (Fin 3) (Fin 3) K) (m : Fin 3 → ℕ) : w239076 K := ∏ r, v957874 (g r) ^ m r
def v454453 (K : Type) [Field K] (m : Fin 3 → ℕ) : w239076 K := ∏ r, MvPolynomial.X r ^ m r
def w844356 {ι : Type} (f : ι → w239076 K) (n : ℕ) : Matrix (v174850 n) ι K := fun m j =>
  (f j).coeff (Finsupp.equivFunOnFinite.symm m.1)

theorem w814532 (g : Matrix (Fin 3) (Fin 3) K) (n : ℕ) : w491520 g n = w844356 (fun m : v174850 n => w340779 g m.1) n :=
  rfl

theorem w122900 (m : v174850 n) : m.1 0 + m.1 1 + m.1 2 = n := by
  simpa [Fin.sum_univ_three] using (Finset.mem_piAntidiag.1 m.2).1

theorem w011656 (m : Fin 3 → ℕ) : v454453 K m = MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm m) 1 := by
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  simp [v454453]

theorem w233837 (l : Fin 3 → K) : (v957874 l).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => MvPolynomial.isHomogeneous_C_mul_X _ i

theorem w955556 (l : Fin 3 → K) (j : ℕ) : (v957874 l ^ j).IsHomogeneous j := by
  simpa using (w233837 l).pow j

theorem w020630 (g : Matrix (Fin 3) (Fin 3) K) (m : v174850 n) : (w340779 g m.1).IsHomogeneous n := by
  have h := MvPolynomial.IsHomogeneous.prod Finset.univ (fun r => v957874 (g r) ^ m.1 r) m.1
    fun r _ => w955556 (g r) _
  rwa [(Finset.mem_piAntidiag.1 m.2).1] at h

theorem w521575 {F : w239076 K} (hF : F.IsHomogeneous n) :
    F = ∑ m : v174850 n, F.coeff (Finsupp.equivFunOnFinite.symm m.1) • v454453 K m.1 := by
  ext d
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, w011656, MvPolynomial.coeff_monomial, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Equiv.symm_apply_eq]
  by_cases hd : d.degree = n
  · have hm : (d : Fin 3 → ℕ) ∈ Finset.piAntidiag Finset.univ n := by
      simpa [Finsupp.degree_eq_sum] using hd
    rw [Finset.sum_eq_single (⟨d, hm⟩ : v174850 n)
      (fun m _ h => ite_eq_right fun e => h (by exact Subtype.ext e)) (by simp)]
    rw [ite_eq_left (by rfl), Finsupp.equivFunOnFinite_symm_coe]
  · rw [hF.coeff_eq_zero hd]
    refine (Finset.sum_eq_zero fun m _ => ite_eq_right fun e => hd ?_).symm
    have := (Finset.mem_piAntidiag.1 m.2).1
    rw [e] at this
    simpa [Finsupp.degree_eq_sum] using this

theorem w158208 (T : w239076 K →ₗ[K] K) {F : w239076 K} (hF : F.IsHomogeneous n) :
    ∑ m : v174850 n, T (v454453 K m.1) * F.coeff (Finsupp.equivFunOnFinite.symm m.1) = T F := by
  conv_rhs => rw [w521575 hF]
  simp [mul_comm]

theorem w270506 {A : Type} [CommRing A] [Algebra K A] (f : Fin 3 → A) (m : Fin 3 → ℕ) :
    MvPolynomial.aeval f (v454453 K m) = ∏ r, f r ^ m r := by
  simp [v454453]

theorem w482901 (γ : Matrix (Fin 3) (Fin 3) K) (l : Fin 3 → K) :
    MvPolynomial.aeval (fun r => v957874 (γ r)) (v957874 l) = v957874 (Matrix.vecMul l γ) := by
  simp only [v957874, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq,
    Matrix.vecMul, dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem w050379 (g γ : Matrix (Fin 3) (Fin 3) K) (n : ℕ) : w491520 (g * γ) n = w491520 γ n * w491520 g n := by
  ext m m'
  have h := w158208 ((MvPolynomial.lcoeff K (Finsupp.equivFunOnFinite.symm m.1)) ∘ₗ
    (MvPolynomial.aeval fun r => v957874 (γ r)).toLinearMap) (w020630 g m')
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, w270506, MvPolynomial.lcoeff_apply] at h
  refine Eq.trans ?_ h.symm
  simp only [w340779, map_prod, _root_.map_pow, w482901]
  rfl

theorem w954805 (n : ℕ) : w491520 (1 : Matrix (Fin 3) (Fin 3) K) n = 1 := by
  ext m m'
  have : w340779 (1 : Matrix (Fin 3) (Fin 3) K) m'.1 = v454453 K m'.1 := by
    simp [w340779, v454453, v957874, Matrix.one_apply, apply_ite MvPolynomial.C]
  rw [w814532, w844356, this, w011656, MvPolynomial.coeff_monomial, Matrix.one_apply]
  exact if_congr ((Equiv.injective _).eq_iff.trans (Subtype.ext_iff.symm.trans eq_comm)) rfl rfl

theorem w759455 {g : Matrix (Fin 3) (Fin 3) K} (hg : g.det ≠ 0) (n : ℕ) :
    v663963 (w491520 g n) (⊥ : M.Sub (v174850 n)) = ⊥ :=
  v751309 (s := w491520 g⁻¹ n) (by rw [← w050379, Matrix.mul_nonsing_inv g hg.isUnit, w954805])

theorem w049194 (f : ℕ → ℝ) (n : ℕ) :
    ∑ m : v174850 n, f (m.1 0) = ∑ d ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (d + 1), f j := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun m _ => ⟨m.1 0 + m.1 1, m.1 0⟩)
    (fun a ha => ⟨![a.2, a.1 - a.2, n - a.1], ?_⟩) (fun m _ => ?_) (by simp) (fun m _ => ?_) (fun a ha => ?_)
    fun _ _ => rfl
  · simp only [Finset.mem_sigma, Finset.mem_range] at ha
    simp only [Finset.mem_piAntidiag, Fin.sum_univ_three, Finset.mem_univ, implies_true, and_true]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    omega
  · have := w122900 m
    simp only [Finset.mem_sigma, Finset.mem_range]
    omega
  · have := w122900 m
    ext r
    fin_cases r <;> simp
    omega
  · simp only [Finset.mem_sigma, Finset.mem_range] at ha
    obtain ⟨d, j⟩ := a
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Sigma.mk.injEq, heq_eq_eq, and_true] at ha ⊢
    omega

theorem w386124 (n : ℕ) : (Fintype.card (v174850 n) : ℝ) = ((n + 2).choose 2 : ℕ) := by
  have h := w049194 (fun _ => 1) n
  simp only [Finset.sum_const, Finset.card_univ, Finset.card_range, nsmul_eq_mul, mul_one] at h
  rw [h, Nat.cast_choose_two]
  push_cast
  rw [Finset.sum_add_distrib, w777085]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

theorem w701062 {g : Matrix (Fin 3) (Fin 3) K} (hg : g.det ≠ 0) {z : M.F} {R : ℕ} (hz : w327685 z R)
    (hn : 2 * R ≤ n + 1) :
    w553964 (⊤ : M.Sub (v174850 n)) - w553964 (w661994 g z R n) = (n + 1) * w418327 z R - w287016 z R := by
  have h := w683273 hz hn
  rw [← w049194 fun j => M.v296260 - w553964 (z.step (R - j)), Finset.sum_sub_distrib] at h
  rw [w661994, w042289.w669972 (w759455 hg n), w918782, w038050]
  simpa using h

end w097391
end w357961.w080701
