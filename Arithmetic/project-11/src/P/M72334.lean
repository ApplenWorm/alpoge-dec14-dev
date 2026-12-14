import P.M69242
import P.M06486

namespace w403962.w180618
open w439130
open Polynomial D

section Helpers
variable {F : Type} [Field F]

private theorem w315522 (i : Fin 2) (G : (w387038 F)[X]) (k : ℕ) :
    (w269440 i G).coeff k = MvPolynomial.pderiv i (G.coeff k) := by
  classical
  rw [w269440, finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq', Polynomial.mem_support_iff]
  split_ifs with hk
  · rfl
  · rw [not_not.mp hk, map_zero]

private theorem w466909 (f : F[X]) (n : ℕ) {N : ℕ} (hN : 1 ≤ N) (i : Fin 2) :
    w269440 i (w484876 f n N) = C (-MvPolynomial.pderiv i (w971576 f n)) := by
  ext k : 1
  rw [w315522, w484876, coeff_sub, coeff_X_pow, coeff_C, coeff_C]
  by_cases hk : k = 0
  · subst hk
    simp [show (0 : ℕ) ≠ N by omega]
  · by_cases w844260 : k = N <;> simp [hk, w844260, show N ≠ 0 by omega]

private theorem w768375 (P : w387038 F) :
    w295700 (MvPolynomial.pderiv 1 P) = derivative (w295700 P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [w295700]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [MvPolynomial.pderiv_mul, map_add, map_mul, hp, derivative_mul]
    fin_cases i <;> simp [w295700, MvPolynomial.pderiv_X]

private theorem w285350 {f : F[X]} {n : ℕ} (hn : f.natDegree ≤ n) :
    w295700 (w971576 f n) = f := by
  have h := Polynomial.aeval_homogenize_of_eq_one (A := F[X]) hn
      (![Polynomial.X, 1] : Fin 2 → F[X]) rfl
  rw [w971576, w295700, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_rename]
  have hc : ((![1, Polynomial.X] : Fin 2 → F[X]) ∘ Equiv.swap (0 : Fin 2) 1) =
      ![Polynomial.X, 1] := by
    ext i : 1
    fin_cases i <;> rfl
  rw [hc]
  simpa [MvPolynomial.aeval_def] using h

private theorem w108198 {f : F[X]} {n : ℕ} (hn : f.natDegree ≤ n) :
    w971576 f n = MvPolynomial.X 0 ^ (n - f.natDegree) * w971576 f f.natDegree := by
  refine w169036 (w661629 f n) ?_ ?_
  · have := (MvPolynomial.isHomogeneous_X_pow (R := F) (0 : Fin 2) (n - f.natDegree)).mul
      (w661629 f f.natDegree)
    rwa [Nat.sub_add_cancel hn] at this
  · rw [map_mul, map_pow, w285350 hn, w285350 le_rfl]
    simp [w295700]

private theorem w513873 {f : F[X]} (hf : f ≠ 0) :
    MvPolynomial.eval ![0, 1] (w971576 f f.natDegree) ≠ 0 := by
  rw [w199869 (w661629 f _), w285350 le_rfl]
  exact leadingCoeff_ne_zero.mpr hf

private theorem w141381 {p : w387038 F} (hp : p ≠ 0) (h : p.totalDegree = 0) :
    IsUnit p := by
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h
  rw [h] at hp ⊢
  exact (isUnit_iff_ne_zero.mpr fun e => hp (by rw [e, map_zero])).map MvPolynomial.C

private theorem w519661 [CharZero F] {f : F[X]} (hf : Squarefree f) {n : ℕ}
    (hn : f.natDegree = n ∨ f.natDegree + 1 = n) {β : F} (hβ : f.eval β ≠ 0) {π : w387038 F}
    (hπ : Prime π)
    (hg : π ∣ w971576 f n)
    (hw : π ∣ MvPolynomial.pderiv 0 (w971576 f n) +
      MvPolynomial.C β * MvPolynomial.pderiv 1 (w971576 f n)) : False := by
  have hdn : f.natDegree ≤ n := by omega
  have w029106 : f ≠ 0 := hf.ne_zero
  have w994228 : w295700 (w971576 f n) = f := w285350 hdn
  have w175219 := congrArg w295700 (w661629 f n).sum_X_mul_pderiv
  have w966046 : w295700 (MvPolynomial.X 0 : w387038 F) = 1 := by simp [w295700]
  have hX1 : w295700 (MvPolynomial.X 1 : w387038 F) = Polynomial.X := by simp [w295700]
  have w921742 : w295700 (MvPolynomial.C β : w387038 F) = Polynomial.C β := by simp [w295700]
  simp only [Fin.sum_univ_two, map_add, map_mul, map_nsmul, w768375, w994228, w966046, hX1,
    one_mul] at w175219
  have w692660 : w295700 (MvPolynomial.pderiv 0 (w971576 f n) +
      MvPolynomial.C β * MvPolynomial.pderiv 1 (w971576 f n)) =
          n • f + (C β - X) * derivative f := by
    rw [map_add, map_mul, w768375, w994228, w921742, ← w175219]
    ring
  have hunit : IsUnit (w295700 π) := by
    have hsep : IsCoprime f (derivative f) := PerfectField.separable_iff_squarefree.mpr hf
    have w745081 : IsCoprime f (C β - X) := by
      have h1 : IsCoprime (X - C β) f := by
        refine (irreducible_X_sub_C β).coprime_iff_not_dvd.mpr ?_
        rw [dvd_iff_isRoot]
        exact hβ
      have h2 : (C β - X : F[X]) = -(X - C β) := by ring
      rw [h2]
      exact h1.symm.neg_right
    have h1 : w295700 π ∣ f := w994228 ▸ map_dvd w295700 hg
    have h2 : w295700 π ∣ n • f + (C β - X) * derivative f := w692660 ▸ map_dvd w295700 hw
    have h3 : w295700 π ∣ (C β - X) * derivative f := by
      refine (dvd_add_right ?_).mp h2
      rw [nsmul_eq_mul]
      exact dvd_mul_of_dvd_right h1 _
    exact (w745081.mul_right hsep).isUnit_of_dvd' h1 h3
  have w452736 : π ≠ 0 := hπ.ne_zero
  have hg0 : MvPolynomial.eval ![0, 1] (w971576 f f.natDegree) ≠ 0 := w513873 w029106
  have hsplit : w971576 f n = MvPolynomial.X 0 ^ (n - f.natDegree) * w971576 f f.natDegree :=
    w108198 hdn
  have w520685 : MvPolynomial.X 0 ∣ π := by
    have hg' := hg
    rw [hsplit] at hg'
    rcases hπ.dvd_or_dvd hg' with h | h
    · obtain ⟨q, hq⟩ := hπ.dvd_of_dvd_pow h
      have w190203 : q ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hq
        exact MvPolynomial.X_ne_zero _ hq
      have htd := congrArg MvPolynomial.totalDegree hq
      rw [MvPolynomial.totalDegree_mul_of_isDomain w452736 w190203, MvPolynomial.totalDegree_X] at htd
      have w795580 : π.totalDegree ≠ 0 := fun h0 =>
          hπ.not_isUnit (w141381 w452736 h0)
      have w396826 : IsUnit q := w141381 w190203 (by omega)
      exact w396826.dvd_mul_right.mp (dvd_of_eq hq)
    · exfalso
      have := w826164 (w661629 f _) hg0 h
      rw [natDegree_eq_zero_of_isUnit hunit] at this
      exact hπ.not_isUnit (w141381 w452736 (by omega))
  have heval : ∀ P : w387038 F, MvPolynomial.X 0 ∣ P → MvPolynomial.eval ![0, 1] P = 0 := by
    rintro P ⟨q, rfl⟩
    simp
  rcases hn with hn | hn
  · have h := heval _ (w520685.trans hg)
    rw [hsplit, show n - f.natDegree = 0 by omega, pow_zero, one_mul] at h
    exact hg0 h
  · have h := heval _ (w520685.trans hw)
    rw [hsplit, show n - f.natDegree = 1 by omega, pow_one] at h
    apply hg0
    simpa [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply] using h

end Helpers

theorem w706150 {F : Type} [Field F] [CharZero F] {f : F[X]}
    (hf : Squarefree f)
    {n N : ℕ} (hN : 1 ≤ N) (hn : f.natDegree = n ∨ f.natDegree + 1 = n) {β : F} (hβ : f.eval β ≠ 0)
    {h : w387038 F}
    (h1 : h ∣ v163401 (w484876 f n N) (derivative (w484876 f n N)))
    (h2 : h ∣ v163401 (w484876 f n N) (w900527 (w484876 f n N) 1 β 0)) : h.totalDegree = 0 := by
  have w295639 : (w484876 f n N).Monic := w027097 f n hN
  have hdim : (AdjoinRoot.powerBasis' w295639).dim = N := w806938 f n N
  have hnorm : ∀ u : w387038 F, Algebra.norm (w387038 F) (AdjoinRoot.of (w484876 f n N) u) = u ^ N := by
    intro u
    rw [← AdjoinRoot.algebraMap_eq, Algebra.norm_algebraMap_of_basis
        (AdjoinRoot.powerBasis' w295639).basis,
      Fintype.card_fin, hdim]
  have w432456 : AdjoinRoot.root (w484876 f n N) ^ N =
      AdjoinRoot.of (w484876 f n N) (w971576 f n) := by
    have h0 : AdjoinRoot.mk (w484876 f n N) (X ^ N - C (w971576 f n)) = 0 := AdjoinRoot.mk_self
    rwa [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at h0
  have hrN : Algebra.norm (w387038 F) (AdjoinRoot.root (w484876 f n N)) ^ N = w971576 f n ^ N := by
    rw [← map_pow, w432456, hnorm]
  have w197245 : derivative (w484876 f n N) = C (N : w387038 F) * X ^ (N - 1) := by
    simp [w484876, derivative_X_pow]
  have w855972 : v163401 (w484876 f n N) (derivative (w484876 f n N)) =
      (N : w387038 F) ^ N * Algebra.norm (w387038 F) (AdjoinRoot.root (w484876 f n N)) ^ (N - 1) := by
    rw [v163401, w197245, map_mul, AdjoinRoot.mk_C, map_pow, AdjoinRoot.mk_X, map_mul, map_pow, hnorm]
  have w162464 : w900527 (w484876 f n N) 1 β 0 = C (-(MvPolynomial.pderiv 0 (w971576 f n) +
      MvPolynomial.C β * MvPolynomial.pderiv 1 (w971576 f n))) := by
    rw [w900527, w466909 f n hN, w466909 f n hN]
    simp only [map_one, map_zero, zero_mul, add_zero, one_mul, ← Polynomial.C_mul,
        ← Polynomial.C_add]
    congr 1
    ring
  have w460915 : v163401 (w484876 f n N) (w900527 (w484876 f n N) 1 β 0) =
      (-(MvPolynomial.pderiv 0 (w971576 f n) +
      MvPolynomial.C β * MvPolynomial.pderiv 1 (w971576 f n))) ^ N := by
    rw [v163401, w162464, AdjoinRoot.mk_C, hnorm]
  rw [w855972] at h1
  rw [w460915] at h2
  have w029106 : f ≠ 0 := hf.ne_zero
  have hg0 : w971576 f n ≠ 0 := w805530 w029106 (by omega)
  have hr0 : Algebra.norm (w387038 F) (AdjoinRoot.root (w484876 f n N)) ≠ 0 := by
    intro h0
    apply pow_ne_zero N hg0
    rw [← hrN, h0, zero_pow (by omega)]
  have w070485 : IsUnit ((N : w387038 F) ^ N) := by
    refine IsUnit.pow _ ?_
    rw [← map_natCast (MvPolynomial.C (σ := Fin 2) (R := F)) N]
    exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))).map _
  have w767044 : h ≠ 0 := by
    rintro rfl
    exact mul_ne_zero w070485.ne_zero (pow_ne_zero _ hr0) (zero_dvd_iff.mp h1)
  suffices hu : IsUnit h by
    obtain ⟨b, hb⟩ := hu.exists_right_inv
    have w055743 : b ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hb
      exact zero_ne_one hb
    have := congrArg MvPolynomial.totalDegree hb
    rw [MvPolynomial.totalDegree_mul_of_isDomain w767044 w055743, MvPolynomial.totalDegree_one] at this
    omega
  by_contra hu
  obtain ⟨π, hπi, w301980⟩ := WfDvdMonoid.exists_irreducible_factor hu w767044
  have hπ : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπi
  have w916011 : π ∣ Algebra.norm (w387038 F) (AdjoinRoot.root (w484876 f n N)) := by
    rcases hπ.dvd_or_dvd (w301980.trans h1) with h | h
    · exact absurd (isUnit_of_dvd_unit h w070485) hπ.not_isUnit
    · exact hπ.dvd_of_dvd_pow h
  have w506377 : π ∣ w971576 f n := by
    refine hπ.dvd_of_dvd_pow (n := N) ?_
    rw [← hrN]
    exact dvd_pow w916011 (by omega)
  have w760032 := dvd_neg.mp (hπ.dvd_of_dvd_pow (w301980.trans h2))
  exact w519661 hf hn hβ hπ w506377 w760032

end w403962.w180618
