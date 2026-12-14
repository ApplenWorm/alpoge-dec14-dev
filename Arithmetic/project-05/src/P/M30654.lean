module
public import P.M70360
public import Mathlib.LinearAlgebra.Lagrange

@[expose] public section

noncomputable section

namespace w439130.w165611

open MvPolynomial

namespace w566672

variable {F : Type} [Field F]

def w787420 (D : MvPolynomial (Fin 2) F) (n i : ℕ) : F :=
  D.coeff (Finsupp.single 0 i + Finsupp.single 1 (n - i))

def w754557 (D : MvPolynomial (Fin 2) F) (n m : ℕ) : Polynomial F :=
  ∑ i : Fin m, Polynomial.C (w787420 D n i) * Polynomial.X ^ (i : ℕ)

theorem w147764 {D : MvPolynomial (Fin 2) F} {n : ℕ} (hD : D.IsHomogeneous n)
    {d : Fin 2 →₀ ℕ} (hd : d ∈ D.support) :
    d 0 ≤ n ∧ d = Finsupp.single 0 (d 0) + Finsupp.single 1 (n - d 0) := by
  have h := hD (mem_support_iff.mp hd)
  simp [Finsupp.weight_apply, Finsupp.sum_fintype] at h
  refine ⟨by omega, ?_⟩
  ext j
  fin_cases j
  · simp
  · simp; omega

theorem v626171 {D : MvPolynomial (Fin 2) F} {n : ℕ} (hD : D.IsHomogeneous n) (y : Fin 2 → F) :
    eval y D = ∑ i : Fin (n + 1), w787420 D n i * (y 0 ^ (i : ℕ) * y 1 ^ (n - i)) := by
  classical
  set g : Fin (n + 1) → Fin 2 →₀ ℕ := fun i => Finsupp.single 0 (i : ℕ) + Finsupp.single 1 (n - i) with hg
  have hinj : Function.Injective g := by
    intro i j hij
    have := congrArg (fun d => d 0) hij
    simpa [g, Fin.val_inj] using this
  have hsub : D.support ⊆ Finset.univ.image g := by
    intro d hd
    obtain ⟨hle, w714195⟩ := w147764 hD hd
    exact Finset.mem_image.mpr ⟨⟨d 0, by omega⟩, Finset.mem_univ _, w714195.symm⟩
  rw [eval_eq', Finset.sum_subset hsub (fun d _ hd => by rw [notMem_support_iff.mp hd, zero_mul]),
    Finset.sum_image (fun i _ j _ h => hinj h)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [g, w787420, Fin.prod_univ_two]

theorem w349626 {D : MvPolynomial (Fin 2) F} {n : ℕ} (hD : D.IsHomogeneous n)
    (h : ∀ i : Fin (n + 1), w787420 D n i = 0) : D = 0 := by
  ext d
  by_contra w713276
  obtain ⟨hle, w714195⟩ := w147764 hD (mem_support_iff.mpr w713276)
  exact w713276 (by rw [AddMonoidAlgebra.coeff_zero]; rw [w714195]; exact h ⟨d 0, by omega⟩)

theorem w840077 (D : MvPolynomial (Fin 2) F) (n m : ℕ) (j : Fin m) :
    (w754557 D n m).coeff j = w787420 D n j := by
  classical
  simp [w754557, Polynomial.finsetSum_coeff, Fin.val_inj]

theorem w729742 {D : MvPolynomial (Fin 2) F} {n : ℕ} (hD : D.IsHomogeneous n) (y : Fin 2 → F)
    (hy : y 1 ≠ 0) : eval y D = y 1 ^ n * (w754557 D n (n + 1)).eval (y 0 / y 1) := by
  rw [v626171 hD, w754557, Polynomial.eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have w462571 : y 1 ^ n = y 1 ^ (i : ℕ) * y 1 ^ (n - i) := by
    rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp i.2)]
  rw [w462571]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, div_pow]
  field_simp

theorem w409254 {D : MvPolynomial (Fin 2) F} {n : ℕ} (h : w787420 D n n = 0) :
    w754557 D n (n + 1) = w754557 D n n := by
  simp [w754557, Fin.sum_univ_castSucc, h]

theorem w644732 {y z : Fin 2 → F} (hy : y 1 ≠ 0) (hz : z 1 ≠ 0)
    (h : v095923 y z ≠ 0) : y 0 / y 1 ≠ z 0 / z 1 := by
  intro heq
  rw [div_eq_div_iff hy hz] at heq
  exact h (by unfold v095923; linear_combination heq)

end w566672

open w566672 in
theorem w814193 : w566672 := by
  intro F _ n D hD x hx hz
  classical
  refine w349626 hD ?_
  set s : Finset (Fin (n + 1)) := Finset.univ.filter (fun k => x k 1 ≠ 0) with hs
  have hinj : Set.InjOn (fun k => x k 0 / x k 1) s := by
    intro j hj k hk hjk
    by_contra w713276
    exact w644732 (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hk).2 (hx j k w713276) hjk
  have heval : ∀ k ∈ s, (w754557 D n (n + 1)).eval (x k 0 / x k 1) = 0 := by
    intro k hk
    have w578897 := (Finset.mem_filter.mp hk).2
    have := hz k
    rw [w729742 hD _ w578897] at this
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ w578897)
  by_cases hinf : ∃ k, x k 1 = 0
  · obtain ⟨k₀, hk₀⟩ := hinf
    have w077111 : ∀ j, j ≠ k₀ → x k₀ 0 ≠ 0 ∧ x j 1 ≠ 0 := by
      intro j hj
      have h := hx k₀ j (Ne.symm hj)
      simp only [v095923, hk₀, zero_mul, sub_zero] at h
      exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩
    have hlast : w787420 D n n = 0 := by
      have h := hz k₀
      rw [v626171 hD, Fin.sum_univ_castSucc] at h
      have w144707 : ∀ i : Fin n, w787420 D n (Fin.castSucc i) *
          (x k₀ 0 ^ ((Fin.castSucc i : Fin (n + 1)) : ℕ) * x k₀ 1 ^ (n - (Fin.castSucc i : Fin (n + 1)))) = 0 := by
        intro i
        rw [hk₀, zero_pow (by simp; omega), mul_zero, mul_zero]
      rw [Finset.sum_eq_zero (fun i _ => w144707 i), zero_add] at h
      simp only [Fin.val_last, Nat.sub_self, pow_zero, mul_one] at h
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn; simpa using h
      · have : Nontrivial (Fin (n + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
        obtain ⟨j, hj⟩ := exists_ne k₀
        have : x k₀ 0 ≠ 0 := (w077111 j hj).1
        exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ this)
    have w579418 : w754557 D n n = 0 := by
      rw [← w409254 hlast]
      refine Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero s hinj ?_ heval
      rw [w409254 hlast]
      refine (Polynomial.degree_sum_fin_lt _).trans_le ?_
      have hcard : (Finset.univ.erase k₀).card ≤ s.card :=
        Finset.card_le_card fun j hj => Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (w077111 j (Finset.ne_of_mem_erase hj)).2⟩
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        Nat.add_sub_cancel] at hcard
      exact_mod_cast hcard
    intro i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
    · rw [Fin.val_castSucc, ← w840077 D n n i', w579418, Polynomial.coeff_zero]
    · simpa using hlast
  · push Not at hinf
    have w507967 : s = Finset.univ := Finset.filter_true_of_mem fun k _ => hinf k
    have w579418 : w754557 D n (n + 1) = 0 := by
      refine Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero s hinj ?_ heval
      rw [w507967, Finset.card_univ, Fintype.card_fin]
      exact Polynomial.degree_sum_fin_lt _
    intro i
    rw [← w840077 D n (n + 1) i, w579418, Polynomial.coeff_zero]

end w439130.w165611
