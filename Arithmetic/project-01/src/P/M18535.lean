module

public import P.M36190
public import P.M82996

@[expose] public section

noncomputable section

namespace w439130.w611278.w960669.w827218

open MvPolynomial w439130.V.w618655 w439130.w364882

namespace w556880

theorem w306198 {K L σ : Type} [Fintype σ] [Field K] [Field L] [Algebra K L] {e : ℕ}
    {φ : MvPolynomial σ ℤ} (hφ : φ.IsHomogeneous e) (Z : L) (b : σ → K) :
    aeval (fun j => Z * algebraMap K L (b j)) φ = Z ^ e * algebraMap K L (aeval b φ) := by
  classical
  rw [aeval_def, aeval_def, eval₂_eq', eval₂_eq', map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have w795580 : ∑ i, d i = e := by
    have h := hφ (mem_support_iff.mp hd)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at h
    simpa using h
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, w795580, map_mul, map_prod, map_pow,
    eq_intCast, map_intCast]
  ring


theorem w503688 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 g P) (N : ℕ) :
    v992012 g (homogeneousComponent N P) := by
  classical
  have hsub : (homogeneousComponent N P).support ⊆ P.support := by
    rw [support_homogeneousComponent]; exact Finset.filter_subset _ _
  refine ⟨(totalDegree_le_of_support_subset hsub).trans hP.1, le_trans ?_ hP.2⟩
  calc ∑ a ∈ (homogeneousComponent N P).support, ((homogeneousComponent N P).coeff a).natAbs
      ≤ ∑ a ∈ (homogeneousComponent N P).support, (P.coeff a).natAbs := by
        refine Finset.sum_le_sum fun a ha => ?_
        rw [coeff_homogeneousComponent]; split_ifs <;> simp
    _ ≤ ∑ a ∈ P.support, (P.coeff a).natAbs := Finset.sum_le_sum_of_subset hsub

theorem w468602 {L : Type} [CommRing L] {m : ℕ} (t : Fin m → L) (x : L)
    (p : MvPolynomial (Option (Fin m)) ℤ) :
    (optionEquivLeft ℤ (Fin m) p).eval₂ (aeval t).toRingHom x = aeval (fun o => o.elim x t) p := by
  induction p using MvPolynomial.induction_on with
  | C r => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp only [map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul, aeval_X]
    cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem w151104 {m : ℕ} (r : MvPolynomial (Fin m) ℤ) :
    (optionEquivLeft ℤ (Fin m)).symm (Polynomial.C r) = rename some r := by
  induction r using MvPolynomial.induction_on with
  | C x => simp [optionEquivLeft_symm_C_C]
  | add p q hp hq => rw [Polynomial.C_add, map_add, map_add, hp, hq]
  | mul_X p j hp => rw [Polynomial.C_mul, map_mul, map_mul, hp, optionEquivLeft_symm_C_X, rename_X]

theorem w341200 {m : ℕ} (D : ℕ) (d : Fin m →₀ ℕ) :
    Finsupp.weight 1 (d.optionElim D) = D + Finsupp.weight 1 d := by
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
    Finsupp.sum_fintype _ _ (by simp), Fintype.sum_option]
  simp [Finsupp.optionElim_apply_none, Finsupp.optionElim_apply_some]

theorem w913733 {K L : Type} [Field K] [Field L] [Algebra K L] {Z : L}
    (w512847 : Transcendental K Z) {m g : ℕ} (a : Fin m → K) (c : K) (Q : MvPolynomial (Option (Fin m)) ℤ)
    (hind : Function.Injective (aeval (fun j => Z * algebraMap K L (a j)) : MvPolynomial (Fin m) ℤ →ₐ[ℤ] L))
    (hQb : v992012 g Q)
    (w307765 : aeval (fun o => o.elim (Z * algebraMap K L c) fun j => Z * algebraMap K L (a j)) Q = 0)
    (w146387 : aeval (fun o => o.elim (Z * algebraMap K L c) fun j => Z * algebraMap K L (a j)) (pderiv none Q) ≠ 0) :
    ∃ (e : ℕ) (h : MvPolynomial (Fin m) ℤ) (W : Polynomial (MvPolynomial (Fin m) ℤ)), e ≤ g ∧ h.IsHomogeneous e ∧
      v992012 g h ∧ aeval (fun j => Z * algebraMap K L (a j)) h ≠ 0 ∧ W.Monic ∧ w596923 ((g + 1) ^ 2) W ∧
      W.eval₂ (aeval fun j => Z * algebraMap K L (a j)).toRingHom
        (aeval (fun j => Z * algebraMap K L (a j)) h * (Z * algebraMap K L c)) = 0 := by
  classical
  set t : Fin m → L := fun j => Z * algebraMap K L (a j) with ht
  set x : L := Z * algebraMap K L c with hx
  set v : Option (Fin m) → L := fun o => o.elim x t with w573381
  set b : Option (Fin m) → K := fun o => o.elim c a with hb
  have hvb : v = fun o => Z * algebraMap K L (b o) := by funext o; cases o <;> rfl
  have hcomp : ∀ N, aeval v (homogeneousComponent N Q) = Z ^ N * algebraMap K L (aeval b (homogeneousComponent N Q)) :=
    fun N => by rw [hvb]; exact w306198 (homogeneousComponent_isHomogeneous N Q) Z b
  have w579418 : ∀ N, aeval v (homogeneousComponent N Q) = 0 := by
    set S := Finset.range (Q.totalDegree + 1)
    set p : Polynomial K := ∑ N ∈ S, Polynomial.monomial N (aeval b (homogeneousComponent N Q)) with hp
    have hp0 : Polynomial.aeval Z p = 0 := by
      rw [← w307765]
      conv_rhs => rw [← sum_homogeneousComponent Q]
      rw [hp, map_sum, map_sum]
      refine Finset.sum_congr rfl fun N _ => ?_
      rw [hcomp, Polynomial.aeval_monomial, mul_comm]
    have hp1 : p = 0 := (transcendental_iff.mp w512847) p hp0
    intro N
    by_cases hN : N ∈ S
    · have h1 := congrArg (fun q : Polynomial K => q.coeff N) hp1
      simp only [hp, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', hN,
        if_true, Polynomial.coeff_zero] at h1
      rw [hcomp, h1, map_zero, mul_zero]
    · rw [homogeneousComponent_eq_zero _ _ (by simp [S] at hN; omega), map_zero]
  obtain ⟨N₀, w869128, hN₀⟩ : ∃ N ∈ Finset.range (Q.totalDegree + 1),
      aeval v (pderiv none (homogeneousComponent N Q)) ≠ 0 := by
    refine Finset.exists_ne_zero_of_sum_ne_zero ?_
    rw [← map_sum, ← map_sum, sum_homogeneousComponent]
    exact w146387
  set Q₀ := homogeneousComponent N₀ Q with w686030
  set R := optionEquivLeft ℤ (Fin m) Q₀ with hR
  have hRb : w596923 g R :=
    (w951798 (Fin m) (Fin m) g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 Q₀ (w503688 hQb N₀)
  have w951415 : R.eval₂ (aeval t).toRingHom x = 0 := by rw [hR, w468602]; exact w579418 N₀
  have hD : 1 ≤ R.natDegree := by
    by_contra hlt
    push_neg at hlt
    have w911481 : R = Polynomial.C (R.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
    have w611706 : Q₀ = rename some (R.coeff 0) := by
      rw [← w151104, ← w911481, hR, AlgEquiv.symm_apply_apply]
    apply hN₀
    rw [w611706, pderiv_eq_zero_of_notMem_vars, map_zero]
    intro hmem
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp (vars_rename _ _ hmem)
    exact Option.some_ne_none j hj
  have w221876 : R ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hD; omega
  set h := R.leadingCoeff with hh
  have w767044 : h ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr w221876
  have w990491 : N₀ ≤ g := by
    have := Finset.mem_range.mp w869128; have := hQb.1; omega
  refine ⟨N₀ - R.natDegree, h, R.integralNormalization, by omega, ?_, hRb.2 _, ?_,
    Polynomial.monic_integralNormalization w221876, ⟨?_, fun i => ?_⟩, ?_⟩
  ·
    intro d hd
    have h1 : Q₀.coeff (d.optionElim R.natDegree) ≠ 0 := by
      rw [← optionEquivLeft_coeff_coeff]; exact hd
    have h2 := homogeneousComponent_isHomogeneous N₀ Q h1
    rw [w341200] at h2
    omega
  · intro h0; exact w767044 (hind (by rw [h0, map_zero]))
  · rw [Polynomial.natDegree_integralNormalization]
    exact hRb.1.trans (by nlinarith)
  · rw [Polynomial.integralNormalization_coeff]
    split_ifs
    · exact w961192 1 (by rw [Int.natAbs_one]; exact Nat.one_le_two_pow)
    · refine w175792 ?_ (w558296 (hRb.2 i) (w018077 (hRb.2 R.natDegree) (R.natDegree - 1 - i)))
      have : R.natDegree - 1 - i ≤ g := by have := hRb.1; omega
      nlinarith
  · have h1 := Polynomial.integralNormalization_eval₂_leadingCoeff_mul hD (aeval t).toRingHom x
    rw [w951415, mul_zero] at h1
    exact h1

end w556880

open w556880 in
public theorem w891275 : w556880 := by
  intro K L _ _ _ _ Z w512847 m g a c P hind hPb hP0 hP1
  classical
  set σ : Fin m ⊕ Unit → Option (Fin m) := Sum.elim some fun _ => none with hσ
  have hσi : Function.Injective σ := by
    rintro (i | ⟨⟩) (j | ⟨⟩) h <;> simp_all [hσ]
  have hcomp : (fun o : Option (Fin m) => o.elim (Z * algebraMap K L c) fun j => Z * algebraMap K L (a j)) ∘ σ =
      Sum.elim (fun j => Z * algebraMap K L (a j)) fun _ => Z * algebraMap K L c := by
    funext i; rcases i with i | ⟨⟩ <;> rfl
  have w105903 : Function.Injective (aeval (fun j => Z * algebraMap K L (a j)) : MvPolynomial (Fin m) ℤ →ₐ[ℤ] L) :=
    (hind.restrictScalars (R := ℤ) (Int.cast_injective (α := ℚ)) :)
  refine w913733 w512847 a c (rename σ P) w105903
    ((w951798 _ _ g g P P).2.2.2.2.2.2.2.2.2.1 hPb σ) ?_ ?_
  · rw [aeval_rename, hcomp]; exact hP0
  · have : (none : Option (Fin m)) = σ (Sum.inr ()) := rfl
    rw [this, pderiv_rename hσi, aeval_rename, hcomp]
    exact hP1

end w439130.w611278.w960669.w827218
