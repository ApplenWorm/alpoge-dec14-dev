module
public import P.M51105
public import P.M61191

@[expose] public section

noncomputable section
namespace w387988.w607049.w782690
open NumberField Height Module MvPolynomial w439130.V.w618655

private theorem w675092 {F : Type} [Field F] [NumberField F] :
    (Multiset.card (AdmissibleAbsValues.archAbsVal (K := F)) : ℝ) = finrank ℚ F := by
  have h := sum_archAbsVal_eq (K := F) fun _ => (1 : ℕ)
  simp only [Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, mul_one,
    InfinitePlace.sum_mult_eq] at h
  exact_mod_cast h

private theorem w675759 {F : Type} [Field F] (v : AbsoluteValue F ℝ) (n : ℤ) :
    v (n : F) ≤ n.natAbs := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simpa using v.apply_nat_le_self m
  · simpa using v.apply_nat_le_self m

private theorem w775949 {g : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (hb : v992012 g P)
    (m : σ →₀ ℕ) : (P.coeff m).natAbs ≤ 2 ^ g := by
  classical
  by_cases hm : m ∈ P.support
  · exact (Finset.single_le_sum (f := fun a => (P.coeff a).natAbs) (fun _ _ => Nat.zero_le _)
      hm).trans hb.2
  · rw [MvPolynomial.notMem_support_iff.1 hm]
    simp

theorem w176798 {F : Type} [Field F] [NumberField F] {g : ℕ}
    (μ : MvPolynomial Unit ℤ) (hμ : μ ≠ 0) (hb : v992012 g μ) (θ : F)
    (hθ : aeval (fun _ => θ) μ = 0) :
    logHeight₁ θ ≤ 2 * (g + 1) * finrank ℚ F := by
  classical
  set p : Polynomial ℤ := uniqueAlgEquiv ℤ Unit μ with hp
  have hp0 : p ≠ 0 := fun h =>
    hμ ((uniqueAlgEquiv ℤ Unit).injective (h.trans (map_zero _).symm))
  have hcoeff : ∀ n, p.coeff n = μ.coeff (Finsupp.single () n) :=
    coeff_uniqueAlgEquiv ℤ μ
  set L := p.natDegree
  have hlead : p.coeff L ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hp0
  have w859586 : L ≤ g := by
    have hmem : Finsupp.single () L ∈ μ.support := by
      rw [MvPolynomial.mem_support_iff, ← hcoeff]
      exact hlead
    have := MvPolynomial.le_totalDegree hmem
    simp only [Finsupp.sum_single_index] at this
    exact this.trans hb.1
  set a : Fin (L + 1) → F := fun i => ((p.coeff i : ℤ) : F) with w692773
  have ha : a (Fin.last L) ≠ 0 := by
    simpa [w692773] using hlead
  have hy : ∑ l, a l * θ ^ (l : ℕ) = 0 := by
    have h1 : Polynomial.aeval θ p = 0 := by
      rw [Polynomial.aeval_def, hp, eval₂_const_uniqueAlgEquiv, ← MvPolynomial.aeval_def]
      exact hθ
    rw [Polynomial.aeval_eq_sum_range] at h1
    rw [← h1, Fin.sum_univ_eq_sum_range (fun i => ((p.coeff i : ℤ) : F) * θ ^ i) (L + 1)]
    simp [zsmul_eq_mul]
    rfl
  have w432456 := w439130.V.w159965.w043190 a ha θ hy
  have hc : (1 : ℝ) ≤ 2 ^ g := one_le_pow₀ one_le_two
  have hu : (fun _ : Unit => (1 : F)) ≠ 0 := fun h => one_ne_zero (congrFun h ())
  have hloc := w439130.V.w159965.w961442 (J := Empty) (κ := Empty) a
    (fun _ : Unit => (1 : F)) hu (fun j => j.elim) (fun j => j.elim) (fun j => j.elim) hc
    (fun v _ => by
      simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, map_one, ciSup_const]
      refine ciSup_le fun i => (w675759 v _).trans ?_
      rw [hcoeff]
      exact_mod_cast w775949 hb _)
    (fun v w573381 => by
      simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, map_one, ciSup_const]
      exact ciSup_le fun i => (AdmissibleAbsValues.isNonarchimedean v w573381).apply_intCast_le_one
        (map_zero_le v 1) (map_one v) (map_neg_eq_map v))
  have hu0 : logHeight (fun _ : Unit => (1 : F)) = 0 := by
    simp [logHeight]
  rw [hu0, w675092, Real.log_pow] at hloc
  rw [w675092] at w432456
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hloc
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have w463900 : Real.log ((L : ℝ) + 1) ≤ g := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < L + 1)
    have : (L : ℝ) ≤ g := by exact_mod_cast w859586
    linarith
  have w203211 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have e1 := mul_le_mul_of_nonneg_left w463900 hd
  have e2 : (finrank ℚ F : ℝ) * (g * Real.log 2) ≤ finrank ℚ F * g :=
    mul_le_mul_of_nonneg_left (by nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]) hd
  nlinarith

end w387988.w607049.w782690
