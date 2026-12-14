import P.M20502

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace w930540.w495262
open Polynomial NumberField Height Module IntermediateField
def v596482 (p : ℤ[X]) : ℕ := ∑ i ∈ p.support, (p.coeff i).natAbs
abbrev v481252 (p : ℤ[X]) : MvPolynomial Unit ℤ := (MvPolynomial.uniqueAlgEquiv ℤ Unit).symm p
variable {p : ℤ[X]} {g : ℕ}
theorem w418779 : ∑ a ∈ (v481252 p).support, ((v481252 p).coeff a).natAbs = v596482 p :=
  Finset.sum_bijective (fun d => d default) ⟨fun _ _ h => Finsupp.ext fun _ => h, fun n => ⟨Finsupp.single () n, by simp⟩⟩
    (fun d => by rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_uniqueAlgEquiv_symm, Polynomial.mem_support_iff])
    fun d _ => by rw [MvPolynomial.coeff_uniqueAlgEquiv_symm]
theorem w917819 : (v481252 p).totalDegree ≤ g ↔ p.natDegree ≤ g := by
  have e : ∀ d : Unit →₀ ℕ, (d.sum fun _ e => e) = d default := fun d => by simp [Finsupp.sum_fintype]
  simp only [MvPolynomial.totalDegree, Finset.sup_le_iff, e, MvPolynomial.mem_support_iff, MvPolynomial.coeff_uniqueAlgEquiv_symm,
    natDegree_le_iff_coeff_eq_zero]
  exact ⟨fun h n l => by_contra fun z => l.not_ge (by simpa using h (Finsupp.single () n) (by simpa using z)),
    fun h d z => not_lt.1 fun l => z (h _ l)⟩
theorem w954094 {L : Type} [CommRing L] (a : L) : MvPolynomial.aeval (fun _ => a) (v481252 p) = aeval a p := by
  rw [MvPolynomial.aeval_def, ← MvPolynomial.eval₂_uniqueAlgEquiv, AlgEquiv.apply_symm_apply, aeval_def]
theorem w463296 (d : p.natDegree ≤ g) (c : ∀ i, (p.coeff i).natAbs ≤ g) : v596482 p ≤ 2 ^ (g + 2) := by
  have e : ∀ n : ℕ, (n + 1) * n ≤ 2 ^ (n + 2) := fun n => by
    induction n with
    | zero => simp
    | succ n ih => have := (n + 1).lt_two_pow_self; rw [pow_succ 2 (n + 1)] at ih; rw [pow_succ 2 (n + 1 + 1), pow_succ 2 (n + 1)]; nlinarith
  exact ((Finset.sum_le_card_nsmul _ _ _ fun i _ => c i).trans
    (Nat.mul_le_mul_right _ ((card_supp_le_succ_natDegree p).trans (Nat.succ_le_succ d)))).trans (e g)
theorem w576022 (p0 : p ≠ 0) : ‖(p.leadingCoeff : ℂ)‖ ≤ v596482 p := by
  rw [Complex.norm_intCast, ← Int.cast_abs, ← Nat.cast_natAbs]
  exact Nat.cast_le.2 (Finset.single_le_sum (f := fun i => (p.coeff i).natAbs) (fun _ _ => Nat.zero_le _) (natDegree_mem_support_of_nonzero p0))
theorem v485831 (p0 : p ≠ 0) {z : ℂ} (h : aeval z p = 0) : ‖(p.leadingCoeff : ℂ) * z‖ ≤ v596482 p := by
  rw [norm_mul]
  rcases le_or_gt ‖z‖ 1 with l | l
  · exact (mul_le_of_le_one_right (norm_nonneg _) l).trans (w576022 p0)
  rw [aeval_def, eval₂_eq_sum, sum_def, ← Finset.add_sum_erase _ _ (natDegree_mem_support_of_nonzero p0), add_eq_zero_iff_eq_neg] at h
  refine le_of_mul_le_mul_right ?_ (pow_pos (one_pos.trans l) p.natDegree)
  have := congrArg norm h
  rw [norm_mul, norm_pow, norm_neg] at this
  rw [mul_right_comm, show ‖(p.leadingCoeff : ℂ)‖ * _ = _ from this, v596482, Nat.cast_sum, Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (norm_nonneg _)).trans ?_
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum fun i m => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => by positivity)
  rw [norm_mul, norm_pow, eq_intCast, Complex.norm_intCast, ← Int.cast_abs, ← Nat.cast_natAbs, mul_assoc, ← pow_succ]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ l.le (lt_of_le_of_ne (le_natDegree_of_mem_supp _ (Finset.mem_of_mem_erase m))
    (Finset.ne_of_mem_erase m))) (Nat.cast_nonneg _)
theorem v301926 {L : Type} [Field L] [Algebra ℚ L] (s : Finset L) (h : ∀ z ∈ s, ∃ q : ℚ[X], q ≠ 0 ∧ q.natDegree ≤ g ∧ aeval z q = 0) :
    finrank ℚ (adjoin ℚ (s : Set L)) ≤ g ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.coe_empty, adjoin_empty, IntermediateField.finrank_bot, Finset.card_empty, pow_zero]
  | insert z s n ih =>
    obtain ⟨⟨q, q0, d, e⟩, h⟩ := Finset.forall_mem_insert _ _ _ |>.1 h
    rw [Finset.card_insert_of_notMem n, pow_succ', Finset.coe_insert, Set.insert_eq, adjoin_union]
    refine (finrank_sup_le _ _).trans (Nat.mul_le_mul ?_ (ih h))
    rw [adjoin.finrank (IsAlgebraic.isIntegral ⟨q, q0, e⟩)]
    exact (natDegree_le_natDegree (minpoly.degree_le_of_ne_zero ℚ _ q0 e)).trans d
variable {K : Type} [Field K] [NumberField K] {x : K}
theorem int (h : aeval x p = 0) : IsIntegral ℤ ((p.leadingCoeff : K) * x) := by simpa using isIntegral_leadingCoeff_smul p x h
theorem conj (p0 : p ≠ 0) (h : aeval x p = 0) (φ : K →+* ℂ) : ‖φ ((p.leadingCoeff : K) * x)‖ ≤ v596482 p := by
  rw [map_mul, map_intCast]
  exact v485831 p0 ((aeval_algHom_apply φ.toIntAlgHom x p).trans (by rw [h, map_zero]))
theorem ht (p0 : p ≠ 0) (h : aeval x p = 0) (l : v596482 p ≤ 2 ^ g) : logHeight₁ x ≤ (g + 1) * finrank ℚ K := by
  have c0 : (p.leadingCoeff : K) ≠ 0 := Int.cast_ne_zero.2 (leadingCoeff_ne_zero.2 p0)
  have l' : (v596482 p : ℝ) ≤ 2 ^ g := by exact_mod_cast l
  have f : ∀ (v : FinitePlace K) y, IsIntegral ℤ y → v y ≤ 1 := fun v y i =>
    (v.norm_embedding_eq y).symm.trans_le (FinitePlace.norm_le_one K v.maximalIdeal (⟨y, i⟩ : 𝓞 K))
  have b : mulHeight₁ x ≤ (2 ^ g) ^ finrank ℚ K := by
    rw [← mul_div_cancel_left₀ x c0, mulHeight₁_div_eq_mulHeight, NumberField.mulHeight_eq (Function.ne_iff.2 ⟨1, c0⟩),
      ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
    have n : ∀ v : InfinitePlace K, 0 ≤ ⨆ i, v (![p.leadingCoeff * x, p.leadingCoeff] i) := fun v => Real.iSup_nonneg fun _ => apply_nonneg _ _
    have u1 : ∀ (v : FinitePlace K) i, v (![p.leadingCoeff * x, p.leadingCoeff] i) ≤ 1 := fun v i => by
      fin_cases i
      exacts [f v _ (int h), f v (p.leadingCoeff : K) (isIntegral_algebraMap (x := p.leadingCoeff))]
    have w780697 : ∀ (v : InfinitePlace K) i, v (![p.leadingCoeff * x, p.leadingCoeff] i) ≤ 2 ^ g := fun v i => by
      rw [← v.norm_embedding_eq]
      fin_cases i
      exacts [(conj p0 h _).trans l', (congrArg norm (map_intCast v.embedding p.leadingCoeff)).trans_le ((w576022 p0).trans l')]
    exact (mul_le_of_le_one_right (Finset.prod_nonneg fun v _ => pow_nonneg (n v) _) (finprod_induction (fun t : ℝ => 0 ≤ t ∧ t ≤ 1)
      ⟨zero_le_one, le_rfl⟩ (fun _ _ a b => ⟨mul_nonneg a.1 b.1, (mul_le_of_le_one_right a.1 b.2).trans a.2⟩) fun v =>
        ⟨Real.iSup_nonneg fun _ => apply_nonneg _ _, ciSup_le (u1 v)⟩).2).trans
      (Finset.prod_le_prod₀ (fun v _ => pow_nonneg (n v) _) fun v _ => pow_le_pow_left₀ (n v) (ciSup_le (w780697 v)) _)
  rw [logHeight₁_eq_log_mulHeight₁]
  refine (Real.log_le_log (mulHeight₁_pos x) b).trans ?_
  rw [Real.log_pow, Real.log_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (by nlinarith [Real.log_two_lt_d9, g.cast_nonneg (α := ℝ)]) (Nat.cast_nonneg _)
theorem w739387 {N h t : ℕ} (w : Fin N → K) (i : ∀ j, IsIntegral ℤ (w j)) (sep : ∀ φ ψ : K →ₐ[ℚ] ℂ, (∀ j, φ (w j) = ψ (w j)) → φ = ψ)
    (b : ∀ (φ : K →+* ℂ) j, ‖φ (w j)‖ ≤ h) (t0 : 14 ≤ t) (n : N ≤ t) (l : h ≤ t) (r : finrank ℚ K ≤ t) : (discr K).natAbs ≤ 2 ^ t ^ 5 := by
  obtain ⟨ζ, w174531, top, w965372⟩ := w399838.K.w669762.v418731 w i sep b
  have a : ∀ {u}, u ≤ t → u ≤ 2 ^ t := fun u => u.trans t.lt_two_pow_self.le
  have m : ∀ {u v e f}, u ≤ 2 ^ e → v ≤ 2 ^ f → u * v ≤ 2 ^ (e + f) := fun u v => (Nat.mul_le_mul u v).trans_eq (pow_add _ _ _).symm
  have q : ∀ {u v e}, u ≤ 2 ^ e → v ≤ t → u ^ v ≤ 2 ^ (e * t) := fun u v => (Nat.pow_le_pow_left u _).trans
    ((pow_mul _ _ _).symm.trans_le (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ v)))
  have s : ∀ {u e}, u ≤ 2 ^ e → u + 1 ≤ 2 ^ (e + 1) := fun {u e} h => by have := e.one_le_two_pow; omega
  have B := m (a n) (m (q (s (m (m (a r) (a r)) (a n))) n) (a l))
  let pb := PowerBasis.ofAdjoinSimpleEqTop (w174531.tower_top (A := ℚ)) top
  have e : pb.gen = ζ := by simp [pb]
  rw [pb.finrank] at r
  obtain ⟨Δ, -, d1, d2, -⟩ := w399838.K.w669762.v724479 (B := 2 ^ ((t + ((t + t + t + 1) * t + t)) * t)) pb.basis
    (fun j => by rw [pb.basis_eq_pow, e]; exact w174531.pow _) fun φ j => by
      rw [pb.basis_eq_pow, e, map_pow, norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg _) (w965372 φ) _).trans (by exact_mod_cast q B (j.2.le.trans r))
  have d := d2.trans d1
  rw [← Int.natCast_natAbs, Nat.cast_le] at d
  refine d.trans ((m (pb.dim.factorial_le_pow.trans (q (a r) r)) (q (m (a r) (m le_rfl le_rfl)) r)).trans (Nat.pow_le_pow_right two_pos ?_))
  have w780697 : t ^ 2 ≤ t ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  have w991243 : t ^ 3 ≤ t ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith [Nat.mul_le_mul_right (t ^ 4) t0]
end w930540.w495262
