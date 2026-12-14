module
public import P.M51105

@[expose] public section

noncomputable section
namespace w387988.w430892.w907770
open Height w439130.V.w618655 Module

private theorem w105144 {t : ℝ} (ht : 0 ≤ t) {h : ℕ} (hl : Real.posLog t ≤ h) : t ≤ 3 ^ h := by
  have h1 : max 1 t ≤ Real.exp h := by
    rw [← Real.exp_log (lt_of_lt_of_le one_pos (le_max_left 1 t)), Real.exp_le_exp,
      ← Real.posLog_eq_log_max_one ht]
    exact hl
  calc t ≤ max 1 t := le_max_right _ _
    _ ≤ Real.exp h := h1
    _ = Real.exp 1 ^ h := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ 3 ^ h := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le h

private theorem w984972 {k : Type} [Field k] [NumberField k] {x : k} {h : ℕ}
    (hx : logHeight₁ x ≤ h) (φ : k →+* ℂ) : ‖φ x‖ ≤ 3 ^ h := by
  refine w105144 (norm_nonneg _) (le_trans ?_ hx)
  rw [NumberField.logHeight₁_eq]
  set v := NumberField.InfinitePlace.mk φ
  have w573381 : v x = ‖φ x‖ := NumberField.InfinitePlace.apply φ x
  have h1 : Real.posLog ‖φ x‖ ≤ ∑ w : NumberField.InfinitePlace k, (w.mult : ℝ) * Real.posLog (w x) := by
    calc Real.posLog ‖φ x‖ ≤ (v.mult : ℝ) * Real.posLog (v x) := by
          rw [w573381]
          exact le_mul_of_one_le_left Real.posLog_nonneg NumberField.InfinitePlace.one_le_mult
      _ ≤ _ := Finset.single_le_sum
          (f := fun w : NumberField.InfinitePlace k => (w.mult : ℝ) * Real.posLog (w x))
          (fun w _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg) (Finset.mem_univ v)
  have h2 : 0 ≤ ∑ᶠ w : NumberField.FinitePlace k, Real.posLog (w x) :=
    finsum_nonneg fun _ => Real.posLog_nonneg
  linarith

theorem w416947 {k : Type} [Field k] [NumberField k] {x : k} {h : ℕ}
    (hx : logHeight₁ x ≤ h) : w536890 (7 * (h + 1) * (finrank ℚ k + 1)) fun _ : Unit => x := by
  classical
  set n := finrank ℚ k with hn
  obtain ⟨d, w579870, w702439, hint⟩ := NumberField.exists_nat_le_mulHeight₁ x
  have hH : mulHeight₁ x ≤ 3 ^ h := w105144 (mulHeight₁_pos x).le (by
    rw [Real.posLog_eq_log (by rw [abs_of_pos (mulHeight₁_pos x)]; exact one_le_mulHeight₁ x)]
    exact hx)
  have hd : d ≤ 3 ^ h := by exact_mod_cast w702439.trans hH
  have hy : ∀ φ : k →+* ℂ, ‖φ (d * x)‖ ≤ 9 ^ h := fun φ => by
    rw [map_mul, norm_mul, map_natCast, Complex.norm_natCast,
      show (9 : ℝ) ^ h = 3 ^ h * 3 ^ h by rw [← mul_pow]; norm_num]
    exact mul_le_mul (w702439.trans hH) (w984972 hx φ) (norm_nonneg _) (by positivity)
  set c := minpoly ℤ ((d : k) * x) with w839225
  have w428092 := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
  have hc : ∀ i, (c.coeff i).natAbs ≤ 9 ^ (h * n) * 2 ^ n := fun i => by
    have h1 := NumberField.Embeddings.coeff_bdd_of_norm_le (A := ℂ) hy i
    rw [w428092, Polynomial.coeff_map, max_eq_left (one_le_pow₀ (by norm_num)), ← pow_mul] at h1
    have h2 : ((c.coeff i).natAbs : ℝ) ≤ 9 ^ (h * n) * 2 ^ n :=
      calc ((c.coeff i).natAbs : ℝ) = ‖algebraMap ℤ ℚ (c.coeff i)‖ := by
            rw [eq_intCast, Nat.cast_natAbs, Int.norm_cast_rat, Int.norm_eq_abs, Int.cast_abs]
        _ ≤ _ := h1
        _ ≤ _ := by gcongr; exact_mod_cast Nat.choose_le_two_pow _ _
    exact_mod_cast h2
  have w795580 : c.natDegree ≤ n := by
    have h1 := minpoly.natDegree_le (A := ℚ) ((d : k) * x)
    rwa [w428092, Polynomial.natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int] at h1
  set P : Polynomial ℤ := c.comp (Polynomial.C (d : ℤ) * Polynomial.X) with w799076
  have hPc : ∀ i, P.coeff i = c.coeff i * (d : ℤ) ^ i := fun i => Polynomial.comp_C_mul_X_coeff
  have hP0 : P ≠ 0 := by
    intro h0
    have h1 := hPc c.natDegree
    rw [h0, Polynomial.coeff_zero, (minpoly.monic hint).coeff_natDegree, one_mul] at h1
    exact pow_ne_zero _ (by exact_mod_cast w579870) h1.symm
  have hPdeg : ∀ i, P.coeff i ≠ 0 → i ≤ n := fun i hi => by
    rw [hPc] at hi
    exact (Polynomial.le_natDegree_of_ne_zero (left_ne_zero_of_mul hi)).trans w795580
  have w432456 : Polynomial.aeval x P = 0 := by
    rw [w799076, Polynomial.aeval_comp, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, eq_intCast, Int.cast_natCast]
    exact minpoly.aeval ℤ ((d : k) * x)
  have hsupp : ∀ a ∈ ((MvPolynomial.uniqueAlgEquiv ℤ Unit).symm P).support, a () ≤ n := fun a ha => by
    have h1 := MvPolynomial.mem_support_iff.1 ha
    rw [MvPolynomial.coeff_uniqueAlgEquiv_symm] at h1
    exact hPdeg _ h1
  refine ⟨(MvPolynomial.uniqueAlgEquiv ℤ Unit).symm P,
    (map_ne_zero_iff _ (MvPolynomial.uniqueAlgEquiv ℤ Unit).symm.injective).2 hP0, ⟨?_, ?_⟩, ?_⟩
  · refine Finset.sup_le fun a ha => ?_
    have h1 : (a.sum fun _ e => e) = a () := by simp [Finsupp.sum_fintype]
    rw [h1]
    exact (hsupp a ha).trans (by nlinarith)
  · calc ∑ a ∈ ((MvPolynomial.uniqueAlgEquiv ℤ Unit).symm P).support,
          (((MvPolynomial.uniqueAlgEquiv ℤ Unit).symm P).coeff a).natAbs
        = ∑ a ∈ ((MvPolynomial.uniqueAlgEquiv ℤ Unit).symm P).support, (P.coeff (a ())).natAbs :=
          Finset.sum_congr rfl fun a _ => by rw [MvPolynomial.coeff_uniqueAlgEquiv_symm]
      _ = ∑ i ∈ ((MvPolynomial.uniqueAlgEquiv ℤ Unit).symm P).support.image (fun a => a ()),
          (P.coeff i).natAbs :=
          (Finset.sum_image (f := fun i => (P.coeff i).natAbs) (g := fun a : Unit →₀ ℕ => a ())
            fun a _ b _ hab => Finsupp.ext fun (u : Unit) => by cases u; exact hab).symm
      _ ≤ ∑ i ∈ Finset.range (n + 1), (P.coeff i).natAbs := Finset.sum_le_sum_of_subset fun i hi => by
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hi
          exact Finset.mem_range.2 (Nat.lt_succ_of_le (hsupp a ha))
      _ ≤ ∑ _i ∈ Finset.range (n + 1), 27 ^ (h * n) * 2 ^ n := Finset.sum_le_sum fun i hi => by
          have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
          rw [hPc, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
          calc (c.coeff i).natAbs * d ^ i ≤ (9 ^ (h * n) * 2 ^ n) * (3 ^ h) ^ n :=
                Nat.mul_le_mul (hc i) ((Nat.pow_le_pow_left hd i).trans
                  (Nat.pow_le_pow_right (by positivity) hi'))
            _ = 27 ^ (h * n) * 2 ^ n := by
                rw [← pow_mul, show (27 : ℕ) = 9 * 3 by norm_num, mul_pow]; ring
      _ = (n + 1) * (27 ^ (h * n) * 2 ^ n) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ 2 ^ n * (2 ^ (5 * (h * n)) * 2 ^ n) := Nat.mul_le_mul Nat.lt_two_pow_self
          (Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left (show 27 ≤ 2 ^ 5 by norm_num) _).trans_eq
            (pow_mul 2 5 (h * n)).symm))
      _ = 2 ^ (2 * n + 5 * (h * n)) := by rw [← pow_add, ← pow_add]; ring_nf
      _ ≤ 2 ^ (7 * (h + 1) * (n + 1)) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  · rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_const_uniqueAlgEquiv_symm, ← Polynomial.aeval_def]
    exact w432456

end w387988.w430892.w907770
