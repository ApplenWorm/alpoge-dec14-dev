import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import P.M85889
import P.M34665

open w403962.v050459
namespace w595962.w325710

open Module

variable {L : Type} [Field L] [NumberField L] {D R : ℕ}

theorem w722859 {N : ℕ} {z : Fin N → L} (h : IntermediateField.adjoin ℚ (Set.range z) = ⊤)
    (hD : finrank ℚ L ≤ D) : ∃ t ≤ N * D ^ 2, ∃ pb : PowerBasis ℚ L, pb.gen = ∑ i : Fin N,
      (t : L) ^ i.1 * z i := by
  classical
  let φ : L →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let P (ψ : L →ₐ[ℚ] ℂ) : Polynomial ℂ := ∑ i : Fin N, .monomial i (φ (z i) - ψ (z i))
  have P₀ : ∀ ψ ∈ Finset.univ.erase φ, P ψ ≠ 0 :=
    fun ψ hψ e => Finset.ne_of_mem_erase hψ (AlgHom.ext fun x => by
    refine congr($(IntermediateField.algHom_ext_of_eq_adjoin ℚ h.symm
      (φ₁ := ψ.comp (IntermediateField.val ⊤))
      (φ₂ := φ.comp (IntermediateField.val ⊤)) ?_) ⟨x, trivial⟩)
    rintro _ ⟨i, rfl⟩
    have := congrArg (Polynomial.coeff · i) e
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Fin.val_inj,
      Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Polynomial.coeff_zero] at this
    exact (sub_eq_zero.1 this).symm)
  have deg : (∏ ψ ∈ Finset.univ.erase φ, P ψ).natDegree < Fintype.card (Fin (N * D ^ 2 + 1)) := by
    refine ((Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_card_nsmul _ _ N fun ψ _ =>
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
        (Polynomial.natDegree_monomial_le _).trans i.2.le)).trans_lt ?_
    rw [Fintype.card_fin, smul_eq_mul, mul_comm, Nat.lt_succ_iff]
    refine Nat.mul_le_mul_left N (Finset.card_erase_le.trans ?_)
    rw [Finset.card_univ, AlgHom.card]
    exact hD.trans (Nat.le_self_pow two_ne_zero D)
  obtain ⟨t, ht⟩ := not_forall.1 fun e => Finset.prod_ne_zero_iff.2 P₀
    (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := fun t : Fin (N * D ^ 2 + 1) =>
      (t.1 : ℂ))
      (Nat.cast_injective.comp Fin.val_injective) e deg)
  refine ⟨t, t.is_le, _, PowerBasis.ofAdjoinSimpleEqTop_gen (Algebra.IsIntegral.isIntegral _)
    ((Field.primitive_element_iff_algHom_eq_of_eval ℚ ℂ (fun _ =>
      IsAlgClosed.splits _) _ φ).2 fun ψ e => ?_)⟩
  by_contra ne
  rw [Polynomial.eval_prod] at ht
  refine ht (Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm ne, Finset.mem_univ ψ⟩) ?_)
  simpa [P, Polynomial.eval_finsetSum, sub_mul, sub_eq_zero, mul_comm] using e

theorem w013662 {x : L} (int : IsIntegral ℤ x) (hD : finrank ℚ L ≤ D) (hR : R ≠ 0)
    (h : ∀ σ : L →+* ℂ, ‖σ x‖ ≤ R) (i : ℕ) : ((minpoly ℤ x).coeff i).natAbs ≤ (2 * R) ^ D := by
  have := NumberField.Embeddings.coeff_bdd_of_norm_le h i
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ int, Polynomial.coeff_map, eq_intCast,
    Int.norm_cast_rat,
    Int.norm_eq_abs, max_eq_left (Nat.one_le_cast.2 hR.bot_lt), ← Int.cast_abs,
      ← Nat.cast_natAbs] at this
  refine le_trans (by exact_mod_cast this) (le_trans ?_ (Nat.pow_le_pow_right (by positivity) hD))
  rw [mul_pow, mul_comm]
  exact Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _)

open Matrix in
theorem w566549 (pb : PowerBasis ℚ L) (int : IsIntegral ℤ pb.gen) (hD : pb.dim ≤ D)
    (hR : R ≠ 0)
    (h : ∀ σ : L →+* ℂ, ‖σ pb.gen‖ ≤ R) {c B : ℕ} (hc : c ≠ 0) (hB : w381669 D R c ≤ B)
      {x : L}
    (hx : IsIntegral ℤ (c * x)) (h' : ∀ σ : L →+* ℂ, ‖σ x‖ ≤ R) (i : Fin pb.dim) :
      pb.basis.repr x i ∈ v193216.w718459 B := by
  have R₁ : (1 : ℝ) ≤ R := Nat.one_le_cast.2 hR.bot_lt
  have c₁ : (1 : ℝ) ≤ c := Nat.one_le_cast.2 hc.bot_lt
  have ib (j) : IsIntegral ℤ (pb.basis j) := pb.basis_eq_pow j ▸ int.pow _
  have w582664 (σ : L →+* ℂ) (j) : ‖σ (pb.basis j)‖ ≤ R ^ D := by
    rw [pb.basis_eq_pow, map_pow, norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) (h σ) _).trans (pow_le_pow_right₀ R₁ (j.2.le.trans hD))
  have tr (y : L) (i : IsIntegral ℤ y) (s : ∀ σ : L →+* ℂ, ‖σ y‖ ≤ c * R ^ D) (j) :
      ∃ t : ℤ, (t : ℚ) = Algebra.trace ℚ L (y * pb.basis j) ∧
        |t| ≤ (c * D * R ^ (2 * D) + 1 : ℕ) := by
    obtain ⟨t, e⟩ :=
      IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_trace (L := ℚ) (i.mul (ib j)))
    refine ⟨t, e, ?_⟩
    have := norm_sum_le_of_le Finset.univ (f := fun σ : L →ₐ[ℚ] ℂ => σ (y * pb.basis j))
      (n := fun _ => (c * R ^ D * R ^ D : ℝ)) fun σ _ => by
        rw [map_mul, norm_mul]
        exact mul_le_mul (s σ) (w582664 σ j) (norm_nonneg _) (by positivity)
    rw [← trace_eq_sum_embeddings, ← e, Finset.sum_const, Finset.card_univ, AlgHom.card,
      pb.finrank] at this
    simp only [eq_intCast, map_intCast, Complex.norm_intCast, nsmul_eq_mul] at this
    replace this := this.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hD) (by positivity))
    rw [← Int.cast_le (R := ℝ)]
    push_cast
    rw [two_mul, pow_add]
    linarith
  choose A A₁ A₂ using fun i => tr _ (ib i) fun σ => (w582664 σ i).trans (le_mul_of_one_le_left (by
    positivity) c₁)
  choose t t₁ t₂ using tr _ hx fun σ => by
    rw [map_mul, norm_mul, map_natCast, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left ((h' σ).trans (le_self_pow₀ R₁ (i.pos.trans_le hD).ne'))
      c.cast_nonneg
  have e : (Int.castRingHom ℚ).mapMatrix (of A) = Algebra.traceMatrix ℚ pb.basis := Matrix.ext A₁
  have d : ((of A).det : ℚ) = (Algebra.traceMatrix ℚ pb.basis).det :=
    e ▸ (Int.castRingHom ℚ).map_det _
  have d₀ : (of A).det ≠ 0 :=
    Int.cast_ne_zero.1 (d.trans_ne (Algebra.discr_not_zero_of_basis ℚ pb.basis))
  have w236842 (N : Matrix (Fin pb.dim) (Fin pb.dim) ℤ) (s : ∀ i j,
    |N i j| ≤ (c * D * R ^ (2 * D) + 1 : ℕ)) :
      |N.det * c| ≤ B := by
    have := det_le (abv := AbsoluteValue.abs) s
    rw [Fintype.card_fin, nsmul_eq_mul, ← Nat.cast_pow, ← Nat.cast_mul] at this
    rw [abs_mul, Nat.abs_cast, mul_comm]
    refine (mul_le_mul_of_nonneg_left this c.cast_nonneg).trans ?_
    rw [← Nat.cast_mul, Nat.cast_le, ← mul_assoc]
    refine le_trans ?_ hB
    unfold w381669
    gcongr
  refine v193216.w567465 (p := ((of A).updateCol i t).det)
    (mul_ne_zero d₀ (Nat.cast_ne_zero.2 hc)) ?_
    (le_trans ?_ (w236842 ((of A).updateCol i t) fun j k => ?_)) (w236842 _ A₂)
  · have k := congrFun (cramer_eq_adjugate_mulVec (Algebra.traceMatrix ℚ pb.basis) fun j => t j) i
    rw [cramer_apply, funext t₁, ← Algebra.traceMatrix_of_basis_mulVec, mulVec_mulVec, adjugate_mul,
      Algebra.traceMatrix_of_basis_mulVec, ← funext t₁, smul_mulVec, one_mulVec, ← nsmul_eq_mul,
        map_nsmul] at k
    have u := (Int.castRingHom ℚ).map_det ((of A).updateCol i t)
    rw [RingHom.mapMatrix_apply, map_updateCol, ← RingHom.mapMatrix_apply, e] at u
    simpa [d, mul_assoc, -PowerBasis.coe_basis] using (u.trans k).symm
  · rw [abs_mul, Nat.abs_cast]
    exact le_mul_of_one_le_right (abs_nonneg _) (Nat.one_le_cast.2 hc.bot_lt)
  · rw [updateCol_apply]
    split_ifs
    exacts [t₂ j, A₂ j k]

end w595962.w325710
