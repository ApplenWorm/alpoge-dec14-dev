import P.M08509
import P.M89270
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [w399838.w930260.Sc]
set_option autoImplicit false
noncomputable section
namespace w581521.w569026.w002806
open Matrix Polynomial Finset Module
variable {m n : ℕ}
section
variable {R A B : Type} [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B] {S : Subalgebra R (A × B)} {x x' : A} {y y' : B}
variable (h : (x, y) ∈ S) (h' : (x', y') ∈ S)
include h
include h'
end
section
variable {K : Type} [Field K] {a : M m K}
end
theorem w156252 (n : ℕ) : w399838.w930260.w213904 (w399838.w930260.w943200 n) (w399838.w930260.v836415 3) w399838.w930260.w943200 fun (c : ℕ) => ∀ (F : Type) [Field F] [NumberField F] (S : Set F) (T : ℝ) (j : F), finrank ℚ F ≤ n → 2 ≤ T → j ≠ 0 →
    ⊤ ≤ Submodule.span ℚ S → (∀ w ∈ S, IsIntegral ℤ w ∧ ∀ φ : F →ₐ[ℚ] ℂ, ‖φ w‖ ≤ T) → ∃ (Δ : ℕ) (s : F), 0 < Δ ∧ Δ ≤ T ^ c ∧
      (∀ t, (∀ w ∈ S, ∃ z : ℤ, Algebra.trace ℚ F (w * t) = z) → IsIntegral ℤ (Δ * t)) ∧ s ≠ 0 ∧ IsIntegral ℤ s ∧
      (∀ φ : F →ₐ[ℚ] ℂ, ‖φ s‖ ≤ T ^ c) ∧ Algebra.adjoin ℚ {s ^ 2 * j} = ⊤ := by
  classical
  refine ⟨n.factorial + (n + 2) * n + (n * (n * (2 * n) + 1) ^ n + 1), fun F _ _ S T j d w074002 w271445 sp h => ?_⟩
  have T1 : 1 ≤ T := by linarith
  obtain ⟨w, ws, w247127, w187560⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ S
  obtain ⟨b, rfl⟩ : ∃ b : Basis _ ℚ F, ⇑b = w := ⟨.mk w187560 (sp.trans_eq w247127.symm), Basis.coe_mk _ _⟩
  have d' : finrank ℚ (Submodule.span ℚ S) ≤ n := (Submodule.finrank_le _).trans d
  generalize finrank ℚ (Submodule.span ℚ S) = k at b ws d'
  have w879939 : Fintype.card (F →ₐ[ℚ] ℂ) ≤ n := (AlgHom.card ℚ F ℂ).trans_le d
  choose G hG using fun i i' => IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_trace (L := ℚ) ((h _ (ws i)).1.mul (h _ (ws i')).1))
  have e : Algebra.traceMatrix ℚ b = (Int.castRingHom ℚ).mapMatrix (of G) := Matrix.ext fun i i' => (hG i i').symm
  let L := fun φ : F →ₐ[ℚ] ℂ => ∑ i, monomial i.1 (φ (b i))
  have co : ∀ φ (i : Fin k), (L φ).coeff i = φ (b i) := fun φ i => by
    rw [finsetSum_coeff, sum_eq_single i (fun a _ k => coeff_monomial_of_ne _ (Fin.val_ne_of_ne k.symm)) (by simp), coeff_monomial_same]
  have w444354 : ∀ φ, (L φ ^ 2 * C (φ j)).natDegree ≤ 2 * n := fun φ => (natDegree_mul_C_le _ _).trans (natDegree_pow_le_of_le _
    (natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_monomial_le _).trans (i.2.le.trans d')))
  have φ₀ : F →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have key : ∀ φ x, L φ₀ = C x * L φ → x = 1 ∧ φ = φ₀ := fun φ x e => by
    have k : φ₀.toLinearMap = x • φ.toLinearMap := b.ext fun i => by simpa [co] using congrArg (coeff · i) e
    obtain rfl : 1 = x := by simpa using LinearMap.congr_fun k 1
    exact ⟨rfl, AlgHom.toLinearMap_injective (k.trans (one_smul _ _)).symm⟩
  obtain ⟨β, hβ⟩ : ∃ β : Fin (n * (2 * n) + 1), ∀ φ, (L φ₀ ^ 2 * C (φ₀ j) - if φ = φ₀ then 0 else L φ ^ 2 * C (φ j)).eval (β.1 : ℂ) ≠ 0 := by
    by_contra! z
    obtain ⟨φ, -, e⟩ := prod_eq_zero_iff.1 (eq_zero_of_natDegree_lt_card_of_eval_eq_zero (∏ φ, (L φ₀ ^ 2 * C (φ₀ j) -
      if φ = φ₀ then 0 else L φ ^ 2 * C (φ j))) (Nat.cast_injective.comp Fin.val_injective)
      (fun β => let ⟨φ, e⟩ := z β; (eval_prod _ _ _).trans (prod_eq_zero (mem_univ φ) e))
      ((Nat.lt_succ_of_le ((natDegree_prod_le _ _).trans ((sum_le_card_nsmul _ _ _ fun φ _ => (natDegree_sub_le _ _).trans (max_le (w444354 _) (by
        split_ifs; exacts [Nat.zero_le _, w444354 _]))).trans (Nat.mul_le_mul_right _ w879939)))).trans_eq (Fintype.card_fin _).symm))
    have c0 := C_ne_zero.2 ((map_ne_zero φ₀).2 w271445)
    split_ifs at e with k
    · exact zero_ne_one (key φ 0 (by simpa [w271445] using e)).1
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (φ j / φ₀ j) two_pos
    rw [(div_eq_iff ((map_ne_zero φ₀).2 w271445)).1 hx.symm, C_mul, C_pow, ← mul_assoc, ← mul_pow, sub_eq_zero, mul_left_inj' c0,
      sq_eq_sq_iff_eq_or_eq_neg, mul_comm, ← neg_mul, ← C_neg] at e
    exact k (e.elim (key _ _ · |>.2) (key _ _ · |>.2))
  have ev : ∀ φ, (L φ).eval (β.1 : ℂ) = φ (∑ i, b i * β.1 ^ i.1) := fun φ => by simp [L, eval_finsetSum]
  have d0 : ((of G).det : ℚ) ≠ 0 := by rw [Int.cast_det]; exact (congrArg det e).symm.trans_ne (Algebra.discr_not_zero_of_basis ℚ b)
  refine ⟨(of G).det.natAbs, ∑ i, b i * β.1 ^ i.1, Int.natAbs_pos.2 (Int.cast_ne_zero.1 d0), ?_, fun t ht => ?_,
    fun z => hβ φ₀ (by simp [ev, z]), IsIntegral.sum _ fun i _ => (h _ (ws i)).1.mul ((isIntegral_natCast _).pow _), fun φ => ?_, ?_⟩
  · rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_det]
    refine (det_le (abv := .abs) (x := T ^ (n + 2)) fun i i' => ?_).trans (le_trans ?_ (pow_le_pow_right₀ T1 le_self_add))
    · have := trace_eq_sum_embeddings ℂ (K := ℚ) (x := b i * b i')
      rw [← hG, eq_intCast, map_intCast] at this
      refine (Complex.norm_intCast _).symm.trans_le (this ▸ (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (T * T) fun φ _ => ?_).trans ?_))
      · rw [map_mul, norm_mul]; exact mul_le_mul ((h _ (ws i)).2 φ) ((h _ (ws i')).2 φ) (norm_nonneg _) (by linarith)
      · rw [nsmul_eq_mul, pow_add, pow_two]; exact mul_le_mul_of_nonneg_right ((Nat.cast_le.2 w879939).trans (w968726 w074002 n)) (by positivity)
    · rw [nsmul_eq_mul, Fintype.card_fin, pow_add T n.factorial, pow_mul]
      exact mul_le_mul ((Nat.cast_le.2 (Nat.factorial_le d')).trans (w968726 w074002 _)) (pow_le_pow_right₀ (one_le_pow₀ T1) d') (by positivity)
        (by positivity)
  · choose z hz using fun i => ht _ (ws i)
    have k := congrArg (((of G).adjugate.map (Int.castRingHom ℚ)) *ᵥ ·) (Algebra.traceMatrix_of_basis_mulVec b t)
    simp only [e, mulVec_mulVec, RingHom.mapMatrix_apply, ← Matrix.map_mul, adjugate_mul, mul_comm t, hz] at k
    have : IsIntegral ℤ ((of G).det * t) := by
      rw [← b.sum_equivFun t, mul_sum]
      refine IsIntegral.sum _ fun i _ => ?_
      have : (of G).det * b.equivFun t i = (((of G).adjugate *ᵥ z) i : ℤ) := by
        simpa [mulVec, dotProduct, one_apply, -zsmul_eq_mul, Matrix.intCast_apply] using congrFun k i
      rw [← Rat.cast_intCast, ← Rat.smul_def, smul_smul, this, Int.cast_smul_eq_zsmul]
      exact (h _ (ws i)).1.smul _
    rw [Nat.cast_natAbs]
    rcases abs_choice (of G).det with k | k <;> rw [k]
    exacts [this, by rw [Int.cast_neg, neg_mul]; exact this.neg]
  · rw [map_sum]
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (((n * (2 * n) + 1) ^ n : ℕ) * T) fun i _ => ?_).trans
      (le_trans ?_ (pow_le_pow_right₀ T1 le_add_self)))
    · rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast, mul_comm, ← Nat.cast_pow]
      exact mul_le_mul (Nat.cast_le.2 ((Nat.pow_le_pow_left β.2.le _).trans (Nat.pow_le_pow_right (by omega) (i.2.le.trans d'))))
        ((h _ (ws i)).2 φ) (norm_nonneg _) (by positivity)
    · rw [nsmul_eq_mul, pow_succ, ← mul_assoc, ← Nat.cast_mul, card_univ, Fintype.card_fin]
      exact mul_le_mul_of_nonneg_right ((Nat.cast_le.2 (Nat.mul_le_mul_right _ d')).trans (w968726 w074002 _)) (by linarith)
  · rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic _),
      (Field.primitive_element_iff_algHom_eq_of_eval ℚ ℂ (fun _ => IsAlgClosed.splits _) _ φ₀).2 fun φ e => by_contra fun k =>
        hβ φ (by rw [if_neg (Ne.symm k)]; simpa [ev, sub_eq_zero] using e), IntermediateField.top_toSubalgebra]
end w581521.w569026.w002806
