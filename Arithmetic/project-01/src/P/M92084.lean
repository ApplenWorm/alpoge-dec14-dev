import Mathlib
set_option autoImplicit false

namespace w438756.w338377
open NumberField Module Height
variable {K F E : Type} [Field K] [Field F] [Field E] [NumberField K] [NumberField F] [NumberField E]
theorem w301269 [Algebra K E] {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι K E) (i : ∀ j, IsIntegral ℤ (b j)) :
    ∃ δ ∈ differentIdeal (𝓞 K) (𝓞 E), (δ : E) = algebraMap K E (Algebra.discr K b) := by
  have m : algebraMap K E (Algebra.discr K b) ∈ IsLocalization.coeSubmodule E (differentIdeal (𝓞 K) (𝓞 E)) := by
    rw [coeSubmodule_differentIdeal (𝓞 K) K, Submodule.mem_div_iff_forall_mul_mem]
    intro x h
    have t : ∀ j, IsIntegral ℤ (Algebra.trace K E (x * b j)) := fun j =>
      let ⟨y, e⟩ := Submodule.mem_traceDual.1 h (b j) (Submodule.mem_one.2 ⟨⟨b j, i j⟩, rfl⟩); (show (y : K) = _ from e) ▸ y.2
    refine Submodule.mem_one.2 ⟨⟨_, show IsIntegral ℤ (algebraMap K E _ * x) from ?_⟩, rfl⟩
    have c := congrArg ((Algebra.traceMatrix K b).adjugate.mulVec) (Algebra.traceMatrix_of_basis_mulVec b x)
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at c
    rw [← Algebra.smul_def, ← b.sum_equivFun x, Finset.smul_sum]
    refine IsIntegral.sum _ fun j _ => ?_
    rw [smul_smul, Algebra.smul_def, show Algebra.discr K b * b.equivFun x j = _ from congrFun c j]
    refine (IsIntegral.algebraMap (IsIntegral.sum _ fun k _ => IsIntegral.mul ?_ (t k))).mul (i j)
    rw [Matrix.adjugate_apply]
    refine IsIntegral.det fun p q => ?_
    rw [Matrix.updateRow_apply, Pi.single_apply]
    split_ifs
    exacts [isIntegral_one, isIntegral_zero, Algebra.isIntegral_trace ((i p).mul (i q))]
  exact m
theorem w754461 (φ : E →+* ℂ) (x : E) : ‖φ x‖ ≤ mulHeight₁ x := by
  classical
  rw [NumberField.mulHeight₁_eq]
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (finprod_induction _ le_rfl (fun _ _ => one_le_mul_of_one_le_of_one_le) fun _ => le_max_right _ _))
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (InfinitePlace.mk φ))]
  exact ((le_max_left _ 1).trans (le_self_pow₀ (le_max_right _ _) InfinitePlace.mult_pos.ne')).trans
    (le_mul_of_one_le_right (by positivity) (Finset.prod_induction _ _ (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl
      fun _ _ => one_le_pow₀ (le_max_right _ _)))
theorem v387518 [Algebra K E] (f : F →+* E) (h : Submodule.span K (Set.range f) = ⊤) {t : ℝ} (t0 : 0 ≤ t)
    (s : ⊤ ≤ Submodule.span ℚ {x : F | logHeight₁ x ≤ t}) : finrank ℚ E ≤ finrank ℚ K * finrank ℚ F ∧
      Real.log |(discr E : ℝ)| ≤ finrank ℚ E * (finrank ℚ F * (2 * finrank ℚ F + 4 * t) + Real.log |(discr K : ℝ)|) := by
  classical
  have sp : ∀ X : Set F, ⊤ ≤ Submodule.span ℚ X → Submodule.span K (f '' X) = ⊤ := fun X u => top_unique (h.ge.trans (Submodule.span_le.2 (by
    rintro _ ⟨x, rfl⟩
    exact Submodule.span_le_restrictScalars ℚ K _ (Submodule.apply_mem_span_image_of_mem_span f.toRatAlgHom.toLinearMap (u trivial)))))
  have r : finrank K E ≤ finrank ℚ F :=
    (finrank_le_of_span_eq_top (Set.range_comp f _ ▸ sp _ (finBasis ℚ F).span_eq.ge)).trans_eq (Fintype.card_fin _)
  have n := finrank_mul_finrank ℚ K E
  refine ⟨n.ge.trans (Nat.mul_le_mul_left _ r), ?_⟩
  have := sp {x | IsIntegral ℤ x ∧ ∀ φ : F →+* ℂ, ‖φ x‖ ≤ Real.exp (2 * t)} (s.trans (Submodule.span_le.2 fun x u => by
    obtain ⟨m, o, a, i⟩ := exists_nat_le_mulHeight₁ x
    replace u := (Real.log_le_iff_le_exp (mulHeight₁_pos x)).1 u
    refine (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 o : (m : ℚ) ≠ 0)).1 (Submodule.subset_span ?_)
    rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
    exact ⟨i, fun φ => by
      rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast, two_mul, Real.exp_add]
      exact mul_le_mul (a.trans u) ((w754461 φ x).trans u) (norm_nonneg _) (Real.exp_pos _).le⟩))
  obtain ⟨v, m, e, l⟩ := Submodule.exists_fun_fin_finrank_span_eq K (f '' {x | IsIntegral ℤ x ∧ ∀ φ : F →+* ℂ, ‖φ x‖ ≤ Real.exp (2 * t)})
  obtain ⟨b, rfl⟩ : ∃ b : Basis _ K E, ⇑b = v := ⟨.mk l (e.trans this).ge, Basis.coe_mk _ _⟩
  have c := finrank_eq_card_basis b
  obtain ⟨δ, d, e⟩ := w301269 b fun j => let ⟨x, p, q⟩ := m j; q ▸ map_isIntegral_int f p.1
  have o : δ ≠ 0 := fun z => Algebra.discr_not_zero_of_basis K b (by simpa [z] using e.symm)
  have a : ∀ φ : E →ₐ[ℚ] ℂ, ‖φ δ‖ ≤ Real.exp (finrank ℚ F * (2 * finrank ℚ F + 4 * t)) := fun φ => by
    letI := (φ.toRingHom.comp (algebraMap K E)).toAlgebra
    let ε := Fintype.equivOfCardEq (c.symm.trans (AlgHom.card K E ℂ).symm)
    have k := Matrix.det_le (A := Algebra.embeddingsMatrixReindex K ℂ b ε) (abv := NormedField.toAbsoluteValue ℂ) (x := Real.exp (2 * t)) fun i j =>
      let ⟨x, p, q⟩ := m i; (congrArg (‖ε j ·‖) q).ge.trans (p.2 ((ε j).toRingHom.comp f))
    rw [e, show φ _ = _ from Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two K ℂ b ε, norm_pow]
    refine (pow_le_pow_left₀ (norm_nonneg _) k 2).trans ?_
    have r' : (finrank K E : ℝ) ≤ finrank ℚ F := Nat.cast_le.2 r
    have : ((finrank K E).factorial : ℝ) ≤ Real.exp (finrank ℚ F) ^ finrank K E := (Nat.cast_le.2 (Nat.factorial_le_pow _)).trans (by
      rw [Nat.cast_pow]; gcongr; linarith [Real.add_one_le_exp (finrank ℚ F : ℝ)])
    rw [← c, nsmul_eq_mul]
    refine (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right this (by positivity)) 2).trans ?_
    rw [← mul_pow, ← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_le_exp]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right r' (by positivity : (0 : ℝ) ≤ finrank ℚ F + 2 * t)]
  have N : (Ideal.absNorm (differentIdeal (𝓞 K) (𝓞 E)) : ℝ) ≤ Real.exp (finrank ℚ F * (2 * finrank ℚ F + 4 * t)) ^ finrank ℚ E := by
    refine (Nat.cast_le.2 (Nat.le_of_dvd (Nat.pos_of_ne_zero (by simpa)) (Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 d)))).trans ?_
    rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs, ← Complex.norm_intCast, ← Rat.cast_intCast, Algebra.coe_norm_int,
      show ((Algebra.norm ℚ (δ : E) : ℚ) : ℂ) = _ from Algebra.norm_eq_prod_embeddings ℚ ℂ _, norm_prod, ← AlgHom.card ℚ E ℂ, ← Finset.card_univ, ← Finset.prod_const]
    gcongr with φ
    exact a φ
  have D := congrArg (Nat.cast : ℕ → ℝ) (natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) E (𝓞 E))
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs] at D
  have p : ∀ (K : Type) [Field K] [NumberField K], (1 : ℝ) ≤ |(discr K : ℝ)| := fun K _ _ => by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  rw [Real.log_le_iff_le_exp (one_pos.trans_le (p E)), D, Real.exp_nat_mul, Real.exp_add, mul_pow, Real.exp_log (one_pos.trans_le (p K))]
  exact mul_le_mul N (pow_le_pow_right₀ (p K) (n ▸ Nat.le_mul_of_pos_left _ finrank_pos)) (by positivity) (by positivity)
theorem v479243 {L : Type} [Field L] [CharZero L] (j : K →+* L) (A : IntermediateField ℚ L) [Algebra K ↥(j.toRatAlgHom.fieldRange ⊔ A)]
    (e : ∀ c, (algebraMap K ↥(j.toRatAlgHom.fieldRange ⊔ A) c : L) = j c) :
    Submodule.span K (Set.range (IntermediateField.inclusion (le_sup_right : A ≤ j.toRatAlgHom.fieldRange ⊔ A)).toRingHom) = ⊤ := by
  have := (AlgEquiv.ofInjectiveField j.toRatAlgHom).isAlgebraic
  refine (fun W hW => hW.trans (top_unique fun ⟨x, h⟩ _ => ?_) : ∀ W, _ = W → _) _ rfl
  have m : x ∈ Subalgebra.toSubmodule j.toRatAlgHom.fieldRange.toSubalgebra * Subalgebra.toSubmodule A.toSubalgebra := by
    rwa [Subalgebra.mul_toSubmodule, ← @IntermediateField.sup_toSubalgebra_of_isAlgebraic_left _ _ _ _ _ _ A this]
  suffices ∃ h, (⟨x, h⟩ : ↥(j.toRatAlgHom.fieldRange ⊔ A)) ∈ W from this.2
  refine Submodule.mul_induction_on m ?_ fun x y ⟨a, p⟩ ⟨b, q⟩ => ⟨add_mem a b, add_mem p q⟩
  rintro _ ⟨c, rfl⟩ y u
  refine ⟨mul_mem (le_sup_left (b := A) ⟨c, rfl⟩) (le_sup_right (b := A) u), ?_⟩
  have := W.smul_mem c (hW.le (Submodule.subset_span ⟨⟨y, u⟩, rfl⟩))
  rw [Algebra.smul_def] at this
  exact Set.mem_of_eq_of_mem (Subtype.ext (by exact congrArg (· * y) (e c).symm)) this
open MvPolynomial
theorem hb {σ : Type} {P : MvPolynomial σ ℤ} {g : ℕ} {x : σ → E} {h : ℝ} (d : P.totalDegree ≤ g) (s : P.support.card ≤ 2 ^ g)
    (c : ∀ m, (P.coeff m).natAbs ≤ 2 ^ g) (l : finrank ℚ E ≤ h) (b : ∀ i, logHeight₁ (x i) ≤ h) : logHeight₁ (aeval x P) ≤ (2 ^ g * (3 * g) : ℕ) * h := by
  have h0 := (Nat.cast_nonneg _).trans l
  have w : ∀ m : ℕ, m ≤ 2 ^ g → totalWeight E * Real.log m ≤ g * h := fun m u => by
    rw [totalWeight_eq_finrank, mul_comm]
    refine mul_le_mul ?_ l (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    obtain rfl | o := m.eq_zero_or_pos
    · simp
    refine (Real.log_le_log (Nat.cast_pos.2 o) (Nat.cast_le.2 u)).trans ?_
    rw [Nat.cast_pow, Real.log_pow]
    exact mul_le_of_le_one_right g.cast_nonneg ((Real.log_le_sub_one_of_pos (by simp)).trans (by norm_num))
  have n : ∀ m : ℕ, m ≤ 2 ^ g → logHeight₁ (m : E) ≤ g * h := fun m u => le_trans (by simpa using logHeight₁_sum_le (.range m) fun _ => (1 : E)) (w m u)
  rw [aeval_def, eval₂_eq]
  refine (logHeight₁_sum_le _ _).trans ((add_le_add (w _ s) (Finset.sum_le_card_nsmul _ _ (g * h + g * h) fun m u =>
    (logHeight₁_mul_le _ _).trans (add_le_add ?_ ((logHeight₁_prod_le _ _).trans ?_)))).trans ?_)
  · have := n _ (c m)
    rcases (P.coeff m).natAbs_eq with e | e <;> rw [e] <;> simpa [logHeight₁_neg, -Nat.cast_natAbs] using this
  · refine (Finset.sum_le_sum fun i _ => (logHeight₁_pow _ _).trans_le (mul_le_mul_of_nonneg_left (b i) (Nat.cast_nonneg _))).trans ?_
    rw [← Finset.sum_mul, ← Nat.cast_sum]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((le_totalDegree u).trans d)) h0
  have : (P.support.card : ℝ) ≤ 2 ^ g := by exact_mod_cast s
  have p : (0 : ℝ) ≤ g * h := by positivity
  rw [nsmul_eq_mul]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right this p, mul_le_mul_of_nonneg_right (one_le_pow₀ (one_le_two (α := ℝ)) (n := g)) p]
theorem v833398 {σ Λ κ : Type} [Fintype σ] [Fintype Λ] [Fintype κ] [DecidableEq σ] [DecidableEq Λ] [DecidableEq κ] (y : σ → E) (mu t : Λ → E)
    (ρ : Λ → MvPolynomial (σ ⊕ Λ) ℤ) (u : κ → MvPolynomial (σ ⊕ Λ) ℤ) (t0 : ∀ l, t l ≠ 0)
    (r : ∀ l o, aeval (Sum.elim y mu) (pderiv o (ρ l)) = if .inr l = o then t l else 0) (v : κ → E) :
    let R : Λ ⊕ κ → MvPolynomial (σ ⊕ Λ ⊕ κ) ℤ := Sum.elim (fun l => rename (Sum.map id .inl) (ρ l)) fun k => X (.inr (.inr k)) - rename (Sum.map id .inl) (u k)
    (Matrix.of fun i j => aeval (Sum.elim y (Sum.elim mu v)) (pderiv (.inr j) (R i))).det ≠ 0 ∧ ∀ s i, ∑ l, Sum.elim (fun t => if s = t then 1 else 0)
      (Sum.elim 0 fun k => aeval (Sum.elim y mu) (pderiv (.inl s) (u k))) l * aeval (Sum.elim y (Sum.elim mu v)) (pderiv l (R i)) = 0 := by
  intro R
  have a : ∀ (P : MvPolynomial (σ ⊕ Λ) ℤ) o, aeval (Sum.elim y (Sum.elim mu v)) (pderiv (Sum.map id .inl o) (rename (Sum.map id .inl) P)) =
      aeval (Sum.elim y mu) (pderiv o P) := fun P o => by
    rw [pderiv_rename (Function.injective_id.sumMap Sum.inl_injective), aeval_rename, Sum.elim_comp_map]; rfl
  have a1 := fun P s => a P (.inl s)
  have a2 := fun P l => a P (.inr l)
  have b : ∀ (P : MvPolynomial (σ ⊕ Λ) ℤ) (k : κ), pderiv (.inr (.inr k)) (rename (Sum.map id Sum.inl) P) = 0 := fun P k => by
    induction P using MvPolynomial.induction_on with
    | mul_X p i h => cases i <;> simp [h]
    | _ => simp [*]
  simp only [Sum.map_inl, Sum.map_inr, id] at a1 a2
  refine ⟨?_, fun s i => ?_⟩
  · rw [show Matrix.of _ = Matrix.fromBlocks (.diagonal t) 0 (.of fun k l => -aeval (Sum.elim y mu) (pderiv (.inr l) (u k))) 1 from Matrix.ext (by
      rintro (i | i) (j | j) <;> simp [R, a2, b, r, Matrix.diagonal_apply, Matrix.one_apply, Pi.single_apply]), Matrix.det_fromBlocks_zero₁₂]
    simpa [Finset.prod_eq_zero_iff] using t0
  · cases i <;> simp [R, a1, b, r, Fintype.sum_sum_type, Pi.single_apply]
end w438756.w338377
