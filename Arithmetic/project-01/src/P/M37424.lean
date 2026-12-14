import Mathlib
set_option autoImplicit false

namespace w858682.w882135
open MvPolynomial IntermediateField
noncomputable section
variable {k L τ ι : Type} [Field k] [Field L] [Algebra k L] {y : τ → L} {θ a : L}

theorem w026919 (i : τ) (p : MvPolynomial τ k) : (pderiv i p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum, map_sum]
  exact totalDegree_finsetSum_le fun m a => by
    rw [pderiv_monomial]
    exact (totalDegree_monomial_le _ _).trans ((Finsupp.degree_mono tsub_le_self).trans (le_totalDegree a))
theorem w172739 {q : τ → MvPolynomial ι k} {d : ℕ} (h : ∀ o, (q o).totalDegree ≤ d) (χ : MvPolynomial τ k) :
    (bind₁ q χ).totalDegree ≤ χ.totalDegree * d := by
  conv_lhs => rw [χ.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun m a => ?_
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun o _ => (totalDegree_pow _ _).trans
    (Nat.mul_le_mul_left _ (h o))).trans ((Finset.sum_mul _ _ _).ge.trans (Nat.mul_le_mul_right _ (le_totalDegree a))))
theorem w678131 (χ : MvPolynomial (Option τ) k) :
    optionEquivLeft k τ (pderiv none χ) = (optionEquivLeft k τ χ).derivative := by
  classical
  induction χ using MvPolynomial.induction_on with
  | C c => simp
  | add p q u v => simp only [map_add, u, v]
  | mul_X p o u => cases o <;> simp [u, mul_comm]
theorem w362701 (χ : MvPolynomial (Option τ) k) :
    (optionEquivLeft k τ χ).eval₂ (aeval y : MvPolynomial τ k →ₐ[k] L).toRingHom θ = aeval (fun o => o.elim θ y) χ := by
  induction χ using MvPolynomial.induction_on with
  | C c => simp
  | add p q u v => rw [map_add, map_add, Polynomial.eval₂_add, u, v]
  | mul_X p o u => rw [map_mul, map_mul, Polynomial.eval₂_mul, u]; cases o <;> simp
variable [CharZero k]
theorem v709014 (i : AlgebraicIndependent k y) {χ : MvPolynomial (Option τ) k} (z : χ ≠ 0) (e : aeval (fun o => o.elim θ y) χ = 0) :
    ∃ ψ : MvPolynomial (Option τ) k, ψ.totalDegree ≤ χ.totalDegree ∧ aeval (fun o => o.elim θ y) ψ = 0 ∧
      aeval (fun o => o.elim θ y) (pderiv none ψ) ≠ 0 := by
  induction h : (optionEquivLeft k τ χ).natDegree using Nat.strong_induction_on generalizing χ with
  | _ n ih =>
    subst h
    have d : (optionEquivLeft k τ χ).natDegree ≠ 0 := fun d => z ((map_eq_zero_iff _ (optionEquivLeft k τ).injective).1 (by
      rw [← w362701, Polynomial.eq_C_of_natDegree_eq_zero d, Polynomial.eval₂_C] at e
      rw [Polynomial.eq_C_of_natDegree_eq_zero d, i.eq_zero_of_aeval_eq_zero _ e, map_zero]))
    refine (eq_or_ne _ 0).elim (fun u => ?_) fun u => ⟨χ, le_rfl, e, u⟩
    exact (ih _ (w678131 χ ▸ Polynomial.natDegree_derivative_lt d) (fun v => d (Polynomial.derivative_eq_zero.1
      (by rw [← w678131, v, map_zero]))) u rfl).imp fun ψ p => ⟨p.1.trans (w026919 _ _), p.2⟩
theorem v418731 [Fintype ι] (K : IntermediateField k L) [FiniteDimensional K L] {x : ι → L}
    (t : ∀ φ ψ : L →ₐ[K] AlgebraicClosure L, (∀ i, φ (x i) = ψ (x i)) → φ = ψ) : ∃ n : ι → k, K⟮∑ i, n i • x i⟯ = ⊤ := by
  classical
  have : CharZero K := algebraRat.charZero _
  obtain ⟨n, h⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (fun p : {p : (L →ₐ[K] AlgebraicClosure L) × _ // p.1 ≠ p.2} =>
    LinearMap.ker (Fintype.linearCombination k fun i => p.1.1 (x i) - p.1.2 (x i))) fun p e => p.2 (t _ _ fun i => by
      simpa [sub_eq_zero] using e.ge (Submodule.mem_top (x := Pi.single i 1)))
  refine ⟨n, (Field.primitive_element_iff_algHom_eq_of_eval' K (AlgebraicClosure L) (fun _ => IsAlgClosed.splits _) _).2
    fun φ ψ e => by_contra fun d => h ⟨(φ, ψ), d⟩ ?_⟩
  have s : ∀ (φ : L →ₐ[K] AlgebraicClosure L) (c : k) z, φ (c • z) = c • φ z := fun φ => map_smul (φ.restrictScalars k)
  simpa [Fintype.linearCombination_apply, smul_sub, sub_eq_zero, s] using e
theorem v966035 (i : AlgebraicIndependent k y) [FiniteDimensional (adjoin k (Set.range y)) L] (p : (adjoin k (Set.range y))⟮θ⟯ = ⊤)
    (h : ∀ O : ValuationSubring L, (∀ c, algebraMap k L c ∈ O) → (∀ j, y j ∈ O) → θ ∈ O ∧ a ∈ O) {χ : MvPolynomial (Option τ) k}
    (e : aeval (fun o => o.elim θ y) χ = 0) : ∃ A : MvPolynomial (Option τ) k,
      aeval (fun o => o.elim θ y) (pderiv none χ) * a = aeval (fun o => o.elim θ y) A := by
  let K := adjoin k (Set.range y)
  have : CharZero K := algebraRat.charZero _
  let y' : τ → K := fun j => ⟨y j, subset_adjoin _ _ ⟨j, rfl⟩⟩
  have v : ∀ P : MvPolynomial τ k, (aeval y' P).1 = aeval y P := fun P => (comp_aeval_apply y' K.val P)
  let _ := (aeval y' : MvPolynomial τ k →ₐ[k] K).toAlgebra
  let _ := (aeval y : MvPolynomial τ k →ₐ[k] L).toAlgebra
  have : IsScalarTower (MvPolynomial τ k) K L := .of_algebraMap_eq fun P => (v P).symm
  have : FaithfulSMul (MvPolynomial τ k) L := (faithfulSMul_iff_algebraMap_injective _ _).2 i
  have : FaithfulSMul (MvPolynomial τ k) K := (faithfulSMul_iff_algebraMap_injective _ _).2 fun P Q u =>
    i ((v P).symm.trans ((congrArg Subtype.val u).trans (v Q)))
  have := IsFractionRing.of_field (MvPolynomial τ k) K fun z => let ⟨P, Q, u⟩ := (mem_adjoin_range_iff k y z.1).1 z.2
    ⟨P, Q, Subtype.ext (u.trans (congrArg₂ (· / ·) (v P) (v Q)).symm)⟩
  have it : ∀ b : L, (∀ O : ValuationSubring L, (∀ c, algebraMap k L c ∈ O) → (∀ j, y j ∈ O) → b ∈ O) →
      IsIntegral (MvPolynomial τ k) b := fun b u => by_contra fun n => by
    have : IsIntegrallyClosedIn (integralClosure (MvPolynomial τ k) L).toSubring L :=
      inferInstanceAs (IsIntegrallyClosedIn (integralClosure (MvPolynomial τ k) L) L)
    obtain ⟨O, c, d⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (R := (integralClosure _ L).toSubring) n
    have w : ∀ P : MvPolynomial τ k, aeval y P ∈ O := fun P => c ((integralClosure _ L).algebraMap_mem P)
    exact d (u O (fun c => aeval_C y c ▸ w (C c)) fun j => aeval_X (R := k) y j ▸ w (X j))
  have w583220 := it θ fun O c d => (h O c d).1
  have m : a ∈ (Algebra.traceForm K L).dualSubmodule (Subalgebra.toSubmodule (Algebra.adjoin (MvPolynomial τ k) {θ})) := fun b u =>
    Submodule.mem_one.2 (IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_trace
      ((it a fun O c d => (h O c d).2).mul (adjoin_le_integralClosure w583220 u))))
  rw [traceForm_dualSubmodule_adjoin _ K (by
    rw [← adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic θ), p, top_toSubalgebra]) w583220,
    Algebra.adjoin_singleton_eq_range_aeval] at m
  obtain ⟨_, ⟨q, rfl⟩, rfl⟩ := m
  obtain ⟨g, u⟩ := minpoly.isIntegrallyClosed_dvd w583220 ((w362701 χ).trans e)
  have s := (Algebra.IsSeparable.isSeparable K θ).aeval_derivative_ne_zero (minpoly.aeval K θ)
  refine ⟨(optionEquivLeft k τ).symm (g * q), ?_⟩
  rw [← w362701, ← w362701, AlgEquiv.apply_symm_apply, w678131, u]
  show Polynomial.aeval θ _ * ((Polynomial.aeval θ (minpoly K θ).derivative)⁻¹ * Polynomial.aeval θ q) = Polynomial.aeval θ _
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' K w583220, Polynomial.derivative_map, Polynomial.aeval_map_algebraMap] at s ⊢
  rw [Polynomial.derivative_mul, map_add, map_mul, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero, mul_mul_mul_comm,
    mul_inv_cancel₀ s, one_mul]
theorem v537254 [Fintype ι] {x : ι → L} (w504903 : ∀ b : L, ∃ G H : MvPolynomial ι k, aeval x H ≠ 0 ∧ b = aeval x G / aeval x H) (e : τ → ι)
    (i : AlgebraicIndependent k (x ∘ e)) (al : ∀ j, IsAlgebraic (Algebra.adjoin k (Set.range (x ∘ e))) (x j)) {r : MvPolynomial τ k}
    (w575353 : aeval (x ∘ e) r ≠ 0) (hr : ∀ O : ValuationSubring L, (∀ c, algebraMap k L c ∈ O) → (∀ j, x (e j) ∈ O) →
      ∀ j, aeval (x ∘ e) r * x j ∈ O) {d N : ℕ} (w293067 : r.totalDegree + 1 ≤ d)
    (g2 : ∀ q : Option τ → MvPolynomial ι k, (∀ o, (q o).totalDegree ≤ d) → ¬ AlgebraicIndependent k (fun o => aeval x (q o)) →
      ∃ χ : MvPolynomial (Option τ) k, χ ≠ 0 ∧ χ.totalDegree ≤ N ∧ aeval (fun o => aeval x (q o)) χ = 0) :
    ∃ Δ : MvPolynomial ι k, Δ.totalDegree ≤ N * d + d ∧ aeval x Δ ≠ 0 ∧ ∀ a, (∀ O : ValuationSubring L, (∀ c, algebraMap k L c ∈ O) →
      ∃ j, O.valuation a ≤ O.valuation (x j)) → ∃ A : MvPolynomial ι k, aeval x Δ * a = aeval x A := by
  let K := adjoin k (Set.range (x ∘ e))
  have mem : ∀ {σ : Type} (z : σ → L) (P : MvPolynomial σ k), aeval z P ∈ adjoin k (Set.range z) := fun z P =>
    (mem_adjoin_range_iff k z _).2 ⟨P, 1, by simp⟩
  have : FiniteDimensional K (adjoin K (Set.range x)) := finiteDimensional_adjoin (by
    rintro _ ⟨j, rfl⟩; exact (isAlgebraic_adjoin_iff.2 (al j)).isIntegral)
  have : FiniteDimensional K L := .of_surjective (adjoin K (Set.range x)).val.toLinearMap fun b => let ⟨G, H, _, u⟩ := w504903 b
    ⟨⟨b, (adjoin_le_iff (T := (adjoin K (Set.range x)).restrictScalars k)).2 (subset_adjoin K _) (u ▸ div_mem (mem x G) (mem x H))⟩, rfl⟩
  obtain ⟨n, p⟩ := v418731 K (x := fun j => aeval (x ∘ e) r * x j) fun φ ψ h => AlgHom.ext fun b => by
    obtain ⟨G, H, -, rfl⟩ := w504903 b
    have u : ψ (aeval (x ∘ e) r) = φ (aeval (x ∘ e) r) := (ψ.commutes ⟨_, mem _ r⟩).trans (φ.commutes ⟨_, mem _ r⟩).symm
    have v : ∀ P : MvPolynomial ι k, φ (aeval x P) = ψ (aeval x P) := fun P =>
      (comp_aeval_apply x (φ.restrictScalars k) P).trans ((congrArg (aeval · P) (funext fun j => mul_left_cancel₀
        ((map_ne_zero φ).2 w575353) (by simpa only [map_mul, u, AlgHom.restrictScalars_apply] using h j))).trans (comp_aeval_apply x (ψ.restrictScalars k) P).symm)
    rw [map_div₀, map_div₀, v, v]
  let q : Option τ → MvPolynomial ι k := fun o => o.elim (∑ j, n j • (rename e r * X j)) (X ∘ e)
  have ev : (fun o => aeval x (q o)) = fun o => o.elim (∑ j, n j • (aeval (x ∘ e) r * x j)) (x ∘ e) := funext fun o => by
    cases o <;> simp [q, aeval_rename]
  have w914363 : ∀ o, (q o).totalDegree ≤ d := fun o => by
    cases o
    · exact totalDegree_finsetSum_le fun j _ => (totalDegree_smul_le _ _).trans ((totalDegree_mul _ _).trans
        ((Nat.add_le_add (totalDegree_rename_le _ _) (totalDegree_X _).le).trans w293067))
    · exact (totalDegree_X _).trans_le (by omega)
  obtain ⟨χ, z, c, u⟩ := g2 q w914363 fun h => (AlgebraicIndependent.option_iff.1 (ev ▸ h)).2
    (isAlgebraic_adjoin_iff.1 (Algebra.IsAlgebraic.isAlgebraic (R := K) _))
  obtain ⟨ψ, c', v, w⟩ := v709014 i z (ev ▸ u)
  refine ⟨bind₁ q (pderiv none ψ) * rename e r, (totalDegree_mul _ _).trans (Nat.add_le_add ((w172739 w914363 _).trans
    (Nat.mul_le_mul_right _ ((w026919 _ _).trans (c'.trans c)))) ((totalDegree_rename_le _ _).trans (by omega))), ?_, fun a h => ?_⟩
  · rw [map_mul, aeval_bind₁, ev, aeval_rename]; exact mul_ne_zero w w575353
  obtain ⟨A, s⟩ := v966035 (a := aeval (x ∘ e) r * a) i p (fun O c d => ⟨sum_mem fun j _ => by
    rw [Algebra.smul_def]; exact mul_mem (c _) (hr O c d j), let ⟨j, t⟩ := h O c
      (O.valuation_le_one_iff _).1 (le_trans (by rw [map_mul, map_mul]; exact mul_le_mul_right t _)
        ((O.valuation_le_one_iff _).2 (hr O c d j)))⟩) v
  exact ⟨bind₁ q A, by rw [map_mul, aeval_bind₁, aeval_bind₁, ev, aeval_rename, mul_assoc, s]⟩

end
end w858682.w882135
