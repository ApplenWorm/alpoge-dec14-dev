import Mathlib

set_option autoImplicit false
noncomputable section
namespace w581521.w260135.w062698
open Matrix Polynomial Finset
open scoped Classical ComplexOrder

variable {n : ℕ} {s : Finset ℂ}
theorem w739387 (fx : ∀ c : ℂ, (∀ σ : ℂ ≃+* ℂ, σ c = c) → ∃ q : ℚ, (q : ℂ) = c) (g : ∀ σ : ℂ ≃+* ℂ, ∀ a ∈ s, σ a ∈ s) {Q : ℝ} (q : 1 ≤ Q)
    (h : ∀ a ∈ s, IsIntegral ℤ a ∧ ‖a‖ ≤ Q) (c : s.card ≤ n) : ∃ b : ℕ, 0 < b ∧ (b : ℝ) ≤ (2 * Q) ^ n ^ 2 ∧
      ∀ a ∈ s, ∃ c, IsIntegral ℤ c ∧ (b : ℂ) = c * ∏ x ∈ s.erase a, (a - x) := by
  have i : ∀ a ∈ s, IsIntegral ℤ (∏ x ∈ s.erase a, (a - x)) := fun a m => .prod _ fun x k => (h a m).1.sub (h x (mem_of_mem_erase k)).1
  obtain ⟨r, e⟩ := fx (∏ a ∈ s, ∏ x ∈ s.erase a, (a - x)) fun σ => by
    have k : ∀ a, a ∈ s ↔ σ a ∈ s := fun a => ⟨g σ a, fun u => σ.symm_apply_apply a ▸ g σ.symm _ u⟩
    rw [map_prod]
    exact prod_equiv σ.toEquiv k fun a _ => (map_prod σ _ _).trans (prod_equiv σ.toEquiv (fun x => by simp [k x]) fun x _ => map_sub σ a x)
  obtain ⟨z, rfl⟩ := IsIntegrallyClosed.isIntegral_iff (R := ℤ) (x := r).1 (isIntegral_algebraMap_iff.1
    (show IsIntegral ℤ (algebraMap ℚ ℂ r) from (show algebraMap ℚ ℂ r = _ from e) ▸ .prod _ i))
  replace e : (z : ℂ) = _ := (Rat.cast_intCast z).symm.trans e
  have o : (1 : ℝ) ≤ 2 * Q := by linarith
  refine ⟨z.natAbs, Int.natAbs_pos.2 fun u => prod_ne_zero_iff.2 (fun a _ => prod_ne_zero_iff.2 fun x k => sub_ne_zero.2
    (ne_of_mem_erase k).symm) (e.symm.trans (by simp [u])), ?_, fun a m => ⟨z.sign * ∏ y ∈ s.erase a, ∏ x ∈ s.erase y, (y - x),
      (isIntegral_algebraMap (x := z.sign)).mul (.prod _ fun y k => i y (mem_of_mem_erase k)), ?_⟩⟩
  · rw [Nat.cast_natAbs, Int.cast_abs, ← Complex.norm_intCast, e, norm_prod, sq, pow_mul]
    refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) fun a m => ?_).trans ((prod_const _).trans_le (pow_le_pow_right₀ (one_le_pow₀ o) c))
    rw [norm_prod]
    exact (prod_le_prod₀ (fun _ _ => norm_nonneg _) fun x k => (norm_sub_le _ _).trans (by
      linarith [(h a m).2, (h x (mem_of_mem_erase k)).2])).trans ((prod_const _).trans_le (pow_le_pow_right₀ o (card_erase_le.trans c)))
  · rw [mul_assoc, prod_erase_mul _ _ m, ← e, ← Int.cast_mul, Int.sign_mul_self_eq_natAbs, Int.cast_natCast]
theorem w213143 (O : ValuationSubring ℂ) {x : ℂ} (h : IsIntegral ℤ x) : x ∈ O :=
  let ⟨y, u⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O) (K := ℂ) (x := x)).1 h.tower_top; u ▸ y.2
theorem w420516 {b q : ℕ} {a a' c : ℂ} (h : ∀ a ∈ s, IsIntegral ℤ a) (m : a ∈ s) (m' : a' ∈ s) (i : IsIntegral ℤ c)
    (e : (b : ℂ) = c * ∏ x ∈ s.erase a, (a - x)) (O : ValuationSubring ℂ) (p : q.Prime) (d : ¬ q ∣ b) (v : O.valuation (q : ℂ) < 1)
    (w : O.valuation (a' - a) < 1) : a' = a := by
  by_contra k
  have l : ∀ {x y : ℂ}, IsIntegral ℤ x → O.valuation y < 1 → O.valuation (x * y) < 1 := fun i u =>
    (map_mul _ _ _).trans_lt ((mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (w213143 O i))).trans_lt u)
  have : O.valuation (b : ℂ) < 1 := by
    rw [e, ← prod_erase_mul _ _ (mem_erase.2 ⟨k, m'⟩)]
    exact l i (l (.prod _ fun x u => (h a m).sub (h x (mem_of_mem_erase (mem_of_mem_erase u)))) (by rwa [Valuation.map_sub_swap]))
  obtain ⟨x, y, u⟩ := Nat.isCoprime_iff_coprime.2 (p.coprime_iff_not_dvd.2 d)
  have u' : (x : ℂ) * q + y * b = 1 := by exact_mod_cast u
  simpa [u'] using O.valuation.map_add_lt (l (isIntegral_algebraMap (x := x)) v) (l (isIntegral_algebraMap (x := y)) this)
theorem w211537 {T : Matrix (Fin n) (Fin n) ℂ} {O : Subring ℂ} {a c : ℂ} (u : ∀ a ∈ s, a ∈ O) (m' : c ∈ O) (m : T ∈ O.matrix) :
    (c * ∏ x ∈ s.erase a, (a - x)) • aeval T (Lagrange.basis s id a) ∈ O.matrix := by
  let S := O.matrix.comap (aeval T : ℂ[X] →ₐ[ℂ] _).toRingHom
  have r : ∀ x ∈ O, C x ∈ S := fun x m i j => by
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, algebraMap_matrix_apply]
    split_ifs
    exacts [m, zero_mem _]
  have x : X ∈ S := Subring.mem_comap.2 (by simpa using m)
  have : (c * ∏ x ∈ s.erase a, (a - x)) • Lagrange.basis s id a ∈ S := by
    clear_value S
    rw [smul_eq_C_mul, Lagrange.basis, map_mul C, map_prod C, mul_assoc, ← prod_mul_distrib]
    refine mul_mem (r c m') (prod_mem fun y d => ?_)
    rw [Lagrange.basisDivisor, ← mul_assoc, ← map_mul, id, id, mul_inv_cancel₀ (sub_ne_zero.2 (ne_of_mem_erase d).symm), map_one, one_mul]
    exact sub_mem x (r y (u y (mem_of_mem_erase d)))
  rw [← map_smul]
  exact Subring.mem_comap.1 this
theorem proj (T : Matrix (Fin n) (Fin n) ℂ) (h : ∀ P : ℂ[X], (∀ a ∈ s, P.eval a = 0) → aeval T P = 0) (c : s.card ≤ n) :
    ∃ e : Fin n → Matrix (Fin n) (Fin n) ℂ, CompleteOrthogonalIdempotents e ∧ (∀ M ∈ Algebra.adjoin ℂ {T}, M ∈ Submodule.span ℂ (Set.range e)) ∧
      ∀ (O : Subring ℂ) (b : ℂ), (∀ a ∈ s, a ∈ O ∧ ∃ c ∈ O, b = c * ∏ x ∈ s.erase a, (a - x)) → T ∈ O.matrix → ∀ χ, b • e χ ∈ O.matrix := by
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le (α := s) (β := Fin n) (by simpa using c)
  let E := fun a : s => aeval T (Lagrange.basis s id a)
  have v : ∀ a x : s, (Lagrange.basis s id a).eval x.1 = if a = x then 1 else 0 := fun a x => by
    split_ifs with k
    · exact k ▸ Lagrange.eval_basis_self (v := id) (Set.injOn_id _) a.2
    · exact Lagrange.eval_basis_of_ne (v := id) (mt Subtype.ext k) x.2
  have t : ∀ P : ℂ[X], aeval T P = ∑ a : s, P.eval a.1 • E a := fun P => sub_eq_zero.1 (by
    simpa only [map_sub, map_sum, map_smul] using h (P - ∑ a : s, P.eval a.1 • Lagrange.basis s id a) fun x m => by
      simp only [eval_sub, eval_finset_sum, eval_smul, v _ ⟨x, m⟩, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true, smul_eq_mul, mul_one, sub_self])
  have o : ∀ a x, E a * E x = if a = x then E a else 0 := fun a x => by
    rw [← map_mul, t]
    simp only [eval_mul, v, ite_mul, one_mul, zero_mul, ite_smul, one_smul, zero_smul, sum_ite_eq, mem_univ, if_true, eq_comm]
  obtain ⟨e, e1, e2⟩ : ∃ e : Fin n → Matrix (Fin n) (Fin n) ℂ, (∀ a, E a = e (ι a)) ∧ ∀ χ ∉ Set.range ι, e χ = 0 :=
    ⟨Function.extend ι E 0, fun a => (ι.injective.extend_apply E 0 a).symm, Function.extend_apply' E (0 : Fin n → _)⟩
  have k : ∀ χ, (∃ a, ι a = χ) ∨ e χ = 0 := fun χ => (em _).imp_right (e2 χ)
  refine ⟨e, ⟨⟨fun χ => ?_, fun χ ψ d => ?_⟩, ?_⟩, fun M m => ?_, fun O b u m χ => ?_⟩
  · obtain ⟨a, rfl⟩ | u := k χ
    · rw [← e1, IsIdempotentElem, o, if_pos rfl]
    · rw [u]; exact .zero
  · obtain ⟨a, rfl⟩ | u := k χ
    · obtain ⟨x, rfl⟩ | w := k ψ
      · rw [← e1, ← e1, o, if_neg (mt (congrArg ι) d)]
      · rw [w, mul_zero]
    · rw [u, zero_mul]
  · rw [← Fintype.sum_of_injective ι ι.injective E e e2 e1, ← map_one (aeval (R := ℂ) T), t]
    simp only [eval_one, one_smul]
  · rw [Algebra.adjoin_singleton_eq_range_aeval] at m
    obtain ⟨P, rfl⟩ := m
    show aeval T P ∈ _
    rw [t]
    exact sum_mem fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨ι a, (e1 a).symm⟩)
  obtain ⟨a, rfl⟩ | w := k χ
  swap
  · rw [w, smul_zero]; exact zero_mem _
  rw [← e1]
  obtain ⟨-, c, m', rfl⟩ := u a a.2
  exact w211537 (fun a k => (u a k).1) m' m
theorem v939934 {g Q : Matrix (Fin n) (Fin n) ℝ} (q : Q.PosDef) (h : gᵀ * Q * g = Q) {μ : ℂ} {v} (o : v ≠ 0)
    (e : g.map Complex.ofRealHom *ᵥ v = μ • v) : ‖μ‖ = 1 := by
  have F : ∀ x, (g *ᵥ x) ⬝ᵥ Q *ᵥ g *ᵥ x = x ⬝ᵥ Q *ᵥ x := fun x => by
    rw [← vecMul_transpose, ← dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, mulVec_mulVec, h]
  have a : g *ᵥ (Complex.re ∘ v) = μ.re • Complex.re ∘ v - μ.im • Complex.im ∘ v := funext fun i => by
    simpa [mulVec, dotProduct] using congrArg Complex.re (congrFun e i)
  have b : g *ᵥ (Complex.im ∘ v) = μ.re • Complex.im ∘ v + μ.im • Complex.re ∘ v := funext fun i => by
    simpa [mulVec, dotProduct] using congrArg Complex.im (congrFun e i)
  have p : 0 < Complex.re ∘ v ⬝ᵥ Q *ᵥ Complex.re ∘ v + Complex.im ∘ v ⬝ᵥ Q *ᵥ Complex.im ∘ v := by
    by_cases z : Complex.re ∘ v = 0
    · exact add_pos_of_nonneg_of_pos (q.posSemidef.dotProduct_mulVec_nonneg _) (q.dotProduct_mulVec_pos fun w =>
        o (funext fun i => Complex.ext (congrFun z i) (congrFun w i)))
    · exact add_pos_of_pos_of_nonneg (q.dotProduct_mulVec_pos z) (q.posSemidef.dotProduct_mulVec_nonneg _)
  have a' := F (Complex.re ∘ v)
  have b' := F (Complex.im ∘ v)
  simp only [a, b, mulVec_add, mulVec_sub, mulVec_smul, add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul] at a' b'
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg μ) two_ne_zero).1 (mul_right_cancel₀ p.ne' ?_)
  rw [Complex.sq_norm, Complex.normSq_apply]
  linear_combination a' + b'
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra in
open LieAlgebra LieModule in
theorem v253188 {F L M : Type} [Field F] [CharZero F] [LieRing L] [LieAlgebra F L] [FiniteDimensional F L] [AddCommGroup M] [Module F M]
    [FiniteDimensional F M] [LieRingModule L M] [LieModule F L M] [IsKilling F L] (i : ∀ x : L, (∀ m : M, ⁅x, m⁆ = 0) → x = 0) {x : L}
    (h : ∀ y, traceForm F L M x y = 0) : x = 0 := by
  let R : LieIdeal F L := ⟨LinearMap.ker (traceForm F L M), fun {y x} a => LinearMap.ext fun w =>
    (traceForm_apply_lie_apply' ..).trans (neg_eq_zero.2 (LinearMap.congr_fun (LinearMap.mem_ker.1 a) _))⟩
  have := isNilpotent_derivedSeries_of_traceForm_eq_zero (show traceForm F R M = 0 from LinearMap.ext₂ fun a b => LinearMap.congr_fun a.2 b.1)
  let f := toEnd F (derivedSeries F R 1) M
  have : LieRing.IsNilpotent f.range := (LieAlgebra.isNilpotent_iff_forall (R := F)).2 fun ⟨_, y, e⟩ =>
    LieSubalgebra.isNilpotent_ad_of_isNilpotent_ad _ (LieAlgebra.ad_nilpotent_of_nilpotent (e ▸ isNilpotent_toEnd_of_isNilpotent F _ M y))
  obtain ⟨k, e⟩ := (isSolvable_iff F _).1 (Function.Injective.lieAlgebra_isSolvable (f := f.rangeRestrict)
    ((injective_iff_map_eq_zero _).2 fun a u => Subtype.ext (Subtype.ext (i _ (LinearMap.congr_fun (congrArg Subtype.val u))))))
  have := (isSolvable_iff F R).2 ⟨k + 1, (derivedSeriesOfIdeal_add _ k 1).trans ((LieIdeal.derivedSeries_eq_bot_iff _ k).1 e)⟩
  exact (HasTrivialRadical.eq_bot_of_isSolvable R).le (show x ∈ R from LinearMap.ext h)
theorem w080611 {κ : Type} {t : Finset κ} {f : κ → ℂ} (i : Function.Injective f) {A : Matrix (Fin n) (Fin n) ℂ}
    (h : aeval A (∏ a ∈ t, (X - C (f a))) = 0) : (minpoly ℂ A).Separable :=
  (separable_prod_X_sub_C_iff'.2 fun _ _ _ _ u => i u).of_dvd (minpoly.dvd ℂ A h)
theorem w687922 {t : Finset ℤ} {A : Matrix (Fin n) (Fin n) ℂ} (h : aeval A (∏ a ∈ t, (X - C a : ℤ[X])) = 0) : (minpoly ℂ A).Separable :=
  w080611 (t := t) Int.cast_injective (by rw [← h, ← aeval_map_algebraMap ℂ (R := ℤ), Polynomial.map_prod]; simp)
theorem spec {A : Matrix (Fin n) (Fin n) ℚ} (i : IsIntegral ℤ A) : ∃ s : Finset ℂ, s.card ≤ n ∧
    (∀ a, a ∈ s ↔ a ∈ spectrum ℂ (A.map (Rat.castHom ℂ))) ∧ (∀ σ : ℂ ≃+* ℂ, ∀ a ∈ s, σ a ∈ s) ∧ ∀ a ∈ s, IsIntegral ℤ a := by
  have e : ∀ a, a ∈ (A.map (Rat.castHom ℂ)).charpoly.roots.toFinset ↔ a ∈ spectrum ℂ (A.map (Rat.castHom ℂ)) := fun a => by
    rw [mem_spectrum_iff_isRoot_charpoly, Multiset.mem_toFinset, mem_roots (charpoly_monic _).ne_zero]
  refine ⟨_, (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (by simp)), e, fun σ a m => ?_, fun a m => ?_⟩
  · rw [e, mem_spectrum_iff_isRoot_charpoly, charpoly_map] at m ⊢
    have := m.map (f := σ.toRingHom)
    rwa [Polynomial.map_map, Subsingleton.elim (RingHom.comp _ _) (Rat.castHom ℂ)] at this
  · obtain ⟨P, p, z⟩ := map_isIntegral_int (Rat.castHom ℂ).mapMatrix i
    have := spectrum.subset_polynomial_aeval _ (P.map (algebraMap ℤ ℂ)) ⟨a, (e a).1 m, rfl⟩
    rw [aeval_map_algebraMap, show aeval (A.map (Rat.castHom ℂ)) P = 0 from z, spectrum.mem_iff, sub_zero] at this
    exact ⟨P, p, (eval_map _ _).symm.trans (by_contra fun u => this ((Ne.isUnit u).map _))⟩
theorem w849978 {W A B : Matrix (Fin n) (Fin n) ℂ} (h : SemiconjBy W A B) (P : ℂ[X]) : SemiconjBy W (aeval A P) (aeval B P) := by
  induction P using Polynomial.induction_on' with
  | add p q u v => rw [map_add, map_add]; exact u.add_right v
  | monomial k c => rw [aeval_monomial, aeval_monomial]; exact SemiconjBy.mul_right (Algebra.commutes c W).symm (h.pow_right k)
theorem w655443 {A B : Matrix (Fin n) (Fin n) ℂ} (h : B ∈ Algebra.adjoin ℂ {A}) : (spectrum ℂ B).ncard ≤ (spectrum ℂ A).ncard := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at h
  obtain ⟨P, rfl⟩ := h
  nontriviality Matrix (Fin n) (Fin n) ℂ
  exact (congrArg _ (spectrum.map_polynomial_aeval_of_nonempty A P (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ A))).trans_le
    (Set.ncard_image_le A.finite_spectrum)
theorem w967247 {𝒜 : Set (Matrix (Fin n) (Fin n) ℂ)} (c : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, Commute A B) (V : Submodule ℂ (Fin n → ℂ)) (o : V ≠ ⊥)
    (h : ∀ A ∈ 𝒜, ∀ v ∈ V, A *ᵥ v ∈ V) : ∃ w ∈ V, w ≠ 0 ∧ ∀ A ∈ 𝒜, ∃ μ : ℂ, A *ᵥ w = μ • w := by
  obtain ⟨W, l, m⟩ := exists_minimal_le_of_wellFoundedLT (fun V : Submodule ℂ (Fin n → ℂ) => V ≠ ⊥ ∧ ∀ A ∈ 𝒜, ∀ v ∈ V, A *ᵥ v ∈ V) V ⟨o, h⟩
  obtain ⟨w, a, b⟩ := W.ne_bot_iff.1 m.1.1
  refine ⟨w, l a, b, fun A k => ?_⟩
  have := Submodule.nontrivial_iff_ne_bot.2 m.1.1
  obtain ⟨μ, u⟩ := Module.End.exists_eigenvalue (A.mulVecLin.restrict (m.1.2 A k))
  obtain ⟨v, u⟩ := u.exists_hasEigenvector
  refine ⟨μ, Module.End.mem_eigenspace_iff.1 (m.2 (y := W ⊓ Module.End.eigenspace A.mulVecLin μ) ⟨(Submodule.ne_bot_iff _).2
    ⟨v, ⟨v.2, Module.End.mem_eigenspace_iff.2 (congrArg Subtype.val u.apply_eq_smul)⟩, fun z => u.2 (Subtype.ext z)⟩, fun B k' x y =>
      ⟨m.1.2 B k' x y.1, Module.End.mem_eigenspace_iff.2 ?_⟩⟩ inf_le_left a).2⟩
  rw [mulVecLin_apply, mulVec_mulVec, (c A k B k').eq, ← mulVec_mulVec, ← mulVec_smul]
  exact congrArg _ (Module.End.mem_eigenspace_iff.1 y.2)

end w581521.w260135.w062698
