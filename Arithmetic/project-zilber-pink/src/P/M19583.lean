import P.M49032

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w399838.M.w891315
open MvPolynomial Set Function TensorProduct
open Algebra (adjoin subset_adjoin adjoin_le)
open w581521.w934757 (top w947351)
variable {k A R κ : Type} [Field k] [CommRing A] [CommRing R] {n : ℕ}

theorem w128737 [CharZero k] [Finite κ] {P : MvPolynomial κ k} (h : P ≠ 0) (d : P.totalDegree ≤ n) :
    ∃ c : κ → ℤ, (∀ i, |c i| ≤ n) ∧ eval (fun i => (c i : k)) P ≠ 0 := by
  classical
  refine by_contra fun z => h (eq_zero_of_eval_zero_at_prod_finset P (fun _ => (Finset.range (n + 1)).image Nat.cast) (fun i => by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree P i).trans d)) fun x u => ?_)
  choose c c1 hc using fun i => Finset.mem_image.1 (u i)
  rw [← _root_.funext hc]
  exact by_contra fun w => z ⟨fun i => c i, fun i => by simpa [Nat.lt_succ_iff] using c1 i, by simpa using w⟩
theorem v418731 [IsDomain A] [IsIntegrallyClosed A] [CharZero A] [IsDomain R] [Algebra A R] [FaithfulSMul A R] [Fintype κ]
    (z : κ → R) (h : ∀ i, IsIntegral A (z i)) (g : ∀ i, ∃ p : Polynomial A, p ≠ 0 ∧ p.natDegree ≤ n ∧ Polynomial.aeval (z i) p = 0) :
    ∃ c : κ → ℤ, ∀ i, |c i| ≤ (n ^ Fintype.card κ * n ^ Fintype.card κ : ℕ) ∧
      Polynomial.aeval (∑ i, c i • z i) (minpoly A (∑ i, c i • z i)).derivative * z i ∈ adjoin A {∑ i, c i • z i} := by
  classical
  let E := FractionRing A
  let Ω := FractionRing R
  let := FractionRing.liftAlgebra A Ω
  have := FractionRing.isScalarTower_liftAlgebra A Ω
  have := charZero_of_injective_algebraMap (IsFractionRing.injective A E)
  let L := IntermediateField.adjoin E (range fun i => algebraMap R Ω (z i))
  have : FiniteDimensional E L := IntermediateField.finiteDimensional_adjoin
    (forall_mem_range.2 fun i => (h i).algebraMap.tower_top)
  let ζ : κ → L := fun i => ⟨_, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
  have cd : Fintype.card (L →ₐ[E] AlgebraicClosure E) ≤ n ^ Fintype.card κ := by
    choose p p0 p1 p2 using g
    refine (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun i => (((p i).map (algebraMap A E)).aroots (AlgebraicClosure E)).toFinset)
      (fun φ i => φ (ζ i)) (fun φ _ => Fintype.mem_piFinset.2 fun i => Multiset.mem_toFinset.2 (Polynomial.mem_aroots.2
        ⟨(Polynomial.map_ne_zero_iff (IsFractionRing.injective A E)).2 (p0 i), ?_⟩)) fun φ _ ψ _ e =>
      IntermediateField.adjoin_algHom_ext E (by rintro _ ⟨i, rfl⟩; exact congrFun e i)).trans ((Fintype.card_piFinset _).trans_le
        (Finset.prod_le_pow_card _ _ _ fun i _ => (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
          (Polynomial.natDegree_map_le.trans (Polynomial.natDegree_map_le.trans (p1 i))))))
    rw [Polynomial.aeval_algHom_apply, map_eq_zero, ← map_eq_zero L.val, ← Polynomial.aeval_algHom_apply, Polynomial.aeval_map_algebraMap]
    exact (Polynomial.aeval_algebraMap_apply Ω (z i) (p i)).trans (by rw [p2, map_zero])
  obtain ⟨c, w246440, hc⟩ := w128737 (n := n ^ Fintype.card κ * n ^ Fintype.card κ) (P := ∏ q ∈ (Finset.univ : Finset (L →ₐ[E] AlgebraicClosure E)).offDiag,
    ∑ i, C (q.1 (ζ i) - q.2 (ζ i)) * X i) (Finset.prod_ne_zero_iff.2 fun q u e => (Finset.mem_offDiag.1 u).2.2
      (IntermediateField.adjoin_algHom_ext E (by
        rintro _ ⟨i, rfl⟩
        simpa [Pi.single_apply, sub_eq_zero] using congrArg (eval (Pi.single i 1)) e)))
    ((totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun q _ => totalDegree_finsetSum_le fun i _ =>
      (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])).trans (by
        rw [smul_eq_mul, mul_one, Finset.offDiag_card]; exact (Nat.sub_le _ _).trans (Nat.mul_le_mul cd cd))))
  have t := Algebra.adjoin_eq_top_of_primitive_element (.of_finite E _)
    ((Field.primitive_element_iff_algHom_eq_of_eval' E (AlgebraicClosure E) (fun _ => IsAlgClosed.splits _)
      (∑ i, c i • ζ i)).2 fun f g e => by_contra fun n => hc (by
        rw [map_prod]
        refine Finset.prod_eq_zero (i := (f, g)) (by simpa using n) ?_
        simpa [mul_sub, sub_eq_zero, mul_comm] using e))
  refine ⟨c, fun i => ⟨w246440 i, ?_⟩⟩
  have s : IsIntegral A (∑ i, c i • z i) := IsIntegral.sum _ fun i _ => (h i).zsmul _
  have e : L.val (∑ i, c i • ζ i) = algebraMap R Ω (∑ i, c i • z i) := by
    simp only [map_sum, map_zsmul]
    rfl
  generalize ∑ i, c i • ζ i = σ at t e
  generalize ∑ i, c i • z i = y at s e ⊢
  have m : minpoly E σ = (minpoly A y).map (algebraMap A E) := by
    rw [← minpoly.algHom_eq L.val L.val.injective, e, minpoly.isIntegrallyClosed_eq_field_fractions E Ω s]
  obtain ⟨g, g1, g2⟩ := exists_derivative_mul_eq_and_isIntegral_coeff (φ := (Polynomial.aeval (R := E) σ).restrictScalars A)
    (fun a => (Algebra.adjoin_singleton_eq_range_aeval E σ).le (t.ge trivial)) (minpoly.monic (.of_finite E σ))
    (fun j => by rw [m, Polynomial.coeff_map]; exact isIntegral_algebraMap) (minpoly.ker_aeval_eq_span_minpoly E σ)
    ((isIntegral_algHom_iff (L.val.restrictScalars A) L.val.injective (x := ζ i)).1 (h i).algebraMap)
  obtain ⟨g, rfl⟩ := (Polynomial.lifts_iff_coeff_lifts (f := algebraMap A E) g).2 fun j =>
    IsIntegrallyClosed.isIntegral_iff.1 (g2 j)
  have q : ∀ P : Polynomial A, L.val (Polynomial.aeval σ (P.map (algebraMap A E))) = algebraMap R Ω (Polynomial.aeval y P) :=
    fun P => by rw [← Polynomial.aeval_algHom_apply, e, Polynomial.aeval_map_algebraMap, Polynomial.aeval_algebraMap_apply]
  refine (Algebra.adjoin_singleton_eq_range_aeval A y).ge ⟨g, IsFractionRing.injective R Ω ?_⟩
  rw [m, Polynomial.derivative_map] at g1
  rw [map_mul, ← q]
  exact (q g).symm.trans ((congrArg L.val g1).symm.trans (map_mul _ _ _))
variable [CharZero k] [Algebra k R] [Nontrivial R]
theorem v791119 {r : ℕ} (x : Fin (r + 1) → R) {f : MvPolynomial (Fin (r + 1)) k} (w085608 : f ≠ 0) (fd : f.totalDegree ≤ n) (f1 : aeval x f = 0) :
    ∃ c : Fin (r + 1) → ℤ, (∀ i, |c i| ≤ (1 + n : ℕ)) ∧ ∀ i, IsIntegral (adjoin k (range fun i : Fin r => c 0 • x i.succ - c i.succ • x 0)) (x i) := by
  obtain ⟨d, d1, d2⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.2 w085608) fun s => s.sum fun _ e => e
  obtain ⟨c, w246440, hc⟩ := w128737 (n := 1 + n) (mul_ne_zero (X_ne_zero 0) (show homogeneousComponent f.totalDegree f ≠ 0 from fun e =>
    mem_support_iff.1 d1 (((if_pos d2.symm).symm.trans (coeff_homogeneousComponent f.totalDegree f d).symm).trans
      (by rw [e]; rfl)))) ((totalDegree_mul _ _).trans (add_le_add (totalDegree_X _).le
        ((homogeneousComponent_isHomogeneous _ _).totalDegree_le.trans fd)))
  rw [map_mul, eval_X, mul_ne_zero_iff] at hc
  refine ⟨c, w246440, ?_⟩
  have y : ∀ i, c 0 • x i - c i • x 0 ∈ adjoin k (range fun i : Fin r => c 0 • x i.succ - c i.succ • x 0) :=
    Fin.cases (by rw [sub_self]; exact zero_mem _) fun i => subset_adjoin (mem_range_self i)
  generalize adjoin k (range fun i : Fin r => c 0 • x i.succ - c i.succ • x 0) = S at y ⊢
  let l := fun i => Polynomial.C (algebraMap k S (c i)) * .X + .C ((c 0 : k)⁻¹ • ⟨_, y i⟩)
  have e : ∀ i, Polynomial.aeval ((c 0 : k)⁻¹ • x 0) (l i) = x i := fun i => by
    simp only [l, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, map_intCast]
    show _ + (c 0 : k)⁻¹ • (c 0 • x i - c i • x 0) = _
    rw [mul_smul_comm, ← smul_add, ← zsmul_eq_mul, add_sub_cancel, ← Int.cast_smul_eq_zsmul k, inv_smul_smul₀ hc.1]
  obtain ⟨t1, t2⟩ := top l (fun i => (c i : k)) (fun i => ⟨Polynomial.natDegree_linear_le, by simp [l, -map_intCast]⟩) f
  have t := isIntegral_leadingCoeff_smul (aeval l f) ((c 0 : k)⁻¹ • x 0)
    ((comp_aeval_apply l ((Polynomial.aeval _).restrictScalars k) f).trans ((congrArg (aeval · f) (_root_.funext e)).trans f1))
  rw [Polynomial.leadingCoeff, Polynomial.natDegree_eq_of_le_of_coeff_ne_zero t1 (t2.trans_ne ((map_ne_zero _).2 hc.2)), t2,
    algebraMap_smul] at t
  replace t := t.smul (eval (fun i => (c i : k)) (homogeneousComponent f.totalDegree f))⁻¹
  rw [inv_smul_smul₀ hc.2] at t
  exact fun i => e i ▸ adjoin_le_integralClosure t (Polynomial.aeval_mem_adjoin_singleton S _)
theorem w011672 [Fintype κ] (z : κ → R) (rel : ∀ r ≤ Fintype.card κ, ∀ π : Fin r → κ → ℤ,
      ¬ AlgebraicIndependent k (fun b => ∑ i, π b i • z i) → ∃ f : MvPolynomial (Fin r) k, f ≠ 0 ∧ f.totalDegree ≤ n ∧
        aeval (fun b => ∑ i, π b i • z i) f = 0) : ∃ (r : ℕ) (π : Fin r → κ → ℤ), (∀ b i, |π b i| ≤ ((2 * (1 + n)) ^ Fintype.card κ : ℕ)) ∧
    AlgebraicIndependent k (fun b => ∑ i, π b i • z i) ∧ ∀ i, IsIntegral (adjoin k (range fun b => ∑ i, π b i • z i)) (z i) := by
  classical
  suffices h : ∀ (r t : ℕ) (π : Fin r → κ → ℤ), r + t = Fintype.card κ → (∀ b i, |π b i| ≤ ((2 * (1 + n)) ^ t : ℕ)) →
      (∀ i, IsIntegral (adjoin k (range fun b => ∑ i, π b i • z i)) (z i)) → ∃ (r : ℕ) (π : Fin r → κ → ℤ), (∀ b i, |π b i| ≤ ((2 * (1 + n)) ^ Fintype.card κ : ℕ)) ∧
        AlgebraicIndependent k (fun b => ∑ i, π b i • z i) ∧ ∀ i, IsIntegral (adjoin k (range fun b => ∑ i, π b i • z i)) (z i) from
    h _ 0 (fun b => Pi.single ((Fintype.equivFin κ).symm b) 1) rfl (fun b i => by rw [Pi.single_apply]; split_ifs <;> simp)
      fun i => isIntegral_algebraMap (x := (⟨z i, subset_adjoin ⟨Fintype.equivFin κ i, by simp [Pi.single_apply]⟩⟩ :
        adjoin k (range fun b => ∑ i, Pi.single (M := fun _ => ℤ) ((Fintype.equivFin κ).symm b) 1 i • z i)))
  intro r
  induction r with
  | zero => exact fun t π e a b => ⟨0, π, fun j => j.elim0, algebraicIndependent_empty_type, b⟩
  | succ r ih =>
    intro t π e a b
    by_cases h : AlgebraicIndependent k fun b => ∑ i, π b i • z i
    · exact ⟨_, π, fun j i => (a j i).trans (Int.ofNat_le.2 (Nat.pow_le_pow_right (by omega) (by omega))), h, b⟩
    obtain ⟨f, w085608, fd, f1⟩ := rel _ (by omega) π h
    obtain ⟨c, w246440, hc⟩ := v791119 _ w085608 fd f1
    refine ih (t + 1) (fun j i => c 0 * π j.succ i - c j.succ * π 0 i) (by omega) (fun j i => (abs_sub _ _).trans ?_) fun i => ?_
    · rw [abs_mul, abs_mul, pow_succ', mul_assoc, two_mul, Nat.cast_add, Nat.cast_mul]
      exact add_le_add (mul_le_mul (w246440 _) (a _ _) (abs_nonneg _) (Int.natCast_nonneg _))
        (mul_le_mul (w246440 _) (a _ _) (abs_nonneg _) (Int.natCast_nonneg _))
    · rw [show (fun j : Fin r => ∑ i, (c 0 * π j.succ i - c j.succ * π 0 i) • z i) = fun j => c 0 • ∑ i, π j.succ i • z i -
        c j.succ • ∑ i, π 0 i • z i by simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, Finset.smul_sum]]
      exact w947351 (fun _ u => adjoin_le (S := (integralClosure _ R).restrictScalars k) (range_subset_iff.2 hc) u) (b i)

omit [CharZero k] [Nontrivial R]
variable {L Y : Type} [Field L] [Algebra k L]
theorem w566004 (ev : Y → R →ₐ[k] L) (ind : ∀ s : Set R, LinearIndepOn k id s → LinearIndepOn L (fun f y => ev y f) s) {u : κ → R}
    {P : MvPolynomial κ L} (P0 : P ≠ 0) (h : ∀ y, eval (fun i => ev y (u i)) P = 0) :
    ∃ f : MvPolynomial κ k, f ≠ 0 ∧ f.totalDegree ≤ P.totalDegree ∧ aeval u f = 0 := by
  classical
  let b := Module.Basis.ofVectorSpace k R
  let Λ : L ⊗[k] R →ₗ[L] Y → L := (LinearMap.pi fun y => (ev y).toLinearMap).liftBaseChange L
  have i : Injective Λ := by
    have := ind _ (Module.Basis.ofVectorSpaceIndex.linearIndependent k R)
    rw [show Λ = Finsupp.linearCombination L (fun j : Module.Basis.ofVectorSpaceIndex k R => fun y => ev y j.1) ∘ₗ
      (b.baseChange L).repr.toLinearMap from (b.baseChange L).ext fun j => by
        rw [LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.repr_self, Finsupp.linearCombination_single,
          Module.Basis.baseChange_apply, LinearMap.liftBaseChange_tmul, Module.Basis.ofVectorSpace_apply_self]; rfl]
    exact fun _ _ e => (b.baseChange L).repr.injective (this e)
  obtain ⟨μ, m⟩ := ne_zero_iff.1 P0
  obtain ⟨φ, q⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff k _).1 m)
  have z := i (a₁ := ∑ ν ∈ P.support, P.coeff ν ⊗ₜ ν.prod fun i e => u i ^ e) (a₂ := 0) (_root_.funext fun y => by
    simpa [Λ, eval_eq, Finsupp.prod] using h y)
  refine ⟨∑ ν ∈ P.support, monomial ν (φ (P.coeff ν)), fun e => q ?_, totalDegree_finsetSum_le fun ν v =>
    (totalDegree_monomial_le _ _).trans (le_totalDegree v), ?_⟩
  · simpa [coeff_sum, coeff_monomial, m] using congrArg (·.coeff μ) e
  · simpa [aeval_monomial, Algebra.smul_def] using congrArg (TensorProduct.lid k R ∘ φ.rTensor R) z
theorem w652045 [Finite κ] {P : MvPolynomial κ L} (P0 : P ≠ 0) (μ) : {Q : MvPolynomial κ L | Q.coeff μ = 1 ∧ Q ∣ P}.Finite := by
  classical
  have := UniqueFactorizationMonoid.fintypeSubtypeDvd (Associates.mk P) (Associates.mk_ne_zero.2 P0)
  refine Finite.of_finite_image (f := Associates.mk) (((finite_coe_iff (s := {x | x ∣ Associates.mk P})).1 this.finite).subset
    (forall_mem_image.2 fun Q u => Associates.mk_dvd_mk.2 u.2)) fun Q u Q' u' e => ?_
  obtain ⟨w, rfl⟩ := Associates.mk_eq_mk_iff_associated.1 e
  obtain ⟨c, -, e⟩ := isUnit_iff_eq_C_of_isReduced.1 w.isUnit
  have := u'.1
  rw [e, mul_comm, coeff_C_mul, u.1, mul_one] at this
  rw [e, this, C_1, mul_one]

end w399838.M.w891315
