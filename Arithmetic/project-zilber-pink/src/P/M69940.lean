import Mathlib

set_option autoImplicit false
noncomputable section
namespace w399838.K.R
open MvPolynomial Matrix Function
variable {k σ τ B L : Type} [Field k]

theorem opt (P : MvPolynomial ((σ × Unit) ⊕ Unit) k) : ∃ p : Polynomial (MvPolynomial σ k), p.natDegree ≤ P.totalDegree ∧
    (∀ i, (p.coeff i).totalDegree ≤ P.totalDegree ∧ ∀ m, ∃ m', (p.coeff i).coeff m = P.coeff m') ∧
    ∀ (B : Type) [CommRing B] [Algebra k B] (a : σ → B) t, p.eval₂ (aeval a : _ →ₐ[k] B) t = aeval (Sum.elim (a ·.1) fun _ => t) P := by
  let e : (σ × Unit) ⊕ Unit ≃ Option σ := ((Equiv.prodUnique σ Unit).sumCongr (.refl _)).trans (Equiv.optionEquivSumPUnit σ).symm
  have d := totalDegree_rename_le e P
  refine ⟨optionEquivLeft k σ (rename e P), (natDegree_optionEquivLeft ..).trans_le ((degreeOf_le_totalDegree ..).trans d), fun i =>
    ⟨(totalDegree_coeff_optionEquivLeft_le ..).trans d, fun m => ⟨(m.optionElim i).mapDomain e.symm, ?_⟩⟩, fun B _ _ a t => ?_⟩
  · rw [optionEquivLeft_coeff_coeff, ← coeff_rename_mapDomain e e.injective, ← Finsupp.mapDomain_comp, e.self_comp_symm, Finsupp.mapDomain_id]
  · exact DFunLike.congr_fun (algHom_ext (f := ((Polynomial.eval₂AlgHom (aeval a : _ →ₐ[k] B) t fun _ => .all _ _).comp
      (optionEquivLeft k σ).toAlgHom).comp (rename e)) (g := aeval _) (by rintro (⟨i, _⟩ | _) <;> simp [e])) P
theorem w084031 [CommRing B] [IsDomain B] [Algebra k B] [CommRing L] [Algebra k L] (ψ : B →ₐ[k] L) {η : σ → B} {θ : τ → B}
    (i : ∀ P : MvPolynomial σ k, aeval (ψ ∘ η) P = 0 → aeval η P = 0) (h : ∀ j, ∃ p : Polynomial (MvPolynomial σ k),
      p.eval₂ (aeval η : _ →ₐ[k] B) (θ j) = 0 ∧ p.map (aeval (ψ ∘ η) : _ →ₐ[k] L).toRingHom ≠ 0) (P : MvPolynomial (σ ⊕ τ) k)
    (z : ψ (aeval (Sum.elim η θ) P) = 0) : aeval (Sum.elim η θ) P = 0 := by_contra fun n => by
  let A := (aeval η : _ →ₐ[k] B).range
  have al : aeval (Sum.elim η θ) P ∈ Subalgebra.algebraicClosure A B := by
    clear z n
    induction P using MvPolynomial.induction_on with
    | C c => rw [aeval_C]; exact isAlgebraic_algebraMap (algebraMap k A c)
    | add p q a b => rw [map_add]; exact add_mem a b
    | mul_X p x a =>
      rw [map_mul, aeval_X]
      refine mul_mem a (x.rec (fun x => isAlgebraic_algebraMap (⟨η x, X x, aeval_X _ _⟩ : A)) fun j => ?_)
      obtain ⟨p, e, o⟩ := h j
      refine ⟨p.map (aeval η : _ →ₐ[k] B).rangeRestrict.toRingHom, fun z => o (Polynomial.ext fun l => ?_), (Polynomial.eval₂_map ..).trans e⟩
      have := congrArg (fun q : Polynomial A => ψ (q.coeff l)) z
      simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at this ⊢
      exact (comp_aeval_apply ..).symm.trans (this.trans (map_zero ψ))
  obtain ⟨⟨_, Q, rfl⟩, o, c, e⟩ := IsAlgebraic.exists_nonzero_dvd al (mem_nonZeroDivisors_of_ne_zero n)
  exact o (Subtype.ext (i Q ((comp_aeval_apply ..).symm.trans ((congrArg ψ e).trans (by rw [map_mul, z, zero_mul])))))
theorem w744033 [Countable k] [Algebra k ℂ] [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B] : ∃ φ : B →ₐ[k] ℂ, Injective φ := by
  obtain ⟨s, g, i, f⟩ := exists_integral_inj_algHom_of_fg k B
  obtain ⟨T, t⟩ := exists_isTranscendenceBasis k ℂ
  have : Infinite T := not_finite_iff_infinite.1 fun _ => ((IsAlgClosed.cardinal_le_max_transcendence_basis' _ t).trans
    (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl)).not_gt (Cardinal.mk_complex ▸ Cardinal.aleph0_lt_continuum)
  have u := t.1.comp _ ((Infinite.natEmbedding T).injective.comp (Fin.val_injective (n := s)))
  let := g.toRingHom.toAlgebra
  let := (aeval (Subtype.val ∘ Infinite.natEmbedding T ∘ Fin.val (n := s)) : _ →ₐ[k] ℂ).toRingHom.toAlgebra
  have : Algebra.IsIntegral (MvPolynomial (Fin s) k) B := ⟨f⟩
  have := (faithfulSMul_iff_algebraMap_injective _ B).2 i
  have := (faithfulSMul_iff_algebraMap_injective _ ℂ).2 u
  let φ : B →ₐ[MvPolynomial (Fin s) k] ℂ := IsAlgClosed.lift
  refine ⟨⟨φ, fun c => ?_⟩, (RingHom.injective_iff_ker_eq_bot φ.toRingHom).2 (Ideal.eq_bot_of_under_eq_bot (R := MvPolynomial (Fin s) k)
    (eq_bot_iff.2 fun x h => u (((φ.commutes x).symm.trans h).trans (map_zero _).symm)))⟩
  exact (congrArg φ (g.commutes c).symm).trans ((φ.commutes _).trans (algHom_C _ c))
theorem w237499 [Field L] [Algebra k L] (V : ValuationSubring L) (Y : Finset L) : (∀ y ∈ Y, y ∈ V) →
    ∃ π : L →ₗ[k] k, π 1 = 1 ∧ ∀ y ∈ Y, algebraMap k L (π y) ∈ V := by
  classical
  induction Y using Finset.strongInduction with
  | _ Y ih =>
  intro h
  by_cases o : (1 : L) ∈ Submodule.span k (Y : Set L)
  swap
  · obtain ⟨f, a, b⟩ := Submodule.exists_le_ker_of_notMem o
    exact ⟨(f 1)⁻¹ • f, inv_mul_cancel₀ a, fun y m => by simp [show f y = 0 from b (Submodule.subset_span m)]⟩
  obtain ⟨c, -, e⟩ := Submodule.mem_span_finset.1 o
  obtain ⟨y, m, x⟩ := Y.exists_max_image (fun y => V.valuation (algebraMap k L (c y))) (Finset.nonempty_of_sum_ne_zero (e ▸ one_ne_zero))
  obtain ⟨π, p, q⟩ := ih _ (Finset.erase_ssubset m) fun z a => h z (Finset.mem_of_mem_erase a)
  have l : 1 ≤ V.valuation (algebraMap k L (c y)) := (map_one V.valuation).ge.trans (e ▸ V.valuation.map_sum_le fun z a => by
    rw [Algebra.smul_def, map_mul]; exact (mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 (h z a))).trans (x z a))
  refine ⟨π, p, fun z a => (eq_or_ne z y).elim (fun r => ?_) fun r => q z (Finset.mem_erase.2 ⟨r, a⟩)⟩
  have := congrArg (fun w => algebraMap k L (π w)) e
  simp only [← Finset.add_sum_erase _ _ m, map_add, map_sum, map_smul, smul_eq_mul, map_mul, p, map_one] at this
  rw [r, ← V.valuation_le_one_iff, ← mul_le_mul_iff_right₀ (one_pos.trans_le l), ← map_mul, eq_sub_of_add_eq this, mul_one]
  exact V.valuation.map_sub_le ((map_one _).trans_le l) (V.valuation.map_sum_le fun z a => by
    rw [map_mul]; exact (mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 (q z a))).trans (x z (Finset.mem_of_mem_erase a)))
theorem w566004 {μ ν : Type} [Fintype ν] [Field L] [Algebra k L] (V : ValuationSubring L) (F : Subfield k) {A : Matrix μ ν (MvPolynomial σ k)}
    {b : μ → MvPolynomial σ k} {y : ν → MvPolynomial σ L} (a : ∀ i j m, (A i j).coeff m ∈ F) (c : ∀ i m, (b i).coeff m ∈ F)
    (h : ∀ j m, (y j).coeff m ∈ V) (e : A.map (map (algebraMap k L)) *ᵥ y = fun i => map (algebraMap k L) (b i)) :
    ∃ x, A *ᵥ x = b ∧ ∀ j m, algebraMap k L ((x j).coeff m) ∈ V ∧ (x j).coeff m ∈ F := by
  classical
  obtain ⟨π, p, q⟩ := w237499 (k := F) V (Finset.univ.biUnion fun j => (y j).coeffs) fun z m => by
    obtain ⟨j, -, m⟩ := Finset.mem_biUnion.1 m
    obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.1 m
    exact h j n
  have u : ∀ t ∈ F, ∀ z, (π (algebraMap k L t * z) : k) = t * π z := fun t m z =>
    congrArg Subtype.val ((congrArg π (Algebra.smul_def (⟨t, m⟩ : F) z).symm).trans (π.map_smul _ _))
  have r : ∀ j m, (∑ n ∈ (y j).support, monomial n (π ((y j).coeff n) : k)).coeff m = π ((y j).coeff m) := fun j m => by
    simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
    split_ifs with o
    exacts [rfl, by simp [not_not.1 o]]
  refine ⟨fun j => ∑ n ∈ (y j).support, monomial n (π ((y j).coeff n) : k), funext fun i => MvPolynomial.ext _ _ fun m => ?_, fun j m => ?_⟩
  · have := congrArg (fun P : MvPolynomial σ L => (π (P.coeff m) : k)) (congrFun e i)
    rw [show (b i).coeff m = π (algebraMap k L ((b i).coeff m)) by simpa [p] using (u _ (c i m) 1).symm, ← coeff_map, ← this]
    simp only [mulVec, dotProduct, coeff_sum (s := Finset.univ), coeff_mul, r, map_apply, coeff_map, map_sum, AddSubmonoidClass.coe_finsetSum, u _ (a ..)]
  · rw [r]
    refine ⟨by_cases (fun o : (y j).coeff m = 0 => by simp [o]) fun o => q _ (Finset.mem_biUnion.2 ⟨j, by simp, coeff_mem_coeffs m o⟩), SetLike.coe_mem _⟩
theorem w230921 [Field L] [Algebra k L] {G : Set (MvPolynomial σ k)} {P} (h : map (algebraMap k L) P ∈ Ideal.span (map (algebraMap k L) '' G)) :
    P ∈ Ideal.span G := by
  obtain ⟨n, y, g, e⟩ := Submodule.mem_span_set'.1 h
  choose f u v using fun i => (g i).2
  obtain ⟨x, a, -⟩ := w566004 (μ := Unit) ⊤ ⊤ (A := of fun _ => f) (b := fun _ => P) (y := y) (fun _ _ _ => trivial) (fun _ _ => trivial)
    (fun _ _ => trivial) (funext fun _ => (Finset.sum_congr rfl fun i _ => (mul_comm _ _).trans (congrArg _ (v i))).trans e)
  exact (show ∑ i, f i * x i = P from congrFun a ()) ▸ sum_mem fun i _ => Ideal.mul_mem_right _ _ (Ideal.subset_span (u i))
theorem w919638 [Fintype σ] {P : MvPolynomial σ k} {d : ℕ} (h : P.totalDegree ≤ d) :
    Fintype.card P.support ≤ (d + 1) ^ Fintype.card σ ∧ ∀ (m : P.support) i, m.1 i ≤ d := by
  classical
  have : ∀ (m : P.support) i, m.1 i ≤ d := fun m i => (monomial_le_degreeOf i m.2).trans ((degreeOf_le_totalDegree P i).trans h)
  exact ⟨(Fintype.card_le_of_injective (fun m i => (⟨m.1 i, Nat.lt_succ_of_le (this m i)⟩ : Fin (d + 1))) fun x y e =>
    Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun e i))).trans_eq (by simp), this⟩
theorem w288109 [CommRing B] [Algebra k B] [CommRing L] [Algebra k L] (ψ : B →ₐ[k] L) (a : σ → B) (p : Polynomial (MvPolynomial σ k)) :
    (∀ t, p.eval₂ (aeval (ψ ∘ a) : _ →ₐ[k] L) (ψ t) = ψ (p.eval₂ (aeval a : _ →ₐ[k] B) t)) ∧
      p.map (aeval (ψ ∘ a) : _ →ₐ[k] L).toRingHom = (p.map (aeval a : _ →ₐ[k] B).toRingHom).map ψ.toRingHom := by
  have : (aeval (ψ ∘ a) : _ →ₐ[k] L) = ψ.comp (aeval a) := (comp_aeval ..).symm
  rw [this]
  exact ⟨fun t => (Polynomial.hom_eval₂ p _ (ψ : B →+* L) t).symm, (Polynomial.map_map ..).symm⟩
theorem w029969 [Field L] [Algebra k L] {Z : Set (σ ⊕ τ → L)} {a c} (m : Sum.elim a c ∈ Z)
    (l : ∀ w ∈ Z, ∀ P : MvPolynomial σ k, aeval a P = 0 → aeval (w ∘ .inl) P = 0) {p : τ → Polynomial (MvPolynomial σ k)}
    (e : ∀ w ∈ Z, ∀ x, (p x).eval₂ (aeval (w ∘ .inl) : _ →ₐ[k] L) (w (.inr x)) = 0) (o : ∀ x, (p x).map (aeval a : _ →ₐ[k] L).toRingHom ≠ 0) :
    ∃ J ∈ (vanishingIdeal L Z).minimalPrimes, (∀ f ∈ J, aeval (Sum.elim a c) f = 0) ∧
      ∀ P : MvPolynomial (σ ⊕ τ) k, aeval (Sum.elim a c) P = 0 → map (algebraMap k L) P ∈ J := by
  have := RingHom.ker_isPrime (aeval (Sum.elim a c) : _ →ₐ[L] L)
  obtain ⟨J, g, le⟩ := Ideal.exists_minimalPrimes_le (J := RingHom.ker (aeval (Sum.elim a c) : _ →ₐ[L] L)) (I := vanishingIdeal L Z) fun f v => v _ m
  refine ⟨J, g, le, fun P z => ?_⟩
  have := g.1.1
  obtain ⟨ε, w824431⟩ : ∃ ε : (σ ⊕ τ → L) → MvPolynomial (σ ⊕ τ) L →ₐ[k] L, ∀ w f, ε w f = aeval w f := ⟨fun w => (aeval w).restrictScalars k, fun _ _ => rfl⟩
  obtain ⟨μ, ψ, w450000, w456038⟩ : ∃ (μ : _ →ₐ[k] _ ⧸ J) (ψ : (_ ⧸ J) →ₐ[k] L), (∀ f, μ f = 0 ↔ f ∈ J) ∧ ∀ f, ψ (μ f) = aeval (Sum.elim a c) f :=
    ⟨Ideal.Quotient.mkₐ k J, Ideal.Quotient.liftₐ J (ε _) fun f v => (w824431 _ f).trans (le v), fun _ => Ideal.Quotient.eq_zero_iff_mem, w824431 _⟩
  have w475049 : ψ ∘ μ ∘ X ∘ .inl = a := funext fun x => by simp [w456038]
  have w353047 : ∀ w, ε w ∘ X ∘ .inl = w ∘ .inl := fun w => funext fun x => by simp [w824431]
  have w303567 : aeval (Sum.elim (μ ∘ X ∘ .inl) (μ ∘ X ∘ .inr)) P = μ (map (algebraMap k L) P) :=
    DFunLike.congr_fun (algHom_ext (f := aeval _) (g := μ.comp (mapAlgHom (Algebra.ofId k L))) (by rintro (x | x) <;> simp)) P
  rw [← w450000, ← w303567]
  refine w084031 ψ (fun Q v => ?_) (fun x => ⟨p x, ((w288109 μ _ _).1 _).trans ((w450000 _).2 (g.1.2 fun w y => ?_)), by rw [w475049]; exact o x⟩) P
    ((congrArg ψ w303567).trans (by rw [w456038, aeval_map_algebraMap, z]))
  · refine (comp_aeval_apply _ μ Q).symm.trans ((w450000 _).2 (g.1.2 fun w y => ?_))
    rw [w475049] at v
    rw [← w824431, ← l w y Q v, ← w353047]
    exact comp_aeval_apply ..
  · rw [← w824431, ← (w288109 ..).1, w353047, w824431, Function.comp_apply, aeval_X]
    exact e w y x
theorem w076410 [CommRing B] [IsDomain B] {q : Polynomial (Polynomial B)} (n : q ≠ 0) {d : ℕ} (h : ∀ i, (q.coeff i).natDegree ≤ d) {y}
    (e : q.eval y = 0) : y.natDegree ≤ d := by
  obtain rfl | o := eq_or_ne y 0
  · simp
  obtain ⟨r, a, b⟩ := q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd n 0
  generalize q.rootMultiplicity 0 = s at a
  simp only [map_zero, sub_zero, Polynomial.X_dvd_iff] at a b
  subst a
  exact (Polynomial.natDegree_le_of_dvd (Polynomial.IsRoot.dvd_coeff_zero (p := r) (by simpa [o] using e)) b).trans
    (Polynomial.coeff_X_pow_mul r s 0 ▸ h _)

end w399838.K.R
