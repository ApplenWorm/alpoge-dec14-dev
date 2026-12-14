import P.M55674
import P.M96509
import P.M98392
import P.M41518
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w955610.w593071
open MvPolynomial IntermediateField Filter E291425
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k] (S : w593071 k) {Ω : Type} [Field Ω] [Algebra k Ω]

theorem w211147 : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra k Ω) (y : S.ι → Ω), S.v893965 y ∧ S.w397363 y = ⊤ := by
  have := S.prime
  let A := S.R ⧸ S.I
  let Ω := FractionRing A
  let y : S.ι → Ω := fun i => algebraMap A Ω (Ideal.Quotient.mk S.I (X i))
  have hc : (aeval y : S.R →ₐ[k] Ω) =
      (IsScalarTower.toAlgHom k A Ω).comp (Ideal.Quotient.mkₐ k S.I) := by
    ext i; simp [y]; rfl
  refine ⟨Ω, inferInstance, inferInstance, y, ?_, ?_⟩
  · show RingHom.ker (aeval y : S.R →ₐ[k] Ω) = S.I
    rw [hc]
    ext p
    simp only [RingHom.mem_ker, AlgHom.coe_comp, Function.comp_apply,
      IsScalarTower.coe_toAlgHom']
    rw [← (algebraMap A Ω).map_zero, (IsFractionRing.injective A Ω).eq_iff,
      Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  · have hA : ∀ a : A, algebraMap A Ω a ∈ S.w397363 y := by
      intro a
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
      have : algebraMap A Ω (Ideal.Quotient.mk S.I p) = aeval y p := by
        rw [hc]; rfl
      rw [this]
      apply IntermediateField.algebra_adjoin_le_adjoin
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨p, rfl⟩
    rw [eq_top_iff]
    intro x _
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := A) x
    exact div_mem (hA a) (hA b)
theorem w662836.v987712 {S : w593071 k} {y : S.ι → Ω} (h : S.w662836 y) : S.w662836 (S.v987712 y) := by
  intro P hP
  have h1 : bind₁ S.F P ∈ w001567 k y := h (S.maps P hP)
  simp only [w001567, RingHom.mem_ker] at h1 ⊢
  rw [aeval_bind₁] at h1
  exact h1
theorem w623717 (y : S.ι → Ω) : w001567 k (S.v987712 y) = S.push (w001567 k y) := by
  ext P
  show aeval (S.v987712 y) P = 0 ↔ aeval y (bind₁ S.F P) = 0
  rw [aeval_bind₁]
  rfl
theorem w147941 (Q : Ideal S.R) (P : MvPolynomial (Fin S.n) k) :
    aeval (fun i : Fin S.n => Ideal.Quotient.mk Q (X (Sum.inl i) : S.R)) P =
      Ideal.Quotient.mk Q (rename Sum.inl P) := by
  have e : (aeval fun i : Fin S.n => Ideal.Quotient.mk Q (X (Sum.inl i) : S.R)) =
      (Ideal.Quotient.mkₐ k Q).comp (rename Sum.inl) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp
  rw [e]
  simp

theorem w594086 (Q : Ideal S.R) (hQ : S.I ≤ Q) :
    Algebra.IsIntegral (Algebra.adjoin k (Set.range fun i : Fin S.n =>
      Ideal.Quotient.mk Q (X (Sum.inl i) : S.R))) (S.R ⧸ Q) := by
  set x : Fin S.n → S.R ⧸ Q := fun i => Ideal.Quotient.mk Q (X (Sum.inl i)) with hx
  set B := Algebra.adjoin k (Set.range x) with hB
  let φ : MvPolynomial (Fin S.n) k →ₐ[k] B := aeval fun i => ⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have hφ : (algebraMap B (S.R ⧸ Q)).comp φ.toRingHom =
      (Ideal.Quotient.mk Q).comp
        (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [φ]
      rfl
    · intro i
      simp [φ, x]
  have hgen : ∀ j : S.ι, IsIntegral B (Ideal.Quotient.mk Q (X j : S.R)) := by
    rintro (i | j)
    · exact isIntegral_algebraMap (R := B) (A := S.R ⧸ Q)
        (x := ⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩)
    · obtain ⟨χ, hm, hχ⟩ := S.integral j
      refine ⟨χ.map φ.toRingHom, hm.map _, ?_⟩
      rw [Polynomial.eval₂_map, hφ]
      have h0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hQ hχ)
      rw [Polynomial.hom_eval₂] at h0
      exact h0
  refine ⟨fun a => ?_⟩
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
  induction r using MvPolynomial.induction_on with
  | C c =>
    exact isIntegral_algebraMap (R := B) (A := S.R ⧸ Q) (x := algebraMap k B c)
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p j hp => rw [map_mul]; exact hp.mul (hgen j)

theorem w336008 (Q : Ideal S.R) [Q.IsPrime] (hQ : S.I ≤ Q) :
    Q = S.I ↔ Algebra.trdeg k (S.R ⧸ Q) = S.n := by
  have := S.prime
  have hint := w594086 S Q hQ
  set x : Fin S.n → S.R ⧸ Q := fun i => Ideal.Quotient.mk Q (X (Sum.inl i)) with hx
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range x)) (S.R ⧸ Q) :=
    Algebra.IsIntegral.isAlgebraic
  have : FaithfulSMul k (S.R ⧸ Q) :=
    (faithfulSMul_iff_algebraMap_injective k _).mpr (algebraMap k _).injective
  have hle : Algebra.trdeg k (S.R ⧸ Q) ≤ S.n :=
    (Algebra.IsAlgebraic.trdeg_le_cardinalMk k (Set.range x)).trans
      (Cardinal.mk_range_le.trans (by simp))
  constructor
  · intro w687786
    have hind : AlgebraicIndependent k x := by
      refine algebraicIndependent_iff.mpr fun P hP => S.indep P ?_
      rw [← w687786]
      exact Ideal.Quotient.eq_zero_iff_mem.mp ((w147941 S Q P).symm.trans hP)
    exact le_antisymm hle (by simpa using hind.cardinalMk_le_trdeg)
  · intro w592256
    have hbasis := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k x
      (by rw [w592256]; simp)
    have hind : AlgebraicIndependent k x := hbasis.1
    set x' : Fin S.n → S.R ⧸ S.I := fun i => Ideal.Quotient.mk S.I (X (Sum.inl i)) with hx'
    have hint' := w594086 S S.I le_rfl
    let J : Ideal (S.R ⧸ S.I) := Q.map (Ideal.Quotient.mk S.I)
    have w563765 : J.under (Algebra.adjoin k (Set.range x')) = ⊥ := by
      refine eq_bot_iff.mpr fun b hb => ?_
      have hb2 : (b : S.R ⧸ S.I) ∈ (aeval (R := k) x').range := by
        rw [← Algebra.adjoin_range_eq_range_aeval]
        exact b.2
      obtain ⟨P, hP⟩ := hb2
      have hPJ : Ideal.Quotient.mk S.I (rename Sum.inl P) ∈ J := by
        rw [← w147941 S S.I P]
        exact hP ▸ hb
      have hPQ := (Ideal.mem_quotient_iff_mem hQ).mp hPJ
      have hP0 : P = 0 := (algebraicIndependent_iff.mp hind) P
        ((w147941 S Q P).trans (Ideal.Quotient.eq_zero_iff_mem.mpr hPQ))
      refine Ideal.mem_bot.mpr (Subtype.ext ?_)
      rw [← hP]
      simp [hP0]
    have w513829 : J = ⊥ := Ideal.eq_bot_of_under_eq_bot w563765
    refine le_antisymm (fun r hr => ?_) hQ
    have hr' : Ideal.Quotient.mk S.I r ∈ J := Ideal.mem_map_of_mem _ hr
    rw [w513829, Ideal.mem_bot] at hr'
    exact Ideal.Quotient.eq_zero_iff_mem.mp hr'

theorem w023851 {y : S.ι → Ω} (h : S.w662836 y) : S.v893965 y ↔ v159054 k (Set.range y) = S.n := by
  have : (w001567 k y).IsPrime := RingHom.ker_isPrime _
  rw [w955610.D.w911380 y]
  exact w336008 S (w001567 k y) h
theorem w176882 {κ : Type} (O : ValuationSubring Ω) (hO : Over k O) (z : κ → Ω)
    (hz : ∀ i, z i ∈ O) (P : MvPolynomial κ k) : aeval z P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa [MvPolynomial.aeval_C] using hO c
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (hz i)

theorem w021770 (O : ValuationSubring Ω) (p : Polynomial Ω) (hp : p.Monic)
    (hc : ∀ n, p.coeff n ∈ O) (x : Ω) (hx : p.eval x = 0) : x ∈ O := by
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := algebraMap O Ω)
    ((Polynomial.lifts_iff_coeff_lifts p).2 fun n => ⟨⟨_, hc n⟩, rfl⟩) hp
  have hint : IsIntegral O x := ⟨q, hqm, by rw [← Polynomial.eval_map, hq, hx]⟩
  have w573381 : O.valuation.Integers O :=
    { hom_inj := Subtype.val_injective
      map_le_one := fun a => O.valuation_le_one a
      exists_of_le_one := fun r h => ⟨⟨r, O.mem_of_valuation_le_one r h⟩, rfl⟩ }
  exact (O.valuation_le_one_iff x).1 ((Valuation.mem_integer_iff _ _).1 (w573381.mem_of_integral hint))

theorem w757424 {y : S.ι → Ω} (h : S.w662836 y) (i) : IsIntegral (Algebra.adjoin k (Set.range (S.v987712 y))) (y i) := by
  rw [D.w466619]
  intro O hA
  have hO : Over k O := fun c => hA _ (Subalgebra.algebraMap_mem _ c)
  have hF : ∀ i, O.valuation (S.v987712 y i) ≤ 1 := fun i =>
    (O.valuation_le_one_iff _).2 (hA _ (Algebra.subset_adjoin ⟨i, rfl⟩))
  have w937357 := S.pole Ω y O hO h
  have h1 : w874281 O (fun i => aeval y (S.F (.inl i))) ≤ 1 :=
    Finset.sup_le fun i _ => hF (.inl i)
  rw [max_eq_left h1] at w937357
  have h2 : max 1 (w874281 O fun i => y (.inl i)) ≤ 1 :=
    calc _ ≤ max 1 (w874281 O fun i => y (.inl i)) ^ S.d :=
          le_self_pow (le_max_left _ _) (by have := S.two_le; omega)
      _ = 1 := w937357.symm
  have hinl : ∀ i, y (.inl i) ∈ O := fun i => (O.valuation_le_one_iff _).1
    ((Finset.le_sup (f := fun i => O.valuation (y (.inl i))) (Finset.mem_univ i)).trans
      ((le_max_right _ _).trans h2))
  rcases i with i | j
  · exact hinl i
  · obtain ⟨χ, hχ, hI⟩ := S.integral j
    have h0 := RingHom.mem_ker.1 (h hI)
    refine w021770 O (χ.map (aeval fun i => y (.inl i)).toRingHom) (hχ.map _)
      (fun n => by rw [Polynomial.coeff_map]; exact w176882 O hO _ hinl _) _ ?_
    rw [Polynomial.eval_map, ← h0]
    have hc : (aeval y).toRingHom.comp
        (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom =
          (aeval fun i => y (.inl i)).toRingHom :=
      RingHom.ext fun p => by simp [aeval_rename, Function.comp_def]
    have := Polynomial.hom_eval₂ χ (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom
      (aeval y).toRingHom (X (Sum.inr j))
    rw [hc] at this
    simpa using this.symm
theorem w243161 (y : S.ι → Ω) : S.w397363 (S.v987712 y) ≤ S.w397363 y := by
  rw [w397363, adjoin_le_iff]
  rintro _ ⟨i, rfl⟩
  refine algebra_adjoin_le_adjoin k (Set.range y) ?_
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨S.F i, rfl⟩

theorem w775543 {y : S.ι → Ω} (h : S.w662836 y) (i : S.ι) :
    IsAlgebraic (S.w397363 (S.v987712 y)) (y i) :=
  (S.w757424 h i).isAlgebraic.tower_top_of_subalgebra_le
    (B := (S.w397363 (S.v987712 y)).toSubalgebra) (algebra_adjoin_le_adjoin k _)

theorem w811151 (K L : IntermediateField k Ω) (hKL : K ≤ L)
    (halg : ∀ x ∈ L, IsAlgebraic K x) : Algebra.trdeg k K = Algebra.trdeg k L := by
  have : Algebra.IsAlgebraic K (IntermediateField.extendScalars hKL) :=
    ⟨fun x => IntermediateField.isAlgebraic_iff.mpr (halg x.1 x.2)⟩
  have : FaithfulSMul k K :=
    (faithfulSMul_iff_algebraMap_injective k K).mpr (algebraMap k K).injective
  have : FaithfulSMul K (IntermediateField.extendScalars hKL) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap K _).injective
  have e := trdeg_add_eq k K (A := IntermediateField.extendScalars hKL)
  rw [trdeg_eq_zero (R := K) (A := IntermediateField.extendScalars hKL), add_zero] at e
  exact e

theorem w192037 {y : S.ι → Ω} (h : S.w662836 y) :
    v159054 k (Set.range (S.v987712 y)) = v159054 k (Set.range y) := by
  refine w811151 _ _ (w243161 S y) fun x hx => ?_
  have hc : S.w397363 y ≤ (algebraicClosure (S.w397363 (S.v987712 y)) Ω).restrictScalars k := by
    rw [w397363, adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact mem_algebraicClosure_iff.mpr (w775543 S h i)
  exact mem_algebraicClosure_iff.mp (hc hx)

theorem w906702 {y : S.ι → Ω} (h : S.w662836 y) : S.v893965 (S.v987712 y) ↔ S.v893965 y := by
  rw [S.w023851 h.v987712, S.w023851 h, w192037 S h]
theorem w053683 {T A K : Type} [CommRing T] [CommRing A] [IsDomain A] [Algebra T A]
    [Algebra.IsIntegral T A] [Field K] [IsAlgClosed K] (ζ : T →+* K)
    (w441061 : RingHom.ker (algebraMap T A) ≤ RingHom.ker ζ) :
    ∃ h : A →+* K, h.comp (algebraMap T A) = ζ := by
  classical
  set P := RingHom.ker ζ with w799076
  have : P.IsPrime := RingHom.ker_isPrime ζ
  obtain ⟨Q, -, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P (⊥ : Ideal A)
    (by
      intro t ht
      apply w441061
      simpa [Ideal.mem_comap, RingHom.mem_ker] using ht)
  have := hQ
  have : Q.LiesOver P := ⟨hQP.symm⟩
  letI : Algebra (T ⧸ P) K := (RingHom.kerLift ζ).toAlgebra
  have : Module.IsTorsionFree (T ⧸ P) K :=
    (Module.isTorsionFree_iff_algebraMap_injective).2 (RingHom.kerLift_injective ζ)
  have : Module.IsTorsionFree (T ⧸ P) (A ⧸ Q) :=
    (Module.isTorsionFree_iff_algebraMap_injective).2
      ((faithfulSMul_iff_algebraMap_injective _ _).1 inferInstance)
  have : Algebra.IsAlgebraic (T ⧸ P) (A ⧸ Q) := Algebra.IsIntegral.isAlgebraic
  let g : (A ⧸ Q) →ₐ[T ⧸ P] K := IsAlgClosed.lift
  refine ⟨g.toRingHom.comp (Ideal.Quotient.mk Q), ?_⟩
  ext t
  have h1 : Ideal.Quotient.mk Q (algebraMap T A t) =
      algebraMap (T ⧸ P) (A ⧸ Q) (Ideal.Quotient.mk P t) := rfl
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, h1, AlgHom.commutes]
  rfl

theorem w069986 [IsAlgClosed Ω] {z : S.ι → Ω} (h : S.w662836 z) : ∃ y, S.w662836 y ∧ S.v987712 y = z := by
  classical
  obtain ⟨w122350, _, _, w253539, hy0, -⟩ := S.w211147
  have w952532 : S.w662836 w253539 := hy0.ge
  have w093507 : S.v893965 (S.v987712 w253539) := (S.w906702 w952532).2 hy0
  set B := Algebra.adjoin k (Set.range (S.v987712 w253539)) with hB
  let w : S.ι → B := fun i => ⟨S.v987712 w253539 i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  let φ : S.R →ₐ[k] B := aeval w
  have hφ : ∀ t, ((φ t : B) : w122350) = aeval (S.v987712 w253539) t := by
    intro t
    have := congrArg (fun f : S.R →ₐ[k] w122350 => f t) (MvPolynomial.comp_aeval (R := k) w B.val)
    simpa [φ, w, Function.comp_def] using this
  have hsurj : Function.Surjective φ := by
    intro b
    have hb : (b : w122350) ∈ (aeval (S.v987712 w253539) : S.R →ₐ[k] w122350).range := by
      rw [MvPolynomial.aeval_range]; exact b.2
    obtain ⟨t, ht⟩ := hb
    exact ⟨t, Subtype.ext ((hφ t).trans ht)⟩
  letI : Algebra S.R B := φ.toRingHom.toAlgebra
  letI : Algebra S.R w122350 := (B.val.comp φ).toRingHom.toAlgebra
  have : IsScalarTower S.R B w122350 := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.IsIntegral S.R B := Algebra.isIntegral_of_surjective hsurj
  have hcoe : ∀ t, algebraMap S.R w122350 t = aeval (S.v987712 w253539) t := hφ
  have hint : ∀ i, w253539 i ∈ integralClosure S.R w122350 := fun i =>
    isIntegral_trans (R := S.R) (A := B) (w253539 i) (S.w757424 w952532 i)
  set A' := integralClosure S.R w122350
  obtain ⟨hh, w270960⟩ := w053683 (T := S.R) (A := A') (K := Ω) (aeval z).toRingHom (by
    intro t ht
    rw [RingHom.mem_ker] at ht ⊢
    have h0 : algebraMap S.R w122350 t = 0 := by
      rw [IsScalarTower.algebraMap_apply S.R A' w122350, ht, map_zero]
    rw [hcoe] at h0
    have : t ∈ w001567 k (S.v987712 w253539) := RingHom.mem_ker.2 h0
    rw [w093507] at this
    exact RingHom.mem_ker.1 (h this))
  have hζ : ∀ t, hh (algebraMap S.R A' t) = aeval z t := fun t => RingHom.congr_fun w270960 t
  let ψ : S.R →+* A' := eval₂Hom ((algebraMap S.R A').comp C) (fun i => ⟨w253539 i, hint i⟩)
  have hψ : ∀ p, ((ψ p : A') : w122350) = aeval w253539 p := by
    intro p
    have : (A'.val.toRingHom.comp ψ) = (aeval w253539 : S.R →ₐ[k] w122350).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp [ψ, hcoe]
      · intro i
        simp [ψ]
    exact RingHom.congr_fun this p
  have hy : ∀ p, aeval (fun i => hh ⟨w253539 i, hint i⟩) p = hh (ψ p) := by
    intro p
    have : (aeval (fun i => hh ⟨w253539 i, hint i⟩) : S.R →ₐ[k] Ω).toRingHom = hh.comp ψ := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp [ψ, hζ]
      · intro i
        simp [ψ]
    exact RingHom.congr_fun this p
  refine ⟨fun i => hh ⟨w253539 i, hint i⟩, ?_, ?_⟩
  · intro p hp
    rw [w001567, RingHom.mem_ker, hy]
    have : ψ p = 0 := Subtype.ext (by rw [hψ]; exact RingHom.mem_ker.1 (w952532 hp))
    rw [this, map_zero]
  · funext i
    change aeval _ (S.F i) = z i
    rw [hy]
    have : ψ (S.F i) = algebraMap S.R A' (X i) := Subtype.ext (by
      rw [hψ]
      change _ = algebraMap S.R w122350 (X i)
      rw [hcoe, aeval_X]
      rfl)
    rw [this, hζ, aeval_X]
theorem w808346 (i : S.ι) :
    ∃ (N : ℕ) (q : Fin N → S.R), ∀ (y : S.ι → Ω), S.w662836 y → y i ^ N + ∑ m : Fin N, aeval (S.v987712 y) (q m) * y i ^ (m : ℕ) = 0 := by
  obtain ⟨Ω₀, _, _, y₀, hg, -⟩ := S.w211147
  have hon : S.w662836 y₀ := hg.ge
  obtain ⟨p, w527694, hp⟩ := S.w757424 hon i
  have hc : ∀ m, ∃ q : S.R, aeval (S.v987712 y₀) q = (p.coeff m : Ω₀) := by
    intro m
    have h : (p.coeff m : Ω₀) ∈ (aeval (R := k) (S.v987712 y₀)).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact (p.coeff m).2
    exact h
  choose q hq using hc
  refine ⟨p.natDegree, fun m => q m, fun y hy => ?_⟩
  set Q : S.R := X i ^ p.natDegree + ∑ m : Fin p.natDegree, bind₁ S.F (q m) * X i ^ (m : ℕ)
    with hQ
  have w215382 : aeval y₀ Q =
      y₀ i ^ p.natDegree + ∑ m : Fin p.natDegree, aeval (S.v987712 y₀) (q m) * y₀ i ^ (m : ℕ) := by
    simp only [hQ, map_add, map_pow, map_sum, map_mul, aeval_X, aeval_bind₁]
    rfl
  have w000881 : aeval y Q =
      y i ^ p.natDegree + ∑ m : Fin p.natDegree, aeval (S.v987712 y) (q m) * y i ^ (m : ℕ) := by
    simp only [hQ, map_add, map_pow, map_sum, map_mul, aeval_X, aeval_bind₁]
    rfl
  have h0 : aeval y₀ Q = 0 := by
    rw [w215382]
    have h1 := hp
    rw [w527694.as_sum] at h1
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_X_pow, Finset.sum_range] at h1
    simpa [hq] using h1
  have hI : Q ∈ S.I := hg ▸ (RingHom.mem_ker.2 h0)
  rw [← w000881]
  exact RingHom.mem_ker.1 (hy hI)

theorem w609961 (z : S.ι → Ω) : {y | S.w662836 y ∧ S.v987712 y = z}.Finite := by
  have h : ∀ i, ∃ s : Set Ω, s.Finite ∧ ∀ y, S.w662836 y → S.v987712 y = z → y i ∈ s := by
    intro i
    obtain ⟨N, q, hq⟩ := S.w808346 (Ω := Ω) i
    let P : Polynomial Ω := Polynomial.X ^ N +
      ∑ m : Fin N, Polynomial.C (aeval z (q m)) * Polynomial.X ^ (m : ℕ)
    have hP : P.Monic := Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)
    refine ⟨{x | P.IsRoot x}, Polynomial.finite_setOfPred_isRoot hP.ne_zero,
      fun y hy hz => ?_⟩
    have h2 := hq y hy
    subst hz
    show P.IsRoot (y i)
    rw [Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    exact h2
  choose s hs hmem using h
  refine (Set.Finite.pi (t := s) (fun i => hs i)).subset ?_
  rintro y ⟨hy, hz⟩
  exact Set.mem_univ_pi.2 fun i => hmem i y hy hz

theorem w467770 (l : ℕ) (z : S.ι → Ω) : {y | S.w662836 y ∧ S.v987712^[l] y = z}.Finite := by
  induction l with
  | zero => exact (Set.finite_singleton z).subset fun y hy => hy.2
  | succ l ih =>
    refine (ih.biUnion fun w _ => S.w609961 w).subset ?_
    rintro y ⟨hy, hz⟩
    rw [Function.iterate_succ_apply] at hz
    exact Set.mem_biUnion (x := S.v987712 y) ⟨hy.v987712, hz⟩ ⟨hy, rfl⟩
theorem w409980 {K : Type} [Field K] [Algebra k K] {E' E : IntermediateField k K}
    (hle : E' ≤ E) (halg : ∀ x ∈ E, IsAlgebraic E' x) :
    Algebra.trdeg k E' = Algebra.trdeg k E := by
  letI : Algebra E' E := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower k E' E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower E' E K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic E' E := ⟨fun x =>
    (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom E' E K) (algebraMap E K).injective).mp
      (halg x x.2)⟩
  have key := _root_.trdeg_add_eq k E' (A := E)
  rw [_root_.trdeg_eq_zero (R := E') (A := E), add_zero] at key
  exact key

theorem w214461 {K : Type} [Field K] [Algebra k K] {A : Subalgebra k K}
    {E : IntermediateField k K} (hle : A ≤ E.toSubalgebra) {x : K} (hx : IsIntegral A x) :
    IsIntegral E x := by
  obtain ⟨p, hp, hpx⟩ := hx
  refine ⟨p.map (Subalgebra.inclusion hle).toRingHom, hp.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  exact hpx

theorem w027197 {D : Ideal S.R} (h : D.IsPrime) (h' : S.I ≤ D) : S.v445937 (S.push D) ↔ S.v445937 D := by
  have hI : S.I ≤ S.push D := fun P hP => h' (S.maps P hP)
  have hp : (S.push D).IsPrime := by
    have := h
    exact Ideal.comap_isPrime _ _
  suffices e : Algebra.trdeg k (S.R ⧸ S.push D) = Algebra.trdeg k (S.R ⧸ D) by
    unfold v445937
    rw [e]
    exact ⟨fun H => ⟨h, h', H.2.2⟩, fun H => ⟨hp, hI, H.2.2⟩⟩
  haveI := h
  let K := FractionRing (S.R ⧸ D)
  let y : S.ι → K := fun i => algebraMap (S.R ⧸ D) K (Ideal.Quotient.mk D (X i))
  have hay : ∀ P : S.R, aeval y P = algebraMap (S.R ⧸ D) K (Ideal.Quotient.mk D P) := by
    intro P
    have hh : (aeval y : S.R →ₐ[k] K) =
        (IsScalarTower.toAlgHom k (S.R ⧸ D) K).comp (Ideal.Quotient.mkₐ k D) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [y]
    rw [hh]
    rfl
  have hy : w001567 k y = D := by
    ext P
    simp only [w001567, RingHom.mem_ker, hay]
    rw [IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  have hy' : w001567 k (S.v987712 y) = S.push D := by
    ext P
    simp only [w001567, RingHom.mem_ker]
    show aeval (fun i => aeval y (S.F i)) P = 0 ↔ bind₁ S.F P ∈ D
    rw [← MvPolynomial.aeval_bind₁, hay, IsFractionRing.to_map_eq_zero_iff,
      Ideal.Quotient.eq_zero_iff_mem]
  have hon : S.w662836 y := by
    unfold w662836
    rw [hy]
    exact h'
  have t1 := w955610.D.w911380 (k := k) y
  have t2 := w955610.D.w911380 (k := k) (S.v987712 y)
  rw [hy] at t1
  rw [hy'] at t2
  rw [← t1, ← t2]
  have hsub : Algebra.adjoin k (Set.range (S.v987712 y)) ≤ (adjoin k (Set.range y)).toSubalgebra := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    have hm : S.v987712 y i ∈ Algebra.adjoin k (Set.range y) := by
      rw [← MvPolynomial.aeval_range]
      exact ⟨S.F i, rfl⟩
    exact algebra_adjoin_le_adjoin k _ hm
  have w117265 : Algebra.adjoin k (Set.range (S.v987712 y)) ≤
      (adjoin k (Set.range (S.v987712 y))).toSubalgebra := algebra_adjoin_le_adjoin k _
  apply w409980 (adjoin_le_iff.mpr fun _ hx => hsub (Algebra.subset_adjoin hx))
  intro x hx
  have hle : adjoin k (Set.range y) ≤
      (algebraicClosure (adjoin k (Set.range (S.v987712 y))) K).restrictScalars k := by
    rw [adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact mem_algebraicClosure_iff.mpr
      (w214461 w117265 (S.w757424 hon i)).isAlgebraic
  exact mem_algebraicClosure_iff.mp (hle hx)
theorem w260724 {g : S.R} (hg : g ∉ S.I) : {D | S.v445937 D ∧ g ∈ D}.Finite := by
  obtain ⟨Ω, _, _, y, hy, htop⟩ := S.w211147
  have hfd : ∀ E : IntermediateField k Ω, E = ⊤ → FiniteDimensional E Ω := by
    rintro E rfl
    exact Module.finite_of_finrank_pos (by rw [IntermediateField.finrank_top]; norm_num)
  have htd : ∀ E : IntermediateField k Ω, E = ⊤ →
      Algebra.trdeg k E = Algebra.trdeg k Ω := by
    rintro E rfl
    exact IntermediateField.topEquiv.trdeg_eq
  have _ : FiniteDimensional (adjoin k (Set.range y)) Ω := hfd _ htop
  have w592256 : Algebra.trdeg k Ω = S.n := by
    rw [← htd _ htop]
    exact (S.w023851 hy.ge).1 hy
  have hg' : aeval y g ≠ 0 := fun h0 => hg (hy ▸ (RingHom.mem_ker).2 h0)
  have hfin := (w903357 y hg').image
    (fun v : w877358 k Ω => {P : S.R | (w770264 v).valuation (aeval y P) < 1})
  refine Set.Finite.of_finite_image (f := fun D : Ideal S.R => (D : Set S.R)) (hfin.subset ?_)
    SetLike.coe_injective.injOn
  rintro _ ⟨D, ⟨hD, w003901⟩, rfl⟩
  obtain ⟨O, hO⟩ := w955610.D.w219048 y hD.1 (hy.le.trans hD.2.1)
  obtain ⟨v, w772319, w573381⟩ := w923763 y O D hO (hD.2.2.trans w592256.symm)
  refine ⟨v, ⟨w573381, ?_⟩, ?_⟩
  · have h1 : (w770264 v).valuation (aeval y g) < 1 := w772319 ▸ (hO.2.2 g).1 w003901
    have h2 : v.val (aeval y g) < 1 :=
      (Valuation.isEquiv_valuation_valuationSubring v.val).lt_one_iff_lt_one.2 h1
    intro h0
    have h3 := v.v994837 hg'
    rw [h0] at h3
    rw [h3] at h2
    simp at h2
  · ext P
    show (w770264 v).valuation (aeval y P) < 1 ↔ P ∈ D
    rw [w772319]
    exact (hO.2.2 P).symm
theorem w504970 {K A B : Type} [Field K] [CommRing A] [CommRing B] [IsDomain B]
    [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B] [FaithfulSMul A B]
    [Algebra.IsIntegral A B] : Algebra.trdeg K B = Algebra.trdeg K A := by
  have : Nontrivial A := nontrivial_of_ne (0 : A) 1 (fun h => by
    have := congrArg (algebraMap A B) h
    simp at this)
  have : Algebra.IsAlgebraic A B := Algebra.IsIntegral.isAlgebraic
  rw [← trdeg_add_eq K A (A := B), trdeg_eq_zero (R := A) (A := B), add_zero]

theorem w564009 {K σ : Type} [Field K] (I : Ideal (MvPolynomial σ K))
    (p : MvPolynomial σ K) :
    Ideal.Quotient.mk I p = aeval (fun i => Ideal.Quotient.mk I (X i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp; rfl
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, aeval_X]

theorem w105164 {K Q : Type} [Field K] [CommRing Q] [Algebra K Q]
    {n : ℕ} (j : Fin n) (v : Fin n → Q) (p : MvPolynomial (Fin n) K) :
    Polynomial.eval₂ (aeval fun i : {b // b ≠ j} => v i).toRingHom (v j)
      (optionEquivLeft K {b // b ≠ j} (rename (Equiv.optionSubtypeNe j).symm p)) = aeval v p := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp [optionEquivLeft_C]
  | add p q hp hq => simp only [map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.eval₂_mul, hp, rename_X]
    by_cases h : i = j
    · subst h; simp [optionEquivLeft_X_none]
    · simp [Equiv.optionSubtypeNe_symm_of_ne h, optionEquivLeft_X_some]

theorem w766756 {K : Type} [Field K] {n : ℕ} {j : Fin n}
    {f : MvPolynomial (Fin n) K} (hj : f.degreeOf j ≠ 0) (p : MvPolynomial {b // b ≠ j} K)
    (h : f ∣ rename Subtype.val p) : p = 0 := by
  classical
  obtain ⟨c, hc⟩ := h
  by_contra hp
  have h0 : rename Subtype.val p ≠ 0 := by
    rwa [Ne, map_eq_zero_iff _ (rename_injective _ Subtype.val_injective)]
  have hf : f ≠ 0 := by rintro rfl; rw [zero_mul] at hc; exact h0 hc
  have hc0 : c ≠ 0 := by rintro rfl; rw [mul_zero] at hc; exact h0 hc
  have h1 : (rename Subtype.val p).degreeOf j = 0 := by
    by_contra w713276
    obtain ⟨i, -, hi⟩ := mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.mpr w713276)
    exact i.2 hi
  rw [hc, degreeOf_mul_eq hf hc0] at h1
  omega

theorem w454146 {K : Type} [Field K] {n : ℕ} {j : Fin n} {f : MvPolynomial (Fin n) K}
    (hj : f.degreeOf j ≠ 0) : AlgebraicIndependent K
      (fun i : {b // b ≠ j} => Ideal.Quotient.mk (Ideal.span {f}) (X i.1)) := by
  rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
  intro p hp
  apply w766756 hj p
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, w564009,
    aeval_rename]
  exact hp

theorem w904367 {K : Type} [Field K] {n : ℕ} {j : Fin n} {f : MvPolynomial (Fin n) K}
    (hj : f.degreeOf j ≠ 0) :
    IsAlgebraic (Algebra.adjoin K (Set.range
      (fun i : {b // b ≠ j} => Ideal.Quotient.mk (Ideal.span {f}) (X i.1))))
      (Ideal.Quotient.mk (Ideal.span {f}) (X j)) := by
  classical
  let x : {b // b ≠ j} → MvPolynomial (Fin n) K ⧸ Ideal.span {f} :=
    fun i => Ideal.Quotient.mk (Ideal.span {f}) (X i.1)
  have hind : AlgebraicIndependent K x := w454146 hj
  let A₀ := Algebra.adjoin K (Set.range x)
  let φ : MvPolynomial {b // b ≠ j} K →ₐ[K] A₀ :=
    aeval fun i => ⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have hcomp : A₀.val.comp φ = aeval x := MvPolynomial.algHom_ext fun i => by simp [φ]
  have key : ∀ p, ((φ p : A₀) : MvPolynomial (Fin n) K ⧸ Ideal.span {f}) = aeval x p :=
    fun p => by rw [← hcomp]; rfl
  have hφ : Function.Injective φ := by
    intro a b hab
    apply hind
    rw [← key, ← key, hab]
  have hf : f ≠ 0 := by rintro rfl; simp at hj
  let G := optionEquivLeft K {b // b ≠ j} (rename (Equiv.optionSubtypeNe j).symm f)
  have hG : G ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (AlgEquiv.injective _),
      map_eq_zero_iff _ (rename_injective _ (Equiv.injective _))]
    exact hf
  refine ⟨G.map φ.toRingHom, (Polynomial.map_ne_zero_iff hφ).mpr hG, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have hr : (algebraMap A₀ (MvPolynomial (Fin n) K ⧸ Ideal.span {f})).comp φ.toRingHom =
      (aeval x).toRingHom := RingHom.ext fun p => key p
  rw [hr]
  have h2 := w105164 (K := K) j
    (fun i => Ideal.Quotient.mk (Ideal.span {f}) (X i)) f
  rw [← w564009, Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_span_singleton_self f)] at h2
  exact h2

theorem w685860 {K : Type} [Field K] {n : ℕ} (f : MvPolynomial (Fin n) K)
    (hf : Prime f) :
    Algebra.trdeg K (MvPolynomial (Fin n) K ⧸ Ideal.span {f}) + 1 = n := by
  classical
  have w029106 := hf.ne_zero
  obtain ⟨j, hj⟩ : ∃ j, f.degreeOf j ≠ 0 := by
    by_contra! h
    have w573381 : f.vars = ∅ := Finset.eq_empty_of_forall_notMem fun i hi =>
      (mem_vars_iff_degreeOf_ne_zero.mp hi) (h i)
    rw [vars_eq_empty_iff_eq_C] at w573381
    apply hf.not_isUnit
    rw [w573381]
    refine IsUnit.map C (IsUnit.mk0 _ ?_)
    intro h0
    rw [h0, C_0] at w573381
    exact w029106 w573381
  have : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime w029106).mpr hf
  have hind := w454146 (K := K) hj
  have hbasis : IsTranscendenceBasis K
      (fun i : {b // b ≠ j} => Ideal.Quotient.mk (Ideal.span {f}) (X i.1)) := by
    rw [hind.isTranscendenceBasis_iff_isAlgebraic]
    constructor
    intro a
    apply IsAlgebraic.adjoin_of_forall_isAlgebraic
      (s := Set.range fun i : Fin n => Ideal.Quotient.mk (Ideal.span {f}) (X i))
    · rintro _ ⟨⟨i, rfl⟩, hnt⟩
      by_cases hij : i = j
      · subst hij; exact w904367 hj
      · exact absurd ⟨⟨i, hij⟩, rfl⟩ hnt
    · have hmem : a ∈ Algebra.adjoin K
          (Set.range fun i : Fin n => Ideal.Quotient.mk (Ideal.span {f}) (X i)) := by
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
        rw [Algebra.adjoin_range_eq_range_aeval]
        exact ⟨p, (w564009 _ p).symm⟩
      exact isAlgebraic_algebraMap (⟨a, hmem⟩ : Algebra.adjoin K _)
  rw [← hbasis.cardinalMk_eq_trdeg, Cardinal.mk_fintype]
  have hc : Fintype.card {b // b ≠ j} = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
  rw [hc]
  have := j.pos
  norm_cast
  omega

theorem w370668 {K : Type} [Field K] {n : ℕ} (q : Ideal (MvPolynomial (Fin n) K))
    [q.IsPrime] (hq : q.height = 1) : Algebra.trdeg K (MvPolynomial (Fin n) K ⧸ q) + 1 = n := by
  have hp : q.IsPrincipal := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hq
  obtain ⟨f, rfl⟩ := hp.principal
  have w190203 : Ideal.span {f} ≠ ⊥ := Ideal.ne_bot_of_height_eq_one hq
  have w029106 : f ≠ 0 := by simpa using w190203
  exact w685860 f ((Ideal.span_singleton_prime w029106).mp inferInstance)

theorem w464290 {K : Type} [Field K] {n : ℕ} {B : Type} [CommRing B] [IsDomain B]
    [IsNoetherianRing B] [Algebra K B] (φ : MvPolynomial (Fin n) K →ₐ[K] B)
    (hφ : Function.Injective φ) (hi : φ.toRingHom.IsIntegral) (w381785 : Ideal B) [w381785.IsPrime]
    (h1 : w381785.height ≤ 1) (h0 : w381785 ≠ ⊥) : Algebra.trdeg K (B ⧸ w381785) + 1 = n := by
  letI := φ.toRingHom.toAlgebra
  haveI : IsScalarTower K (MvPolynomial (Fin n) K) B :=
    IsScalarTower.of_algebraMap_eq (fun c => (φ.commutes c).symm)
  haveI : FaithfulSMul (MvPolynomial (Fin n) K) B :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hφ
  haveI : Algebra.IsIntegral (MvPolynomial (Fin n) K) B := ⟨hi⟩
  let q := w381785.under (MvPolynomial (Fin n) K)
  have w190203 : q ≠ ⊥ := Ideal.under_ne_bot _ h0
  have w814094 : q.height ≤ w381785.height := by
    rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown q w381785]
    exact le_self_add
  have w094685 : q.height = 1 := by
    have h0 : q.height ≠ 0 := by rwa [Ne, Ideal.height_eq_zero_iff_eq_bot]
    have := w814094.trans h1
    exact le_antisymm this (Order.one_le_iff_ne_zero.mpr h0)
  rw [w504970 (A := MvPolynomial (Fin n) K ⧸ q)]
  exact w370668 q w094685

theorem w849269 (S : w593071 k) {g : S.R} (hg : g ∉ S.I) {D : Ideal S.R}
    (hD : D ∈ (S.I ⊔ Ideal.span {g}).minimalPrimes) : Algebra.trdeg k (S.R ⧸ D) + 1 = S.n := by
  classical
  have hID : S.I ≤ D := le_sup_left.trans hD.1.2
  have w003901 : g ∈ D := (le_sup_right.trans hD.1.2) (Ideal.subset_span rfl)
  have : S.I.IsPrime := S.prime
  let φ : MvPolynomial (Fin S.n) k →ₐ[k] S.R ⧸ S.I :=
    (Ideal.Quotient.mkₐ k S.I).comp (rename Sum.inl)
  have hX : ∀ i, φ.toRingHom.IsIntegralElem (Ideal.Quotient.mk S.I (X i)) := by
    intro i
    rcases i with i | j
    · have : Ideal.Quotient.mk S.I (X (Sum.inl i)) = φ.toRingHom (X i) := by simp [φ]
      rw [this]; exact RingHom.isIntegralElem_map _
    · obtain ⟨χ, hm, hχ⟩ := S.integral j
      refine ⟨χ, hm, ?_⟩
      rw [show φ.toRingHom = (Ideal.Quotient.mk S.I).comp (rename Sum.inl).toRingHom from rfl,
        ← Polynomial.hom_eval₂, Ideal.Quotient.eq_zero_iff_mem]
      exact hχ
  have hi : φ.toRingHom.IsIntegral := by
    intro b
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
    induction p using MvPolynomial.induction_on with
    | C a =>
      have : Ideal.Quotient.mk S.I (C a) = φ.toRingHom (C a) := by
        simp only [φ, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.comp_apply, rename_C,
          Ideal.Quotient.mkₐ_eq_mk]
      rw [this]; exact RingHom.isIntegralElem_map _
    | add p q hp hq => rw [map_add]; exact RingHom.IsIntegralElem.add _ hp hq
    | mul_X p i hp => rw [map_mul]; exact RingHom.IsIntegralElem.mul _ hp (hX i)
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    exact S.indep a (by simpa [φ, Ideal.Quotient.eq_zero_iff_mem] using ha)
  have : D.IsPrime := hD.1.1
  have w441061 : RingHom.ker (Ideal.Quotient.mk S.I) ≤ D := by rwa [Ideal.mk_ker]
  have : (D.map (Ideal.Quotient.mk S.I)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective w441061
  have w427169 : D.map (Ideal.Quotient.mk S.I) ≠ ⊥ := by
    intro h
    have : Ideal.Quotient.mk S.I g ∈ D.map (Ideal.Quotient.mk S.I) := Ideal.mem_map_of_mem _ w003901
    rw [h, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at this
    exact hg this
  have w428092 : D.map (Ideal.Quotient.mkₐ k S.I) = D.map (Ideal.Quotient.mk S.I) := rfl
  rw [← (DoubleQuot.quotQuotEquivQuotOfLEₐ k hID).trdeg_eq, w428092]
  exact w464290 φ hinj hi _ (Ideal.map_height_le_one_of_mem_minimalPrimes hD) w427169

theorem w997823 {P : Ideal S.R} (hP : P.IsPrime) (h : S.I ≤ P) {g : S.R} (hg : g ∉ S.I) (hg' : g ∈ P) :
    ∃ D, S.v445937 D ∧ g ∈ D ∧ D ≤ P := by
  obtain ⟨D, hD, w758293⟩ := Ideal.exists_minimalPrimes_le
    (show S.I ⊔ Ideal.span {g} ≤ P from sup_le h (by simpa [Ideal.span_le] using hg'))
  exact ⟨D, ⟨hD.1.1, le_sup_left.trans hD.1.2, w849269 S hg hD⟩,
    (le_sup_right.trans hD.1.2) (Ideal.subset_span rfl), w758293⟩
theorem w955808 (b : ℕ) {Λ : Type} [Field Λ] [Algebra k Λ] (y : S.ι → Λ)
    (P : S.R) :
    aeval y (((bind₁ S.F : S.R →ₐ[k] S.R) ^ b) P) = aeval (S.v987712^[b] y) P := by
  induction b generalizing y with
  | zero => simp
  | succ b ih =>
    rw [pow_succ', AlgHom.mul_apply, aeval_bind₁, Function.iterate_succ_apply]
    exact ih (S.v987712 y)
theorem w458833 (b : ℕ) (D : Ideal S.R) :
    S.push^[b] D = D.comap ((bind₁ S.F : S.R →ₐ[k] S.R) ^ b) := by
  induction b generalizing D with
  | zero => ext P; simp
  | succ b ih =>
    ext P
    rw [Function.iterate_succ_apply, ih, Ideal.mem_comap, push, Ideal.mem_comap, Ideal.mem_comap,
      pow_succ', AlgHom.mul_apply]
theorem w316991 (b : ℕ) (hb : 0 < b) : ∃ G : S.ι → S.R, (∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω),
    (fun i => aeval y (G i)) = S.v987712^[b] y) ∧ ∀ D, S.push^[b] D = D.comap (bind₁ G) := by
  refine ⟨fun i => ((bind₁ S.F : S.R →ₐ[k] S.R) ^ b) (X i), fun Λ _ _ y => ?_,
    fun D => ?_⟩
  · funext i
    rw [S.w955808 b y (X i), aeval_X]
  · have hG : (bind₁ fun i => ((bind₁ S.F : S.R →ₐ[k] S.R) ^ b) (X i)) =
        ((bind₁ S.F : S.R →ₐ[k] S.R) ^ b) := by
      ext i
      simp
    rw [hG, w458833]
theorem w264793 {A B K : Type} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.IsIntegral A B] [Field K] [IsAlgClosed K] (f : A →+* K)
    (hf : RingHom.ker (algebraMap A B) ≤ RingHom.ker f) :
    ∃ g : B →+* K, g.comp (algebraMap A B) = f := by
  classical
  have : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  obtain ⟨Q, -, hQ, hQp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker f)
    (⊥ : Ideal B) (by
      show Ideal.comap (algebraMap A B) ⊥ ≤ _
      rw [← RingHom.ker_eq_comap_bot]; exact hf)
  have := hQ
  have : Q.LiesOver (RingHom.ker f) := ⟨hQp.symm⟩
  letI : Algebra (A ⧸ RingHom.ker f) K := (RingHom.kerLift f).toAlgebra
  have : Module.IsTorsionFree (A ⧸ RingHom.ker f) K :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (RingHom.kerLift_injective f)
  have : Module.IsTorsionFree (A ⧸ RingHom.ker f) (B ⧸ Q) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (FaithfulSMul.algebraMap_injective _ _)
  have : Algebra.IsAlgebraic (A ⧸ RingHom.ker f) (B ⧸ Q) := inferInstance
  let φ : (B ⧸ Q) →ₐ[A ⧸ RingHom.ker f] K := IsAlgClosed.lift
  refine ⟨φ.toRingHom.comp (Ideal.Quotient.mk Q), ?_⟩
  ext a
  have h1 := φ.commutes (Ideal.Quotient.mk (RingHom.ker f) a)
  rw [Ideal.Quotient.algebraMap_mk_of_liesOver] at h1
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [h1]
  exact RingHom.kerLift_mk f a

theorem w200919 (l : ℕ) (x : S.ι → Ω) (i : S.ι) :
    aeval x ((bind₁ S.F)^[l] (X i)) = S.v987712^[l] x i := by
  induction l generalizing x with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply, aeval_bind₁]
    exact ih (S.v987712 x)

theorem w190314 [IsAlgClosed Ω] (l : ℕ) {y : S.ι → Ω} (hy : S.w662836 y) :
    ∃ w, S.w662836 w ∧ S.v987712^[l] w = y := by
  induction l with
  | zero => exact ⟨y, hy, rfl⟩
  | succ l ih =>
    obtain ⟨w, hw, rfl⟩ := ih
    obtain ⟨w', hw', rfl⟩ := S.w069986 hw
    exact ⟨w', hw', by rw [Function.iterate_succ_apply]⟩

theorem w664725 (l : ℕ) {w : S.ι → Ω} (h : S.w662836 w) :
    S.v893965 (S.v987712^[l] w) ↔ S.v893965 w := by
  induction l generalizing w with
  | zero => exact Iff.rfl
  | succ l ih => rw [Function.iterate_succ_apply, ih h.v987712, S.w906702 h]

theorem w749630 {ι : Type} (V : ValuationSubring Ω) (hV : Over k V) (x : ι → Ω)
    (hx : ∀ i, x i ∈ V) (P : MvPolynomial ι k) : aeval x P ∈ V := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hV a
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (hx i)

theorem w235793 {ι K : Type} [Field K] [Algebra k K] (V : ValuationSubring Ω)
    (hV : Over k V) (ρ : V →+* K) (hρ : ∀ c, ρ ⟨_, hV c⟩ = algebraMap k K c) (x : ι → Ω)
    (hx : ∀ i, x i ∈ V) (P : MvPolynomial ι k) (a : Ω) (ha : a ∈ V) (hP : aeval x P = a) :
    ρ ⟨a, ha⟩ = aeval (fun i => ρ ⟨x i, hx i⟩) P := by
  subst hP
  have key : ρ.comp ((aeval x).toRingHom.codRestrict V (w749630 V hV x hx)) =
      (aeval fun i => ρ ⟨x i, hx i⟩ : MvPolynomial ι k →ₐ[k] K).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      have e : (aeval x).toRingHom.codRestrict V (w749630 V hV x hx) (C c) =
          ⟨_, hV c⟩ := Subtype.ext (by simp)
      rw [RingHom.comp_apply, e, hρ]
      simp
    · intro i
      have e : (aeval x).toRingHom.codRestrict V (w749630 V hV x hx) (X i) =
          ⟨x i, hx i⟩ := Subtype.ext (by simp)
      rw [RingHom.comp_apply, e]
      simp
  exact RingHom.congr_fun key P

theorem w361734 (l : ℕ) {w : S.ι → Ω} (h : S.w662836 w) (V : ValuationSubring Ω)
    (hV : Over k V) (hw : ∀ i, S.v987712^[l] w i ∈ V) (i : S.ι) : w i ∈ V := by
  induction l generalizing w i with
  | zero => exact hw i
  | succ l ih =>
    have h1 : ∀ j, S.v987712 w j ∈ V := fun j =>
      ih h.v987712 (by simpa only [Function.iterate_succ_apply] using hw) j
    refine (D.w466619 _ _).1 (S.w757424 h i) V (fun a ha => ?_)
    refine Algebra.adjoin_induction (fun x hx => ?_) (fun c => hV c)
      (fun x y _ _ hx hy => add_mem hx hy) (fun x y _ _ hx hy => mul_mem hx hy) ha
    obtain ⟨j, rfl⟩ := hx
    exact h1 j

theorem w431182 (A : Subalgebra k Ω) (x : Ω) : IsIntegral A.toSubring x ↔ IsIntegral A x :=
  Iff.rfl

theorem w808150 [IsAlgClosed Ω] (l : ℕ) {y : S.ι → Ω} (hy : S.v893965 y) (O : ValuationSubring Ω) (hO : Over k O)
    (z : S.ι → Ω) (hz : ∀ i, z i ∈ O) (hz' : ∀ P ∈ S.I, O.valuation (aeval z P) < 1)
    (h : ∀ i, O.valuation (S.v987712^[l] z i - y i) < 1) :
    ∃ y', S.w662836 y' ∧ S.v987712^[l] y' = y ∧ ∀ i, O.valuation (y' i - z i) < 1 := by
  classical
  obtain ⟨K, _, _, ρ, -, w770969, hρ, hK⟩ := D.v711957 O hO
  have : IsAlgClosed K := hK inferInstance
  have w767815 : ∀ (a b : Ω) (ha : a ∈ O) (hb : b ∈ O),
      ρ ⟨a, ha⟩ = ρ ⟨b, hb⟩ ↔ O.valuation (a - b) < 1 := by
    intro a b ha hb
    rw [← sub_eq_zero, ← map_sub, hρ]
    rfl
  have w408410 : S.w662836 y := hy.symm.le
  obtain ⟨w, hw, hwy⟩ := S.w190314 l w408410
  have w316762 : S.v893965 w := (S.w664725 l hw).1 (hwy ▸ hy)
  have w089497 : ∀ i, aeval w ((bind₁ S.F)^[l] (X i)) = y i := fun i => by
    rw [S.w200919, hwy]
  have w490566 : ∀ P : S.R, aeval z P ∈ O := w749630 O hO z hz
  have w598112 : ∀ i, y i ∈ O := fun i => by
    have h1 : S.v987712^[l] z i - y i ∈ O := (O.valuation_le_one_iff _).1 (h i).le
    have h2 := w490566 ((bind₁ S.F)^[l] (X i))
    rw [S.w200919] at h2
    have h3 := O.sub_mem h2 h1
    rwa [sub_sub_cancel] at h3
  obtain ⟨ζ, hζ⟩ : ∃ ζ : S.R →ₐ[k] K, ζ = aeval fun i => ρ ⟨z i, hz i⟩ := ⟨_, rfl⟩
  have w330904 : ∀ P, ρ ⟨aeval z P, w490566 P⟩ = ζ P := fun P => by
    rw [hζ]; exact w235793 O hO ρ w770969 z hz P _ _ rfl
  have w946691 : ∀ P ∈ S.I, ζ P = 0 := fun P hP => by
    rw [← w330904, hρ]; exact hz' P hP
  have w046161 : ∀ i, ρ ⟨y i, w598112 i⟩ = ζ ((bind₁ S.F)^[l] (X i)) := fun i => by
    rw [← w330904, w767815, S.w200919, Valuation.map_sub_swap]; exact h i
  set A : Subalgebra k Ω := (aeval y : S.R →ₐ[k] Ω).range with hA
  set A' : Subalgebra k Ω := (aeval w : S.R →ₐ[k] Ω).range with hA'
  have w207513 : ∀ a, a ∈ A ↔ ∃ P, aeval y P = a := fun a => AlgHom.mem_range _
  have w851705 : ∀ a, a ∈ A' ↔ ∃ P, aeval w P = a := fun a => AlgHom.mem_range _
  have w188998 : ∀ a ∈ A, a ∈ A' := by
    intro a ha
    obtain ⟨P, rfl⟩ := (w207513 a).1 ha
    exact (w851705 _).2 ⟨bind₁ (fun i => (bind₁ S.F)^[l] (X i)) P, by simp only [aeval_bind₁, w089497]⟩
  have w287946 : ∀ a ∈ A, a ∈ O := fun a ha => by
    obtain ⟨P, rfl⟩ := (w207513 a).1 ha
    exact w749630 O hO y w598112 P
  have w854758 : ∀ x : Ω, (∀ V : ValuationSubring Ω, (∀ a ∈ A, a ∈ V) → x ∈ V) → IsIntegral A' x :=
    fun x hx => (D.w466619 A' x).2 fun V hV => hx V fun a ha => hV a (w188998 a ha)
  have w056385 : ∀ i, IsIntegral A (w i) := fun i =>
    (D.w466619 A (w i)).2 fun V hV => S.w361734 l hw V
      (fun c => hV _ (A.algebraMap_mem c))
      (fun j => by rw [hwy]; exact hV _ ((w207513 _).2 ⟨X j, aeval_X _ _⟩)) i
  have := S.normal
  let R : Subring Ω := A.toSubring
  have : IsIntegrallyClosed R := by
    have e : S.R ⧸ S.I ≃+* A := (Ideal.quotEquivOfEq hy.symm).trans
      (Ideal.quotientKerEquivRange (aeval y : S.R →ₐ[k] Ω)).toRingEquiv
    exact IsIntegrallyClosed.of_equiv (S := R) e
  have hRA : ∀ x, IsIntegral R x → ∀ V : ValuationSubring Ω, (∀ a ∈ A, a ∈ V) → x ∈ V :=
    fun x hx => (D.w466619 A x).1 ((w431182 A x).1 hx)
  let B := integralClosure A' Ω
  have w441061 : ∀ a ∈ RingHom.ker (aeval w : S.R →ₐ[k] Ω), ζ.toRingHom a = 0 := fun a ha => by
    have h4 : a ∈ w001567 k w := ha
    rw [w316762] at h4
    exact w946691 a h4
  let f : A' →+* K := (Ideal.Quotient.lift (RingHom.ker (aeval w : S.R →ₐ[k] Ω)) ζ.toRingHom
    w441061).comp (Ideal.quotientKerEquivRange (aeval w : S.R →ₐ[k] Ω)).symm.toRingEquiv.toRingHom
  have w202805 : ∀ (a : Ω) (ha : a ∈ A') (P : S.R), aeval w P = a → f ⟨a, ha⟩ = ζ P := by
    rintro a ha P rfl
    have e : (⟨aeval w P, ha⟩ : A') =
        Ideal.quotientKerEquivRange (aeval w : S.R →ₐ[k] Ω) (Ideal.Quotient.mk _ P) :=
      Subtype.ext rfl
    show (Ideal.Quotient.lift _ ζ.toRingHom w441061)
      ((Ideal.quotientKerEquivRange (aeval w : S.R →ₐ[k] Ω)).symm ⟨aeval w P, ha⟩) = ζ P
    rw [e, AlgEquiv.symm_apply_apply]
    exact Ideal.Quotient.lift_mk _ _ _
  have w657703 : RingHom.ker (algebraMap A' B) ≤ RingHom.ker f := by
    intro a ha
    have h0 : (a : Ω) = 0 := congrArg Subtype.val (RingHom.mem_ker.1 ha)
    rw [RingHom.mem_ker, show a = 0 from Subtype.ext h0, map_zero]
  obtain ⟨g, hg⟩ := w264793 (A := A') (B := B) f w657703
  have w247319 : ∀ (a : Ω) (ha : a ∈ A') (hb : a ∈ B), g ⟨a, hb⟩ = f ⟨a, ha⟩ :=
    fun a ha _ => RingHom.congr_fun hg ⟨a, ha⟩
  let ξ : integralClosure R Ω →+* K :=
    ρ.comp ((integralClosure R Ω).val.toRingHom.codRestrict O fun b => hRA b b.2 O w287946)
  let w005195 : integralClosure R Ω →+* K :=
    g.comp ((integralClosure R Ω).val.toRingHom.codRestrict B fun b => w854758 b (hRA b b.2))
  have w763468 : ∀ a : R, ξ (algebraMap _ _ a) = w005195 (algebraMap _ _ a) := by
    intro a
    obtain ⟨P, hP⟩ := (w207513 _).1 a.2
    have hb : (a : Ω) ∈ B := w854758 _ fun V hV => hV _ a.2
    have h1 : ξ (algebraMap R (integralClosure R Ω) a) = ρ ⟨(a : Ω), w287946 _ a.2⟩ := rfl
    have h2 : w005195 (algebraMap R (integralClosure R Ω) a) = g ⟨(a : Ω), hb⟩ := rfl
    rw [h1, h2, w247319 _ (w188998 _ a.2), w202805 _ _ (bind₁ (fun i => (bind₁ S.F)^[l] (X i)) P)
      (by simp only [aeval_bind₁, w089497]; exact hP), w235793 O hO ρ w770969 y w598112 P _ _ hP]
    simp only [w046161]
    rw [hζ, aeval_bind₁]
  obtain ⟨τ, hτ⟩ := D.w286413 R ξ w005195 w763468
  have w135782 : ∀ r ∈ A, τ r = r := fun r hr => τ.commutes ⟨r, hr⟩
  have w180596 : ∀ P : S.R, aeval (fun i => τ (w i)) P = τ (aeval w P) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C c => simp only [aeval_C]; exact (w135782 _ (A.algebraMap_mem c)).symm
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, hp, aeval_X]
  have w447218 : ∀ i, IsIntegral R (w i) := fun i => (w431182 A _).2 (w056385 i)
  refine ⟨fun i => τ (w i), ?_, ?_, ?_⟩
  · intro P hP
    exact RingHom.mem_ker.2 (by rw [w180596, RingHom.mem_ker.1 (hw hP), map_zero])
  · funext i
    rw [← S.w200919 l (fun i => τ (w i)) i, w180596, S.w200919, hwy]
    exact w135782 _ ((w207513 _).2 ⟨X i, aeval_X _ _⟩)
  · intro i
    have hb : IsIntegral R (τ (w i)) := (w447218 i).map τ
    have h5 := hτ ⟨w i, w447218 i⟩ ⟨τ (w i), hb⟩ rfl
    have e1 : w005195 ⟨w i, w447218 i⟩ = ρ ⟨z i, hz i⟩ := by
      show g ⟨w i, _⟩ = _
      refine (w247319 _ ((w851705 _).2 ⟨X i, aeval_X _ _⟩) _).trans ?_
      rw [w202805 _ _ (X i) (aeval_X _ _), hζ, aeval_X]
    have e2 : ξ ⟨τ (w i), hb⟩ = ρ ⟨τ (w i), hRA _ hb O w287946⟩ := rfl
    rw [e1, e2] at h5
    exact (w767815 _ _ _ _).1 h5.symm

theorem w353217 {F L : Type} [Field F] [Field L] [Algebra F L] {s B : Set L}
    (h : ∀ x ∈ s, IsAlgebraic (Algebra.adjoin F B) x) :
    ∀ z ∈ IntermediateField.adjoin F s, IsAlgebraic (Algebra.adjoin F B) z := by
  intro z hz
  simp only [← IntermediateField.isAlgebraic_adjoin_iff] at h ⊢
  have hle : IntermediateField.adjoin F s ≤
      (algebraicClosure (IntermediateField.adjoin F B) L).restrictScalars F := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    exact mem_algebraicClosure_iff.2 (h x hx)
  exact mem_algebraicClosure_iff.1 (hle hz)

theorem w406463 {F L : Type} [Field F] [Field L] [Algebra F L] (E : IntermediateField F L)
    {B : Set L} (hB : B ⊆ E) (h : ∀ z ∈ E, IsAlgebraic (Algebra.adjoin F B) z) :
    Algebra.trdeg F E ≤ Cardinal.mk B := by
  set B' : Set E := Subtype.val ⁻¹' B with hB'
  set A' := Algebra.adjoin F B' with hA'
  have w428092 : A'.map E.val = Algebra.adjoin F B := by
    rw [hA', AlgHom.map_adjoin]
    congr 1
    exact Set.image_preimage_eq_of_subset (by simpa using hB)
  let e := A'.equivMapOfInjective E.val E.val.toRingHom.injective
  let _ : Algebra (A'.map E.val) A' := e.symm.toRingHom.toAlgebra
  have : IsScalarTower (A'.map E.val) A' L := .of_algebraMap_eq fun r => by
    show (r : L) = E.val ((e.symm r : A') : E)
    conv_lhs => rw [← e.apply_symm_apply r]
    rfl
  have : Algebra.IsAlgebraic A' E := ⟨fun z => by
    rw [← isAlgebraic_algebraMap_iff (A := L) (algebraMap E L).injective]
    have hz := h z z.2
    rw [← w428092] at hz
    exact hz.extendScalars e.symm.injective⟩
  calc Algebra.trdeg F E ≤ Cardinal.mk B' := Algebra.IsAlgebraic.trdeg_le_cardinalMk F B'
    _ ≤ Cardinal.mk B := Cardinal.mk_preimage_of_injective _ _ Subtype.val_injective

theorem w781347 {F L : Type} [Field F] [Field L] [Algebra F L] (E : IntermediateField F L)
    {B : Set L} (hB : B ⊆ E) (hi : AlgebraicIndepOn F id B)
    (h : ∀ z ∈ E, IsAlgebraic (Algebra.adjoin F B) z) : Algebra.trdeg F E = Cardinal.mk B := by
  refine le_antisymm (w406463 E hB h) ?_
  let g : B → E := fun b => ⟨b.1, hB b.2⟩
  have hg : AlgebraicIndependent F g := AlgebraicIndependent.of_comp E.val hi
  exact hg.cardinalMk_le_trdeg

theorem w547815 {F L : Type} [Field F] [Field L] [Algebra F L] {s s' : Set L} (hss : s ⊆ s')
    (h : ∀ x ∈ s', IsAlgebraic (Algebra.adjoin F s) x) :
    Algebra.trdeg F (IntermediateField.adjoin F s) =
      Algebra.trdeg F (IntermediateField.adjoin F s') := by
  obtain ⟨B, hB⟩ := (AlgebraicIndependent.matroid F L).exists_isBasis s (by simp)
  rw [AlgebraicIndependent.matroid_isBasis_iff] at hB
  obtain ⟨hi, hBs, halg⟩ := hB
  rw [w781347 _ (hBs.trans (IntermediateField.subset_adjoin F s)) hi (w353217 halg),
    w781347 _ ((hBs.trans hss).trans (IntermediateField.subset_adjoin F s')) hi
      (w353217 fun x hx => (h x hx).adjoin_of_forall_isAlgebraic fun z hz => halg z hz.1)]

theorem w015284 {F L : Type} [Field F] [Field L] [Algebra F L] (E : IntermediateField F L)
    {m : ℕ} (hm : Algebra.trdeg F E = m) (v : Fin m → L) (w573381 : ∀ a, v a ∈ E)
    (h : ∀ z ∈ E, IsAlgebraic (Algebra.adjoin F (Set.range v)) z) : AlgebraicIndependent F v := by
  obtain ⟨B, hB⟩ := (AlgebraicIndependent.matroid F L).exists_isBasis (Set.range v) (by simp)
  rw [AlgebraicIndependent.matroid_isBasis_iff] at hB
  obtain ⟨hi, hBs, halg⟩ := hB
  have hE : ∀ z ∈ E, IsAlgebraic (Algebra.adjoin F B) z := fun z hz =>
    (h z hz).adjoin_of_forall_isAlgebraic fun x hx => halg x hx.1
  have h1 := w406463 E (hBs.trans (Set.range_subset_iff.2 w573381)) hE
  rw [hm] at h1
  have hfin : (Set.range v).Finite := Set.finite_range v
  have w351976 : B.Finite := hfin.subset hBs
  have w536415 : (B.ncard : Cardinal) = Cardinal.mk B := by
    have := w351976.to_subtype
    rw [← Nat.card_coe_set_eq, Nat.cast_card]
  have w172686 : m ≤ B.ncard := by exact_mod_cast h1.trans w536415.symm.le
  have hrv : (Set.range v).ncard ≤ m := by
    rw [← Set.image_univ]
    exact (Set.ncard_image_le Set.finite_univ).trans (by simp)
  have w500740 : B = Set.range v :=
    Set.eq_of_subset_of_ncard_le hBs (hrv.trans w172686) hfin
  have hinj : Function.Injective v := by
    have hb := (Set.rangeFactorization_surjective (f := v)).bijective_of_nat_card_le
      (by rw [Nat.card_coe_set_eq, ← w500740, Nat.card_eq_fintype_card, Fintype.card_fin]; exact w172686)
    intro a b hab
    exact hb.1 (Subtype.ext hab)
  rw [w500740] at hi
  exact (algebraicIndependent_subtype_range hinj).1 hi

theorem w836776 {L ι : Type} [Field L] [Fintype ι] (O : ValuationSubring L) (w : ι → L)
    {e : ℕ} (he : 0 < e) : max 1 (w874281 O fun a => w a ^ e) = max 1 (w874281 O w) ^ e := by
  have w573381 : w874281 O (fun a => w a ^ e) = w874281 O w ^ e := by
    apply le_antisymm
    · exact Finset.sup_le fun a _ => by
        rw [map_pow]
        exact pow_le_pow_left'
          (Finset.le_sup (f := fun i => O.valuation (w i)) (Finset.mem_univ a)) e
    · show (Finset.univ.sup fun i => O.valuation (w i)) ^ e ≤
        Finset.univ.sup fun i => O.valuation (w i ^ e)
      rcases isEmpty_or_nonempty ι with hι | hι
      · have h0 : (⊥ : O.ValueGroup) = 0 := le_antisymm bot_le zero_le
        simp [Finset.univ_eq_empty, h0, zero_pow he.ne']
      · obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
          (fun i => O.valuation (w i))
        rw [ha, ← map_pow]
        exact Finset.le_sup (f := fun i => O.valuation (w i ^ e)) (Finset.mem_univ a)
  rw [w573381]
  rcases le_total (w874281 O w) 1 with h | h
  · rw [max_eq_left h, max_eq_left (pow_le_one' h e), one_pow]
  · rw [max_eq_right h, max_eq_right (one_le_pow_of_one_le' h e)]

theorem w620601 (Ψ : IntermediateField k Ω) {y : S.ι → Ω} (h : S.w662836 y) {m : ℕ} (hm : v159054 Ψ (Set.range y) = m)
    (u : Fin m → Ω) (hu : ∀ a, u a ∈ S.w397363 y) (e : ℕ) (he : 0 < e) (w573381 : ∀ O : ValuationSubring Ω, Over Ψ O →
      max 1 (w874281 O u) = max 1 (w874281 O fun i => y (.inl i)) ^ e) :
    0 < S.v201174 Ψ y ∧ (Ψ ⊔ adjoin k (Set.range u)).relfinrank (Ψ ⊔ S.w397363 y) = e ^ m * S.v201174 Ψ y := by
  classical
  set t : Fin S.n → Ω := fun i => y (.inl i) with ht
  set E : IntermediateField Ψ Ω := IntermediateField.adjoin Ψ (Set.range y) with w730890
  have w681542 : Algebra.trdeg Ψ E = m := hm
  have w034648 : ∀ O : ValuationSubring Ω, Over Ψ O → Over k O := fun O hO c => by
    rw [IsScalarTower.algebraMap_apply k Ψ Ω]; exact hO _
  have hint : ∀ j, IsIntegral (Algebra.adjoin k (Set.range t)) (y (.inr j)) := by
    intro j
    obtain ⟨χ, hχ, hmem⟩ := S.integral j
    have h0 : aeval y (χ.eval₂ (rename Sum.inl : _ →ₐ[k] _).toRingHom (X (Sum.inr j))) = 0 :=
      (RingHom.mem_ker).1 (h hmem)
    let φ := (aeval (fun i => (⟨t i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ :
      Algebra.adjoin k (Set.range t))) : MvPolynomial (Fin S.n) k →ₐ[k] _).toRingHom
    have hφ : (algebraMap (Algebra.adjoin k (Set.range t)) Ω).comp φ =
        (aeval (R := k) y).toRingHom.comp (rename Sum.inl : _ →ₐ[k] _).toRingHom := by
      apply MvPolynomial.ringHom_ext <;> intro <;> simp [φ, t]
    refine ⟨χ.map φ, hχ.map _, ?_⟩
    have hy : y (.inr j) = (aeval (R := k) y).toRingHom (X (Sum.inr j)) := by simp
    rw [Polynomial.eval₂_map, hφ, hy, ← Polynomial.hom_eval₂]
    exact h0
  have w869306 : ∀ O : ValuationSubring Ω, Over k O → (∀ i, t i ∈ O) → ∀ i, y i ∈ O := by
    intro O hO ht' i
    cases i with
    | inl i => exact ht' i
    | inr j =>
      refine (D.w466619 (Algebra.adjoin k (Set.range t)) (y (.inr j))).1 (hint j) O
        fun a ha => ?_
      let A : Subalgebra k Ω := { O.toSubring with algebraMap_mem' := hO }
      exact (Algebra.adjoin_le (S := A) (by rintro _ ⟨i, rfl⟩; exact ht' i)) ha
  have w110784 : ∀ {ι' : Type} [Fintype ι'] (w : ι' → Ω),
      (∀ O : ValuationSubring Ω, Over Ψ O → w874281 O t ≤ max 1 (w874281 O w)) →
      ∀ i, IsIntegral (Algebra.adjoin Ψ (Set.range w)) (y i) := by
    intro ι' _ w hw i
    rw [D.w466619]
    intro O hO
    have w800066 : Over Ψ O := fun c => hO _ (Subalgebra.algebraMap_mem _ c)
    have hw1 : w874281 O w ≤ 1 := Finset.sup_le fun a _ =>
      (O.valuation_le_one_iff _).2 (hO _ (Algebra.subset_adjoin ⟨a, rfl⟩))
    have w038255 : ∀ i, t i ∈ O := fun i => (O.valuation_le_one_iff _).1 <|
      (Finset.le_sup (f := fun i => O.valuation (t i)) (Finset.mem_univ i)).trans
        ((hw O w800066).trans (max_le le_rfl hw1))
    exact w869306 O (w034648 O w800066) w038255 i
  have w155722 : ∀ {ι' : Type} [Fintype ι'] (w : ι' → Ω),
      (∀ O : ValuationSubring Ω, Over Ψ O → w874281 O t ≤ max 1 (w874281 O w)) →
      ∀ z ∈ E, IsAlgebraic (Algebra.adjoin Ψ (Set.range w)) z := fun w hw =>
    w353217 (by rintro _ ⟨i, rfl⟩; exact (w110784 w hw i).isAlgebraic)
  have hindep : ∀ w : Fin m → Ω, (∀ a, w a ∈ E) →
      (∀ O : ValuationSubring Ω, Over Ψ O → w874281 O t ≤ max 1 (w874281 O w)) →
      AlgebraicIndependent Ψ w := fun w w105981 hw => w015284 E w681542 w w105981 (w155722 w hw)
  have hpos : ∀ w : Fin m → Ω, (∀ a, w a ∈ E) →
      (∀ O : ValuationSubring Ω, Over Ψ O → w874281 O t ≤ max 1 (w874281 O w)) →
      0 < (IntermediateField.adjoin Ψ (Set.range w)).relfinrank E := by
    intro w w105981 hw
    have hle : IntermediateField.adjoin Ψ (Set.range w) ≤ E :=
      IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 w105981)
    rw [IntermediateField.relfinrank_eq_finrank_of_le hle, IntermediateField.extendScalars_adjoin]
    have : FiniteDimensional (IntermediateField.adjoin Ψ (Set.range w))
        (IntermediateField.adjoin (IntermediateField.adjoin Ψ (Set.range w)) (Set.range y)) :=
      IntermediateField.finiteDimensional_adjoin fun x hx => by
        obtain ⟨i, rfl⟩ := hx
        exact (IntermediateField.isAlgebraic_adjoin_iff.2 (w110784 w hw i).isAlgebraic).isIntegral
    exact Module.finrank_pos
  have hmt : v159054 Ψ (Set.range t) = m := by
    show Algebra.trdeg Ψ (IntermediateField.adjoin Ψ (Set.range t)) = m
    rw [w547815 (s' := Set.range y) (by rintro _ ⟨i, rfl⟩; exact ⟨.inl i, rfl⟩)
      (by rintro _ ⟨i, rfl⟩; exact (w110784 t (fun O _ => le_max_right _ _) i).isAlgebraic)]
    exact hm
  obtain ⟨u₀, w466154, w985779⟩ := D.w721912 Ψ t hmt
  have w735597 : ∀ x ∈ Submodule.span k (Set.range t), x ∈ E := fun x hx =>
    (Submodule.span_le (p := (E.restrictScalars k).toSubalgebra.toSubmodule)).2
      (by rintro _ ⟨i, rfl⟩; exact IntermediateField.subset_adjoin Ψ _ ⟨.inl i, rfl⟩) hx
  have w357828 : ∀ O : ValuationSubring Ω, Over k O → ∀ x ∈ Submodule.span k (Set.range t),
      O.valuation x ≤ w874281 O t := by
    intro O hO x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact Finset.le_sup (f := fun i => O.valuation (t i)) (Finset.mem_univ i)
    | zero => simp
    | add x z _ _ hx hz => exact (Valuation.map_add _ _ _).trans (max_le hx hz)
    | smul a x _ hx =>
      rw [Algebra.smul_def, Valuation.map_mul]
      exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (hO a))).trans hx
  have w380838 : ∀ x ∈ S.w397363 y, x ∈ E := fun x hx =>
    (IntermediateField.adjoin_le_iff.2
      (fun z hz => (IntermediateField.subset_adjoin Ψ _ hz : z ∈ E)) :
      S.w397363 y ≤ E.restrictScalars k) hx
  have w512740 : ∀ a, u₀ a ∈ E := fun a => w735597 _ (w466154 a)
  have w945344 : ∀ O : ValuationSubring Ω, Over Ψ O → max 1 (w874281 O u₀) = max 1 (w874281 O t) :=
    fun O hO => le_antisymm
      (max_le_max le_rfl (Finset.sup_le fun a _ => w357828 O (w034648 O hO) _ (w466154 a)))
      (max_le (le_max_left _ _) (w985779 O hO))
  have w952903 : ∀ O : ValuationSubring Ω, Over Ψ O →
      max 1 (w874281 O u) = max 1 (w874281 O fun a => u₀ a ^ e) := fun O hO => by
    rw [w573381 O hO, w836776 O u₀ he, w945344 O hO]
  have w702652 : ∀ O : ValuationSubring Ω, Over Ψ O →
      w874281 O t ≤ max 1 (w874281 O fun a => u₀ a ^ e) := fun O hO => by
    rw [w836776 O u₀ he, w945344 O hO]
    exact (le_max_right _ _).trans (le_self_pow (le_max_left _ _) he.ne')
  have w561833 := hindep u₀ w512740 w985779
  have w783342 : ∀ a, u₀ a ^ e ∈ E := fun a => pow_mem (w512740 a) e
  have w665386 := hindep _ w783342 w702652
  have w281942 : ∀ a, u a ∈ E := fun a => w380838 _ (hu a)
  have w192668 : ∀ O : ValuationSubring Ω, Over Ψ O → w874281 O t ≤ max 1 (w874281 O u) :=
    fun O hO => by rw [w952903 O hO]; exact w702652 O hO
  have hui := hindep u w281942 w192668
  have h1 := D.w242273 u (fun a => u₀ a ^ e) hui E w281942 w783342 (hpos u w281942 w192668)
    (fun O hO => (le_max_right _ _).trans (w952903 O hO).ge)
  have h2 := D.w242273 (fun a => u₀ a ^ e) u w665386 E w783342 w281942 (hpos _ w783342 w702652)
    (fun O hO => (le_max_right _ _).trans (w952903 O hO).le)
  have w462571 := D.w724197 u₀ w561833 he
  have w399561 : IntermediateField.adjoin Ψ (Set.range fun a => u₀ a ^ e) ≤
      IntermediateField.adjoin Ψ (Set.range u₀) :=
    IntermediateField.adjoin_le_iff.2 (by
      rintro _ ⟨a, rfl⟩; exact pow_mem (IntermediateField.subset_adjoin Ψ (Set.range u₀) ⟨a, rfl⟩ :
        u₀ a ∈ IntermediateField.adjoin Ψ (Set.range u₀)) e)
  have w400025 : IntermediateField.adjoin Ψ (Set.range u₀) ≤ E :=
    IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 w512740)
  have w125541 := IntermediateField.relfinrank_mul_relfinrank w399561 w400025
  have hconv : ∀ w : Fin m → Ω, (Ψ ⊔ adjoin k (Set.range w)).relfinrank (Ψ ⊔ S.w397363 y) =
      (IntermediateField.adjoin Ψ (Set.range w)).relfinrank E := by
    intro w
    rw [w593071.w397363, ← IntermediateField.restrictScalars_adjoin_eq_sup,
      ← IntermediateField.restrictScalars_adjoin_eq_sup]
    rfl
  have w375690 : S.v201174 Ψ y = (IntermediateField.adjoin Ψ (Set.range u₀)).relfinrank E := by
    unfold w593071.v201174
    apply IsGreatest.csSup_eq
    refine ⟨⟨m, u₀, hm, w466154, (hconv u₀).symm⟩, ?_⟩
    rintro N ⟨m', u', hm', hu', rfl⟩
    obtain rfl : m' = m := by exact_mod_cast hm'.symm.trans hm
    rw [hconv]
    exact D.w242273 u₀ u' w561833 E w512740 (fun a => w735597 _ (hu' a)) (hpos u₀ w512740 w985779)
      (fun O hO => (Finset.sup_le fun a _ => w357828 O (w034648 O hO) _ (hu' a)).trans (w985779 O hO))
  refine ⟨?_, ?_⟩
  · rw [w375690]; exact hpos u₀ w512740 w985779
  · rw [hconv, w375690, le_antisymm h2 h1, ← w125541, w462571]
theorem w791066 (Ψ : IntermediateField k Ω) (y : S.ι → Ω) : ∃ m : ℕ, v159054 Ψ (Set.range y) = m := by
  classical
  have : Algebra.EssFiniteType Ψ (adjoin Ψ (Set.range y)) :=
    IntermediateField.essFiniteType_iff.mpr ⟨(Set.range y).toFinset, by simp⟩
  exact Cardinal.lt_aleph0.mp (trdeg_lt_aleph0 _ _)

theorem w231291 (Ψ : IntermediateField k Ω) {y : S.ι → Ω} (h : S.w662836 y) (i : S.ι) :
    IsIntegral (adjoin Ψ (Set.range fun j => y (.inl j))) (y i) := by
  set E₀ := adjoin Ψ (Set.range fun j => y (.inl j))
  have hmem : ∀ j, y (.inl j) ∈ E₀ := fun j => subset_adjoin _ _ ⟨j, rfl⟩
  rcases i with i | j
  · exact isIntegral_algebraMap (R := E₀) (A := Ω) (x := ⟨_, hmem i⟩)
  · obtain ⟨χ, hχ, hI⟩ := S.integral j
    have h1 := RingHom.mem_ker.mp (h hI)
    let φ : MvPolynomial (Fin S.n) k →+* E₀ :=
      eval₂Hom ((algebraMap Ψ E₀).comp (algebraMap k Ψ)) fun j => ⟨_, hmem j⟩
    refine ⟨χ.map φ, hχ.map φ, ?_⟩
    have hφ : (algebraMap E₀ Ω).comp φ =
        (aeval y).toRingHom.comp (rename Sum.inl : _ →ₐ[k] S.R).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun c => ?_) (fun j => ?_)
      · simp only [φ, RingHom.comp_apply, coe_eval₂Hom, eval₂_C, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, rename_C, aeval_C]
        rw [← IsScalarTower.algebraMap_apply Ψ E₀ Ω, ← IsScalarTower.algebraMap_apply k Ψ Ω]
      · simp [φ]
    have hy : y (.inr j) = (aeval y : S.R →ₐ[k] Ω).toRingHom (X (.inr j)) := by simp
    rw [Polynomial.eval₂_map, hφ, hy, ← Polynomial.hom_eval₂]
    exact h1

theorem w828001 (Ψ : IntermediateField k Ω) {y : S.ι → Ω} (h : S.w662836 y) :
    v159054 Ψ (Set.range y) = v159054 Ψ (Set.range fun i => y (.inl i)) := by
  set E₀ := adjoin Ψ (Set.range fun j => y (.inl j))
  set E' : IntermediateField E₀ Ω := adjoin E₀ (Set.range y)
  have hE : E'.restrictScalars Ψ = adjoin Ψ (Set.range y) := by
    rw [adjoin_adjoin_left]
    congr 1
    exact Set.union_eq_right.mpr (Set.range_comp_subset_range Sum.inl y)
  have : Algebra.IsAlgebraic E₀ E' := by
    refine isAlgebraic_adjoin fun x hx => ?_
    obtain ⟨i, rfl⟩ := hx
    exact S.w231291 Ψ h i
  have : FaithfulSMul Ψ E₀ :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap Ψ E₀).injective
  have : FaithfulSMul E₀ E' :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap E₀ E').injective
  have h0 := trdeg_add_eq Ψ E₀ (A := E')
  rw [trdeg_eq_zero (R := E₀) (A := E'), add_zero] at h0
  unfold v159054
  rw [← hE]
  exact h0.symm

theorem w175850 (Ψ : IntermediateField k Ω) (y : S.ι → Ω) (O : ValuationSubring Ω)
    (hO : Over Ψ O) {x : Ω} (hx : x ∈ Submodule.span k (Set.range fun i => y (.inl i))) :
    O.valuation x ≤ max 1 (w874281 O fun i => y (.inl i)) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact le_max_of_le_right
      (Finset.le_sup (f := fun i => O.valuation (y (.inl i))) (Finset.mem_univ i))
  | zero => simp
  | add x z _ _ hx hz => exact (Valuation.map_add _ _ _).trans (max_le hx hz)
  | smul c x _ hx =>
    rw [Algebra.smul_def, map_mul]
    have hc : O.valuation (algebraMap k Ω c) ≤ 1 := by
      rw [O.valuation_le_one_iff, IsScalarTower.algebraMap_apply k Ψ Ω]
      exact hO _
    exact (mul_le_of_le_one_left' hc).trans hx

theorem w121720 (Ψ : IntermediateField k Ω) {y : S.ι → Ω} (h : S.w662836 y) : 0 < S.v201174 Ψ y := by
  obtain ⟨m, hm⟩ := S.w791066 Ψ y
  obtain ⟨u, hu, w573381⟩ := w955610.D.w721912 Ψ (fun i : Fin S.n => y (.inl i))
    ((S.w828001 Ψ h).symm.trans hm)
  refine (S.w620601 Ψ h hm u (fun a => ?_) 1 one_pos (fun O hO => ?_)).1
  · refine Submodule.span_le (p := (S.w397363 y).toSubalgebra.toSubmodule).mpr ?_ (hu a)
    rintro _ ⟨i, rfl⟩
    exact subset_adjoin _ _ ⟨_, rfl⟩
  · rw [pow_one]
    apply le_antisymm
    · exact max_le le_sup_left (Finset.sup_le fun a _ => S.w175850 Ψ y O hO (hu a))
    · exact max_le le_sup_left (w573381 O hO)
theorem w349636 {R R' A A' : Type} [Field R] [Field R'] [CommRing A] [CommRing A']
    [Algebra R A] [Algebra R' A'] (f : R →+* R') (g : A →+* A') (hf : Function.Surjective f)
    (hg : Function.Injective g) (h : ∀ r, algebraMap R' A' (f r) = g (algebraMap R A r)) :
    Algebra.trdeg R A ≤ Algebra.trdeg R' A' := by
  rw [Algebra.trdeg]
  exact ciSup_le' fun i ↦
    (i.2.ringHom_of_comp_eq f g hf hg (RingHom.ext fun r ↦ h r)).cardinalMk_le_trdeg
theorem w757351 {R R' A A' : Type} [Field R] [Field R'] [CommRing A] [CommRing A']
    [Algebra R A] [Algebra R' A'] (f : R →+* R') (g : A →+* A') (hf : Function.Injective f)
    (hg : Function.Surjective g) (h : ∀ r, algebraMap R' A' (f r) = g (algebraMap R A r)) :
    Algebra.trdeg R' A' ≤ Algebra.trdeg R A := by
  rw [Algebra.trdeg]
  refine ciSup_le' fun i ↦ ?_
  have hx : AlgebraicIndependent R (fun a : i.1 ↦ Function.invFun g (a : A')) := by
    refine AlgebraicIndependent.of_ringHom_of_comp_eq f g ?_ hf (RingHom.ext fun r ↦ h r)
    convert i.2 using 1
    funext a
    exact Function.invFun_eq (hg a)
  exact hx.cardinalMk_le_trdeg
theorem w260555 {Ω' : Type} [Field Ω'] [Algebra k Ω'] (φ : Ω →ₐ[k] Ω')
    (Ψ : IntermediateField k Ω) (s : Set Ω) :
    ((adjoin Ψ s).restrictScalars k).map φ = (adjoin (Ψ.map φ) (φ '' s)).restrictScalars k := by
  rw [restrictScalars_adjoin, restrictScalars_adjoin, adjoin_map, Set.image_union, coe_map]
theorem w644396 {Ω' : Type} [Field Ω'] [Algebra k Ω'] (φ : Ω →ₐ[k] Ω')
    (Ψ : IntermediateField k Ω) (s : Set Ω) : v159054 (Ψ.map φ) (φ '' s) = v159054 Ψ s := by
  have hinj : Function.Injective φ := (φ : Ω →+* Ω').injective
  have hmem : ∀ x : Ω, x ∈ adjoin Ψ s → φ x ∈ adjoin (Ψ.map φ) (φ '' s) := fun x hx ↦ by
    have : φ x ∈ ((adjoin Ψ s).restrictScalars k).map φ :=
      (IntermediateField.mem_map _).mpr ⟨x, hx, rfl⟩
    rwa [w260555] at this
  let f : Ψ →+* Ψ.map φ :=
    { toFun := fun r ↦ ⟨φ r, (IntermediateField.mem_map _).mpr ⟨r, r.2, rfl⟩⟩
      map_one' := by ext; simp
      map_mul' := fun a b ↦ by ext; simp
      map_zero' := by ext; simp
      map_add' := fun a b ↦ by ext; simp }
  let g : adjoin Ψ s →+* adjoin (Ψ.map φ) (φ '' s) :=
    { toFun := fun x ↦ ⟨φ x, hmem x x.2⟩
      map_one' := by ext; simp
      map_mul' := fun a b ↦ by ext; simp
      map_zero' := by ext; simp
      map_add' := fun a b ↦ by ext; simp }
  have hf : Function.Injective f := fun a b hab ↦ Subtype.ext (hinj (congrArg Subtype.val hab))
  have hf' : Function.Surjective f := fun b ↦ by
    obtain ⟨x, hx, hxb⟩ := (IntermediateField.mem_map _).mp b.2
    exact ⟨⟨x, hx⟩, Subtype.ext hxb⟩
  have hg : Function.Injective g := fun a b hab ↦ Subtype.ext (hinj (congrArg Subtype.val hab))
  have hg' : Function.Surjective g := fun b ↦ by
    have hb : (b : Ω') ∈ ((adjoin Ψ s).restrictScalars k).map φ := by
      rw [w260555]; exact b.2
    obtain ⟨x, hx, hxb⟩ := (IntermediateField.mem_map _).mp hb
    exact ⟨⟨x, hx⟩, Subtype.ext hxb⟩
  have h : ∀ r, algebraMap (Ψ.map φ) (adjoin (Ψ.map φ) (φ '' s)) (f r) =
      g (algebraMap Ψ (adjoin Ψ s) r) := fun r ↦ Subtype.ext rfl
  exact le_antisymm (w757351 f g hf hg' h) (w349636 f g hf' hg h)
theorem w860917 {Ω' : Type} [Field Ω'] [Algebra k Ω'] (φ : Ω →ₐ[k] Ω') (Ψ : IntermediateField k Ω) (y : S.ι → Ω) :
    S.v201174 (Ψ.map φ) (φ ∘ y) = S.v201174 Ψ y := by
  have w861729 : S.w397363 (φ ∘ y) = (S.w397363 y).map φ := by
    unfold w593071.w397363; rw [adjoin_map, Set.range_comp]
  have hsup : ∀ {m : ℕ} (v : Fin m → Ω),
      Ψ.map φ ⊔ adjoin k (Set.range (φ ∘ v)) = (Ψ ⊔ adjoin k (Set.range v)).map φ := by
    intro m v; rw [IntermediateField.map_sup, adjoin_map, Set.range_comp]
  have w592256 : v159054 (Ψ.map φ) (Set.range (φ ∘ y)) = v159054 Ψ (Set.range y) := by
    rw [Set.range_comp]; exact w644396 φ Ψ _
  have w477261 : Submodule.span k (Set.range fun i ↦ (φ ∘ y) (.inl i)) =
      (Submodule.span k (Set.range fun i ↦ y (.inl i))).map φ.toLinearMap := by
    rw [← Submodule.span_image]
    congr 1
    ext x
    simp
  unfold w593071.v201174
  congr 1
  ext N
  constructor
  · rintro ⟨m, u, hm, hu, rfl⟩
    have hex : ∀ a, ∃ v, v ∈ Submodule.span k (Set.range fun i ↦ y (.inl i)) ∧
        φ.toLinearMap v = u a := fun a ↦ by
      have := hu a
      rw [w477261] at this
      exact Submodule.mem_map.mp this
    choose v w573381 hvu using hex
    obtain rfl : u = φ ∘ v := funext fun a ↦ by simpa using (hvu a).symm
    refine ⟨m, v, by rw [← w592256]; exact hm, w573381, ?_⟩
    rw [hsup, w861729, ← IntermediateField.map_sup, relfinrank_map_map]
  · rintro ⟨m, v, hm, w573381, rfl⟩
    refine ⟨m, φ ∘ v, w592256.trans hm, fun a ↦ ?_, ?_⟩
    · rw [w477261]; exact Submodule.mem_map_of_mem (w573381 a)
    · rw [hsup, w861729, ← IntermediateField.map_sup, relfinrank_map_map]
theorem w814284 {Ω' : Type} [Field Ω'] [Algebra k Ω'] {y : S.ι → Ω} {y' : S.ι → Ω'}
    (h : w001567 k y = w001567 k y') : ∃ φ : IntermediateField.adjoin k (Set.range y) →ₐ[k] Ω',
      ∀ i, φ ⟨y i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩ = y' i := by
  classical
  let f := (aeval y : S.R →ₐ[k] Ω).rangeRestrict
  have hf : Function.Surjective f := AlgHom.rangeRestrict_surjective _
  let e := Ideal.quotientKerAlgEquivOfSurjective hf
  have w441061 : RingHom.ker f = w001567 k y := AlgHom.ker_rangeRestrict _
  let g₀ : S.R ⧸ RingHom.ker f →ₐ[k] Ω' := Ideal.Quotient.liftₐ (RingHom.ker f) (aeval y') (by
    intro a ha
    rw [w441061, h] at ha
    exact RingHom.mem_ker.mp ha)
  have hg₀ : Function.Injective g₀ := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [Ideal.Quotient.eq_zero_iff_mem, w441061, h]
    simp only [g₀, Ideal.Quotient.liftₐ_apply] at hq
    exact RingHom.mem_ker.mpr hq
  have heq := Algebra.adjoin_range_eq_range_aeval k y
  let g : Algebra.adjoin k (Set.range y) →ₐ[k] Ω' :=
    (g₀.comp e.symm.toAlgHom).comp (Subalgebra.equivOfEq _ _ heq).toAlgHom
  have hg : Function.Injective g :=
    hg₀.comp (e.symm.injective.comp (Subalgebra.equivOfEq _ _ heq).injective)
  open IntermediateField.algebraAdjoinAdjoin in
  refine ⟨IsFractionRing.liftAlgHom (K := IntermediateField.adjoin k (Set.range y)) hg, fun i => ?_⟩
  have hmem : y i ∈ Algebra.adjoin k (Set.range y) := Algebra.subset_adjoin ⟨i, rfl⟩
  have hx : (⟨y i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩ :
      IntermediateField.adjoin k (Set.range y)) =
      algebraMap (Algebra.adjoin k (Set.range y)) (IntermediateField.adjoin k (Set.range y))
        ⟨y i, hmem⟩ := rfl
  rw [hx, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
  have he : e.symm (Subalgebra.equivOfEq _ _ heq ⟨y i, hmem⟩) = Ideal.Quotient.mk _ (X i) := by
    rw [AlgEquiv.symm_apply_eq]
    apply Subtype.ext
    simp [e, f]
  show g₀ (e.symm (Subalgebra.equivOfEq _ _ heq ⟨y i, hmem⟩)) = y' i
  rw [he]
  exact (Ideal.Quotient.lift_mk _ _ _).trans (aeval_X _ _)
theorem w470578 {Ω' : Type} [Field Ω'] [Algebra k Ω'] {y : S.ι → Ω} {y' : S.ι → Ω'} (h : w001567 k y = w001567 k y') :
    S.v201174 ⊥ y = S.v201174 ⊥ y' := by
  obtain ⟨φ, hφ⟩ := S.w814284 h
  let L := IntermediateField.adjoin k (Set.range y)
  let y₀ : S.ι → L := fun i => ⟨y i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩
  have h1 := S.w860917 L.val ⊥ y₀
  have h2 := S.w860917 φ ⊥ y₀
  rw [IntermediateField.map_bot] at h1 h2
  have e1 : (L.val ∘ y₀) = y := rfl
  have e2 : (φ ∘ y₀) = y' := funext hφ
  rw [e1] at h1
  rw [e2] at h2
  exact h1.trans h2.symm
theorem w954344 (O : ValuationSubring Ω) (hO : Over k O) {ι : Type} [Fintype ι] (t : ι → Ω)
    {x : Ω} (hx : x ∈ Submodule.span k (Set.range t)) : O.valuation x ≤ max 1 (w874281 O t) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact le_max_of_le_right (Finset.le_sup (f := fun i => O.valuation (t i)) (Finset.mem_univ i))
  | zero => rw [map_zero]; exact zero_le
  | add x y _ _ hx hy => exact (Valuation.map_add _ _ _).trans (max_le hx hy)
  | smul c x _ hx =>
    rw [Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_left' (O.valuation_le_one ⟨_, hO c⟩)).trans hx

theorem w517044 (Ψ : IntermediateField k Ω) {s : Set Ω} {x : Ω} (hx : x ∈ adjoin k s) :
    x ∈ adjoin Ψ s :=
  (adjoin_le_iff.mpr (subset_adjoin Ψ s) : adjoin k s ≤ (adjoin Ψ s).restrictScalars k) hx

theorem w210492 (Ψ : IntermediateField k Ω) {A : Subalgebra k Ω} {s : Set Ω}
    (hA : ∀ a ∈ A, a ∈ adjoin Ψ s) {x : Ω} (hx : IsIntegral A x) : IsIntegral (adjoin Ψ s) x := by
  obtain ⟨p, hp, hpx⟩ := hx
  let φ : A →+* adjoin Ψ s :=
    { toFun := fun a => ⟨a, hA a a.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  refine ⟨p.map φ, hp.map φ, ?_⟩
  have e : (algebraMap (adjoin Ψ s) Ω).comp φ = algebraMap A Ω := RingHom.ext fun _ => rfl
  rw [Polynomial.eval₂_map, e]
  exact hpx

theorem w389632 (Ψ : IntermediateField k Ω) {s t : Set Ω} (h₁ : s ⊆ adjoin Ψ t)
    (h₂ : ∀ x ∈ t, IsIntegral (adjoin Ψ s) x) : v159054 Ψ s = v159054 Ψ t := by
  show Algebra.trdeg Ψ (adjoin Ψ s) = Algebra.trdeg Ψ (adjoin Ψ t)
  have hle : adjoin Ψ s ≤ adjoin Ψ t := adjoin_le_iff.mpr h₁
  let _ : Algebra (adjoin Ψ s) (adjoin Ψ t) := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower Ψ (adjoin Ψ s) (adjoin Ψ t) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower (adjoin Ψ s) (adjoin Ψ t) Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hc : adjoin Ψ t ≤ (algebraicClosure (adjoin Ψ s) Ω).restrictScalars Ψ :=
    adjoin_le_iff.mpr fun x hx => mem_algebraicClosure_iff.mpr (h₂ x hx).isAlgebraic
  have : Algebra.IsAlgebraic (adjoin Ψ s) (adjoin Ψ t) := by
    constructor
    intro z
    rw [← isAlgebraic_algebraMap_iff (FaithfulSMul.algebraMap_injective (adjoin Ψ t) Ω)]
    exact mem_algebraicClosure_iff.mp (hc z.2)
  have : FaithfulSMul Ψ (adjoin Ψ s) :=
    (faithfulSMul_iff_algebraMap_injective (R := Ψ) (A := adjoin Ψ s)).mpr
      (algebraMap Ψ (adjoin Ψ s)).injective
  have : FaithfulSMul (adjoin Ψ s) (adjoin Ψ t) :=
    (faithfulSMul_iff_algebraMap_injective (R := adjoin Ψ s) (A := adjoin Ψ t)).mpr
      (algebraMap (adjoin Ψ s) (adjoin Ψ t)).injective
  have h0 : Algebra.trdeg (adjoin Ψ s) (adjoin Ψ t) = 0 := trdeg_eq_zero
  rw [← trdeg_add_eq Ψ (adjoin Ψ s) (A := adjoin Ψ t), h0, add_zero]

theorem w769237 {z : S.ι → Ω} (hz : S.w662836 z) (j : Fin S.M) :
    IsIntegral (Algebra.adjoin k (Set.range fun i => z (.inl i))) (z (.inr j)) := by
  obtain ⟨χ, hχ, hI⟩ := S.integral j
  let φ : MvPolynomial (Fin S.n) k →ₐ[k] Algebra.adjoin k (Set.range fun i => z (.inl i)) :=
    aeval fun i => ⟨z (.inl i), Algebra.subset_adjoin ⟨i, rfl⟩⟩
  refine ⟨χ.map φ.toRingHom, hχ.map _, ?_⟩
  have h0 : (aeval z : S.R →ₐ[k] Ω).toRingHom
      (χ.eval₂ (rename Sum.inl : _ →ₐ[k] S.R).toRingHom (X (Sum.inr j))) = 0 :=
    RingHom.mem_ker.mp (hz hI)
  rw [Polynomial.hom_eval₂] at h0
  rw [Polynomial.eval₂_map]
  convert h0 using 2
  · refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_) <;> simp [φ]
  · simp

theorem w323504 (Ψ : IntermediateField k Ω) {y : S.ι → Ω} (h : S.w662836 y) {m : ℕ} (hm : v159054 Ψ (Set.range y) = m) :
    (Ψ ⊔ S.w397363 (S.v987712 y)).relfinrank (Ψ ⊔ S.w397363 y) * S.v201174 Ψ (S.v987712 y) = S.d ^ m * S.v201174 Ψ y := by
  have hz : S.w662836 (S.v987712 y) := w593071.w662836.v987712 h
  have w861729 : S.w397363 (S.v987712 y) ≤ S.w397363 y := by
    refine adjoin_le_iff.mpr ?_
    rintro _ ⟨i, rfl⟩
    refine algebra_adjoin_le_adjoin k _ ?_
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨S.F i, rfl⟩
  have hm1 : v159054 Ψ (Set.range (S.v987712 y)) = m := by
    refine (w389632 Ψ ?_ ?_).trans hm
    · rintro _ ⟨i, rfl⟩
      exact w517044 Ψ (w861729 (subset_adjoin k _ ⟨i, rfl⟩))
    · rintro _ ⟨i, rfl⟩
      exact w210492 Ψ (fun a ha => w517044 Ψ (algebra_adjoin_le_adjoin k _ ha))
        (S.w757424 h i)
  have w304552 : v159054 Ψ (Set.range fun i => S.v987712 y (.inl i)) = m := by
    refine (w389632 Ψ ?_ ?_).trans hm1
    · rintro _ ⟨i, rfl⟩
      exact subset_adjoin Ψ _ ⟨.inl i, rfl⟩
    · rintro _ ⟨j, rfl⟩
      cases j with
      | inl i =>
        have hmem : S.v987712 y (.inl i) ∈ adjoin Ψ (Set.range fun i => S.v987712 y (.inl i)) :=
          subset_adjoin Ψ _ ⟨i, rfl⟩
        exact isIntegral_algebraMap (A := Ω)
          (x := (⟨_, hmem⟩ : adjoin Ψ (Set.range fun i => S.v987712 y (.inl i))))
      | inr j =>
        exact w210492 Ψ (fun a ha => w517044 Ψ (algebra_adjoin_le_adjoin k _ ha))
          (S.w769237 hz j)
  obtain ⟨u, hu, w573381⟩ := w955610.D.w721912 Ψ (fun i => S.v987712 y (.inl i)) w304552
  have hv' : ∀ O : ValuationSubring Ω, Over Ψ O →
      max 1 (w874281 O u) = max 1 (w874281 O fun i => S.v987712 y (.inl i)) := by
    intro O hO
    have w034648 : Over k O := fun c => by
      have := hO (algebraMap k Ψ c)
      rwa [← IsScalarTower.algebraMap_apply] at this
    refine le_antisymm (max_le (le_max_left _ _) ?_) (max_le (le_max_left _ _) (w573381 O hO))
    exact Finset.sup_le (f := fun a => O.valuation (u a)) fun a _ => w954344 O w034648 _ (hu a)
  have hu1 : ∀ a, u a ∈ S.w397363 (S.v987712 y) := by
    intro a
    have hs : Submodule.span k (Set.range fun i => S.v987712 y (.inl i)) ≤
        (S.w397363 (S.v987712 y)).toSubalgebra.toSubmodule := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      exact subset_adjoin k _ ⟨.inl i, rfl⟩
    exact hs (hu a)
  obtain ⟨-, h1⟩ := S.w620601 Ψ hz hm1 u hu1 1 one_pos fun O hO => by rw [pow_one]; exact hv' O hO
  obtain ⟨-, h2⟩ := S.w620601 Ψ h hm u (fun a => w861729 (hu1 a)) S.d (by have := S.two_le; omega)
    fun O hO => by
      have w034648 : Over k O := fun c => by
        have := hO (algebraMap k Ψ c)
        rwa [← IsScalarTower.algebraMap_apply] at this
      rw [hv' O hO]
      exact S.pole Ω y O w034648 h
  rw [one_pow, one_mul] at h1
  have w399561 : Ψ ⊔ adjoin k (Set.range u) ≤ Ψ ⊔ S.w397363 (S.v987712 y) :=
    sup_le_sup_left (adjoin_le_iff.mpr (Set.range_subset_iff.mpr hu1)) _
  have w400025 : Ψ ⊔ S.w397363 (S.v987712 y) ≤ Ψ ⊔ S.w397363 y := sup_le_sup_left w861729 _
  rw [← h1, ← h2, ← IntermediateField.relfinrank_mul_relfinrank w399561 w400025]
  exact mul_comm _ _
theorem w553646 (Ψ : IntermediateField k Ω) {y : S.ι → Ω} (h : S.w662836 y) {m : ℕ} (hm : v159054 Ψ (Set.range y) = m)
    (u : Fin m → Ω) (hu : ∀ a, u a ∈ Submodule.span k (Set.range fun i => y (.inl i))) :
    (Ψ ⊔ adjoin k (Set.range u)).relfinrank (Ψ ⊔ S.w397363 y) ≤ S.v201174 Ψ y := by
  have hpos := S.w121720 Ψ h
  by_cases hb : BddAbove {N | ∃ (m : ℕ) (u : Fin m → Ω), v159054 Ψ (Set.range y) = m ∧
      (∀ a, u a ∈ Submodule.span k (Set.range fun i => y (.inl i))) ∧
        N = (Ψ ⊔ adjoin k (Set.range u)).relfinrank (Ψ ⊔ S.w397363 y)}
  · exact le_csSup hb ⟨m, u, hm, hu, rfl⟩
  · exfalso
    have h0 : S.v201174 Ψ y = 0 := Nat.sSup_of_not_bddAbove hb
    omega
theorem w383616 (s : Set Ω) : v159054 (⊥ : IntermediateField k Ω) s = v159054 k s := by
  unfold v159054
  have : FaithfulSMul (⊥ : IntermediateField k Ω) (adjoin (⊥ : IntermediateField k Ω) s) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2
      (algebraMap (⊥ : IntermediateField k Ω)
        (adjoin (⊥ : IntermediateField k Ω) s)).injective
  have : FaithfulSMul k (⊥ : IntermediateField k Ω) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2
      (algebraMap k (⊥ : IntermediateField k Ω)).injective
  have h1 := trdeg_add_eq k (⊥ : IntermediateField k Ω)
    (A := adjoin (⊥ : IntermediateField k Ω) s)
  rw [trdeg_eq_zero, zero_add] at h1
  rw [h1]
  have h2 : (adjoin (⊥ : IntermediateField k Ω) s).restrictScalars k = adjoin k s := by
    rw [restrictScalars_adjoin]
    refine le_antisymm (adjoin_le_iff.2 (Set.union_subset ?_ (subset_adjoin k s)))
      (adjoin.mono _ _ _ Set.subset_union_right)
    exact fun x hx => (bot_le : ⊥ ≤ adjoin k s) hx
  exact (equivOfEq h2).trdeg_eq
theorem w781681 {y : S.ι → Ω} (h : S.v893965 y) : (S.w397363 (S.v987712 y)).relfinrank (S.w397363 y) = S.d ^ S.n := by
  have w408410 : S.w662836 y := h.ge
  have hm : v159054 (⊥ : IntermediateField k Ω) (Set.range y) = S.n := by
    rw [w383616]; exact (S.w023851 w408410).1 h
  have key := S.w323504 ⊥ w408410 hm
  have hg : S.v893965 (S.v987712 y) := (S.w906702 w408410).2 h
  have w375690 : S.v201174 ⊥ (S.v987712 y) = S.v201174 ⊥ y := S.w470578 (hg.trans h.symm)
  have hpos := S.w121720 ⊥ w408410
  simp only [bot_sup_eq] at key
  rw [w375690] at key
  exact Nat.eq_of_mul_eq_mul_right hpos key
theorem w576283 (z : S.ι → Ω) : S.w397363 (S.v987712 z) ≤ S.w397363 z := by
  refine adjoin_le_iff.mpr ?_
  rintro _ ⟨i, rfl⟩
  show aeval z (S.F i) ∈ adjoin k (Set.range z)
  have : aeval z (S.F i) ∈ Algebra.adjoin k (Set.range z) := by
    rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨S.F i, rfl⟩
  exact algebra_adjoin_le_adjoin k _ this

theorem w038469 (z : S.ι → Ω) (l : ℕ) : S.w397363 (S.v987712^[l] z) ≤ S.w397363 z := by
  induction l with
  | zero => exact le_rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    exact (S.w576283 _).trans ih

theorem w539854 {y : S.ι → Ω} (h : S.w662836 y) (l : ℕ) : S.w662836 (S.v987712^[l] y) := by
  induction l with
  | zero => exact h
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    exact ih.v987712

theorem w074195 (Ψ : IntermediateField k Ω) {z : S.ι → Ω} (h : S.w662836 z) :
    v159054 Ψ (Set.range (S.v987712 z)) = v159054 Ψ (Set.range z) := by
  set A := adjoin Ψ (Set.range (S.v987712 z)) with hA
  set B := adjoin Ψ (Set.range z) with hB
  have hAB : A ≤ B := by
    refine adjoin_le_iff.mpr ?_
    rintro _ ⟨i, rfl⟩
    have h1 := S.w576283 z (subset_adjoin k _ ⟨i, rfl⟩)
    have h2 : S.w397363 z ≤ B.restrictScalars k :=
      adjoin_le_iff.mpr (fun x hx => subset_adjoin Ψ _ hx)
    exact h2 h1
  have hle : Algebra.adjoin k (Set.range (S.v987712 z)) ≤ (A.restrictScalars k).toSubalgebra :=
    Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact subset_adjoin Ψ _ ⟨i, rfl⟩)
  let φ : Algebra.adjoin k (Set.range (S.v987712 z)) →+* A :=
    { toFun := fun r => ⟨r.1, hle r.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hint : ∀ x ∈ Set.range z, IsIntegral A x := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨p, hp, hpx⟩ := S.w757424 h i
    refine ⟨p.map φ, hp.map φ, ?_⟩
    have hφ : (algebraMap A Ω).comp φ = algebraMap (Algebra.adjoin k (Set.range (S.v987712 z))) Ω :=
      RingHom.ext fun _ => rfl
    rw [Polynomial.eval₂_map, hφ]
    exact hpx
  let C := adjoin A (Set.range z)
  have hC : Algebra.IsAlgebraic A C := isAlgebraic_adjoin hint
  have hBC : B ≤ C.restrictScalars Ψ := adjoin_le_iff.mpr (fun x hx => subset_adjoin A _ hx)
  let B' := extendScalars hAB
  have halg : Algebra.IsAlgebraic A B' := by
    refine ⟨fun x => ?_⟩
    have hx : IsAlgebraic A (⟨x.1, hBC x.2⟩ : C) := Algebra.IsAlgebraic.isAlgebraic _
    have hx' : IsAlgebraic A (x.1 : Ω) :=
      (IntermediateField.isAlgebraic_iff (x := (⟨x.1, hBC x.2⟩ : C))).mp hx
    exact IntermediateField.isAlgebraic_iff.mpr hx'
  have : FaithfulSMul Ψ A :=
    (faithfulSMul_iff_algebraMap_injective Ψ A).mpr (algebraMap Ψ A).injective
  have : FaithfulSMul A B' :=
    (faithfulSMul_iff_algebraMap_injective A B').mpr (algebraMap A B').injective
  have w446516 := trdeg_add_eq (A := B') Ψ A
  have h0 : Algebra.trdeg A B' = 0 := trdeg_eq_zero_iff.mpr halg
  rw [h0, add_zero] at w446516
  let e : B' ≃ₐ[Ψ] B :=
    { toFun := fun x => ⟨x.1, x.2⟩, invFun := fun x => ⟨x.1, x.2⟩, left_inv := fun _ => rfl,
      right_inv := fun _ => rfl, map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl,
      commutes' := fun _ => rfl }
  show Algebra.trdeg Ψ A = Algebra.trdeg Ψ B
  rw [w446516]
  exact e.trdeg_eq

theorem w571452 (Ψ : IntermediateField k Ω) {y : S.ι → Ω} (h : S.w662836 y) (l : ℕ) :
    v159054 Ψ (Set.range (S.v987712^[l] y)) = v159054 Ψ (Set.range y) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply', S.w074195 Ψ (S.w539854 h l), ih]


theorem w720527 (Ψ : IntermediateField k Ω) {y : S.ι → Ω} (h : S.w662836 y) {m : ℕ} (hm : v159054 Ψ (Set.range y) = m) (l : ℕ) :
    (Ψ ⊔ S.w397363 (S.v987712^[l] y)).relfinrank (Ψ ⊔ S.w397363 y) * S.v201174 Ψ (S.v987712^[l] y) = S.d ^ (l * m) * S.v201174 Ψ y := by
  induction l with
  | zero => simp
  | succ l ih =>
    have w408410 := S.w539854 h l
    have key := S.w323504 Ψ w408410 ((S.w571452 Ψ h l).trans hm)
    have w389279 : Ψ ⊔ S.w397363 (S.v987712 (S.v987712^[l] y)) ≤ Ψ ⊔ S.w397363 (S.v987712^[l] y) :=
      sup_le_sup_left (S.w576283 _) Ψ
    have w872992 : Ψ ⊔ S.w397363 (S.v987712^[l] y) ≤ Ψ ⊔ S.w397363 y :=
      sup_le_sup_left (S.w038469 y l) Ψ
    rw [Function.iterate_succ_apply', ← relfinrank_mul_relfinrank w389279 w872992]
    calc _ = ((Ψ ⊔ S.w397363 (S.v987712 (S.v987712^[l] y))).relfinrank (Ψ ⊔ S.w397363 (S.v987712^[l] y)) *
          S.v201174 Ψ (S.v987712 (S.v987712^[l] y))) * (Ψ ⊔ S.w397363 (S.v987712^[l] y)).relfinrank (Ψ ⊔ S.w397363 y) := by
          ring
      _ = S.d ^ m * ((Ψ ⊔ S.w397363 (S.v987712^[l] y)).relfinrank (Ψ ⊔ S.w397363 y) *
          S.v201174 Ψ (S.v987712^[l] y)) := by rw [key]; ring
      _ = _ := by rw [ih]; ring
theorem w955317 {w : S.ι → Ω} (h : S.v893965 w) : S.w662836 w := by
  have h' : w001567 k w = S.I := h
  show S.I ≤ w001567 k w
  rw [h']

theorem w302719 (l : ℕ) {y : S.ι → Ω} (h : S.v893965 y) : S.v893965 (S.v987712^[l] y) := by
  induction l with
  | zero => exact h
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    exact (S.w906702 (S.w955317 ih)).mpr ih

theorem w170151 (w : S.ι → Ω) : S.w397363 (S.v987712 w) ≤ S.w397363 w := by
  unfold w593071.w397363
  refine IntermediateField.adjoin_le_iff.mpr ?_
  rintro _ ⟨j, rfl⟩
  have hj : S.v987712 w j ∈ Algebra.adjoin k (Set.range w) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨S.F j, rfl⟩
  exact IntermediateField.algebra_adjoin_le_adjoin k _ hj

theorem w101613 (l : ℕ) (w : S.ι → Ω) : S.w397363 (S.v987712^[l] w) ≤ S.w397363 w := by
  induction l with
  | zero => exact le_rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    exact (S.w170151 _).trans ih

theorem w492584 (l : ℕ) {y : S.ι → Ω} (h : S.v893965 y) :
    (S.w397363 (S.v987712^[l] y)).relfinrank (S.w397363 y) = S.d ^ (l * S.n) := by
  induction l with
  | zero => simp [IntermediateField.relfinrank_self]
  | succ l ih =>
    rw [Function.iterate_succ_apply', ← IntermediateField.relfinrank_mul_relfinrank
      (S.w170151 _) (S.w101613 l y), ih,
      S.w781681 (S.w302719 l h)]
    ring

theorem w125424 (l : ℕ) (y : S.ι → Ω) (h : S.w662836 y) (O : ValuationSubring Ω)
    (hO : ∀ a ∈ Algebra.adjoin k (Set.range (S.v987712^[l] y)), a ∈ O) (i : S.ι) : y i ∈ O := by
  induction l generalizing y i with
  | zero => exact hO _ (Algebra.subset_adjoin ⟨i, rfl⟩)
  | succ l ih =>
    have h1 : ∀ j, S.v987712 y j ∈ O := fun j => ih (S.v987712 y) h.v987712 hO j
    have h2 : ∀ a ∈ Algebra.adjoin k (Set.range (S.v987712 y)), a ∈ O := by
      intro a ha
      induction ha using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨j, rfl⟩ := hx
        exact h1 j
      | algebraMap c =>
        exact hO _ (Subalgebra.algebraMap_mem _ c)
      | add x x' _ _ hx hx' => exact O.add_mem _ _ hx hx'
      | mul x x' _ _ hx hx' => exact O.mul_mem _ _ hx hx'
    exact (D.w466619 _ _).mp (S.w757424 h i) O h2

theorem w376382 (l : ℕ) {y : S.ι → Ω} (h : S.w662836 y) (i : S.ι) :
    IsIntegral (Algebra.adjoin k (Set.range (S.v987712^[l] y))) (y i) :=
  (D.w466619 _ _).mpr fun O hO => S.w125424 l y h O hO i

theorem w660290 {w : S.ι → Ω} (h : S.v893965 w) :
    IsIntegrallyClosed (Algebra.adjoin k (Set.range w)) := by
  have h' : w001567 k w = S.I := h
  have hk : S.I = RingHom.ker (aeval w : S.R →ₐ[k] Ω).rangeRestrict := by
    rw [AlgHom.ker_rangeRestrict]
    exact h'.symm
  let e1 : (S.R ⧸ S.I) ≃ₐ[k] (aeval w : S.R →ₐ[k] Ω).range :=
    (Ideal.quotientEquivAlgOfEq k hk).trans
      (Ideal.quotientKerAlgEquivOfSurjective (aeval w : S.R →ₐ[k] Ω).rangeRestrict_surjective)
  let e2 : Algebra.adjoin k (Set.range w) ≃ₐ[k] (aeval w : S.R →ₐ[k] Ω).range :=
    Subalgebra.equivOfEq _ _ (Algebra.adjoin_range_eq_range_aeval k w)
  have := S.normal
  exact IsIntegrallyClosed.of_equiv (e1.trans e2.symm).toRingEquiv

theorem w933537 (l : ℕ) (z : S.ι → Ω) : {y | S.w662836 y ∧ S.v987712^[l] y = z}.ncard ≤ S.d ^ (l * S.n) := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp only [Function.iterate_zero, id_eq, zero_mul, pow_zero]
    calc _ ≤ ({z} : Set (S.ι → Ω)).ncard :=
          Set.ncard_le_ncard (fun y hy => hy.2) (Set.finite_singleton z)
      _ = 1 := Set.ncard_singleton z
  obtain ⟨G, hG, -⟩ := S.w316991 l hl
  obtain ⟨Ω₀, _, _, y₀, hy₀, -⟩ := S.w211147
  have hu : (fun a => aeval y₀ (G a)) = S.v987712^[l] y₀ := hG Ω₀ y₀
  have hn : IsIntegrallyClosed (Algebra.adjoin k (Set.range fun a => aeval y₀ (G a))) := by
    rw [hu]
    exact S.w660290 (S.w302719 l hy₀)
  have hi : ∀ i, IsIntegral (Algebra.adjoin k (Set.range fun a => aeval y₀ (G a))) (y₀ i) := by
    rw [hu]
    exact S.w376382 l (S.w955317 hy₀)
  have key := D.w933537 y₀ G hn hi Ω z
  have w181343 : {y' : S.ι → Ω | w001567 k y₀ ≤ w001567 k y' ∧ ∀ a, aeval y' (G a) = z a} =
      {y | S.w662836 y ∧ S.v987712^[l] y = z} := by
    ext y'
    have h0 : w001567 k y₀ = S.I := hy₀
    simp only [Set.mem_ofPred_eq]
    rw [h0, ← hG Ω y', funext_iff]
    exact Iff.rfl
  have hr : (adjoin k (Set.range (S.v987712^[l] y₀))).relfinrank (adjoin k (Set.range y₀)) =
      S.d ^ (l * S.n) := S.w492584 l hy₀
  rw [w181343, hu, hr] at key
  have hfin := Set.finite_of_encard_le_coe key
  rw [← hfin.cast_ncard_eq] at key
  exact_mod_cast key
theorem w155649 (u : ℕ) : ∃ G : S.ι → S.R, ∀ (K : Type) [Field K] [Algebra k K]
    (y : S.ι → K) (i : S.ι), aeval y (G i) = S.v987712^[u] y i := by
  induction u with
  | zero => exact ⟨X, fun K _ _ y i => by simp⟩
  | succ u ih =>
    obtain ⟨G, hG⟩ := ih
    refine ⟨fun i => bind₁ G (S.F i), fun K _ _ y i => ?_⟩
    rw [Function.iterate_succ_apply', aeval_bind₁]
    have w990265 : (fun j => aeval y (G j)) = S.v987712^[u] y := funext (hG K y)
    rw [w990265]
    rfl

theorem w972639 {y : S.ι → Ω} (h : S.w662836 y) (l : ℕ) : S.w662836 (S.v987712^[l] y) := by
  induction l with
  | zero => exact h
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    exact ih.v987712

theorem w194649 (z : S.ι → Ω) : S.w397363 (S.v987712 z) ≤ S.w397363 z := by
  refine adjoin_le_iff.mpr ?_
  rintro _ ⟨i, rfl⟩
  show aeval z (S.F i) ∈ adjoin k (Set.range z)
  have : aeval z (S.F i) ∈ Algebra.adjoin k (Set.range z) := by
    rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨S.F i, rfl⟩
  exact algebra_adjoin_le_adjoin k _ this

theorem w968238 (z : S.ι → Ω) (l : ℕ) : S.w397363 (S.v987712^[l] z) ≤ S.w397363 z := by
  induction l with
  | zero => exact le_rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    exact (S.w194649 _).trans ih

theorem w427919 {y : S.ι → Ω} (h : S.w662836 y) (O : ValuationSubring Ω) (hO : Over k O)
    (u : ℕ) : max 1 (w874281 O fun i => S.v987712^[u] y (.inl i)) =
      max 1 (w874281 O fun i => y (.inl i)) ^ (S.d ^ u) := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Function.iterate_succ_apply']
    have key := S.pole Ω (S.v987712^[u] y) O hO (S.w972639 h u)
    have w990265 : (fun i => S.v987712 (S.v987712^[u] y) (.inl i)) =
        fun i => aeval (S.v987712^[u] y) (S.F (.inl i)) := rfl
    rw [w990265, key, ih, ← pow_mul, pow_succ]

theorem w915020 (t : Fin S.n → Ω) (O : ValuationSubring Ω) (hO : Over k O) {x : Ω}
    (hx : x ∈ Submodule.span k (Set.range t)) : O.valuation x ≤ max 1 (w874281 O t) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact le_max_of_le_right (Finset.le_sup (f := fun i => O.valuation (t i)) (Finset.mem_univ i))
  | zero => simp
  | add x z _ _ hx hz => exact (Valuation.map_add _ _ _).trans (max_le hx hz)
  | smul c x _ hx =>
    rw [Algebra.smul_def, map_mul]
    have hc : O.valuation (algebraMap k Ω c) ≤ 1 := by
      rw [O.valuation_le_one_iff]; exact hO c
    exact (mul_le_of_le_one_left' hc).trans hx

theorem w912423 (O : ValuationSubring Ω) (hO : Over k O) :
    Over (⊥ : IntermediateField k Ω) O := by
  intro c
  obtain ⟨c', hc'⟩ := IntermediateField.mem_bot.mp c.2
  show (c : Ω) ∈ O
  rw [← hc']
  exact hO c'

theorem w083385 (O : ValuationSubring Ω)
    (hO : Over (⊥ : IntermediateField k Ω) O) : Over k O := fun c =>
  hO ⟨algebraMap k Ω c, IntermediateField.algebraMap_mem _ c⟩

theorem w978357 (y : S.ι → Ω) (O : ValuationSubring Ω) {α : Type} [Fintype α]
    (a : α → Ω) (ha : ∀ i, a i ∈ O) {e : ℕ} (he : 0 < e)
    (hrel : max 1 (w874281 O a) = max 1 (w874281 O fun i => y (.inl i)) ^ e) (j : Fin S.n) :
    y (.inl j) ∈ O := by
  have h1 : w874281 O a ≤ 1 := Finset.sup_le fun i _ => (O.valuation_le_one_iff _).mpr (ha i)
  rw [max_eq_left h1] at hrel
  have h3 : max 1 (w874281 O fun i => y (.inl i)) ≤ 1 := by
    by_contra hc
    push Not at hc
    have h4 := one_lt_pow' hc he.ne'
    rw [← hrel] at h4
    exact lt_irrefl _ h4
  rw [← O.valuation_le_one_iff]
  exact (Finset.le_sup (f := fun i => O.valuation (y (.inl i))) (Finset.mem_univ j)).trans
    ((le_max_right _ _).trans h3)

theorem w077187 {y : S.ι → Ω} (h : S.w662836 y) (i : S.ι) :
    IsIntegral (Algebra.adjoin k (Set.range fun j => y (.inl j))) (y i) := by
  set E₀ := Algebra.adjoin k (Set.range fun j => y (.inl j))
  have hmem : ∀ j, y (.inl j) ∈ E₀ := fun j => Algebra.subset_adjoin ⟨j, rfl⟩
  rcases i with i | j
  · exact isIntegral_algebraMap (R := E₀) (A := Ω) (x := ⟨_, hmem i⟩)
  · obtain ⟨χ, hχ, hI⟩ := S.integral j
    have h1 := RingHom.mem_ker.mp (h hI)
    let φ : MvPolynomial (Fin S.n) k →+* E₀ := eval₂Hom (algebraMap k E₀) fun j => ⟨_, hmem j⟩
    refine ⟨χ.map φ, hχ.map φ, ?_⟩
    have hφ : (algebraMap E₀ Ω).comp φ =
        (aeval y).toRingHom.comp (rename Sum.inl : _ →ₐ[k] S.R).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun c => ?_) (fun j => ?_)
      · simp only [φ, RingHom.comp_apply, coe_eval₂Hom, eval₂_C, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, rename_C, aeval_C]
        rfl
      · simp [φ]
    have hy : y (.inr j) = (aeval y : S.R →ₐ[k] Ω).toRingHom (X (.inr j)) := by simp
    rw [Polynomial.eval₂_map, hφ, hy, ← Polynomial.hom_eval₂]
    exact h1

theorem w211643 {y : S.ι → Ω} (h : S.w662836 y) {α : Type} (a : α → Ω)
    (ha : ∀ O : ValuationSubring Ω, Over k O → (∀ i, a i ∈ O) → ∀ j, y (.inl j) ∈ O) (i : S.ι) :
    IsIntegral (Algebra.adjoin k (Set.range a)) (y i) := by
  rw [w955610.D.w466619]
  intro O hA
  have hO : Over k O := fun c => hA _ (Subalgebra.algebraMap_mem _ c)
  have hinl := ha O hO (fun i => hA _ (Algebra.subset_adjoin ⟨i, rfl⟩))
  have hE : ∀ x ∈ Algebra.adjoin k (Set.range fun j => y (.inl j)), x ∈ O := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨j, rfl⟩ := hx; exact hinl j
    | algebraMap c => exact hO c
    | add x z _ _ hx hz => exact add_mem hx hz
    | mul x z _ _ hx hz => exact mul_mem hx hz
  exact (w955610.D.w466619 _ (y i)).mp (S.w077187 h i) O hE

omit [IsAlgClosed k] in
theorem w120363 (s : Set Ω) : v159054 (⊥ : IntermediateField k Ω) s = v159054 k s := by
  unfold v159054
  have h0 : Algebra.trdeg k (⊥ : IntermediateField k Ω) = 0 := trdeg_eq_zero_iff.mpr inferInstance
  have : FaithfulSMul k (⊥ : IntermediateField k Ω) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr
      (algebraMap k (⊥ : IntermediateField k Ω)).injective
  have : FaithfulSMul (⊥ : IntermediateField k Ω) (adjoin (⊥ : IntermediateField k Ω) s) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr
      (algebraMap (⊥ : IntermediateField k Ω) (adjoin (⊥ : IntermediateField k Ω) s)).injective
  have h1 := trdeg_add_eq k (⊥ : IntermediateField k Ω) (A := adjoin (⊥ : IntermediateField k Ω) s)
  rw [h0, zero_add] at h1
  rw [h1]
  have h2 : (adjoin (⊥ : IntermediateField k Ω) s).restrictScalars k = adjoin k s := by
    rw [restrictScalars_adjoin_eq_sup, bot_sup_eq]
  rw [← h2]
  rfl

omit [IsAlgClosed k] in
theorem w419537 (Ψ : IntermediateField k Ω) {α β : Type} (a : α → Ω) (b : β → Ω)
    (hab : ∀ i, a i ∈ adjoin Ψ (Set.range b))
    (hint : ∀ j, IsIntegral (Algebra.adjoin k (Set.range a)) (b j)) :
    v159054 Ψ (Set.range a) = v159054 Ψ (Set.range b) := by
  set A := adjoin Ψ (Set.range a) with hA
  set B := adjoin Ψ (Set.range b) with hB
  have hAB : A ≤ B := adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact hab i)
  have hle : Algebra.adjoin k (Set.range a) ≤ (A.restrictScalars k).toSubalgebra :=
    Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact subset_adjoin Ψ _ ⟨i, rfl⟩)
  let φ : Algebra.adjoin k (Set.range a) →+* A :=
    { toFun := fun r => ⟨r.1, hle r.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hint' : ∀ x ∈ Set.range b, IsIntegral A x := by
    rintro _ ⟨j, rfl⟩
    obtain ⟨p, hp, hpx⟩ := hint j
    refine ⟨p.map φ, hp.map φ, ?_⟩
    have hφ : (algebraMap A Ω).comp φ = algebraMap (Algebra.adjoin k (Set.range a)) Ω :=
      RingHom.ext fun _ => rfl
    rw [Polynomial.eval₂_map, hφ]
    exact hpx
  let C := adjoin A (Set.range b)
  have hC : Algebra.IsAlgebraic A C := isAlgebraic_adjoin hint'
  have hBC : B ≤ C.restrictScalars Ψ := adjoin_le_iff.mpr (fun x hx => subset_adjoin A _ hx)
  let B' := extendScalars hAB
  have halg : Algebra.IsAlgebraic A B' := by
    refine ⟨fun x => ?_⟩
    have hx : IsAlgebraic A (⟨x.1, hBC x.2⟩ : C) := Algebra.IsAlgebraic.isAlgebraic _
    have hx' : IsAlgebraic A (x.1 : Ω) :=
      (IntermediateField.isAlgebraic_iff (x := (⟨x.1, hBC x.2⟩ : C))).mp hx
    exact IntermediateField.isAlgebraic_iff.mpr hx'
  have : FaithfulSMul Ψ A :=
    (faithfulSMul_iff_algebraMap_injective Ψ A).mpr (algebraMap Ψ A).injective
  have : FaithfulSMul A B' :=
    (faithfulSMul_iff_algebraMap_injective A B').mpr (algebraMap A B').injective
  have w446516 := trdeg_add_eq (A := B') Ψ A
  have h0 : Algebra.trdeg A B' = 0 := trdeg_eq_zero_iff.mpr halg
  rw [h0, add_zero] at w446516
  let e : B' ≃ₐ[Ψ] B :=
    { toFun := fun x => ⟨x.1, x.2⟩, invFun := fun x => ⟨x.1, x.2⟩, left_inv := fun _ => rfl,
      right_inv := fun _ => rfl, map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl,
      commutes' := fun _ => rfl }
  show Algebra.trdeg Ψ A = Algebra.trdeg Ψ B
  rw [w446516]
  exact e.trdeg_eq

omit [IsAlgClosed k] in
theorem w331518 {m : ℕ} (w : Fin m → Ω) (hw : v159054 k (Set.range w) = m) :
    AlgebraicIndependent k w := by
  set F := adjoin k (Set.range w)
  let x : Fin m → F := fun a => ⟨w a, subset_adjoin k _ ⟨a, rfl⟩⟩
  have htop : ∀ e : F, e ∈ adjoin k (Set.range x) := by
    intro e
    have hm : (e : Ω) ∈ (adjoin k (Set.range x)).map F.val := by
      rw [adjoin_map, ← Set.range_comp]
      exact e.2
    obtain ⟨e', w681963, hee'⟩ := hm
    have : e' = e := Subtype.val_injective hee'
    exact this ▸ w681963
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range x)) F := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
    exact ⟨fun e => isAlgebraic_algebraMap (⟨e, htop e⟩ : adjoin k (Set.range x))⟩
  have : FaithfulSMul k F :=
    (faithfulSMul_iff_algebraMap_injective k F).mpr (algebraMap k F).injective
  have hle : Cardinal.mk (Fin m) ≤ Algebra.trdeg k F := by
    rw [Cardinal.mk_fin]
    exact (show Algebra.trdeg k F = m from hw).ge
  have hb := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k x hle
  exact hb.1.map' (f := F.val) Subtype.val_injective

theorem w638879 {D : Ideal S.R} (h : D.IsPrime) (h' : S.I ≤ D) {m : ℕ} (hm : Algebra.trdeg k (S.R ⧸ D) = m) :
    ∃ C : ℕ, ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (u : ℕ) (z : S.ι → Ω),
      {y | D ≤ w001567 k y ∧ S.v987712^[u] y = z}.ncard ≤ C * S.d ^ (u * m) := by
  classical
  obtain ⟨K, _, _, _, y₀, hy₀⟩ := w955610.D.v779970 h
  have w408410 : S.w662836 y₀ := by unfold w662836; rw [hy₀]; exact h'
  refine ⟨S.v201174 ⊥ y₀, fun Ω' _ _ u z => ?_⟩
  have hm0 : v159054 (⊥ : IntermediateField k K) (Set.range y₀) = m := by
    rw [w120363, w955610.D.w911380, hy₀, hm]
  have hd : 0 < S.d ^ u := pow_pos (by have := S.two_le; omega) u
  have w861729 : ∀ x ∈ S.w397363 y₀, x ∈ adjoin (⊥ : IntermediateField k K) (Set.range y₀) := by
    intro x hx
    have hle : S.w397363 y₀ ≤ (adjoin (⊥ : IntermediateField k K) (Set.range y₀)).restrictScalars k :=
      adjoin_le_iff.mpr (fun x hx => subset_adjoin (⊥ : IntermediateField k K) _ hx)
    exact hle hx
  set t : Fin S.n → K := fun i => S.v987712^[u] y₀ (.inl i) with ht
  have w351931 : ∀ i, t i ∈ S.w397363 y₀ := fun i =>
    S.w968238 y₀ u (subset_adjoin k _ ⟨.inl i, rfl⟩)
  have w937357 : ∀ O : ValuationSubring K, Over k O →
      max 1 (w874281 O t) = max 1 (w874281 O fun i => y₀ (.inl i)) ^ (S.d ^ u) :=
    fun O hO => S.w427919 w408410 O hO u
  have w214345 : ∀ j, IsIntegral (Algebra.adjoin k (Set.range t)) (y₀ j) :=
    S.w211643 w408410 t
      (fun O hO w494166 => S.w978357 y₀ O t w494166 hd (w937357 O hO))
  have w592256 : v159054 (⊥ : IntermediateField k K) (Set.range t) = m :=
    (w419537 ⊥ t y₀ (fun i => w861729 _ (w351931 i)) w214345).trans hm0
  obtain ⟨w, w901049, hwv⟩ := w955610.D.w721912 (⊥ : IntermediateField k K) t w592256
  have w409719 : ∀ a, w a ∈ S.w397363 y₀ := fun a =>
    (Submodule.span_le (p := (S.w397363 y₀).toSubalgebra.toSubmodule)).mpr
      (by rintro _ ⟨i, rfl⟩; exact w351931 i) (w901049 a)
  have hrel : ∀ O : ValuationSubring K, Over k O →
      max 1 (w874281 O w) = max 1 (w874281 O fun i => y₀ (.inl i)) ^ (S.d ^ u) := by
    intro O hO
    rw [← w937357 O hO]
    apply le_antisymm
    · exact max_le le_sup_left
        (Finset.sup_le fun a _ => S.w915020 t O hO (w901049 a))
    · exact max_le le_sup_left (hwv O (w912423 O hO))
  have w561134 : ∀ j, IsIntegral (Algebra.adjoin k (Set.range w)) (y₀ j) :=
    S.w211643 w408410 w
      (fun O hO w494166 => S.w978357 y₀ O w w494166 hd (hrel O hO))
  have w144879 : v159054 k (Set.range w) = m := by
    rw [← w120363]
    exact (w419537 ⊥ w y₀ (fun a => w861729 _ (w409719 a)) w561134).trans hm0
  have hind := w331518 w w144879
  obtain ⟨-, w795580⟩ := S.w620601 ⊥ w408410 hm0 w w409719 (S.d ^ u) hd
    (fun O hO => hrel O (w083385 O hO))
  rw [bot_sup_eq, bot_sup_eq] at w795580
  obtain ⟨G, hG⟩ := S.w155649 u
  choose c hc using fun a => (Submodule.mem_span_range_iff_exists_fun k).mp (w901049 a)
  let P : Fin m → S.R := fun a => ∑ i, c a i • G (.inl i)
  have hP : ∀ (K' : Type) [Field K'] [Algebra k K'] (y : S.ι → K') (a : Fin m),
      aeval y (P a) = ∑ i, c a i • S.v987712^[u] y (.inl i) := by
    intro K' _ _ y a
    simp [P, map_sum, map_smul, hG]
  have w106157 : (fun a => aeval y₀ (P a)) = w := funext fun a => by rw [hP]; exact hc a
  have hn : IsIntegrallyClosed (Algebra.adjoin k (Set.range fun a => aeval y₀ (P a))) := by
    rw [w106157]
    exact IsIntegrallyClosed.of_equiv hind.aevalEquiv.toRingEquiv
  have hi : ∀ i, IsIntegral (Algebra.adjoin k (Set.range fun a => aeval y₀ (P a))) (y₀ i) := by
    rw [w106157]; exact w561134
  have hcard := w955610.D.w933537 y₀ P hn hi Ω' (fun a => ∑ i, c a i • z (.inl i))
  rw [w106157] at hcard
  have hsub : {y | D ≤ w001567 k y ∧ S.v987712^[u] y = z} ⊆
      {y' : S.ι → Ω' | w001567 k y₀ ≤ w001567 k y' ∧ ∀ a, aeval y' (P a) = ∑ i, c a i • z (.inl i)} := by
    rintro y ⟨hy1, hy2⟩
    refine ⟨by rw [hy₀]; exact hy1, fun a => ?_⟩
    rw [hP, hy2]
  have hfin := (Set.encard_le_encard hsub).trans hcard
  have w107972 : (adjoin k (Set.range w)).relfinrank (adjoin k (Set.range y₀)) =
      S.v201174 ⊥ y₀ * S.d ^ (u * m) := by
    rw [show adjoin k (Set.range y₀) = S.w397363 y₀ from rfl, w795580, pow_mul]
    ring
  rw [w107972] at hfin
  rw [Set.ncard_def]
  exact ENat.toNat_le_of_le_natCast hfin
def w047238 (g : S.R) (H : ℕ) : Prop := ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω) (O : ValuationSubring Ω),
  Over k O → S.w662836 y → O.valuation (aeval y g) ≤ max 1 (w874281 O fun i => y (.inl i)) ^ H
theorem w180050 {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (p : Polynomial K) (hp : p.Monic) {x : K} (hx : p.eval x = 0) {C : Γ}
    (hC : 1 ≤ C) (h : ∀ i < p.natDegree, v (p.coeff i) ≤ C ^ (p.natDegree - i)) : v x ≤ C := by
  by_contra hlt
  rw [not_le] at hlt
  have hx0 : v x ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (hC.trans hlt.le))
  have hsum : v (∑ i ∈ Finset.range p.natDegree, p.coeff i * x ^ i) < v (x ^ p.natDegree) := by
    apply Valuation.map_sum_lt _ (by rw [map_pow]; exact pow_ne_zero _ hx0)
    intro i hi
    have hi' : i < p.natDegree := Finset.mem_range.mp hi
    have hpos : p.natDegree - i ≠ 0 := by omega
    rw [map_mul, map_pow, map_pow]
    calc v (p.coeff i) * v x ^ i ≤ C ^ (p.natDegree - i) * v x ^ i :=
          mul_le_mul' (h i hi') le_rfl
      _ < v x ^ (p.natDegree - i) * v x ^ i :=
          mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hlt zero_le hpos)
            (pow_pos (zero_lt_iff.mpr hx0) _)
      _ = v x ^ p.natDegree := by rw [← pow_add]; congr 1; omega
  have heq : p.eval x = x ^ p.natDegree + ∑ i ∈ Finset.range p.natDegree, p.coeff i * x ^ i := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_mul,
      add_comm]
  have := Valuation.map_add_eq_of_lt_left v hsum
  rw [← heq, hx, map_zero, map_pow] at this
  exact pow_ne_zero _ hx0 this.symm

theorem w820835 {L σ : Type} [Field L] [Algebra k L] (O : ValuationSubring L)
    (hO : Over k O) (w : σ → L) {B : O.ValueGroup} (hB : 1 ≤ B) (hw : ∀ s, O.valuation (w s) ≤ B)
    (P : MvPolynomial σ k) : O.valuation (aeval w P) ≤ B ^ P.totalDegree := by
  rw [aeval_def, eval₂_eq]
  apply Valuation.map_sum_le
  intro d hd
  rw [map_mul, map_prod]
  calc O.valuation (algebraMap k L (P.coeff d)) * ∏ i ∈ d.support, O.valuation (w i ^ d i)
        ≤ 1 * ∏ i ∈ d.support, B ^ d i := by
          apply mul_le_mul' ((O.valuation_le_one_iff _).mpr (hO _))
          apply Finset.prod_le_prod'
          intro i _
          rw [map_pow]
          exact pow_le_pow_left' (hw i) _
    _ = B ^ (d.sum fun _ e => e) := by rw [one_mul, Finset.prod_pow_eq_pow_sum]; rfl
    _ ≤ B ^ P.totalDegree := pow_le_pow_right' hB (le_totalDegree hd)

theorem w661439 (g : S.R) : ∃ H, S.w047238 g H := by
  choose χ w903800 hχ using S.integral
  let T : Fin S.M → ℕ := fun j =>
    (Finset.range ((χ j).natDegree + 1)).sup fun i => ((χ j).coeff i).totalDegree
  refine ⟨(1 + ∑ j, T j) * g.totalDegree, ?_⟩
  intro Ω _ _ y O hO hy
  have hB : (1 : O.ValueGroup) ≤ max 1 (w874281 O fun i => y (.inl i)) := le_max_left _ _
  set B := max 1 (w874281 O fun i => y (.inl i)) with w332491
  have hl : ∀ i, O.valuation (y (.inl i)) ≤ B := fun i =>
    le_max_of_le_right (Finset.le_sup (f := fun i => O.valuation (y (.inl i))) (Finset.mem_univ i))
  have hr : ∀ j, O.valuation (y (.inr j)) ≤ B ^ T j := by
    intro j
    have hm := (w903800 j).map (aeval fun i => y (.inl i) : MvPolynomial (Fin S.n) k →ₐ[k] Ω).toRingHom
    apply w180050 O.valuation _ hm _ (one_le_pow₀ hB)
    · intro i hi
      rw [(w903800 j).natDegree_map] at hi ⊢
      rw [Polynomial.coeff_map]
      have hT : ((χ j).coeff i).totalDegree ≤ T j :=
        Finset.le_sup (f := fun i => ((χ j).coeff i).totalDegree) (Finset.mem_range.mpr (by omega))
      calc _ ≤ B ^ ((χ j).coeff i).totalDegree :=
            w820835 O hO _ hB (fun i => hl i) _
        _ ≤ B ^ T j := pow_le_pow_right' hB hT
        _ = (B ^ T j) ^ 1 := (pow_one _).symm
        _ ≤ (B ^ T j) ^ ((χ j).natDegree - i) :=
            pow_le_pow_right' (one_le_pow₀ hB) (by omega)
    · have h0 := hy (hχ j)
      rw [w001567, RingHom.mem_ker] at h0
      have h1 : (aeval y : S.R →ₐ[k] Ω).toRingHom
          (Polynomial.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr j)) (χ j)) = 0 := h0
      rw [Polynomial.hom_eval₂] at h1
      rw [Polynomial.eval_map]
      convert h1 using 2
      all_goals first | (ext <;> simp) | simp
  have w264725 : ∀ s, O.valuation (y s) ≤ B ^ (1 + ∑ j, T j) := by
    rintro (i | j)
    · exact (hl i).trans (by
        simpa using pow_le_pow_right' hB (Nat.le_add_right 1 (∑ j, T j)))
    · refine (hr j).trans (pow_le_pow_right' hB ?_)
      exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
        (Nat.le_add_left _ _)
  calc O.valuation (aeval y g) ≤ (B ^ (1 + ∑ j, T j)) ^ g.totalDegree :=
        w820835 O hO y (one_le_pow₀ hB) w264725 g
    _ = B ^ ((1 + ∑ j, T j) * g.totalDegree) := (pow_mul _ _ _).symm
theorem w127987 (hS : S.w733139) (Ψ : IntermediateField k Ω) {y : S.ι → Ω} (h : S.v893965 y) {m : ℕ} (hm : v159054 Ψ (Set.range y) = m) : ∃ C : ℕ,
    ∀ H, Module.rank Ψ (Submodule.span Ψ {a | ∃ g, S.w047238 g H ∧ a = aeval y g}) ≤ (C * (H + 1) ^ m : ℕ) :=
  by exact D.w127987 S hS S.w661439 Ψ h hm

theorem w823012 {D : Ideal S.R} (hD : S.v445937 D) : D.IsPrime ∧ S.I ≤ D ∧ 0 < S.n ∧
    Algebra.trdeg k (S.R ⧸ D) = ((S.n - 1 : ℕ) : Cardinal) := by
  obtain ⟨h1, h2, h⟩ := hD
  have hlt : Algebra.trdeg k (S.R ⧸ D) < Cardinal.aleph0 :=
    lt_of_le_of_lt le_self_add (by rw [h]; exact Cardinal.natCast_lt_aleph0)
  obtain ⟨a, ha⟩ := Cardinal.lt_aleph0.1 hlt
  rw [ha] at h ⊢
  have e : a + 1 = S.n := by exact_mod_cast h
  refine ⟨h1, h2, by omega, ?_⟩
  congr 1
  omega
theorem w184600 {g : S.R} (hg : g ∉ S.I) : ∃ C : ℕ, ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (u : ℕ) (z : S.ι → Ω),
    {y | S.w662836 y ∧ S.v987712^[u] y = z ∧ aeval y g = 0}.ncard * S.d ^ u ≤ C * S.d ^ (u * S.n) := by
  classical
  have hT := S.w260724 hg
  have hex : ∀ D ∈ {D | S.v445937 D ∧ g ∈ D}, ∃ C : ℕ, ∀ (Ω : Type) [Field Ω] [Algebra k Ω]
      (u : ℕ) (z : S.ι → Ω),
        {y | D ≤ w001567 k y ∧ S.v987712^[u] y = z}.ncard ≤ C * S.d ^ (u * (S.n - 1)) :=
    fun D hD => S.w638879 (S.w823012 hD.1).1
      (S.w823012 hD.1).2.1 (S.w823012 hD.1).2.2.2
  choose! C hC using hex
  refine ⟨∑ D ∈ hT.toFinset, C D, fun Ω _ _ u z => ?_⟩
  have key : ∀ y : S.ι → Ω, S.w662836 y → aeval y g = 0 →
      ∃ D, S.v445937 D ∧ g ∈ D ∧ D ≤ w001567 k y := by
    intro y hy hy0
    have hP : (w001567 k y).IsPrime := RingHom.ker_isPrime (aeval y : S.R →ₐ[k] Ω)
    have hgy : g ∈ w001567 k y := RingHom.mem_ker.2 hy0
    exact S.w997823 hP hy hg hgy
  rcases Nat.eq_zero_or_pos S.n with hn | hn
  · have h0 : {y | S.w662836 y ∧ S.v987712^[u] y = z ∧ aeval y g = 0} = ∅ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hy, -, hy0⟩
      obtain ⟨D, hD, -, -⟩ := key y hy hy0
      have := (S.w823012 hD).2.2.1
      omega
    rw [h0, Set.ncard_empty, zero_mul]
    exact Nat.zero_le _
  · have hsub : {y | S.w662836 y ∧ S.v987712^[u] y = z ∧ aeval y g = 0} ⊆
        ⋃ D ∈ hT.toFinset, {y | D ≤ w001567 k y ∧ S.v987712^[u] y = z} := by
      rintro y ⟨hy, hyz, hy0⟩
      obtain ⟨D, hD, w003901, w215061⟩ := key y hy hy0
      exact Set.mem_iUnion₂.2 ⟨D, hT.mem_toFinset.2 ⟨hD, w003901⟩, w215061, hyz⟩
    have hfin : (⋃ D ∈ hT.toFinset, {y | D ≤ w001567 k y ∧ S.v987712^[u] y = z}).Finite := by
      refine (S.w467770 u z).subset fun y hy => ?_
      obtain ⟨D, hD, w215061, hyz⟩ := Set.mem_iUnion₂.1 hy
      exact ⟨le_trans (S.w823012 (hT.mem_toFinset.1 hD).1).2.1 w215061, hyz⟩
    have hle : {y | S.w662836 y ∧ S.v987712^[u] y = z ∧ aeval y g = 0}.ncard ≤
        (∑ D ∈ hT.toFinset, C D) * S.d ^ (u * (S.n - 1)) :=
      calc _ ≤ (⋃ D ∈ hT.toFinset, {y | D ≤ w001567 k y ∧ S.v987712^[u] y = z}).ncard :=
            Set.ncard_le_ncard hsub hfin
        _ ≤ ∑ D ∈ hT.toFinset, {y | D ≤ w001567 k y ∧ S.v987712^[u] y = z}.ncard :=
            hT.toFinset.set_ncard_biUnion_le _
        _ ≤ ∑ D ∈ hT.toFinset, C D * S.d ^ (u * (S.n - 1)) :=
            Finset.sum_le_sum fun D hD => hC D (hT.mem_toFinset.1 hD) Ω u z
        _ = _ := (Finset.sum_mul _ _ _).symm
    have e : u * (S.n - 1) + u = u * S.n := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel hn]
    calc _ ≤ (∑ D ∈ hT.toFinset, C D) * S.d ^ (u * (S.n - 1)) * S.d ^ u :=
          Nat.mul_le_mul_right _ hle
      _ = _ := by rw [mul_assoc, ← pow_add, e]

variable (hS : S.w733139)
omit [IsAlgClosed k] in
theorem w236280 (w : S.ι → Ω) (Q : Polynomial S.R) (i : S.ι) :
    aeval w (Q.eval₂ (bind₁ S.F).toRingHom (X i)) =
      Q.eval₂ (aeval (S.v987712 w) : S.R →ₐ[k] Ω).toRingHom (w i) := by
  have hc : (aeval w : S.R →ₐ[k] Ω).toRingHom.comp (bind₁ S.F).toRingHom =
      (aeval (S.v987712 w) : S.R →ₐ[k] Ω).toRingHom := by
    have : (aeval w : S.R →ₐ[k] Ω).comp (bind₁ S.F) = aeval (S.v987712 w) :=
      MvPolynomial.algHom_ext fun j => by simp [v987712]
    rw [← this]; rfl
  have key := Polynomial.hom_eval₂ Q (bind₁ S.F).toRingHom (aeval w : S.R →ₐ[k] Ω).toRingHom (X i)
  rw [hc] at key
  have hx : (aeval w : S.R →ₐ[k] Ω).toRingHom (X i) = w i := aeval_X _ _
  rw [hx] at key
  exact key

theorem w800338 (i : S.ι) : ∃ Q : Polynomial S.R, Q.Monic ∧ Q.natDegree ≤ S.d ^ S.n ∧
    Q.eval₂ (bind₁ S.F).toRingHom (X i) ∈ S.I := by
  obtain ⟨Ω₀, _, _, y₀, hg, htop⟩ := S.w211147
  have w408410 : S.w662836 y₀ := by unfold w662836; rw [hg]
  have hga : S.v893965 (S.v987712 y₀) := (S.w906702 w408410).2 hg
  let f : S.R →ₐ[k] Algebra.adjoin k (Set.range (S.v987712 y₀)) :=
    aeval fun j => ⟨S.v987712 y₀ j, Algebra.subset_adjoin ⟨j, rfl⟩⟩
  have hcomp : (Algebra.adjoin k (Set.range (S.v987712 y₀))).val.comp f = aeval (S.v987712 y₀) :=
    MvPolynomial.algHom_ext fun j => by simp [f]
  have hf : ∀ r, (f r : Ω₀) = aeval (S.v987712 y₀) r := fun r =>
    congrArg (fun g : S.R →ₐ[k] Ω₀ => g r) hcomp
  have hsurj : Function.Surjective f := by
    rintro ⟨b, hb⟩
    rw [Algebra.adjoin_range_eq_range_aeval] at hb
    obtain ⟨r, hr⟩ := hb
    exact ⟨r, Subtype.ext ((hf r).trans hr)⟩
  have w441061 : RingHom.ker f = S.I := by
    ext r
    rw [RingHom.mem_ker, ← hga, w001567, RingHom.mem_ker, ← hf]
    constructor
    · intro h0; rw [h0]; rfl
    · intro h0; exact Subtype.ext h0
  have : IsIntegrallyClosed (S.R ⧸ S.I) := S.normal
  have : IsIntegrallyClosed (Algebra.adjoin k (Set.range (S.v987712 y₀))) := IsIntegrallyClosed.of_equiv
    ((Ideal.quotEquivOfEq w441061.symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective hsurj).toRingEquiv)
  have hint : IsIntegral (Algebra.adjoin k (Set.range (S.v987712 y₀))) (y₀ i) := S.w757424 w408410 i
  have hfin : Module.finrank (adjoin k (Set.range (S.v987712 y₀))) Ω₀ = S.d ^ S.n := by
    rw [← relfinrank_top_right, ← htop]; exact S.w781681 hg
  have : FiniteDimensional (adjoin k (Set.range (S.v987712 y₀))) Ω₀ :=
    Module.finite_of_finrank_pos (by rw [hfin]; exact pow_pos (by have := S.two_le; omega) _)
  have w795580 : (minpoly (Algebra.adjoin k (Set.range (S.v987712 y₀))) (y₀ i)).natDegree ≤ S.d ^ S.n := by
    open IntermediateField.algebraAdjoinAdjoin in
    have w159613 := minpoly.isIntegrallyClosed_eq_field_fractions'
      (adjoin k (Set.range (S.v987712 y₀))) hint
    have h1 := minpoly.natDegree_le (A := adjoin k (Set.range (S.v987712 y₀))) (y₀ i)
    rw [w159613, (minpoly.monic hint).natDegree_map] at h1
    exact h1.trans hfin.le
  obtain ⟨Q, hQ, w308868, w544475⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (Polynomial.mem_lifts_of_surjective (f := f.toRingHom) hsurj _) (minpoly.monic hint)
  refine ⟨Q, w544475, w308868 ▸ w795580, ?_⟩
  rw [← hg, w001567, RingHom.mem_ker, w236280]
  have hc : (aeval (S.v987712 y₀) : S.R →ₐ[k] Ω₀).toRingHom =
      (algebraMap (Algebra.adjoin k (Set.range (S.v987712 y₀))) Ω₀).comp f.toRingHom :=
    RingHom.ext fun r => (hf r).symm
  rw [hc, ← Polynomial.eval₂_map, hQ, ← Polynomial.aeval_def, minpoly.aeval]

theorem w911863 {y : S.ι → Ω} (h : S.w662836 y) (i : S.ι) :
    IsIntegral (S.w397363 (S.v987712 y)) (y i) ∧
      (minpoly (S.w397363 (S.v987712 y)) (y i)).natDegree ≤ S.d ^ S.n := by
  obtain ⟨Q, w544475, w308868, hQ⟩ := S.w800338 i
  let g : S.R →ₐ[k] S.w397363 (S.v987712 y) := aeval fun j => ⟨S.v987712 y j, subset_adjoin _ _ ⟨j, rfl⟩⟩
  have hc : (aeval (S.v987712 y) : S.R →ₐ[k] Ω).toRingHom =
      (algebraMap (S.w397363 (S.v987712 y)) Ω).comp g.toRingHom := by
    have : (IsScalarTower.toAlgHom k (S.w397363 (S.v987712 y)) Ω).comp g = aeval (S.v987712 y) :=
      MvPolynomial.algHom_ext fun j => by simp [g]
    rw [← this]; rfl
  have h0 : Polynomial.aeval (y i) (Q.map g.toRingHom) = 0 := by
    have h1 := h hQ
    rw [w001567, RingHom.mem_ker, w236280, hc, ← Polynomial.eval₂_map] at h1
    rw [Polynomial.aeval_def]; exact h1
  have w295639 : (Q.map g.toRingHom).Monic := w544475.map _
  refine ⟨⟨_, w295639, by rwa [Polynomial.aeval_def] at h0⟩, ?_⟩
  have h2 := Polynomial.natDegree_le_natDegree (minpoly.min (S.w397363 (S.v987712 y)) (y i) w295639 h0)
  rw [w544475.natDegree_map] at h2
  exact h2.trans w308868

theorem w840654 (hS : S.w733139) (p : ℕ) (hp : p.Prime) (hpk : (p : k) = 0) : S.d ^ S.n < p := by
  obtain ⟨Ω₀, _, _, y₀, hg, htop⟩ := S.w211147
  have hT := hS p hp hpk Ω₀ y₀ hg
  have hint : ∀ x ∈ Set.range (fun j => y₀ (.inr j)),
      IsIntegral (adjoin k (Set.range fun i => y₀ (.inl i))) x := by
    rintro _ ⟨j, rfl⟩
    obtain ⟨χ, hχ, w277272⟩ := S.integral j
    let g : MvPolynomial (Fin S.n) k →ₐ[k] adjoin k (Set.range fun i => y₀ (.inl i)) :=
      aeval fun i => ⟨y₀ (.inl i), subset_adjoin _ _ ⟨i, rfl⟩⟩
    have hc : (aeval y₀ : S.R →ₐ[k] Ω₀).toRingHom.comp (rename Sum.inl : _ →ₐ[k] S.R).toRingHom =
        (algebraMap (adjoin k (Set.range fun i => y₀ (.inl i))) Ω₀).comp g.toRingHom := by
      have : (IsScalarTower.toAlgHom k (adjoin k (Set.range fun i => y₀ (.inl i))) Ω₀).comp g =
          (aeval y₀ : S.R →ₐ[k] Ω₀).comp (rename Sum.inl) :=
        MvPolynomial.algHom_ext fun i => by simp [g]
      exact RingHom.ext fun r => (DFunLike.congr_fun this r).symm
    have h0 : χ.eval₂ (rename Sum.inl : _ →ₐ[k] S.R).toRingHom (X (Sum.inr j)) ∈ w001567 k y₀ := by
      rw [hg]; exact w277272
    rw [w001567, RingHom.mem_ker] at h0
    have key := Polynomial.hom_eval₂ χ (rename Sum.inl : _ →ₐ[k] S.R).toRingHom
      (aeval y₀ : S.R →ₐ[k] Ω₀).toRingHom (X (Sum.inr j))
    have hx : (aeval y₀ : S.R →ₐ[k] Ω₀).toRingHom (X (Sum.inr j)) = y₀ (.inr j) := aeval_X _ _
    rw [hc, hx] at key
    refine ⟨χ.map g.toRingHom, hχ.map _, ?_⟩
    rw [Polynomial.eval₂_map, ← key]
    exact h0
  have hfd : FiniteDimensional (adjoin k (Set.range fun i => y₀ (.inl i)))
      (adjoin (adjoin k (Set.range fun i => y₀ (.inl i))) (Set.range fun j => y₀ (.inr j))) :=
    finiteDimensional_adjoin hint
  have w735962 : adjoin (adjoin k (Set.range fun i => y₀ (.inl i)))
      (Set.range fun j => y₀ (.inr j)) = ⊤ := by
    rw [eq_top_iff]
    have hle : S.w397363 y₀ ≤ (adjoin (adjoin k (Set.range fun i => y₀ (.inl i)))
        (Set.range fun j => y₀ (.inr j))).restrictScalars k := by
      rw [w397363, adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      rcases j with i | j
      · exact IntermediateField.algebraMap_mem _
          (⟨y₀ (.inl i), subset_adjoin _ _ ⟨i, rfl⟩⟩ : adjoin k (Set.range fun i => y₀ (.inl i)))
      · rw [SetLike.mem_coe, mem_restrictScalars]; exact subset_adjoin _ _ ⟨j, rfl⟩
    intro x _
    have hx : x ∈ S.w397363 y₀ := by rw [htop]; trivial
    exact hle hx
  have hpos := Module.finrank_pos (R := adjoin k (Set.range fun i => y₀ (.inl i)))
    (M := adjoin (adjoin k (Set.range fun i => y₀ (.inl i))) (Set.range fun j => y₀ (.inr j)))
  rw [w735962, IntermediateField.finrank_top', ← relfinrank_top_right, ← htop] at hpos
  calc S.d ^ S.n ≤ (adjoin k (Set.range fun i => y₀ (.inl i))).relfinrank (S.w397363 y₀) * S.d ^ S.n :=
        Nat.le_mul_of_pos_left _ hpos
    _ < p := hT

theorem w554880 (hS : S.w733139) {y : S.ι → Ω} (h : S.w662836 y) (i : S.ι) :
    IsSeparable (S.w397363 (S.v987712 y)) (y i) := by
  obtain ⟨hint, w795580⟩ := S.w911863 h i
  have hirr := minpoly.irreducible hint
  have hpos := minpoly.natDegree_pos hint
  have w895501 : (((minpoly (S.w397363 (S.v987712 y)) (y i)).natDegree : ℕ) : S.w397363 (S.v987712 y)) ≠ 0 := by
    intro h0
    have hdvd := (ringChar.spec (S.w397363 (S.v987712 y)) _).1 h0
    have hcp : CharP (S.w397363 (S.v987712 y)) (ringChar (S.w397363 (S.v987712 y))) := ringChar.charP _
    rcases CharP.char_is_prime_or_zero (S.w397363 (S.v987712 y)) (ringChar (S.w397363 (S.v987712 y))) with hp | hp
    · have hpk : ((ringChar (S.w397363 (S.v987712 y)) : ℕ) : k) = 0 := by
        apply (algebraMap k (S.w397363 (S.v987712 y))).injective
        rw [map_natCast, map_zero]; exact ringChar.Nat.cast_ringChar
      have h3 := S.w840654 hS _ hp hpk
      have h4 := Nat.le_of_dvd hpos hdvd
      omega
    · rw [hp, zero_dvd_iff] at hdvd; omega
  unfold IsSeparable
  rw [Polynomial.separable_iff_derivative_ne_zero hirr]
  intro hd
  have h5 := congrArg (fun q => q.coeff ((minpoly (S.w397363 (S.v987712 y)) (y i)).natDegree - 1)) hd
  simp only [Polynomial.coeff_derivative, Polynomial.coeff_zero] at h5
  rw [← Nat.cast_succ, Nat.sub_add_cancel hpos, (minpoly.monic hint).coeff_natDegree, one_mul,
    Nat.succ_eq_add_one, Nat.sub_add_cancel hpos] at h5
  exact w895501 h5

omit [IsAlgClosed k] in
theorem w828460 {K : Type} [Field K] [Algebra K Ω] (A : IntermediateField k Ω)
    (hA : ∀ a ∈ A, IsSeparable K a) {x : Ω} (hx : IsSeparable A x) : IsSeparable K x := by
  let φ : A →+* separableClosure K Ω := (algebraMap A Ω).codRestrict (separableClosure K Ω)
    (fun a => mem_separableClosure_iff.2 (hA a a.2))
  have h0 : Polynomial.aeval x ((minpoly A x).map φ) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hc : (algebraMap (separableClosure K Ω) Ω).comp φ = algebraMap A Ω :=
      RingHom.ext fun _ => rfl
    rw [hc, ← Polynomial.aeval_def, minpoly.aeval]
  have hE : IsSeparable (separableClosure K Ω) x :=
    (Polynomial.Separable.map hx (f := φ)).of_dvd (minpoly.dvd _ x h0)
  exact IsSeparable.of_algebra_isSeparable_of_isSeparable K hE

include hS
theorem w098043 {y : S.ι → Ω} (h : S.w662836 y) (l : ℕ) (i) : IsSeparable (S.w397363 (S.v987712^[l] y)) (y i) ∧
    (minpoly (S.w397363 (S.v987712 y)) (y i)).natDegree ≤ S.d ^ S.n := by
  refine ⟨?_, (S.w911863 h i).2⟩
  induction l generalizing y i with
  | zero =>
    show IsSeparable (S.w397363 y) (y i)
    exact isSeparable_algebraMap (⟨y i, subset_adjoin _ _ ⟨i, rfl⟩⟩ : S.w397363 y)
  | succ l ih =>
    rw [Function.iterate_succ_apply]
    refine w828460 (S.w397363 (S.v987712 y)) (fun a ha => ?_) (S.w554880 hS h i)
    have hle : S.w397363 (S.v987712 y) ≤
        (separableClosure (S.w397363 (S.v987712^[l] (S.v987712 y))) Ω).restrictScalars k := by
      rw [w397363, adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      exact mem_separableClosure_iff.2 (ih h.v987712 j)
    exact mem_separableClosure_iff.1 (hle ha)
omit [IsAlgClosed k] hS in
theorem w567565 {Ω' : Type} [Field Ω'] [Algebra k Ω'] (φ : Ω →ₐ[k] Ω') (y : S.ι → Ω) (l : ℕ) :
    S.v987712^[l] (φ ∘ y) = φ ∘ S.v987712^[l] y := by
  induction l generalizing y with
  | zero => rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
    congr 1
    funext i
    exact DFunLike.congr_fun (MvPolynomial.comp_aeval y φ).symm (S.F i)

omit [IsAlgClosed k] hS in
theorem w253282 (y : S.ι → Ω) (l : ℕ) : S.w397363 (S.v987712^[l] y) ≤ S.w397363 y := by
  induction l generalizing y with
  | zero => exact le_rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply]
    refine (ih (S.v987712 y)).trans ?_
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ⟨i, rfl⟩
    have hm : S.v987712 y i ∈ Algebra.adjoin k (Set.range y) := by
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨S.F i, rfl⟩
    exact IntermediateField.algebra_adjoin_le_adjoin k _ hm

theorem w770642 [IsAlgClosed Ω] {y : S.ι → Ω} (h : S.w662836 y) (l : ℕ) :
    {y' | w001567 k y' = w001567 k y ∧ S.v987712^[l] y' = S.v987712^[l] y}.ncard = (S.w397363 (S.v987712^[l] y)).relfinrank (S.w397363 y) := by
  classical
  have hK := S.w253282 y l
  set K := S.w397363 (S.v987712^[l] y) with w423438
  have hsep : ∀ i, IsSeparable K (y i) := fun i => (S.w098043 hS h l i).1
  have key := w955610.D.w770642 (k := K) (Ω := Ω) y hsep
  have w181343 : {y' | w001567 k y' = w001567 k y ∧ S.v987712^[l] y' = S.v987712^[l] y} =
      {y' | ∃ τ : Ω ≃ₐ[K] Ω, y' = τ ∘ y} := by
    ext y'
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨τ, hτ⟩ := w955610.D.v905798 h1.symm
      have e : (⇑(τ : Ω →ₐ[k] Ω) ∘ y) = y' := hτ
      have h3 := S.w567565 (τ : Ω →ₐ[k] Ω) y l
      rw [e, h2] at h3
      have hz : ∀ i, τ (S.v987712^[l] y i) = S.v987712^[l] y i := fun i => (congrFun h3 i).symm
      let M : IntermediateField k Ω :=
        (AlgHom.equalizer (τ : Ω →ₐ[k] Ω) (AlgHom.id k Ω)).toIntermediateField
          (fun x hx => by
            have hx' : τ x = x := hx
            show τ x⁻¹ = x⁻¹
            rw [map_inv₀, hx'])
      have hKM : K ≤ M := by
        refine IntermediateField.adjoin_le_iff.mpr ?_
        rintro _ ⟨i, rfl⟩
        exact hz i
      refine ⟨{ τ with commutes' := fun c => hKM c.2 }, ?_⟩
      rw [← hτ]
      rfl
    · rintro ⟨τ, rfl⟩
      let w671502 : Ω →ₐ[k] Ω := ((τ.restrictScalars k : Ω ≃ₐ[k] Ω) : Ω →ₐ[k] Ω)
      have ev : ∀ P : S.R, aeval (⇑w671502 ∘ y) P = w671502 (aeval y P) := fun P =>
        DFunLike.congr_fun (MvPolynomial.comp_aeval y w671502).symm P
      refine ⟨?_, ?_⟩
      · ext P
        change aeval (⇑w671502 ∘ y) P = 0 ↔ aeval y P = 0
        rw [ev]
        exact map_eq_zero_iff w671502 (RingHom.injective (w671502 : Ω →+* Ω))
      · change S.v987712^[l] (⇑w671502 ∘ y) = S.v987712^[l] y
        rw [S.w567565 w671502 y l]
        funext i
        exact τ.commutes ⟨S.v987712^[l] y i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩
  rw [w181343, key, IntermediateField.relfinrank_eq_finrank_of_le hK,
    ← IntermediateField.extendScalars_adjoin (S := Set.range y) hK]
  rfl
theorem w488011 (p : ℕ) (hp : p.Prime) (h0 : (p : k) = 0) : S.d ^ S.n < p := by
  obtain ⟨Ω', _, _, y, hy, -⟩ := S.w211147
  have ht := hS p hp h0 Ω' y hy
  set A := adjoin k (Set.range fun i => y (.inl i)) with hA
  have hle : A ≤ S.w397363 y :=
    adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact subset_adjoin _ _ ⟨_, rfl⟩)
  have heq : extendScalars hle = adjoin A (Set.range fun j => y (.inr j)) := by
    apply restrictScalars_injective k
    rw [extendScalars_restrictScalars, adjoin_adjoin_left, w593071.w397363]
    congr 1
    ext x
    simp [Sum.exists]
  have hint : ∀ x ∈ Set.range (fun j => y (.inr j)), IsIntegral A x := by
    rintro _ ⟨j, rfl⟩
    obtain ⟨χ, hχ, hmem⟩ := S.integral j
    rw [← hy] at hmem
    let φ : MvPolynomial (Fin S.n) k →+* A :=
      (aeval fun i => (⟨y (.inl i), subset_adjoin _ _ ⟨i, rfl⟩⟩ : A)).toRingHom
    refine ⟨χ.map φ, hχ.map φ, ?_⟩
    have h1 : (aeval y : S.R →ₐ[k] Ω').toRingHom
        (χ.eval₂ (rename Sum.inl : _ →ₐ[k] _).toRingHom (X (Sum.inr j))) = 0 :=
      RingHom.mem_ker.1 hmem
    rw [Polynomial.hom_eval₂] at h1
    rw [Polynomial.eval₂_map]
    convert h1 using 2
    · apply MvPolynomial.ringHom_ext
      · intro r
        simp [φ]
      · intro i
        simp [φ]
    · simp
  have : FiniteDimensional A (extendScalars hle) := by
    rw [heq]
    exact finiteDimensional_adjoin hint
  have hpos : 0 < A.relfinrank (S.w397363 y) := by
    rw [relfinrank_eq_finrank_of_le hle]
    exact Module.finrank_pos
  calc S.d ^ S.n ≤ A.relfinrank (S.w397363 y) * S.d ^ S.n := Nat.le_mul_of_pos_left _ hpos
    _ < p := ht

theorem w245305 {K : IntermediateField k Ω} (E : IntermediateField k Ω)
    (G : IntermediateField K Ω) (hle : ∀ a ∈ E, a ∈ G) {x : Ω} (hx : IsIntegral E x) :
    (minpoly G x).natDegree ≤ (minpoly E x).natDegree := by
  let f : E →+* G :=
    { toFun := fun a => ⟨a, hle a a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hm := minpoly.monic hx
  have hf : (algebraMap G Ω).comp f = algebraMap E Ω := RingHom.ext fun _ => rfl
  have hq : Polynomial.aeval x ((minpoly E x).map f) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hf]
    exact minpoly.aeval E x
  have w895189 : IsIntegral G x := ⟨_, hm.map f, hq⟩
  calc (minpoly G x).natDegree ≤ ((minpoly E x).map f).natDegree :=
        Polynomial.Monic.natDegree_le_of_dvd (minpoly.monic w895189) (hm.map f).ne_zero
          (minpoly.dvd G x hq)
    _ = (minpoly E x).natDegree := hm.natDegree_map f

theorem w176063 (σ : Ω →ₐ[k] Ω) (y : S.ι → Ω) (j : ℕ) :
    S.v987712^[j] (fun a => σ (y a)) = fun a => σ (S.v987712^[j] y a) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    funext a
    show aeval (fun b => σ (S.v987712^[j] y b)) (S.F a) = σ (aeval (S.v987712^[j] y) (S.F a))
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]

theorem w134839 [IsAlgClosed Ω] (j : ℕ) {z w : S.ι → Ω} (hw : S.w662836 w)
    (hwz : S.v987712^[j] w = z) (i : S.ι) {x : Ω}
    (hx : Polynomial.aeval x (minpoly (S.w397363 z) (w i)) = 0) :
    ∃ w', S.w662836 w' ∧ S.v987712^[j] w' = z ∧ w' i = x := by
  have hsep := (S.w098043 hS hw j i).1
  rw [hwz] at hsep
  have hint := hsep.isIntegral
  have w159613 : minpoly (S.w397363 z) x = minpoly (S.w397363 z) (w i) :=
    (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) hx (minpoly.monic hint)).symm
  have key : ∀ (a : Ω) (P : MvPolynomial Unit (S.w397363 z)), aeval (fun _ => a) P =
      Polynomial.aeval a (aeval (fun _ => (Polynomial.X : Polynomial (S.w397363 z))) P) := by
    intro a P
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    simp
  have hidl : w001567 (S.w397363 z) (fun _ : Unit => w i) = w001567 (S.w397363 z) (fun _ : Unit => x) := by
    ext P
    simp only [w001567, RingHom.mem_ker]
    rw [key, key, ← minpoly.dvd_iff, ← minpoly.dvd_iff, w159613]
  obtain ⟨τ, hτ⟩ := w955610.D.v905798 hidl
  let σ : Ω →ₐ[k] Ω := τ.toAlgHom.restrictScalars k
  refine ⟨fun a => σ (w a), ?_, ?_, congrFun hτ ()⟩
  · intro P hP
    have h1 : aeval w P = 0 := RingHom.mem_ker.1 (hw hP)
    show aeval (fun a => σ (w a)) P = 0
    rw [← MvPolynomial.comp_aeval, AlgHom.comp_apply, h1, map_zero]
  · rw [S.w176063 hS σ w j, hwz]
    funext a
    exact τ.commutes ⟨z a, subset_adjoin _ _ ⟨a, rfl⟩⟩

theorem w842513 [IsAlgClosed Ω] {z : S.ι → Ω} (j : ℕ) :
    ∃ G : IntermediateField (S.w397363 z) Ω, FiniteDimensional (S.w397363 z) G ∧
      IsGalois (S.w397363 z) G ∧ ((Module.finrank (S.w397363 z) G : ℕ) : S.w397363 z) ≠ 0 ∧
        ∀ w, S.w662836 w → S.v987712^[j] w = z → ∀ i, w i ∈ G := by
  induction j with
  | zero =>
    refine ⟨⊥, inferInstance, inferInstance, by simp, ?_⟩
    intro w _ hwz i
    have w542335 : w = z := hwz
    exact IntermediateField.mem_bot.2
      ⟨⟨w i, by rw [w542335]; exact subset_adjoin _ _ ⟨i, rfl⟩⟩, rfl⟩
  | succ j ih =>
    obtain ⟨G, hfin, w779677, w795580, hmem⟩ := ih
    have := hfin
    have := w779677
    have hT := S.w467770 (j + 1) z
    set s : Set Ω := ⋃ w ∈ {y | S.w662836 y ∧ S.v987712^[j + 1] y = z}, Set.range w with hs
    have w827350 : s.Finite := hT.biUnion fun w _ => Set.finite_range w
    have w387345 : ∀ x, x ∈ s ↔ ∃ w, (S.w662836 w ∧ S.v987712^[j + 1] w = z) ∧ ∃ i, w i = x := by
      intro x
      simp [hs]
    have hsep : ∀ x ∈ s, IsSeparable (S.w397363 z) x := by
      intro x hx
      obtain ⟨w, ⟨hw, hwz⟩, i, rfl⟩ := (w387345 x).1 hx
      have := (S.w098043 hS hw (j + 1) i).1
      rwa [hwz] at this
    set P : Polynomial (S.w397363 z) := ∏ x ∈ w827350.toFinset, minpoly (S.w397363 z) x with w799076
    have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun x hx =>
      minpoly.ne_zero (hsep x (w827350.mem_toFinset.1 hx)).isIntegral
    set H := adjoin (S.w397363 z) (P.rootSet Ω) with hH
    have : Polynomial.IsSplittingField (S.w397363 z) H P :=
      adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
    have : FiniteDimensional (S.w397363 z) H := Polynomial.IsSplittingField.finiteDimensional H P
    have w432456 : ∀ y ∈ P.rootSet Ω, ∃ x ∈ s, Polynomial.aeval y (minpoly (S.w397363 z) x) = 0 := by
      intro y hy
      rw [Polynomial.mem_rootSet, w799076, map_prod] at hy
      obtain ⟨x, hx, h⟩ := Finset.prod_eq_zero_iff.1 hy.2
      exact ⟨x, w827350.mem_toFinset.1 hx, h⟩
    have : Algebra.IsSeparable (S.w397363 z) H :=
      (isSeparable_adjoin_iff_isSeparable (S.w397363 z) _).2 fun y hy => by
        obtain ⟨x, hx, hyx⟩ := w432456 y hy
        have hi := (hsep x hx).isIntegral
        have : minpoly (S.w397363 z) y = minpoly (S.w397363 z) x :=
          (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hi) hyx (minpoly.monic hi)).symm
        unfold IsSeparable
        rw [this]
        exact hsep x hx
    have : Normal (S.w397363 z) H := Normal.of_isSplittingField P
    have : IsGalois (S.w397363 z) H := ⟨⟩
    have w964920 : ∀ p : ℕ, p.Prime → (p : S.w397363 z) = 0 → ∀ x ∈ P.rootSet Ω,
        (minpoly G x).natDegree < p := by
      intro p hp hp0 y hy
      have hpk : (p : k) = 0 := by
        apply (algebraMap k (S.w397363 z)).injective
        rw [map_natCast, hp0, map_zero]
      obtain ⟨x, hx, hyx⟩ := w432456 y hy
      obtain ⟨w, ⟨hw, hwz⟩, i, rfl⟩ := (w387345 x).1 hx
      obtain ⟨w', hw', w542335, rfl⟩ := S.w134839 hS (j + 1) hw hwz i hyx
      have happ : S.w662836 (S.v987712 w') := hw'.v987712
      have hE : ∀ a ∈ S.w397363 (S.v987712 w'), a ∈ G := by
        intro a ha
        refine (adjoin_le_iff.2 ?_ : S.w397363 (S.v987712 w') ≤ G.restrictScalars k) ha
        rintro _ ⟨b, rfl⟩
        exact hmem _ happ (by rw [← Function.iterate_succ_apply]; exact w542335) b
      have hs1 := S.w098043 hS hw' 1 i
      have hint : IsIntegral (S.w397363 (S.v987712 w')) (w' i) := hs1.1.isIntegral
      calc (minpoly G (w' i)).natDegree
          ≤ (minpoly (S.w397363 (S.v987712 w')) (w' i)).natDegree := S.w245305 hS _ G hE hint
        _ ≤ S.d ^ S.n := hs1.2
        _ < p := S.w488011 hS p hp hpk
    refine ⟨G ⊔ H, inferInstance, inferInstance,
      w955610.D.w494595 G (G ⊔ H) (P.rootSet Ω) rfl w795580 w964920, ?_⟩
    intro w hw hwz i
    apply (le_sup_right : H ≤ G ⊔ H)
    apply subset_adjoin
    rw [Polynomial.mem_rootSet]
    refine ⟨hP0, ?_⟩
    rw [w799076, map_prod]
    exact Finset.prod_eq_zero (w827350.mem_toFinset.2 ((w387345 _).2 ⟨w, ⟨hw, hwz⟩, i, rfl⟩))
      (minpoly.aeval _ _)


theorem w196243 [IsAlgClosed Ω] (l : ℕ) {z : S.ι → Ω} (hz : S.w662836 z) : ∃ (M : IntermediateField k Ω) (h : S.w397363 z ≤ M),
    IsGalois (S.w397363 z) (extendScalars h) ∧ (((S.w397363 z).relfinrank M : ℕ) : k) ≠ 0 ∧
      ∀ w, S.w662836 w → S.v987712^[l] w = z → S.w397363 w ≤ M := by
  obtain ⟨G, hfin, w779677, w795580, hmem⟩ := S.w842513 hS (z := z) l
  have h : S.w397363 z ≤ G.restrictScalars k := fun a ha => G.algebraMap_mem ⟨a, ha⟩
  have he : extendScalars h = G :=
    restrictScalars_injective k (extendScalars_restrictScalars h)
  refine ⟨G.restrictScalars k, h, by rw [he]; exact w779677, ?_, ?_⟩
  · rw [relfinrank_eq_finrank_of_le h, he]
    intro h0
    apply w795580
    rw [← map_natCast (algebraMap k (S.w397363 z)), h0, map_zero]
  · intro w hw hwz
    exact adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact hmem w hw hwz i)
theorem w957133 (y : S.ι → Ω) : S.w397363 (S.v987712 y) ≤ S.w397363 y := by
  refine IntermediateField.adjoin_le_iff.mpr ?_
  rintro _ ⟨i, rfl⟩
  have hm : aeval y (S.F i) ∈ Algebra.adjoin k (Set.range y) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨S.F i, rfl⟩
  exact IntermediateField.algebra_adjoin_le_adjoin k _ hm
theorem w185732 (l : ℕ) {y : S.ι → Ω} (h : S.w662836 y) :
    S.w662836 (S.v987712^[l] y) ∧ (S.v893965 (S.v987712^[l] y) ↔ S.v893965 y) := by
  induction l generalizing y with
  | zero => exact ⟨h, Iff.rfl⟩
  | succ l ih =>
    rw [Function.iterate_succ_apply]
    obtain ⟨h1, h2⟩ := ih h.v987712
    exact ⟨h1, h2.trans (S.w906702 h)⟩
theorem w742578 (l : ℕ) {y : S.ι → Ω} (h : S.v893965 y) :
    S.w397363 (S.v987712^[l] y) ≤ S.w397363 y ∧
      (S.w397363 (S.v987712^[l] y)).relfinrank (S.w397363 y) = S.d ^ (l * S.n) := by
  induction l generalizing y with
  | zero => simp [IntermediateField.relfinrank_self]
  | succ l ih =>
    have hon : S.w662836 y := le_of_eq (show w001567 k y = S.I from h).symm
    have hg : S.v893965 (S.v987712 y) := (S.w906702 hon).mpr h
    obtain ⟨h1, h2⟩ := ih hg
    have h3 := S.w957133 hS y
    rw [Function.iterate_succ_apply]
    refine ⟨h1.trans h3, ?_⟩
    rw [← IntermediateField.relfinrank_mul_relfinrank h1 h3, h2, S.w781681 h]
    ring
theorem w401179 [IsAlgClosed Ω] (l : ℕ) {z : S.ι → Ω} (hz : S.w662836 z) :
    ∃ y, S.w662836 y ∧ S.v987712^[l] y = z := by
  induction l generalizing z with
  | zero => exact ⟨z, hz, rfl⟩
  | succ l ih =>
    obtain ⟨w, hw, rfl⟩ := S.w069986 hz
    obtain ⟨y, hy, rfl⟩ := ih hw
    exact ⟨y, hy, Function.iterate_succ_apply' _ _ _⟩
theorem w986397 [IsAlgClosed Ω] (l : ℕ) {z : S.ι → Ω} (hz : S.v893965 z) :
    {y | S.w662836 y ∧ S.v987712^[l] y = z}.ncard = S.d ^ (l * S.n) := by
  obtain ⟨y, hy, rfl⟩ := S.w401179 hS l (le_of_eq (show w001567 k z = S.I from hz).symm)
  have hg : S.v893965 y := (S.w185732 hS l hy).2.mp hz
  have w181343 : {y' | S.w662836 y' ∧ S.v987712^[l] y' = S.v987712^[l] y} =
      {y' | w001567 k y' = w001567 k y ∧ S.v987712^[l] y' = S.v987712^[l] y} := by
    ext y'
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      have hz' : S.v893965 (S.v987712^[l] y') := by rw [h2]; exact hz
      have hg' : S.v893965 y' := (S.w185732 hS l h1).2.mp hz'
      exact (show w001567 k y' = S.I from hg').trans (show w001567 k y = S.I from hg).symm
    · rintro ⟨h1, h2⟩
      exact ⟨le_of_eq (h1.trans (show w001567 k y = S.I from hg)).symm, h2⟩
  rw [w181343, S.w770642 hS hy l, (S.w742578 hS l hg).2]
omit hS in
theorem w047629 {K : Type} [Field K] (O : ValuationSubring K) (a : K) :
    O.valuation a < 1 ↔ a = 0 ∨ a⁻¹ ∉ O := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · have ha' : a⁻¹ ≠ 0 := inv_ne_zero ha
    simp only [ha, false_or]
    rw [← O.valuation_le_one_iff a⁻¹, not_le, O.valuation.one_lt_val_iff ha', inv_inv]
omit hS in
theorem w641910 {K L : Type} [Field K] [Field L] (f : K →+* L) {O₁ : ValuationSubring K}
    {O₂ : ValuationSubring L} (hO : O₂.comap f = O₁) (a : K) :
    O₂.valuation (f a) < 1 ↔ O₁.valuation a < 1 := by
  have hm : ∀ b, f b ∈ O₂ ↔ b ∈ O₁ := fun b => by rw [← hO]; rfl
  rw [w047629, w047629, ← map_inv₀, hm, map_eq_zero_iff f f.injective]
omit hS in
theorem w988125 {Ω₁ Ω₂ : Type} [Field Ω₁] [Algebra k Ω₁] [Field Ω₂] [Algebra k Ω₂]
    (f : Ω₁ →ₐ[k] Ω₂) (y : S.ι → Ω₁) (P : S.R) : aeval (f ∘ y) P = f (aeval y P) := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]; rfl
omit hS in
theorem w628335 {Ω₁ Ω₂ : Type} [Field Ω₁] [Algebra k Ω₁] [Field Ω₂] [Algebra k Ω₂]
    (f : Ω₁ →ₐ[k] Ω₂) (y : S.ι → Ω₁) : w001567 k (f ∘ y) = w001567 k y := by
  ext P
  simp only [w001567, RingHom.mem_ker]
  rw [S.w988125 f y P]
  exact map_eq_zero_iff f f.toRingHom.injective
omit hS in
theorem w715540 {Ω₁ Ω₂ : Type} [Field Ω₁] [Algebra k Ω₁] [Field Ω₂] [Algebra k Ω₂]
    (f : Ω₁ →ₐ[k] Ω₂) (l : ℕ) (y : S.ι → Ω₁) : S.v987712^[l] (f ∘ y) = f ∘ S.v987712^[l] y := by
  have h1 : ∀ y : S.ι → Ω₁, S.v987712 (f ∘ y) = f ∘ S.v987712 y := fun y => by
    funext i; exact S.w988125 f y (S.F i)
  induction l generalizing y with
  | zero => rfl
  | succ l ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, h1, ih]
omit hS in
theorem w945987 {Ω₁ Ω₂ : Type} [Field Ω₁] [Algebra k Ω₁] [Field Ω₂] [Algebra k Ω₂]
    (f : Ω₁ →ₐ[k] Ω₂) {O₁ : ValuationSubring Ω₁} {O₂ : ValuationSubring Ω₂}
    (hO : O₂.comap f.toRingHom = O₁) {y : S.ι → Ω₁} {D : Ideal S.R} (h : w082618 O₁ y D) :
    w082618 O₂ (f ∘ y) D := by
  have hm : ∀ b, f b ∈ O₂ ↔ b ∈ O₁ := fun b => by rw [← hO]; rfl
  refine ⟨fun c => ?_, fun i => (hm _).2 (h.2.1 i), fun P => ?_⟩
  · rw [← f.commutes]; exact (hm _).2 (h.1 c)
  · rw [h.2.2 P, S.w988125 f y P]
    exact (w641910 f.toRingHom hO _).symm
omit hS in
theorem w224596 (l : ℕ) {y : S.ι → Ω} (hy : S.v893965 y) : S.v893965 (S.v987712^[l] y) := by
  induction l generalizing y with
  | zero => exact hy
  | succ l ih =>
    rw [Function.iterate_succ_apply]
    exact ih ((S.w906702 hy.ge).2 hy)
theorem w584901 {Ω₁ Ω₂ : Type} [Field Ω₁] [Algebra k Ω₁] [IsAlgClosed Ω₁] [Field Ω₂]
    [Algebra k Ω₂] [IsAlgClosed Ω₂] (f : Ω₁ →ₐ[k] Ω₂) {O₁ : ValuationSubring Ω₁}
    {O₂ : ValuationSubring Ω₂} (hO : O₂.comap f.toRingHom = O₁) (l : ℕ) {y : S.ι → Ω₁}
    (hy : S.v893965 y) : (S.w305471 O₂ l (f ∘ y)).ncard = (S.w305471 O₁ l y).ncard := by
  have hinj : Function.Injective fun y' : S.ι → Ω₁ => (f ∘ y' : S.ι → Ω₂) :=
    fun a b hab => funext fun i => f.toRingHom.injective (congrFun hab i)
  have hz : S.v893965 (S.v987712^[l] y) := S.w224596 l hy
  have hz' : S.v893965 (f ∘ S.v987712^[l] y) := (S.w628335 f _).trans hz
  have c₁ := S.w986397 hS l hz
  have c₂ := S.w986397 hS l hz'
  have hsub : (fun y' : S.ι → Ω₁ => (f ∘ y' : S.ι → Ω₂)) ''
      {y' | S.w662836 y' ∧ S.v987712^[l] y' = S.v987712^[l] y} ⊆
        {y' | S.w662836 y' ∧ S.v987712^[l] y' = f ∘ S.v987712^[l] y} := by
    rintro _ ⟨y', ⟨h1, h2⟩, rfl⟩
    exact ⟨by unfold w662836; rw [S.w628335]; exact h1, by rw [S.w715540, h2]⟩
  have w700341 := S.w467770 l (f ∘ S.v987712^[l] y)
  have heq := Set.eq_of_subset_of_ncard_le hsub
    (by rw [Set.ncard_image_of_injective _ hinj, c₁, c₂]) w700341
  have w752278 : S.w305471 O₂ l (f ∘ y) =
      (fun y' : S.ι → Ω₁ => (f ∘ y' : S.ι → Ω₂)) '' S.w305471 O₁ l y := by
    ext w
    constructor
    · rintro ⟨w247127, w187560, w850106⟩
      have : w ∈ {y' | S.w662836 y' ∧ S.v987712^[l] y' = f ∘ S.v987712^[l] y} :=
        ⟨w247127, by rw [w187560, S.w715540]⟩
      rw [← heq] at this
      obtain ⟨y', ⟨h1, h2⟩, rfl⟩ := this
      refine ⟨y', ⟨h1, h2, fun i => ?_⟩, rfl⟩
      have := w850106 i
      simp only [Function.comp_apply] at this
      rw [← map_sub] at this
      exact (w641910 f.toRingHom hO _).1 this
    · rintro ⟨y', ⟨h1, h2, h3⟩, rfl⟩
      refine ⟨by unfold w662836; rw [S.w628335]; exact h1,
        by rw [S.w715540, S.w715540, h2], fun i => ?_⟩
      simp only [Function.comp_apply]
      rw [← map_sub]
      exact (w641910 f.toRingHom hO _).2 (h3 i)
  rw [w752278, Set.ncard_image_of_injective _ hinj]
omit hS in
theorem w387384 {Ω₁ : Type} [Field Ω₁] [Algebra k Ω₁] (T : Subalgebra k Ω₁)
    (w : S.ι → Ω₁) (hw : ∀ i, w i ∈ T) (P : S.R) : aeval w P ∈ T := by
  induction P using MvPolynomial.induction_on
  next c => simp
  next p q hp hq => simpa using T.add_mem hp hq
  next p i hp => simpa using T.mul_mem hp (hw i)
omit hS in
theorem w124737 {Ω₁ : Type} [Field Ω₁] [Algebra k Ω₁] (T : Subalgebra k Ω₁) (l : ℕ)
    (w : S.ι → Ω₁) (hw : ∀ i, w i ∈ T) (i : S.ι) : S.v987712^[l] w i ∈ T := by
  induction l generalizing w with
  | zero => exact hw i
  | succ l ih =>
    rw [Function.iterate_succ_apply]
    exact ih _ fun j => S.w387384 T w hw (S.F j)
omit hS in
theorem w646553 {Ω₁ : Type} [Field Ω₁] [Algebra k Ω₁] (O : ValuationSubring Ω₁)
    (hO : Over k O) (l : ℕ) {w : S.ι → Ω₁} (hw : S.w662836 w) (h : ∀ i, S.v987712^[l] w i ∈ O) (i : S.ι) :
    w i ∈ O := by
  let T : Subalgebra k Ω₁ := { O.toSubring with algebraMap_mem' := hO }
  induction l generalizing w i with
  | zero => exact h i
  | succ l ih =>
    have h1 : ∀ j, S.v987712 w j ∈ O := fun j =>
      ih (w := S.v987712 w) (i := j) hw.v987712 (by simpa [Function.iterate_succ_apply] using h)
    refine (w955610.D.w466619 _ _).1 (S.w757424 hw i) O fun a ha => ?_
    have hle : Algebra.adjoin k (Set.range (S.v987712 w)) ≤ T :=
      Algebra.adjoin_le (by rintro _ ⟨j, rfl⟩; exact h1 j)
    exact hle ha
theorem w530853 {Ω₁ : Type} [Field Ω₁] [Algebra k Ω₁] [IsAlgClosed Ω₁] (l : ℕ)
    {y : S.ι → Ω₁} (hy : S.v893965 y) {D : Ideal S.R} {O O' : ValuationSubring Ω₁} (hO : w082618 O y D)
    (w494166 : w082618 O' y D) : (S.w305471 O' l y).ncard ≤ (S.w305471 O l y).ncard := by
  classical
  let w879198 : Subalgebra k Ω₁ := (aeval y : S.R →ₐ[k] Ω₁).range
  let R : Subring Ω₁ := w879198.toSubring
  have hyR : ∀ i, y i ∈ w879198 := fun i => ⟨X i, by simp⟩
  have : IsIntegrallyClosed R := by
    have := S.normal
    have e : (S.R ⧸ S.I) ≃+* (aeval y : S.R →ₐ[k] Ω₁).toRingHom.range :=
      (Ideal.quotEquivOfEq (show S.I = RingHom.ker (aeval y : S.R →ₐ[k] Ω₁) from hy.symm)).trans
        (RingHom.quotientKerEquivRange _)
    have := IsIntegrallyClosed.of_equiv e
    exact this
  have w298347 : ∀ (V : ValuationSubring Ω₁), w082618 V y D → ∀ b ∈ w879198, b ∈ V := by
    intro V hV b hb
    obtain ⟨P, rfl⟩ := (AlgHom.mem_range _).1 hb
    exact S.w387384 ({ V.toSubring with algebraMap_mem' := hV.1 } : Subalgebra k Ω₁)
      y hV.2.1 P
  let A := integralClosure R Ω₁
  have w030833 : ∀ (V : ValuationSubring Ω₁), w082618 V y D → ∀ a : A, (a : Ω₁) ∈ V := by
    intro V hV a
    exact (w955610.D.w466619 w879198 a).1 a.2 V (w298347 V hV)
  obtain ⟨K, _, _, ρ, -, -, w401770, w538380⟩ := w955610.D.v711957 O hO.1
  have := w538380 ‹_›
  obtain ⟨K', _, _, ρ', -, -, w475158, -⟩ := w955610.D.v711957 O' w494166.1
  let ι : A →+* O :=
    { toFun := fun a => ⟨a, w030833 O hO a⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let ι' : A →+* O' :=
    { toFun := fun a => ⟨a, w030833 O' w494166 a⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let ξ : A →+* K := ρ.comp ι
  let w005195 : A →+* K' := ρ'.comp ι'
  have hξ : ∀ a b : A, ξ a = ξ b ↔ O.valuation ((a : Ω₁) - b) < 1 := by
    intro a b
    rw [← sub_eq_zero, ← map_sub]
    exact w401770 (ι (a - b))
  have w474137 : ∀ a b : A, w005195 a = w005195 b ↔ O'.valuation ((a : Ω₁) - b) < 1 := by
    intro a b
    rw [← sub_eq_zero, ← map_sub]
    exact w475158 (ι' (a - b))
  have w441061 : ∀ r : R, ξ (algebraMap R A r) = 0 ↔ w005195 (algebraMap R A r) = 0 := by
    intro r
    obtain ⟨P, hP⟩ := (AlgHom.mem_range _).1 r.2
    have e1 := w401770 (ι (algebraMap R A r))
    have e2 := w475158 (ι' (algebraMap R A r))
    have c1 := (hO.2.2 P).symm
    have c2 := (w494166.2.2 P)
    rw [hP] at c1 c2
    exact e1.trans (c1.trans (c2.trans e2.symm))
  let Q' : Ideal A := RingHom.ker w005195
  have hQ' : Q'.IsPrime := RingHom.ker_isPrime w005195
  let p : Ideal R := Q'.comap (algebraMap R A)
  let w223330 : R →+* K := ξ.comp (algebraMap R A)
  have hp : ∀ r, r ∈ p ↔ w223330 r = 0 := fun r => by
    show w005195 (algebraMap R A r) = 0 ↔ _
    exact (w441061 r).symm
  let w010263 : (R ⧸ p) →+* K := Ideal.Quotient.lift p w223330 fun r hr => (hp r).1 hr
  let : Algebra (R ⧸ p) K := w010263.toAlgebra
  have : FaithfulSMul (R ⧸ p) K := by
    rw [faithfulSMul_iff_algebraMap_injective]
    refine (injective_iff_map_eq_zero w010263).2 fun c hc => ?_
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
    exact Ideal.Quotient.eq_zero_iff_mem.2 ((hp r).2 hc)
  have : FaithfulSMul (R ⧸ p) (A ⧸ Q') :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 Ideal.algebraMap_quotient_injective
  have : Algebra.IsIntegral (R ⧸ p) (A ⧸ Q') := Algebra.IsIntegral.quotient
  have : p.IsPrime := Ideal.IsPrime.comap _
  have : IsDomain (R ⧸ p) := Ideal.Quotient.isDomain p
  have : IsDomain (A ⧸ Q') := Ideal.Quotient.isDomain Q'
  have : Module.IsTorsionFree (R ⧸ p) (A ⧸ Q') := FaithfulSMul.to_isTorsionFree (R ⧸ p) (A ⧸ Q')
  have : Module.IsTorsionFree (R ⧸ p) K := FaithfulSMul.to_isTorsionFree (R ⧸ p) K
  have : Algebra.IsAlgebraic (R ⧸ p) (A ⧸ Q') := Algebra.IsIntegral.isAlgebraic
  let θ := IsAlgClosed.lift (M := K) (R := R ⧸ p) (S := A ⧸ Q')
  let w564961 : A →+* K := θ.toRingHom.comp (Ideal.Quotient.mk Q')
  have h'' : ∀ r : R, ξ (algebraMap R A r) = w564961 (algebraMap R A r) := by
    intro r
    have := θ.commutes (Ideal.Quotient.mk p r)
    exact this.symm
  have heq : ∀ a b : A, w005195 a = w005195 b → w564961 a = w564961 b := by
    intro a b hab
    show θ (Ideal.Quotient.mk Q' a) = θ (Ideal.Quotient.mk Q' b)
    congr 1
    refine Ideal.Quotient.eq.2 ?_
    show w005195 (a - b) = 0
    rw [map_sub, hab, sub_self]
  obtain ⟨τ, hτ⟩ := w955610.D.w286413 R ξ w564961 h''
  let w671502 : Ω₁ →ₐ[k] Ω₁ := { τ.toRingHom with
    commutes' := fun c => τ.commutes (⟨algebraMap k Ω₁ c, w879198.algebraMap_mem c⟩ : R) }
  have w135782 : ∀ x ∈ w879198, τ x = x := fun x hx => τ.commutes (⟨x, hx⟩ : R)
  have hyA : ∀ i, y i ∈ A := fun i => A.algebraMap_mem (⟨y i, hyR i⟩ : R)
  have hint : ∀ y' : S.ι → Ω₁, S.w662836 y' → S.v987712^[l] y' = S.v987712^[l] y → ∀ i, y' i ∈ A := by
    intro y' hy' h i
    refine (w955610.D.w466619 w879198 (y' i)).2 fun V hV => ?_
    refine S.w646553 V (fun c => hV _ (w879198.algebraMap_mem c)) l hy' (fun j => ?_) i
    rw [h]
    exact hV _ (S.w124737 w879198 l y hyR j)
  have hfin : (S.w305471 O l y).Finite :=
    (S.w467770 l (S.v987712^[l] y)).subset fun y' hy' => by exact ⟨hy'.1, hy'.2.1⟩
  refine Set.ncard_le_ncard_of_injOn (fun y' => w671502 ∘ y') ?_ ?_ hfin
  · intro y' hy'
    obtain ⟨w408410, hap, w573381⟩ := hy'
    have hA := hint y' w408410 hap
    refine ⟨?_, ?_, ?_⟩
    · show S.I ≤ w001567 k (w671502 ∘ y')
      rw [S.w628335 w671502 y']
      exact w408410
    · show S.v987712^[l] (w671502 ∘ y') = S.v987712^[l] y
      rw [S.w715540 w671502 l y', hap]
      funext i
      exact w135782 _ (S.w124737 w879198 l y hyR i)
    · intro i
      let a : A := ⟨y' i, hA i⟩
      let w989778 : A := ⟨y i, hyA i⟩
      let w427540 : A := ⟨τ (y' i), (hA i).map τ.toAlgHom⟩
      have e1 : w005195 a = w005195 w989778 := (w474137 a w989778).2 (w573381 i)
      have e2 : w564961 a = w564961 w989778 := heq a w989778 e1
      have w694113 : w564961 a = ξ w427540 := hτ a w427540 rfl
      have w033666 : w564961 w989778 = ξ w989778 := hτ w989778 w989778 (w135782 _ (hyR i)).symm
      exact (hξ w427540 w989778).1 (w694113.symm.trans (e2.trans w033666))
  · intro a _ b _ hab
    funext i
    exact τ.injective (congrFun hab i)
omit hS in
theorem w605201 (Ω₁ Ω₂ : Type) [Field Ω₁] [Algebra k Ω₁] [Field Ω₂] [Algebra k Ω₂] :
    ∃ (w264150 : Type) (_ : Field w264150) (_ : Algebra k w264150) (_ : IsAlgClosed w264150) (_ : Ω₁ →ₐ[k] w264150),
      Nonempty (Ω₂ →ₐ[k] w264150) := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (TensorProduct k Ω₁ Ω₂)
  let _ : Field (TensorProduct k Ω₁ Ω₂ ⧸ M) := Ideal.Quotient.field M
  let q : TensorProduct k Ω₁ Ω₂ →ₐ[k] TensorProduct k Ω₁ Ω₂ ⧸ M := Ideal.Quotient.mkₐ k M
  let j := (IsScalarTower.toAlgHom k (TensorProduct k Ω₁ Ω₂ ⧸ M)
    (AlgebraicClosure (TensorProduct k Ω₁ Ω₂ ⧸ M))).comp q
  exact ⟨AlgebraicClosure (TensorProduct k Ω₁ Ω₂ ⧸ M), inferInstance, inferInstance, inferInstance,
    j.comp Algebra.TensorProduct.includeLeft, ⟨j.comp Algebra.TensorProduct.includeRight⟩⟩
omit hS in
theorem w239701 {Ω₁ Ω₂ : Type} [Field Ω₁] [Field Ω₂] (f : Ω₁ →+* Ω₂)
    (O : ValuationSubring Ω₁) : ∃ O₂ : ValuationSubring Ω₂, O₂.comap f = O := by
  obtain ⟨A, hA, hloc⟩ := IsLocalRing.exists_factor_valuationRing (f.comp O.subtype)
  refine ⟨A, le_antisymm ?_ fun a ha => hA ⟨a, ha⟩⟩
  intro a ha
  rw [ValuationSubring.mem_comap] at ha
  by_contra hna
  have ha0 : a ≠ 0 := fun e => hna (e ▸ O.zero_mem)
  have hinv : a⁻¹ ∈ O := (O.mem_or_inv_mem a).resolve_left hna
  have hu : IsUnit ((f.comp O.subtype).codRestrict A.toSubring hA ⟨a⁻¹, hinv⟩) := by
    refine IsUnit.of_mul_eq_one (b := ⟨f a, ha⟩) ?_
    apply Subtype.ext
    simp [ha0]
  obtain ⟨b, hb⟩ := (hloc.map_nonunit _ hu).exists_right_inv
  have hb' : a⁻¹ * (b : Ω₁) = 1 := congrArg Subtype.val hb
  rw [inv_mul_eq_one₀ ha0] at hb'
  exact hna (hb' ▸ b.2)
omit hS in
theorem w857331 {D : Ideal S.R} (h : D.IsPrime) (h' : S.I ≤ D) :
    ∃ (Ω₁ : Type) (_ : Field Ω₁) (_ : Algebra k Ω₁) (_ : IsAlgClosed Ω₁) (y : S.ι → Ω₁)
      (O : ValuationSubring Ω₁), S.v893965 y ∧ w082618 O y D := by
  obtain ⟨K, _, _, hK, z, hz⟩ := w955610.D.v779970 (k := k) S.prime
  obtain ⟨O, hO⟩ := w955610.D.w219048 z h (hz ▸ h')
  exact ⟨K, _, _, hK, z, O, hz, hO⟩
theorem w490381 (l : ℕ) {D : Ideal S.R} {Ω₁ Ω₂ : Type} [Field Ω₁] [Algebra k Ω₁]
    [IsAlgClosed Ω₁] [Field Ω₂] [Algebra k Ω₂] [IsAlgClosed Ω₂] {y₁ : S.ι → Ω₁} {y₂ : S.ι → Ω₂}
    {O₁ : ValuationSubring Ω₁} {O₂ : ValuationSubring Ω₂} (h₁ : S.v893965 y₁) (h₂ : S.v893965 y₂)
    (c₁ : w082618 O₁ y₁ D) (c₂ : w082618 O₂ y₂ D) :
    (S.w305471 O₁ l y₁).ncard = (S.w305471 O₂ l y₂).ncard := by
  obtain ⟨w264150, _, _, _, f₁, ⟨f₂⟩⟩ := w605201 (k := k) Ω₁ Ω₂
  obtain ⟨P₁, hP₁⟩ := w239701 f₁.toRingHom O₁
  obtain ⟨P₂, hP₂⟩ := w239701 f₂.toRingHom O₂
  have g₁ : S.v893965 (f₁ ∘ y₁) := (S.w628335 f₁ y₁).trans h₁
  have g₂ : S.v893965 (f₂ ∘ y₂) := (S.w628335 f₂ y₂).trans h₂
  obtain ⟨τ, hτ⟩ := w955610.D.v905798 (g₁.trans g₂.symm)
  have e₁ := S.w584901 hS f₁ hP₁ l h₁
  have e₂ := S.w584901 hS f₂ hP₂ l h₂
  have hc : (P₁.comap τ.symm.toAlgHom.toRingHom).comap τ.toAlgHom.toRingHom = P₁ := by
    ext a; simp [ValuationSubring.mem_comap]
  have e₃ := S.w584901 hS τ.toAlgHom hc l g₁
  have d₁ := S.w945987 τ.toAlgHom hc (S.w945987 f₁ hP₁ c₁)
  have d₂ := S.w945987 f₂ hP₂ c₂
  have hτ' : (τ.toAlgHom : w264150 → w264150) ∘ (f₁ ∘ y₁) = f₂ ∘ y₂ := hτ
  rw [hτ'] at e₃ d₁
  rw [← e₁, ← e₂, ← e₃]
  exact le_antisymm (S.w530853 hS l g₂ d₂ d₁) (S.w530853 hS l g₂ d₁ d₂)
theorem w724722 (l : ℕ) {D : Ideal S.R} (h : D.IsPrime) (h' : S.I ≤ D) :
    ∃ e, 0 < e ∧ e ≤ S.d ^ (l * S.n) ∧ S.Loc l D e ∧ ∀ e', S.Loc l D e' → e' = e := by
  obtain ⟨Ω₀, _, _, _, y₀, w848696, hg₀, hc₀⟩ := S.w857331 h h'
  have hfin : (S.w305471 w848696 l y₀).Finite :=
    (S.w467770 l (S.v987712^[l] y₀)).subset fun y' hy' => by exact ⟨hy'.1, hy'.2.1⟩
  have hmem : y₀ ∈ S.w305471 w848696 l y₀ := ⟨hg₀.ge, rfl, fun i => by simp⟩
  refine ⟨(S.w305471 w848696 l y₀).ncard, (Set.ncard_pos hfin).2 ⟨_, hmem⟩, ?_, ?_, ?_⟩
  · exact (Set.ncard_le_ncard (fun y' hy' => by exact ⟨hy'.1, hy'.2.1⟩) (S.w467770 l _)).trans
      (S.w933537 l _)
  · intro Ω _ _ _ y O hy hO
    exact S.w490381 hS l hy hg₀ hO hc₀
  · intro e' w681963
    exact (w681963 Ω₀ y₀ w848696 hg₀ hc₀).symm
omit hS in
theorem w756112 {T : Type} (B : Subring Ω) (s : Finset T) (f : T → Ω) (h : ∀ y ∈ s, f y ∈ B) (n : ℕ) :
    (∏ y ∈ s, (Polynomial.X - Polynomial.C (f y))).coeff n ∈ B := by
  have : ∏ y ∈ s, (Polynomial.X - Polynomial.C (f y)) ∈ Polynomial.lifts B.subtype := prod_mem fun y hy =>
    (Polynomial.mem_lifts _).2 ⟨Polynomial.X - Polynomial.C ⟨f y, h y hy⟩, by simp⟩
  obtain ⟨q, hq⟩ := (Polynomial.mem_lifts _).1 this
  rw [← hq, Polynomial.coeff_map]; exact (q.coeff n).2

theorem w434080 [IsAlgClosed Ω] (l : ℕ) {z : S.ι → Ω} (hz : S.v893965 z) (θ : S.R) : ∃ χ : Polynomial S.R, χ.Monic ∧
    χ.natDegree = S.d ^ (l * S.n) ∧ χ.map (aeval z : S.R →ₐ[k] Ω).toRingHom =
      ∏ y ∈ (S.w467770 l z).toFinset, (Polynomial.X - Polynomial.C (aeval y θ)) := by
  classical
  obtain ⟨p, hp⟩ : ∃ p, p = ∏ y ∈ (S.w467770 l z).toFinset, (Polynomial.X - Polynomial.C (aeval y θ)) := ⟨_, rfl⟩
  have hT : ∀ {y}, y ∈ (S.w467770 l z).toFinset ↔ S.w662836 y ∧ S.v987712^[l] y = z := (S.w467770 l z).mem_toFinset
  have hst : ∀ (τ : Ω ≃ₐ[S.w397363 z] Ω), ∀ y ∈ (S.w467770 l z).toFinset, τ ∘ y ∈ (S.w467770 l z).toFinset :=
    fun τ y hy => hT.2 ⟨(hT.1 hy).1.trans (w803503.w879837 (τ.restrictScalars k).toAlgHom y).ge,
      (w803503.w173693 S (τ.restrictScalars k).toAlgHom y l).trans (by
        rw [(hT.1 hy).2]; exact funext fun i => τ.commutes (w803503.v105279 k z i))⟩
  have hfix : ∀ (τ : Ω ≃ₐ[S.w397363 z] Ω) n, τ (p.coeff n) = p.coeff n := fun τ n => by
    have : p.map (τ : Ω →+* Ω) = p := by
      rw [hp, Polynomial.map_prod]
      refine Finset.prod_bij (fun y _ => τ ∘ y) (hst τ) (fun a _ b _ h => τ.injective.comp_left h)
        (fun b hb => ⟨τ.symm ∘ b, hst τ.symm b hb, funext fun i => τ.apply_symm_apply _⟩) fun a _ => ?_
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      exact congrArg (fun c => Polynomial.X - Polynomial.C c) (w803503.v713420 (τ.restrictScalars k).toAlgHom a θ).symm
    exact (Polynomial.coeff_map (τ : Ω →+* Ω) n).symm.trans (congrArg (·.coeff n) this)
  have hF : ∀ n, p.coeff n ∈ S.w397363 z := fun n => by
    have hs : p.coeff n ∈ separableClosure (S.w397363 z) Ω := by
      rw [hp]
      refine w756112 (separableClosure (S.w397363 z) Ω).toSubring _ _ (fun y hy => ?_) n
      have : aeval y θ ∈ Algebra.adjoin k (Set.range y) := by
        rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨θ, rfl⟩
      refine Algebra.adjoin_le (S := ((separableClosure (S.w397363 z) Ω).restrictScalars k).toSubalgebra) ?_ this
      rintro _ ⟨i, rfl⟩
      have := (S.w098043 hS (hT.1 hy).1 l i).1
      rwa [(hT.1 hy).2] at this
    have h1 := D.w770642 (k := S.w397363 z) (fun _ : Unit => p.coeff n) fun _ => hs
    replace h1 := h1.symm.trans (Set.ncard_eq_one.2 ⟨fun _ => p.coeff n, Set.eq_singleton_iff_unique_mem.2 ⟨⟨1, rfl⟩, by
      rintro _ ⟨τ, rfl⟩; exact funext fun _ => hfix τ n⟩⟩)
    have h2 : p.coeff n ∈ adjoin (S.w397363 z) (Set.range fun _ : Unit => p.coeff n) := subset_adjoin _ _ ⟨(), rfl⟩
    rw [finrank_eq_one_iff.1 h1] at h2
    obtain ⟨c, hc⟩ := mem_bot.1 h2
    exact hc ▸ c.2
  have hl : p ∈ Polynomial.lifts (aeval z : S.R →ₐ[k] Ω).toRingHom := (Polynomial.lifts_iff_coeff_lifts _).2 fun n => by
    obtain ⟨P, hP⟩ := w803503.w247082 (y := w803503.v105279 k z) (a := ⟨p.coeff n, hF n⟩)
      (by rw [w803503.w120061, hz]; exact S.normal) (w803503.v477553 z) ((D.w466619 _ _).2 fun O' w494166 => by
        obtain ⟨O, rfl, -⟩ := w776436 O' (Empty.elim : Empty → Ω) algebraicIndependent_empty_type
        have o : Over k O := fun c => w494166 _ (Subalgebra.algebraMap_mem _ c)
        change p.coeff n ∈ O.toSubring
        rw [hp]
        exact w756112 _ _ _ (fun y hy => w803503.w713358 o (S.w361734 l (hT.1 hy).1 O o (by
          rw [(hT.1 hy).2]; exact fun i => w494166 _ (Algebra.subset_adjoin ⟨i, rfl⟩))) θ) n)
    exact ⟨P, (w803503.v713420 (adjoin k (Set.range z)).val (w803503.v105279 k z) P).trans (congrArg Subtype.val hP)⟩
  obtain ⟨χ, h1, h2, h3⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl
    (hp ▸ Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _)
  refine ⟨χ, h3, ?_, h1.trans hp⟩
  rw [h2, hp, Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _, ← S.w986397 hS l hz,
    Set.ncard_eq_toFinset_card _ (S.w467770 l z)]
  simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]

theorem w884967 (l : ℕ) (θ : S.R) : ∃ χ : Polynomial S.R, χ.Monic ∧ χ.natDegree = S.d ^ (l * S.n) ∧
    ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (z : S.ι → Ω) (e : (S.ι → Ω) → ℕ), S.w662836 z →
      (∀ y, S.w662836 y → S.v987712^[l] y = z → S.Loc l (w001567 k y) (e y)) → χ.map (aeval z : S.R →ₐ[k] Ω).toRingHom =
        ∏ y ∈ (S.w467770 l z).toFinset, (Polynomial.X - Polynomial.C (aeval y θ)) ^ e y := by
  classical
  obtain ⟨L, _, _, _, z₀, hz₀⟩ := D.v779970 S.prime
  obtain ⟨χ, h1, h2, h3⟩ := S.w434080 hS l hz₀ θ
  refine ⟨χ, h1, h2, fun Ω _ _ _ z e hz he => ?_⟩
  have hT : ∀ {y}, y ∈ (S.w467770 l z₀).toFinset ↔ S.w662836 y ∧ S.v987712^[l] y = z₀ := (S.w467770 l z₀).mem_toFinset
  have hT' : ∀ {y}, y ∈ (S.w467770 l z).toFinset ↔ S.w662836 y ∧ S.v987712^[l] y = z := (S.w467770 l z).mem_toFinset
  let f := (aeval z₀ : S.R →ₐ[k] L).toRingHom
  let ξ : f.range →+* Ω := f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective
    ⟨(aeval z : S.R →ₐ[k] Ω).toRingHom, fun P hP => hz (hz₀.le (congrArg Subtype.val hP))⟩
  have hξ : ∀ P, ξ (f.rangeRestrict P) = aeval z P := fun P => RingHom.liftOfRightInverse_comp_apply _ _ _ _ P
  obtain ⟨O, hle, ρ, r1, r2⟩ := w593874 f.range ξ
  have o : Over k O := fun c => hle ⟨C c, aeval_C _ c⟩
  have hρ : ∀ c, ρ ⟨_, o c⟩ = algebraMap k Ω c := fun c => by
    have := (r1 (f.rangeRestrict (C c))).trans (hξ _)
    rw [aeval_C] at this
    rw [← this]; congr 1; exact Subtype.ext (aeval_C _ c).symm
  have w441375 : ∀ i, z₀ i ∈ O := fun i => hle ⟨X i, aeval_X _ i⟩
  let r : L → Ω := fun a => if h : a ∈ O then ρ ⟨a, h⟩ else 0
  have hr : ∀ {a} (h : a ∈ O), r a = ρ ⟨a, h⟩ := fun h => dif_pos h
  have w000881 : ∀ {y : S.ι → L}, (∀ i, y i ∈ O) → ∀ P : S.R, aeval (r ∘ y) P = r (aeval y P) := fun {y} hy P => by
    rw [hr (w803503.w713358 o hy P), w235793 O o ρ hρ y hy P _ _ rfl]
    congr 2; exact funext fun i => hr (hy i)
  have w808970 : r ∘ z₀ = z := funext fun i => by
    have := (r1 (f.rangeRestrict (X i))).trans (hξ _)
    rw [aeval_X] at this
    rw [← this, Function.comp, hr (w441375 i)]; congr 1; exact Subtype.ext (aeval_X _ i).symm
  have hO : ∀ {y}, y ∈ (S.w467770 l z₀).toFinset → ∀ i, y i ∈ O := fun hy =>
    S.w361734 l (hT.1 hy).1 O o ((hT.1 hy).2.symm ▸ w441375)
  have hc : ∀ {y : S.ι → L}, (∀ i, y i ∈ O) → w082618 O y (w001567 k (r ∘ y)) := fun hy => ⟨o, hy, fun P => by
    change aeval _ P = 0 ↔ _
    rw [w000881 hy, hr (w803503.w713358 o hy P), r2]⟩
  obtain ⟨G, hG⟩ := w803503.w190435 S l
  have hm : ∀ y ∈ (S.w467770 l z₀).toFinset, r ∘ y ∈ (S.w467770 l z).toFinset := fun y hy => hT'.2
    ⟨fun P hP => ((hc (hO hy)).2.2 P).2 (by rw [show aeval y P = 0 from (hT.1 hy).1 hP, map_zero]; exact zero_lt_one), by
      rw [← hG, ← w808970, ← (hT.1 hy).2, ← hG]; exact funext fun i => w000881 (hO hy) _⟩
  have w418967 : ∀ (θ : S.R) (χ : Polynomial S.R), χ.map f =
      ∏ y ∈ (S.w467770 l z₀).toFinset, (Polynomial.X - Polynomial.C (aeval y θ)) →
      χ.map (aeval z : S.R →ₐ[k] Ω).toRingHom =
        ∏ y ∈ (S.w467770 l z₀).toFinset, (Polynomial.X - Polynomial.C (aeval (r ∘ y) θ)) := fun θ χ h => by
    let g : S.R →+* O := f.codRestrict O fun P => w803503.w713358 o w441375 P
    have e1 : χ.map g = ∏ y ∈ (S.w467770 l z₀).toFinset.attach,
        (Polynomial.X - Polynomial.C (⟨aeval y.1 θ, w803503.w713358 o (hO y.2) θ⟩ : O)) := by
      apply Polynomial.map_injective O.subtype O.subtype_injective
      rw [Polynomial.map_map, Polynomial.map_prod]
      refine h.trans ((Finset.prod_attach _ _).symm.trans (Finset.prod_congr rfl fun y _ => ?_))
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]; rfl
    have e2 : (aeval z : S.R →ₐ[k] Ω).toRingHom = ρ.comp g :=
      RingHom.ext fun P => ((r1 (f.rangeRestrict P)).trans (hξ P)).symm
    rw [e2, ← Polynomial.map_map, e1, Polynomial.map_prod, ← Finset.prod_attach (S.w467770 l z₀).toFinset]
    refine Finset.prod_congr rfl fun y _ => ?_
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, w000881 (hO y.2), hr]
  have hsur : ∀ w ∈ (S.w467770 l z).toFinset, ∃ y ∈ (S.w467770 l z₀).toFinset, r ∘ y = w := fun w hw => by
    obtain ⟨c, hc⟩ := D.w611696 (k := k) _ (S.w467770 l z)
    obtain ⟨ψ, -, -, hψ⟩ := S.w434080 hS l hz₀ (∑ i, c i • X i)
    obtain ⟨y₁, a1, a2⟩ := S.w190314 l (y := z₀) hz₀.ge
    have key : ∀ (K : Type) [Field K] [Algebra k K] (y : S.ι → K), aeval y (ψ.eval₂ (aeval G : S.R →ₐ[k] S.R).toRingHom
        (∑ i, c i • X i)) = (ψ.map (aeval (S.v987712^[l] y) : S.R →ₐ[k] K).toRingHom).eval (aeval y (∑ i, c i • X i : S.R)) := by
      intro K _ _ y
      refine (Polynomial.hom_eval₂ ψ _ (aeval y : S.R →ₐ[k] K).toRingHom _).trans ?_
      rw [Polynomial.eval_map, ← hG]
      congr 1
      exact RingHom.ext fun P => comp_aeval_apply G (aeval y) P
    have w747348 : ψ.eval₂ (aeval G : S.R →ₐ[k] S.R).toRingHom (∑ i, c i • X i) ∈ S.I :=
      ((S.w664725 l a1).1 (a2.symm ▸ hz₀)).le ((key L y₁).trans (by
        rw [a2, hψ, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (hT.2 ⟨a1, a2⟩) (by
          rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self])))
    have w583709 := (key Ω w).symm.trans ((hT'.1 hw).1 w747348)
    rw [(hT'.1 hw).2, w418967 _ ψ hψ, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at w583709
    obtain ⟨y, hy, w462446⟩ := w583709
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at w462446
    simp only [map_sum, map_smul, aeval_X] at w462446
    exact ⟨y, hy, hc (hT'.1 (hm y hy)) (hT'.1 hw) w462446.symm⟩
  rw [w418967 θ χ h3, ← Finset.prod_fiberwise_of_maps_to hm]
  refine Finset.prod_congr rfl fun w hw => ?_
  rw [Finset.prod_congr rfl fun y hy => by rw [(Finset.mem_filter.1 hy).2], Finset.prod_const]
  congr 1
  obtain ⟨y, hy, rfl⟩ := hsur w hw
  rw [← he _ (hT'.1 hw).1 (hT'.1 hw).2 L y O ((S.w664725 l (hT.1 hy).1).1 ((hT.1 hy).2.symm ▸ hz₀)) (hc (hO hy)),
    ← Set.ncard_coe_finset]
  congr 1
  ext y'
  rw [Finset.mem_coe, Finset.mem_filter, w305471, Set.mem_setOf_eq, (hT.1 hy).2, ← and_assoc, ← hT]
  refine and_congr_right fun hy' => funext_iff.trans (forall_congr' fun i => ?_)
  rw [Function.comp, Function.comp, hr (hO hy' i), hr (hO hy i), ← sub_eq_zero, ← map_sub, r2]; rfl

omit hS in
theorem w837670 {T K : Type} [Field K] [DecidableEq K] (s : Finset T) (f : T → K) (e : T → ℕ)
    (b : K) : (∏ a ∈ s, (Polynomial.X - Polynomial.C (f a)) ^ e a).rootMultiplicity b =
      ∑ a ∈ s, if f a = b then e a else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Polynomial.rootMultiplicity_mul, ih, Finset.sum_insert ha]
    · congr 1
      split_ifs with h
      · subst h; exact Polynomial.rootMultiplicity_X_sub_C_pow _ _
      · apply Polynomial.rootMultiplicity_eq_zero
        rw [Polynomial.IsRoot.def]
        simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        exact fun h' => h (sub_eq_zero.mp (pow_eq_zero_iff'.mp h').1).symm
    · exact mul_ne_zero (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))
        (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))

omit hS in
theorem w493082 {T K : Type} [Field K] [DecidableEq K] (s : Finset T) (f : T → K)
    (e : T → ℕ) (Λ : ℕ) (hf : Set.InjOn f s) (he : ∀ a ∈ s, e a ≤ Λ) (b : K) :
    (∏ a ∈ s, (Polynomial.X - Polynomial.C (f a)) ^ e a).rootMultiplicity b ≤ Λ := by
  rw [w837670]
  by_cases hb : ∃ a ∈ s, f a = b
  · obtain ⟨a, ha, hab⟩ := hb
    rw [Finset.sum_eq_single a]
    · rw [if_pos hab]; exact he a ha
    · intro c hc hca
      rw [if_neg]
      intro hcb
      exact hca (hf hc ha (hcb.trans hab.symm))
    · intro h; exact absurd ha h
  · rw [Finset.sum_eq_zero]
    · exact Nat.zero_le _
    · intro a ha; rw [if_neg]; exact fun h => hb ⟨a, ha, h⟩

omit hS in
theorem w531834 {T K : Type} [Field K] [DecidableEq K] (s : Finset T) (f : T → K)
    (e : T → ℕ) (he : ∀ a ∈ s, 0 < e a) (b : K) (t : Set T)
    (ht : ∀ a ∈ t, a ∈ s ∧ f a = b) :
    t.ncard ≤ (∏ a ∈ s, (Polynomial.X - Polynomial.C (f a)) ^ e a).rootMultiplicity b := by
  classical
  rw [w837670, ← Finset.sum_filter]
  calc t.ncard ≤ (s.filter fun a => f a = b).card := by
        rw [← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard (fun a ha => by simpa using ht a ha) (Finset.finite_toSet _)
    _ = ∑ a ∈ s.filter (fun a => f a = b), 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun a ha => he a (Finset.mem_filter.mp ha).1

omit hS in
theorem w143024 {T L : Type} [Field L] [Algebra k L] (y : T → L) : (w001567 k y).IsPrime :=
  RingHom.ker_isPrime _

omit hS in
theorem w206468 (l : ℕ) (y : S.ι → Ω) :
    w001567 k (S.v987712^[l] y) = S.push^[l] (w001567 k y) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply' S.v987712, Function.iterate_succ_apply' S.push, S.w623717, ih]

omit hS in
theorem w339559 (l : ℕ) {y : S.ι → Ω} (h : S.w662836 y) : S.w662836 (S.v987712^[l] y) := by
  induction l with
  | zero => exact h
  | succ l ih => rw [Function.iterate_succ_apply' S.v987712]; exact ih.v987712

omit hS in
theorem w921678 (l : ℕ) (P : Ideal S.R) (ρ : S.R) :
    ρ ∈ S.push^[l] P ↔ (⇑(bind₁ S.F))^[l] ρ ∈ P := by
  induction l generalizing P with
  | zero => exact Iff.rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply S.push, ih, Function.iterate_succ_apply' (⇑(bind₁ S.F))]
    exact Iff.rfl

omit hS in
theorem w355857 (l : ℕ) (y : S.ι → Ω) (ρ : S.R) :
    aeval y ((⇑(bind₁ S.F))^[l] ρ) = aeval (S.v987712^[l] y) ρ := by
  induction l generalizing y with
  | zero => rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply' (⇑(bind₁ S.F)), aeval_bind₁]
    exact ih (S.v987712 y)

omit hS in
theorem w318227 {L : Type} [Field L] [Algebra k L] (φ : Ω →ₐ[k] L) (l : ℕ)
    (y : S.ι → Ω) : S.v987712^[l] (φ ∘ y) = φ ∘ S.v987712^[l] y := by
  induction l generalizing y with
  | zero => rfl
  | succ l ih =>
    have h1 : S.v987712 (φ ∘ y) = φ ∘ S.v987712 y := by
      funext i
      exact (MvPolynomial.comp_aeval_apply y φ (S.F i)).symm
    rw [Function.iterate_succ_apply, h1, ih]
    rfl

omit hS in
theorem w751280 {L : Type} [Field L] [Algebra k L] (φ : Ω →ₐ[k] L)
    (y : S.ι → Ω) :
    w001567 k (φ ∘ y) = w001567 k y := by
  ext P
  show aeval (fun i => φ (y i)) P = 0 ↔ aeval y P = 0
  rw [← MvPolynomial.comp_aeval_apply]
  exact map_eq_zero_iff φ (RingHom.injective φ.toRingHom)

omit hS in
theorem w581610 {T L : Type} [Field L] [Algebra k L] (O : ValuationSubring L)
    (hO : Over k O) (y : T → L) (hy : ∀ i, y i ∈ O) (Q : MvPolynomial T k) :
    aeval y Q ∈ O := by
  induction Q using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact hO a
  | add p q hp hq => rw [map_add]; exact O.add_mem _ _ hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact O.mul_mem _ _ hp (hy i)

omit hS in
theorem w178878 {L : Type} [Field L] [Algebra k L] (O : ValuationSubring L)
    (hO : Over k O) (s : Set L) (hs : s ⊆ O) : ∀ a ∈ Algebra.adjoin k s, a ∈ O := by
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem x hx => exact hs hx
  | algebraMap r => exact hO r
  | add _ _ _ _ hx hy => exact O.add_mem _ _ hx hy
  | mul _ _ _ _ hx hy => exact O.mul_mem _ _ hx hy

omit hS in
theorem w020238 {L : Type} [Field L] [Algebra k L] (A : ValuationSubring L)
    (hA : Over k A) (j : ℕ) (w : S.ι → L) (hw : S.w662836 w) (h : ∀ i, S.v987712^[j] w i ∈ A)
    (i : S.ι) : w i ∈ A := by
  induction j generalizing w i with
  | zero => exact h i
  | succ j ih =>
    have h1 : ∀ i, S.v987712 w i ∈ A := fun i => ih (S.v987712 w) hw.v987712 h i
    exact (w955610.D.w466619 _ (w i)).mp (S.w757424 hw i) A
      (w178878 A hA _ (by rintro _ ⟨i, rfl⟩; exact h1 i))

omit hS in
theorem w623455 {L : Type} [Field L] [Algebra k L] (A : ValuationSubring L) (hA : Over k A)
    (c : S.ι → k) (w u : S.ι → L) (h : ∀ i, A.valuation (w i - u i) < 1) :
    A.valuation (∑ i, c i • w i - ∑ i, c i • u i) < 1 := by
  rw [← Finset.sum_sub_distrib]
  refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
  rw [← smul_sub, Algebra.smul_def, Valuation.map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' (A.valuation_le_one ⟨_, hA (c i)⟩)) (h i)

omit hS in
theorem w605306 {K L : Type} [Field K] [Field L] [Algebra K L] (O : ValuationSubring K) :
    ∃ A : ValuationSubring L, (∀ x ∈ O, algebraMap K L x ∈ A) ∧
      ∀ x ∈ O, O.valuation x < 1 → A.valuation (algebraMap K L x) < 1 := by
  obtain ⟨A, hA, hloc⟩ :=
    IsLocalRing.exists_factor_valuationRing ((algebraMap K L).comp O.subtype)
  refine ⟨A, fun x hx => hA ⟨x, hx⟩, fun x hx w573381 => ?_⟩
  have h1 : ¬ IsUnit (⟨x, hx⟩ : O) := by
    rw [O.valuation_eq_one_iff]; exact ne_of_lt w573381
  rcases A.valuation_lt_one_or_eq_one ⟨algebraMap K L x, hA ⟨x, hx⟩⟩ with h3 | h3
  · exact h3
  · exact absurd (hloc.map_nonunit _ ((A.valuation_eq_one_iff _).mpr h3)) h1

theorem w144403 {l Λ : ℕ} {D : Ideal S.R} (h : D.IsPrime) (h' : S.I ≤ D) (hΛ : ∀ D' e, D'.IsPrime → S.I ≤ D' →
    S.push^[l] D' = D → S.Loc l D' e → e ≤ Λ) : ∃ ρ ∉ D, ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω)
      (O : ValuationSubring Ω) (P), S.w662836 y → w082618 O y P → ρ ∉ S.push^[l] P → (S.w305471 O l y).ncard ≤ Λ := by
  classical
  obtain ⟨K, _, _, _, z, hz⟩ := w955610.D.v779970 h
  have hfin := S.w467770 l z
  obtain ⟨c, hc⟩ := w955610.D.w611696 (k := k) _ hfin
  obtain ⟨θ, w212091⟩ : ∃ θ : S.R, ∀ (L : Type) [Field L] [Algebra k L] (w : S.ι → L),
      aeval w θ = ∑ i, c i • w i :=
    ⟨∑ i, MvPolynomial.C (c i) * X i, fun L _ _ w => by simp [Algebra.smul_def]⟩
  obtain ⟨χ, w903800, -, hχ⟩ := S.w884967 hS l θ
  have hE : ∀ (L : Type) [Field L] [Algebra k L] (w : S.ι → L), S.w662836 w →
      ∃ e, S.Loc l (w001567 k w) e ∧ 0 < e := by
    intro L _ _ w hw
    obtain ⟨e, he, -, hl, -⟩ := S.w724722 hS l (w143024 w) hw
    exact ⟨e, hl, he⟩
  let E : (S.ι → K) → ℕ := fun w => if hw : S.w662836 w then Classical.choose (hE K w hw) else 0
  have w076789 : ∀ w, S.w662836 w → S.v987712^[l] w = z → S.Loc l (w001567 k w) (E w) := by
    intro w hw _
    simp only [E, dif_pos hw]
    exact (Classical.choose_spec (hE K w hw)).1
  have w083105 : S.w662836 z := by show S.I ≤ w001567 k z; rw [hz]; exact h'
  have w887429 := hχ K z E w083105 w076789
  obtain ⟨ρ, hρ, w694965⟩ := w955610.D.w644965 (aeval z : S.R →ₐ[k] K).toRingHom χ w903800 Λ (by
    intro a
    rw [w887429]
    refine w493082 _ _ _ Λ ?_ ?_ a
    · intro w hw w' hw' heq
      have hw1 := (S.w467770 l z).mem_toFinset.mp hw
      have w503105 := (S.w467770 l z).mem_toFinset.mp hw'
      apply hc hw1 w503105
      have e1 := w212091 K w
      have e2 := w212091 K w'
      simp only at heq ⊢
      rw [← e1, ← e2]
      exact heq
    · intro w hw
      have hw := (S.w467770 l z).mem_toFinset.mp hw
      exact hΛ _ _ (w143024 w) hw.1 (by rw [← w206468, hw.2, hz])
        (w076789 w hw.1 hw.2))
  refine ⟨ρ, fun hmem => hρ ?_, ?_⟩
  · rw [← hz] at hmem
    simpa [w001567] using hmem
  intro Ω' _ _ y O P hy hP w026508
  obtain ⟨A, w106705, hAv⟩ := w605306 (L := AlgebraicClosure Ω') O
  let ι' : Ω' →ₐ[k] AlgebraicClosure Ω' :=
    IsScalarTower.toAlgHom k Ω' (AlgebraicClosure Ω')
  have hι' : ∀ x, ι' x = algebraMap Ω' (AlgebraicClosure Ω') x := fun x => rfl
  have w034648 : Over k O := hP.1
  have w598112 : ∀ i, y i ∈ O := hP.2.1
  have w093010 : Over k A := fun r => by
    have := w106705 _ (w034648 r)
    rwa [← IsScalarTower.algebraMap_apply] at this
  have hyb : S.w662836 (ι' ∘ y) := by
    show S.I ≤ w001567 k (ι' ∘ y)
    rw [w751280]
    exact hy
  have w333364 : ∀ i, (ι' ∘ y) i ∈ A := fun i => w106705 _ (w598112 i)
  have w055630 : S.w662836 (S.v987712^[l] (ι' ∘ y)) := w339559 S l hyb
  have w983064 : ∀ i, S.v987712^[l] (ι' ∘ y) i ∈ A := fun i => by
    have := w581610 A w093010 _ w333364 ((⇑(bind₁ S.F))^[l] (X i))
    rwa [w355857, aeval_X] at this
  have w420136 : ∀ w, S.w662836 w → S.v987712^[l] w = S.v987712^[l] (ι' ∘ y) → ∀ i, w i ∈ A :=
    fun w hw w503105 i => w020238 S A w093010 l w hw (by rw [w503105]; exact w983064) i
  let E' : (S.ι → AlgebraicClosure Ω') → ℕ := fun w =>
    if hw : S.w662836 w then Classical.choose (hE _ w hw) else 0
  have w820008 : ∀ w, S.w662836 w → S.v987712^[l] w = S.v987712^[l] (ι' ∘ y) →
      S.Loc l (w001567 k w) (E' w) := by
    intro w hw _
    simp only [E', dif_pos hw]
    exact (Classical.choose_spec (hE _ w hw)).1
  have w181448 : ∀ w, S.w662836 w → 0 < E' w := by
    intro w hw
    simp only [E', dif_pos hw]
    exact (Classical.choose_spec (hE _ w hw)).2
  have w169580 := hχ (AlgebraicClosure Ω') (S.v987712^[l] (ι' ∘ y)) E' w055630 w820008
  have w207513 : ∀ Q : S.R, aeval (S.v987712^[l] (ι' ∘ y)) Q ∈ A :=
    w581610 A w093010 _ w983064
  obtain ⟨K2, _, _, red, -, -, w418967, -⟩ := w955610.D.v711957 A w093010
  let ev : S.R →+* A :=
    { toFun := fun Q => ⟨aeval (S.v987712^[l] (ι' ∘ y)) Q, w207513 Q⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ a b)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ a b) }
  let g : (S.ι → AlgebraicClosure Ω') → A := fun w =>
    if hw : aeval w θ ∈ A then ⟨aeval w θ, hw⟩ else 0
  have hg : ∀ w, (∀ i, w i ∈ A) → (g w : AlgebraicClosure Ω') = aeval w θ := by
    intro w hw
    simp only [g, dif_pos (w581610 A w093010 w hw θ)]
  have w000881 : χ.map ev = ∏ w ∈ (S.w467770 l (S.v987712^[l] (ι' ∘ y))).toFinset,
      (Polynomial.X - Polynomial.C (g w)) ^ (E' w) := by
    apply Polynomial.map_injective A.subtype Subtype.val_injective
    rw [Polynomial.map_map, Polynomial.map_prod]
    have h1 : A.subtype.comp ev = (aeval (S.v987712^[l] (ι' ∘ y)) : S.R →ₐ[k] _).toRingHom :=
      RingHom.ext fun Q => rfl
    rw [h1, w169580]
    refine Finset.prod_congr rfl fun w hw => ?_
    have hw' := (S.w467770 l _).mem_toFinset.mp hw
    rw [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      ValuationSubring.coe_subtype, hg w (w420136 w hw'.1 hw'.2)]
  have hx : aeval (S.v987712^[l] (ι' ∘ y)) ρ = ι' (aeval y ((⇑(bind₁ S.F))^[l] ρ)) := by
    rw [w318227, w355857]
    exact (MvPolynomial.comp_aeval_apply (S.v987712^[l] y) ι' ρ).symm
  have w611581 : (red.comp ev) ρ ≠ 0 := by
    intro h0
    have hlt : A.valuation (aeval (S.v987712^[l] (ι' ∘ y)) ρ) < 1 := (w418967 (ev ρ)).mp h0
    rw [hx] at hlt
    have hnot : ¬ O.valuation (aeval y ((⇑(bind₁ S.F))^[l] ρ)) < 1 := by
      rw [← hP.2.2]
      exact fun hm => w026508 ((w921678 S l P ρ).mpr hm)
    have w538510 := w581610 O w034648 y w598112 ((⇑(bind₁ S.F))^[l] ρ)
    have hx1 : O.valuation (aeval y ((⇑(bind₁ S.F))^[l] ρ)) = 1 :=
      le_antisymm (O.valuation_le_one ⟨_, w538510⟩) (not_lt.mp hnot)
    have hx0 : aeval y ((⇑(bind₁ S.F))^[l] ρ) ≠ 0 := by
      intro w918091
      rw [w918091, Valuation.map_zero] at hx1
      exact zero_ne_one hx1
    have hxi : (aeval y ((⇑(bind₁ S.F))^[l] ρ))⁻¹ ∈ O :=
      O.mem_of_valuation_le_one _ (by rw [map_inv₀, hx1, inv_one])
    have h1 : A.valuation (ι' (aeval y ((⇑(bind₁ S.F))^[l] ρ))⁻¹) ≤ 1 :=
      A.valuation_le_one ⟨_, w106705 _ hxi⟩
    have h2 : A.valuation (ι' (aeval y ((⇑(bind₁ S.F))^[l] ρ)) *
        ι' (aeval y ((⇑(bind₁ S.F))^[l] ρ))⁻¹) < 1 := by
      rw [Valuation.map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' h1) hlt
    rw [← map_mul, mul_inv_cancel₀ hx0, map_one, Valuation.map_one] at h2
    exact lt_irrefl _ h2
  have hbound := w694965 K2 (red.comp ev) w611581 (red (g (ι' ∘ y)))
  rw [← Polynomial.map_map, w000881, Polynomial.map_prod] at hbound
  simp only [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] at hbound
  refine le_trans ?_ hbound
  have hinj : Function.Injective (fun w : S.ι → Ω' => ι' ∘ w) := fun a b hab =>
    funext fun i => (ι' : Ω' →+* AlgebraicClosure Ω').injective (congrFun hab i)
  rw [← Set.ncard_image_of_injective _ hinj]
  refine w531834 _ (fun w => red (g w)) E' (fun w hw => w181448 w
    ((S.w467770 l _).mem_toFinset.mp hw).1) _ _ ?_
  rintro _ ⟨y', ⟨w656973, w445548, w942431⟩, rfl⟩
  have w408410 : S.w662836 (ι' ∘ y') := by
    show S.I ≤ w001567 k (ι' ∘ y')
    rw [w751280]
    exact w656973
  have happ : S.v987712^[l] (ι' ∘ y') = S.v987712^[l] (ι' ∘ y) := by
    rw [w318227, w318227, w445548]
  refine ⟨(S.w467770 l _).mem_toFinset.mpr ⟨w408410, happ⟩, ?_⟩
  show red (g (ι' ∘ y')) = red (g (ι' ∘ y))
  rw [← sub_eq_zero, ← map_sub, w418967]
  have hc1 : ((g (ι' ∘ y') - g (ι' ∘ y) : A) : AlgebraicClosure Ω') =
      aeval (ι' ∘ y') θ - aeval (ι' ∘ y) θ := by
    rw [← hg _ (w420136 _ w408410 happ), ← hg _ w333364]
    rfl
  rw [hc1, w212091, w212091]
  refine w623455 S A w093010 c _ _ fun i => ?_
  have w731994 := w942431 i
  have hmi : y' i - y i ∈ O := O.mem_of_valuation_le_one _ (le_of_lt w731994)
  have := hAv _ hmi w731994
  rwa [map_sub] at this
omit hS [IsAlgClosed k] in
theorem w050030 {K : Type} [Field K] {f : Polynomial K} (hf : f.Monic) {N : ℕ}
    (hN : f.natDegree = N) :
    f.resultant (Polynomial.derivative f) N (N - 1) ≠ 0 ↔ f.Separable := by
  have hg : (Polynomial.derivative f).natDegree ≤ N - 1 :=
    hN ▸ Polynomial.natDegree_derivative_le f
  obtain ⟨j, hj⟩ : ∃ j, N - 1 = (Polynomial.derivative f).natDegree + j :=
    ⟨_, (Nat.add_sub_cancel' hg).symm⟩
  rw [hj, Polynomial.resultant_add_right_deg _ _ _ _ j le_rfl]
  have h1 : f.coeff N = 1 := hN ▸ hf.coeff_natDegree
  rw [h1, one_pow, one_mul, ← hN, ← isUnit_iff_ne_zero,
    Polynomial.isUnit_resultant_iff_isCoprime hf]
  rfl

omit hS [IsAlgClosed k] in
theorem w751766 {ι : Type} (O : ValuationSubring Ω) (hO : Over k O) {y : ι → Ω}
    (hy : ∀ i, y i ∈ O) (P : MvPolynomial ι k) : aeval y P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hO a
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (hy i)

theorem w083658 : ∃ Δ ∉ S.I, (∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (z : S.ι → Ω), S.w662836 z →
    aeval z Δ ≠ 0 → {y | S.w662836 y ∧ S.v987712 y = z}.ncard = S.d ^ S.n) ∧
    (∀ D : Ideal S.R, D.IsPrime → S.I ≤ D → S.w103285 D → Δ ∈ S.push D) ∧
    ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω) (O : ValuationSubring Ω) (D) (E : IntermediateField k Ω)
      (v : w877358 k E), O.comap (algebraMap E Ω) = w770264 v → S.v893965 y → w082618 O y D → Δ ∉ S.push D → S.w397363 (S.v987712 y) ≤ E → w972657 O (E ⊔ S.w397363 y : IntermediateField k Ω) E := by
  classical
  obtain ⟨K0, _, _, _, w253539, hy0⟩ := w955610.D.v779970 (k := k) S.prime
  have w952532 : S.w662836 w253539 := hy0.ge
  have w736210 : S.v893965 (S.v987712 w253539) := (S.w906702 w952532).2 hy0
  have w494229 := S.w467770 1 (S.v987712 w253539)
  obtain ⟨c, hc⟩ := w955610.D.w611696 (k := k) _ w494229
  set θ : S.R := ∑ i, C (c i) * X i with w606571
  have hθ : ∀ (Ω' : Type) [Field Ω'] [Algebra k Ω'] (y : S.ι → Ω'),
      aeval y θ = ∑ i, c i • y i := by
    intro Ω' _ _ y
    simp [w606571, Algebra.smul_def]
  obtain ⟨χ, w295639, w795580, w728137⟩ := S.w884967 hS 1 θ
  have w237745 : χ.natDegree = S.d ^ S.n := by simpa using w795580
  have w595136 : 0 < S.d ^ S.n := pow_pos (by have := S.two_le; omega) _
  have hloc : ∀ (Ω' : Type) [Field Ω'] [Algebra k Ω'] (y : S.ι → Ω') (_ : S.w662836 y),
      ∃ e, 0 < e ∧ S.Loc 1 (w001567 k y) e := by
    intro Ω' _ _ y h
    have hp : (w001567 k y).IsPrime := RingHom.ker_isPrime _
    obtain ⟨e, he, -, hl, -⟩ := S.w724722 hS 1 hp h
    exact ⟨e, he, hl⟩
  have hP : ∀ (Ω' : Type) [Field Ω'] [Algebra k Ω'] [IsAlgClosed Ω'] (z : S.ι → Ω'), S.w662836 z →
      ∃ e : (S.ι → Ω') → ℕ, (∀ y, S.w662836 y → 0 < e y ∧ S.Loc 1 (w001567 k y) (e y)) ∧
        χ.map (aeval z).toRingHom = ∏ y ∈ (S.w467770 1 z).toFinset,
          (Polynomial.X - Polynomial.C (aeval y θ)) ^ e y := by
    intro Ω' _ _ _ z hz
    refine ⟨fun y => if h : S.w662836 y then (hloc Ω' y h).choose else 0, fun y hy => ?_, ?_⟩
    · simp only [hy, ↓reduceDIte]; exact (hloc Ω' y hy).choose_spec
    · refine w728137 Ω' z _ hz fun y hy _ => ?_
      simp only [hy, ↓reduceDIte]; exact (hloc Ω' y hy).choose_spec.2
  have hsep : ∀ (Ω' : Type) [Field Ω'] [Algebra k Ω'] (z : S.ι → Ω'),
      aeval z (χ.resultant (Polynomial.derivative χ) (S.d ^ S.n) (S.d ^ S.n - 1)) ≠ 0 ↔
        (χ.map (aeval z).toRingHom).Separable := by
    intro Ω' _ _ z
    rw [← w050030 (w295639.map _) ((w295639.natDegree_map _).trans w237745),
      Polynomial.derivative_map, Polynomial.resultant_map_map]
    rfl
  have hinj : ∀ a ∈ (S.w467770 1 (S.v987712 w253539)).toFinset,
      ∀ b ∈ (S.w467770 1 (S.v987712 w253539)).toFinset, aeval a θ = aeval b θ → a = b := by
    intro a ha b hb hab
    refine hc ((Set.Finite.mem_toFinset _).1 ha) ((Set.Finite.mem_toFinset _).1 hb) ?_
    simpa [hθ] using hab
  have hcard0 : (S.w467770 1 (S.v987712 w253539)).toFinset.card = S.d ^ S.n := by
    have := S.w986397 hS 1 w736210
    rw [Set.ncard_eq_toFinset_card _ (S.w467770 1 (S.v987712 w253539))] at this
    simpa using this
  refine ⟨χ.resultant (Polynomial.derivative χ) (S.d ^ S.n) (S.d ^ S.n - 1), ?_, ?_, ?_, ?_⟩
  · intro hmem
    have w574516 : S.w662836 (S.v987712 w253539) := w736210.ge
    obtain ⟨e, he, w428092⟩ := hP K0 (S.v987712 w253539) w574516
    have w903681 : ∀ y ∈ (S.w467770 1 (S.v987712 w253539)).toFinset, S.w662836 y :=
      fun y hy => ((Set.Finite.mem_toFinset _).1 hy).1
    have hsum : ∑ y ∈ (S.w467770 1 (S.v987712 w253539)).toFinset, e y = S.d ^ S.n := by
      have := congrArg Polynomial.natDegree w428092
      rw [w295639.natDegree_map, w237745, Polynomial.natDegree_prod_of_monic _ _
        (fun y _ => (Polynomial.monic_X_sub_C _).pow _)] at this
      rw [Finset.sum_congr rfl fun y _ => by
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]] at this
      exact this.symm
    have h1 : ∀ y ∈ (S.w467770 1 (S.v987712 w253539)).toFinset, e y = 1 := by
      have := (Finset.sum_eq_sum_iff_of_le (f := fun _ => 1) (g := e)
        (s := (S.w467770 1 (S.v987712 w253539)).toFinset)
        fun y hy => (he y (w903681 y hy)).1).1
          (by rw [Finset.sum_const, smul_eq_mul, mul_one, hcard0, hsum])
      exact fun y hy => (this y hy).symm
    have w217862 : (χ.map (aeval (S.v987712 w253539)).toRingHom).Separable := by
      rw [w428092, Finset.prod_congr rfl fun y hy => by rw [h1 y hy, pow_one]]
      exact Polynomial.separable_prod_X_sub_C_iff'.2 hinj
    refine (hsep K0 (S.v987712 w253539)).2 w217862 ?_
    exact (RingHom.mem_ker).1 (w574516 hmem)
  · intro Ω' _ _ _ z hz hΔ
    obtain ⟨e, he, w428092⟩ := hP Ω' z hz
    have w217862 := (hsep Ω' z).1 hΔ
    have hle := S.w933537 1 z
    rw [Set.ncard_eq_toFinset_card _ (S.w467770 1 z), one_mul] at hle
    show {y | S.w662836 y ∧ S.v987712^[1] y = z}.ncard = S.d ^ S.n
    rw [Set.ncard_eq_toFinset_card _ (S.w467770 1 z)]
    refine le_antisymm hle ?_
    have w029106 : χ.map (aeval z).toRingHom ≠ 0 := (w295639.map _).ne_zero
    have hroots : (χ.map (aeval z).toRingHom).roots.toFinset ⊆
        (S.w467770 1 z).toFinset.image fun y => aeval y θ := by
      intro a ha
      rw [Multiset.mem_toFinset, Polynomial.mem_roots w029106, Polynomial.IsRoot, w428092,
        Polynomial.eval_prod, Finset.prod_eq_zero_iff] at ha
      obtain ⟨y, hy, hy0⟩ := ha
      rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hy0
      exact Finset.mem_image.2 ⟨y, hy, (sub_eq_zero.1 (pow_eq_zero_iff'.1 hy0).1).symm⟩
    calc S.d ^ S.n = (χ.map (aeval z).toRingHom).roots.card := by
          rw [IsAlgClosed.card_roots_eq_natDegree, w295639.natDegree_map, w237745]
      _ = (χ.map (aeval z).toRingHom).roots.toFinset.card :=
          (Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots w217862)).symm
      _ ≤ _ := Finset.card_le_card hroots
      _ ≤ _ := Finset.card_image_le
  · intro D hD hID w854758
    by_contra hnot
    simp only [w593071.w103285] at w854758
    apply w854758
    obtain ⟨K1, _, _, _, w, hw⟩ := w955610.D.v779970 (k := k) hD
    have w754324 : S.w662836 w := by show S.I ≤ w001567 k w; rw [hw]; exact hID
    have w574516 : S.w662836 (S.v987712 w) := w754324.v987712
    obtain ⟨e, he, w428092⟩ := hP K1 (S.v987712 w) w574516
    have w398841 : aeval (S.v987712 w) (χ.resultant (Polynomial.derivative χ) (S.d ^ S.n)
        (S.d ^ S.n - 1)) ≠ 0 := by
      intro h0
      apply hnot
      show _ ∈ Ideal.comap _ D
      rw [Ideal.mem_comap, ← hw]
      show _ ∈ RingHom.ker _
      rw [RingHom.mem_ker, MvPolynomial.aeval_bind₁]
      exact h0
    have w217862 := (hsep K1 (S.v987712 w)).1 w398841
    have w409719 : w ∈ (S.w467770 1 (S.v987712 w)).toFinset :=
      (Set.Finite.mem_toFinset _).2 ⟨w754324, rfl⟩
    have hdvd : (Polynomial.X - Polynomial.C (aeval w θ)) ^ e w ∣
        χ.map (aeval (S.v987712 w)).toRingHom := by
      rw [w428092]; exact Finset.dvd_prod_of_mem _ w409719
    have hle : e w ≤ 1 := ((Polynomial.le_rootMultiplicity_iff (w295639.map _).ne_zero).2 hdvd).trans
      (Polynomial.rootMultiplicity_le_one_of_separable w217862 _)
    have h1 : e w = 1 := le_antisymm hle (he w w754324).1
    have := (he w w754324).2
    rwa [h1, hw] at this
  · intro Ω' _ _ y O D E v w573381 hy w829029 hΔ hE
    let G : S.ι ⊕ Unit → S.R := Sum.elim S.F fun _ => θ
    have w233430 : ∀ P : S.R, aeval w253539 P ∈ S.w397363 w253539 := fun P =>
      IntermediateField.algebra_adjoin_le_adjoin k _
        (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P, rfl⟩)
    have w396579 : S.w397363 (S.v987712 w253539) ≤ S.w397363 w253539 := by
      rw [w593071.w397363, IntermediateField.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩; exact w233430 (S.F j)
    have hrank : Module.finrank (S.w397363 (S.v987712 w253539)) (IntermediateField.extendScalars w396579) =
        S.d ^ S.n := by
      rw [← IntermediateField.relfinrank_eq_finrank_of_le w396579]; exact S.w781681 hy0
    have : FiniteDimensional (S.w397363 (S.v987712 w253539)) (IntermediateField.extendScalars w396579) :=
      Module.finite_of_finrank_pos (hrank ▸ w595136)
    have w440277 : aeval w253539 θ ∈ IntermediateField.extendScalars w396579 :=
      (IntermediateField.mem_extendScalars w396579).2 (w233430 θ)
    have hint : IsIntegral (S.w397363 (S.v987712 w253539)) (aeval w253539 θ) :=
      IntermediateField.isIntegral_iff.1
        (IsIntegral.of_finite (S.w397363 (S.v987712 w253539)) (⟨_, w440277⟩ : IntermediateField.extendScalars w396579))
    have hroots : (S.w467770 1 (S.v987712 w253539)).toFinset.image (fun y => aeval y θ) ⊆
        ((minpoly (S.w397363 (S.v987712 w253539)) (aeval w253539 θ)).map
          (algebraMap (S.w397363 (S.v987712 w253539)) K0)).roots.toFinset := by
      intro a ha
      obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨w976902, w714540⟩ := (Set.Finite.mem_toFinset _).1 hy'
      have happ : S.v987712 y' = S.v987712 w253539 := w714540
      have hG' : S.v893965 y' := (S.w906702 w976902).1 (happ ▸ w736210)
      obtain ⟨τ, hτ⟩ := w955610.D.v905798 (hy0.trans hG'.symm)
      have w493388 : ∀ P : S.R, τ (aeval w253539 P) = aeval y' P := by
        intro P
        rw [← hτ]
        induction P using MvPolynomial.induction_on with
        | C a => simp
        | add p q hp hq => simp [hp, hq]
        | mul_X p i hp => simp [hp]
      have hfix : ∀ x ∈ S.w397363 (S.v987712 w253539), τ x = x := by
        intro x hx
        simp only [w593071.w397363] at hx
        induction hx using IntermediateField.adjoin_induction with
        | mem x hx =>
          obtain ⟨j, rfl⟩ := hx
          show τ (aeval w253539 (S.F j)) = aeval w253539 (S.F j)
          rw [w493388]; exact congrFun happ j
        | algebraMap x => exact τ.commutes x
        | add x y _ _ hx hy => rw [map_add, hx, hy]
        | inv x _ hx => rw [map_inv₀, hx]
        | mul x y _ _ hx hy => rw [map_mul, hx, hy]
      let w575776 : K0 →ₐ[S.w397363 (S.v987712 w253539)] K0 :=
        { τ.toAlgHom.toRingHom with commutes' := fun x => hfix x x.2 }
      have w692000 : w575776 (aeval w253539 θ) = aeval y' θ := w493388 θ
      rw [Multiset.mem_toFinset,
        Polynomial.mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero hint)),
        Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def, ← w692000,
        Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
    have hA : IntermediateField.adjoin (S.w397363 (S.v987712 w253539)) {aeval w253539 θ} =
        IntermediateField.extendScalars w396579 := by
      refine IntermediateField.eq_of_le_of_finrank_le
        ((IntermediateField.adjoin_simple_le_iff).2 w440277) ?_
      rw [hrank, IntermediateField.adjoin.finrank hint]
      calc S.d ^ S.n
          = ((S.w467770 1 (S.v987712 w253539)).toFinset.image (fun y => aeval y θ)).card := by
            rw [Finset.card_image_of_injOn (fun a ha b hb h => hinj a ha b hb h), hcard0]
        _ ≤ _ := Finset.card_le_card hroots
        _ ≤ _ := Multiset.toFinset_card_le _
        _ ≤ _ := Polynomial.card_roots' _
        _ = _ := Polynomial.natDegree_map _
    have w607871 : ∀ i, w253539 i ∈ IntermediateField.adjoin k (Set.range fun j => aeval w253539 (G j)) := by
      intro i
      have h1 : w253539 i ∈
          (IntermediateField.adjoin (S.w397363 (S.v987712 w253539)) {aeval w253539 θ}).restrictScalars k := by
        show w253539 i ∈ IntermediateField.adjoin (S.w397363 (S.v987712 w253539)) {aeval w253539 θ}
        rw [hA, IntermediateField.mem_extendScalars]
        exact IntermediateField.subset_adjoin k _ ⟨i, rfl⟩
      rw [IntermediateField.restrictScalars_adjoin] at h1
      refine (IntermediateField.adjoin_le_iff.2 ?_) h1
      rintro x (hx | hx)
      · have hL : S.w397363 (S.v987712 w253539) ≤
            IntermediateField.adjoin k (Set.range fun j => aeval w253539 (G j)) := by
          rw [w593071.w397363, IntermediateField.adjoin_le_iff]
          rintro _ ⟨j, rfl⟩
          exact IntermediateField.subset_adjoin k _ ⟨Sum.inl j, rfl⟩
        exact hL hx
      · rw [Set.mem_singleton_iff] at hx; subst hx
        exact IntermediateField.subset_adjoin k _ ⟨Sum.inr (), rfl⟩
    have w703215 : ∀ P : S.R, P ∈ S.I ↔ aeval w253539 P = 0 := fun P => by
      rw [← hy0]; exact RingHom.mem_ker
    have w896382 : ∀ P : S.R, P ∈ S.I ↔ aeval y P = 0 := fun P => by
      rw [← hy]; exact RingHom.mem_ker
    have hprim : ∀ i, ∃ P Q : MvPolynomial (S.ι ⊕ Unit) k, bind₁ G Q ∉ S.I ∧
        bind₁ G Q * X i - bind₁ G P ∈ S.I := by
      intro i
      obtain ⟨r, hr, s, hs, hrs⟩ := IntermediateField.mem_adjoin_iff_div.1 (w607871 i)
      rw [Algebra.adjoin_range_eq_range_aeval] at hr hs
      obtain ⟨P, rfl⟩ := (AlgHom.mem_range _).1 hr
      obtain ⟨Q, rfl⟩ := (AlgHom.mem_range _).1 hs
      by_cases hQ : aeval (fun j => aeval w253539 (G j)) Q = 0
      · refine ⟨0, 1, ?_, ?_⟩
        · rw [w703215]; simp
        · rw [w703215]; simp [hrs, hQ]
      · refine ⟨P, Q, ?_, ?_⟩
        · rw [w703215, MvPolynomial.aeval_bind₁]; exact hQ
        · rw [w703215, map_sub, map_mul, MvPolynomial.aeval_bind₁, MvPolynomial.aeval_bind₁,
            aeval_X, hrs]
          field_simp
          ring
    obtain ⟨hO, w598112, w782524⟩ := w829029
    have w869306 : ∀ P : S.R, aeval y P ∈ O := w751766 O hO w598112
    have w000881 : ∀ (Ω'' : Type) [Field Ω''] [Algebra k Ω''] (y : S.ι → Ω'') (p : Polynomial S.R),
        p.eval₂ (aeval (S.v987712 y)).toRingHom (aeval y θ) =
          aeval y (p.eval₂ (bind₁ S.F).toRingHom θ) := by
      intro Ω'' _ _ y p
      induction p using Polynomial.induction_on' with
      | add p q hp hq => simp only [Polynomial.eval₂_add, hp, hq, map_add]
      | monomial n a =>
        simp only [Polynomial.eval₂_monomial, map_mul, map_pow, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, MvPolynomial.aeval_bind₁]
        rfl
    have w963865 : χ.eval₂ (bind₁ S.F).toRingHom θ ∈ S.I := by
      rw [w703215, ← w000881 K0 w253539 χ]
      obtain ⟨e, he, w428092⟩ := hP K0 (S.v987712 w253539) w736210.ge
      rw [← Polynomial.eval_map, w428092, Polynomial.eval_prod]
      exact Finset.prod_eq_zero ((Set.Finite.mem_toFinset _).2 ⟨w952532, rfl⟩)
        (by rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          sub_self, zero_pow (he w253539 w952532).1.ne'])
    have w432456 : χ.eval₂ (aeval (S.v987712 y)).toRingHom (aeval y θ) = 0 := by
      rw [w000881]; exact (w896382 _).1 w963865
    obtain ⟨p, q, -, -, hpq⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant
      (m := S.d ^ S.n) (n := S.d ^ S.n - 1) χ (Polynomial.derivative χ) w237745.le
      ((Polynomial.natDegree_derivative_le χ).trans (by rw [w237745])) (Or.inl w595136.ne')
    have h2 := congrArg (Polynomial.eval₂ (aeval (S.v987712 y)).toRingHom (aeval y θ)) hpq
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      w432456, zero_mul, zero_add] at h2
    have w684780 : O.valuation ((aeval (S.v987712 y)).toRingHom
        (χ.resultant (Polynomial.derivative χ) (S.d ^ S.n) (S.d ^ S.n - 1))) = 1 := by
      have h3 : (aeval (S.v987712 y)).toRingHom
          (χ.resultant (Polynomial.derivative χ) (S.d ^ S.n) (S.d ^ S.n - 1)) =
          aeval y (bind₁ S.F
            (χ.resultant (Polynomial.derivative χ) (S.d ^ S.n) (S.d ^ S.n - 1))) := by
        rw [MvPolynomial.aeval_bind₁]; rfl
      rw [h3]
      refine le_antisymm ((O.valuation_le_one_iff _).2 (w869306 _)) ?_
      rw [← not_lt, ← w782524]
      exact hΔ
    have w624778 : O.valuation ((Polynomial.derivative χ).eval₂ (aeval (S.v987712 y)).toRingHom
        (aeval y θ)) = 1 := by
      have ha : (Polynomial.derivative χ).eval₂ (aeval (S.v987712 y)).toRingHom (aeval y θ) ∈ O := by
        rw [w000881]; exact w869306 _
      have hb : q.eval₂ (aeval (S.v987712 y)).toRingHom (aeval y θ) ∈ O := by
        rw [w000881]; exact w869306 _
      have hab := congrArg O.valuation h2
      rw [map_mul, w684780] at hab
      refine le_antisymm ((O.valuation_le_one_iff _).2 ha) ?_
      calc (1 : _) = _ := hab.symm
        _ ≤ _ := mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 hb)
    have hV := w565147 O E v w573381 (χ.map (aeval (S.v987712 y)).toRingHom) (w295639.map _)
      (fun i => ⟨?_, ?_⟩) (θ := aeval y θ) (by rw [Polynomial.eval_map]; exact w432456)
      (by rw [Polynomial.derivative_map, Polynomial.eval_map]; exact w624778)
    rotate_left
    · rw [Polynomial.coeff_map]
      exact hE (IntermediateField.algebra_adjoin_le_adjoin k _
        (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨_, rfl⟩))
    · rw [Polynomial.coeff_map]
      have h3 : (aeval (S.v987712 y)).toRingHom (χ.coeff i) = aeval y (bind₁ S.F (χ.coeff i)) := by
        rw [MvPolynomial.aeval_bind₁]; rfl
      rw [h3]; exact w869306 _
    have hfy : S.w397363 y ≤ E ⊔ IntermediateField.adjoin k {aeval y θ} := by
      rw [w593071.w397363, IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      obtain ⟨P, Q, hQ, hPQ⟩ := hprim i
      have w611094 : aeval y (bind₁ G Q) ≠ 0 := fun h0 => hQ ((w896382 _).2 h0)
      have w732278 := (w896382 _).1 hPQ
      rw [map_sub, map_mul, aeval_X, sub_eq_zero] at w732278
      have w207513 : ∀ R : MvPolynomial (S.ι ⊕ Unit) k,
          aeval y (bind₁ G R) ∈ E ⊔ IntermediateField.adjoin k {aeval y θ} := by
        intro R
        rw [MvPolynomial.aeval_bind₁]
        have hsub : Algebra.adjoin k (Set.range fun j => aeval y (G j)) ≤
            (E ⊔ IntermediateField.adjoin k {aeval y θ}).toSubalgebra := by
          refine Algebra.adjoin_le ?_
          rintro _ ⟨j, rfl⟩
          rcases j with j | u
          · exact (le_sup_left : E ≤ _) (hE (IntermediateField.subset_adjoin k _ ⟨j, rfl⟩))
          · exact (le_sup_right : IntermediateField.adjoin k {aeval y θ} ≤ _)
              (IntermediateField.mem_adjoin_simple_self k _)
        exact hsub (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨R, rfl⟩)
      have : y i = aeval y (bind₁ G P) / aeval y (bind₁ G Q) := by
        rw [eq_div_iff w611094, mul_comm]; exact w732278
      rw [this]
      exact div_mem (w207513 P) (w207513 Q)
    intro a ha
    exact hV a (sup_le le_sup_left hfy ha)

theorem w435504 (l : ℕ) (θ : S.R) : ∃ g' : S.R, ∀ (Ω : Type) [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] (z : S.ι → Ω), S.w662836 z →
      (aeval z g' ≠ 0 ↔ ∀ y, S.w662836 y → S.v987712^[l] y = z → aeval y θ ≠ 0) := by
  classical
  obtain ⟨χ, -, -, hχ⟩ := S.w884967 hS l θ
  refine ⟨χ.coeff 0, fun Ω _ _ _ z hz => ?_⟩
  have hex : ∀ y : S.ι → Ω, S.w662836 y → ∃ e, 0 < e ∧ e ≤ S.d ^ (l * S.n) ∧ S.Loc l (w001567 k y) e ∧
      ∀ e', S.Loc l (w001567 k y) e' → e' = e := fun y hy =>
    S.w724722 hS l (RingHom.ker_isPrime (aeval y : S.R →ₐ[k] Ω)) hy
  let e : (S.ι → Ω) → ℕ := fun y => if h : S.w662836 y then Classical.choose (hex y h) else 0
  have he : ∀ y, S.w662836 y → 0 < e y ∧ S.Loc l (w001567 k y) (e y) := by
    intro y hy
    simp only [e, dif_pos hy]
    exact ⟨(Classical.choose_spec (hex y hy)).1, (Classical.choose_spec (hex y hy)).2.2.1⟩
  have h1 := hχ Ω z e hz fun y hy _ => (he y hy).2
  have h2 : aeval z (χ.coeff 0) = ∏ y ∈ (S.w467770 l z).toFinset, (0 - aeval y θ) ^ e y := by
    have h3 := congrArg (fun p => Polynomial.coeff p 0) h1
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h3
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at h3
    exact h3
  rw [h2, Finset.prod_ne_zero_iff]
  constructor
  · intro h y hy hyz h0
    have hm : y ∈ (S.w467770 l z).toFinset := by simp [hy, hyz]
    exact h y hm (by rw [h0, sub_zero, zero_pow (he y hy).1.ne'])
  · intro h y hm
    simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hm
    exact pow_ne_zero _ (by rw [zero_sub, neg_ne_zero]; exact h y hm.1 hm.2)

theorem w342146 {y : S.ι → Ω} (h : S.w662836 y) (l : ℕ) :
    S.v893965 (S.v987712^[l] y) ↔ S.v893965 y := by
  induction l generalizing y with
  | zero => rfl
  | succ l ih => rw [Function.iterate_succ_apply, ih h.v987712, S.w906702 h]

theorem w697803 [IsAlgClosed Ω] {Δ : S.R} (w491845 : ∀ (Ω : Type) [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] (z : S.ι → Ω), S.w662836 z → aeval z Δ ≠ 0 →
      {y | S.w662836 y ∧ S.v987712 y = z}.ncard = S.d ^ S.n)
    (z : S.ι → Ω) (j : ℕ) :
    S.d ^ S.n * {y | S.w662836 y ∧ S.v987712^[j] y = z ∧ aeval y Δ ≠ 0}.ncard ≤
      {y | S.w662836 y ∧ S.v987712^[j + 1] y = z}.ncard := by
  classical
  have hT : {y | S.w662836 y ∧ S.v987712^[j] y = z ∧ aeval y Δ ≠ 0}.Finite :=
    (S.w467770 j z).subset fun y hy => ⟨hy.1, hy.2.1⟩
  rw [Set.ncard_eq_toFinset_card _ hT, Set.ncard_eq_toFinset_card _ (S.w467770 (j + 1) z)]
  have hcard : ∀ w ∈ hT.toFinset, ((S.w467770 1 w).toFinset).card = S.d ^ S.n := by
    intro w hw
    rw [Set.Finite.mem_toFinset] at hw
    rw [← Set.ncard_eq_toFinset_card _ (S.w467770 1 w)]
    exact w491845 Ω w hw.1 hw.2.2
  calc S.d ^ S.n * hT.toFinset.card
      = ∑ w ∈ hT.toFinset, ((S.w467770 1 w).toFinset).card := by
        rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (hT.toFinset.biUnion fun w => (S.w467770 1 w).toFinset).card := by
        rw [Finset.card_biUnion]
        intro w _ w' _ w713276
        rw [Function.onFun, Finset.disjoint_left]
        intro y hy hy'
        simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hy hy'
        exact w713276 (hy.2.symm.trans hy'.2)
    _ ≤ _ := by
        apply Finset.card_le_card
        intro y hy
        simp only [Finset.mem_biUnion, Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hy ⊢
        obtain ⟨w, hw, hy1, hy2⟩ := hy
        refine ⟨hy1, ?_⟩
        rw [Function.iterate_one] at hy2
        rw [Function.iterate_succ_apply, hy2]
        exact hw.2.1

theorem w219856 (P : S.R) (z : S.ι → Ω) (j : ℕ) :
    {y | S.w662836 y ∧ S.v987712^[j] y = z}.ncard =
    {y | S.w662836 y ∧ S.v987712^[j] y = z ∧ aeval y P ≠ 0}.ncard +
      {y | S.w662836 y ∧ S.v987712^[j] y = z ∧ aeval y P = 0}.ncard := by
  have hd : Disjoint {y | S.w662836 y ∧ S.v987712^[j] y = z ∧ aeval y P ≠ 0}
      {y | S.w662836 y ∧ S.v987712^[j] y = z ∧ aeval y P = 0} := by
    rw [Set.disjoint_left]
    intro y h1 h2
    exact h1.2.2 h2.2.2
  rw [← Set.ncard_union_eq hd ((S.w467770 j z).subset fun y hy => ⟨hy.1, hy.2.1⟩)
    ((S.w467770 j z).subset fun y hy => ⟨hy.1, hy.2.1⟩)]
  congr 1
  ext y
  simp only [Set.mem_union, Set.mem_setOf_eq]
  by_cases h : aeval y P = 0 <;> simp [h]

theorem w440400 {g : S.R} (hg : g ∉ S.I) : ∃ g' ∉ S.I, ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    (z : S.ι → Ω) (i : ℕ), S.w662836 z → aeval z g' ≠ 0 →
      S.d ^ (i * S.n) ≤ 2 * {y | S.w662836 y ∧ S.v987712^[i] y = z ∧ aeval y g ≠ 0}.ncard := by
  classical
  obtain ⟨Δ, hΔ, w491845, -, -⟩ := S.w083658 hS
  obtain ⟨C1, w821773⟩ := S.w184600 hΔ
  obtain ⟨w171972, w221389⟩ := S.w184600 hg
  have hθ : Δ * g ∉ S.I := fun h => (S.prime.mem_or_mem h).elim hΔ hg
  choose G hG using fun l => S.w435504 hS l (Δ * g)
  set m := 2 * C1 + w171972 + 1 with hm
  refine ⟨∏ l ∈ Finset.range m, G l, ?_, ?_⟩
  · intro hI
    obtain ⟨w122350, _, _, w253539, hy0, -⟩ := S.w211147
    let z : S.ι → AlgebraicClosure w122350 := algebraMap w122350 (AlgebraicClosure w122350) ∘ w253539
    have hz : w001567 k z = S.I := by
      have w049452 : w001567 k w253539 = S.I := hy0
      rw [← w049452]
      ext P
      simp only [w001567, RingHom.mem_ker, z]
      exact (MvPolynomial.aeval_algebraMap_eq_zero_iff_of_injective (R := k) (A := w122350)
        (B := AlgebraicClosure w122350) (h := (algebraMap w122350 (AlgebraicClosure w122350)).injective))
    have h0 : aeval z (∏ l ∈ Finset.range m, G l) = 0 := by
      have : (∏ l ∈ Finset.range m, G l) ∈ w001567 k z := by rw [hz]; exact hI
      exact RingHom.mem_ker.mp this
    rw [map_prod, Finset.prod_eq_zero_iff] at h0
    obtain ⟨l, -, hl⟩ := h0
    refine ((hG l (AlgebraicClosure w122350) z hz.ge).mpr fun y hy hyz => ?_) hl
    have hgy : w001567 k y = S.I := (S.w342146 hS hy l).mp (by rw [hyz]; exact hz)
    intro h
    have hmem : Δ * g ∈ w001567 k y := RingHom.mem_ker.mpr h
    rw [hgy] at hmem
    exact hθ hmem
  · intro Ω _ _ _ z i hz hg'
    rw [map_prod, Finset.prod_ne_zero_iff] at hg'
    have w740289 : ∀ j < m, ∀ y, S.w662836 y → S.v987712^[j] y = z → aeval y Δ ≠ 0 ∧ aeval y g ≠ 0 := by
      intro j hj y hy hyz
      have := (hG j Ω z hz).mp (hg' j (Finset.mem_range.mpr hj)) y hy hyz
      rw [map_mul] at this
      exact ⟨left_ne_zero_of_mul this, right_ne_zero_of_mul this⟩
    have w264725 : ∀ (P : S.R) j, (∀ y, S.w662836 y → S.v987712^[j] y = z → aeval y P ≠ 0) →
        {y | S.w662836 y ∧ S.v987712^[j] y = z ∧ aeval y P ≠ 0} = {y | S.w662836 y ∧ S.v987712^[j] y = z} := by
      intro P j h
      ext y
      exact ⟨fun h' => ⟨h'.1, h'.2.1⟩, fun h' => ⟨h'.1, h'.2, h y h'.1 h'.2⟩⟩
    have w469865 : (2 : ℝ) ≤ S.d := by exact_mod_cast S.two_le
    have w579870 : (0 : ℝ) < S.d := by linarith
    set r : ℝ := (S.d : ℝ)⁻¹ with hr
    have hr0 : 0 ≤ r := inv_nonneg.mpr w579870.le
    have w492960 : 2 * r ≤ 1 := by
      rw [hr, ← div_eq_mul_inv, div_le_one w579870]
      exact w469865
    have w895930 : ∀ j : ℕ, (S.d : ℝ) ^ j * r ^ j = 1 := fun j => by
      rw [← mul_pow, hr, mul_inv_cancel₀ w579870.ne', one_pow]
    have hX : ∀ j : ℕ, (S.d : ℝ) ^ ((j + 1) * S.n) = (S.d : ℝ) ^ S.n * (S.d : ℝ) ^ (j * S.n) := by
      intro j
      rw [add_mul, one_mul, pow_add, mul_comm]
    have w373821 : ∀ (P : S.R) (C : ℕ),
        (∀ (u : ℕ), {y | S.w662836 y ∧ S.v987712^[u] y = z ∧ aeval y P = 0}.ncard * S.d ^ u ≤
          C * S.d ^ (u * S.n)) → ∀ j : ℕ,
        ({y | S.w662836 y ∧ S.v987712^[j] y = z ∧ aeval y P = 0}.ncard : ℝ) ≤
          C * (S.d : ℝ) ^ (j * S.n) * r ^ j := by
      intro P C hC j
      have h1 : ({y | S.w662836 y ∧ S.v987712^[j] y = z ∧ aeval y P = 0}.ncard : ℝ) * (S.d : ℝ) ^ j ≤
          C * (S.d : ℝ) ^ (j * S.n) := by exact_mod_cast hC j
      have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hr0 j)
      rw [mul_assoc, w895930, mul_one] at h2
      exact h2
    have hb1 := w373821 Δ C1 fun u => w821773 Ω u z
    have hb2 := w373821 g w171972 fun u => w221389 Ω u z
    have w424931 : ∀ j : ℕ, (S.d : ℝ) ^ S.n * ({y | S.w662836 y ∧ S.v987712^[j] y = z}.ncard -
        {y | S.w662836 y ∧ S.v987712^[j] y = z ∧ aeval y Δ = 0}.ncard : ℝ) ≤
          {y | S.w662836 y ∧ S.v987712^[j + 1] y = z}.ncard := by
      intro j
      have h1 := S.w697803 hS w491845 z j
      have h2 := S.w219856 hS Δ z j
      have h3 : (S.d : ℝ) ^ S.n * ({y | S.w662836 y ∧ S.v987712^[j] y = z ∧ aeval y Δ ≠ 0}.ncard : ℝ) ≤
          {y | S.w662836 y ∧ S.v987712^[j + 1] y = z}.ncard := by exact_mod_cast h1
      have h4 : ({y | S.w662836 y ∧ S.v987712^[j] y = z}.ncard : ℝ) =
          {y | S.w662836 y ∧ S.v987712^[j] y = z ∧ aeval y Δ ≠ 0}.ncard +
            {y | S.w662836 y ∧ S.v987712^[j] y = z ∧ aeval y Δ = 0}.ncard := by exact_mod_cast h2
      rw [h4, add_sub_cancel_right]
      exact h3
    have w800715 : ∀ j ≤ m, S.d ^ (j * S.n) ≤ {y | S.w662836 y ∧ S.v987712^[j] y = z}.ncard := by
      intro j
      induction j with
      | zero =>
        intro _
        have : {y | S.w662836 y ∧ S.v987712^[0] y = z} = {z} := by
          ext y
          simp only [Function.iterate_zero, id, Set.mem_setOf_eq, Set.mem_singleton_iff]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ hz, h⟩⟩
        rw [this, Set.ncard_singleton, zero_mul, pow_zero]
      | succ j ih =>
        intro hj
        have h1 := S.w697803 hS w491845 z j
        rw [w264725 Δ j fun y hy hyz => (w740289 j (by omega) y hy hyz).1] at h1
        calc S.d ^ ((j + 1) * S.n) = S.d ^ S.n * S.d ^ (j * S.n) := by
              rw [add_mul, one_mul, pow_add, mul_comm]
          _ ≤ S.d ^ S.n * {y | S.w662836 y ∧ S.v987712^[j] y = z}.ncard :=
              Nat.mul_le_mul_left _ (ih (by omega))
          _ ≤ _ := h1
    have w539582 : ∀ t : ℕ,
        (S.d : ℝ) ^ ((m + t) * S.n) * (1 - 2 * C1 * r ^ m + 2 * C1 * r ^ (m + t)) ≤
        {y | S.w662836 y ∧ S.v987712^[m + t] y = z}.ncard := by
      intro t
      induction t with
      | zero =>
        have := w800715 m le_rfl
        rw [add_zero]
        have h' : ((S.d ^ (m * S.n) : ℕ) : ℝ) ≤ {y | S.w662836 y ∧ S.v987712^[m] y = z}.ncard := by
          exact_mod_cast this
        push_cast at h'
        linarith
      | succ t ih =>
        have hs := w424931 (m + t)
        have hb := hb1 (m + t)
        rw [← add_assoc, hX, pow_succ r (m + t)]
        have w547519 : (0 : ℝ) ≤ (S.d : ℝ) ^ S.n := pow_nonneg w579870.le _
        have w876650 : (0 : ℝ) ≤ (S.d : ℝ) ^ ((m + t) * S.n) := pow_nonneg w579870.le _
        have e1 := mul_le_mul_of_nonneg_left ih w547519
        have e2 := mul_le_mul_of_nonneg_left hb w547519
        have w694113 := mul_le_mul_of_nonneg_left w492960
          (mul_nonneg (mul_nonneg (mul_nonneg w547519 w876650) (Nat.cast_nonneg C1))
            (pow_nonneg hr0 (m + t)))
        nlinarith [e1, e2, w694113, hs]
    have w137697 : (S.d : ℝ) ^ (i * S.n) ≤
        2 * {y | S.w662836 y ∧ S.v987712^[i] y = z ∧ aeval y g ≠ 0}.ncard := by
      have w217862 : ({y | S.w662836 y ∧ S.v987712^[i] y = z}.ncard : ℝ) =
          {y | S.w662836 y ∧ S.v987712^[i] y = z ∧ aeval y g ≠ 0}.ncard +
            {y | S.w662836 y ∧ S.v987712^[i] y = z ∧ aeval y g = 0}.ncard := by
        exact_mod_cast S.w219856 hS g z i
      have w876650 : (0 : ℝ) ≤ (S.d : ℝ) ^ (i * S.n) := pow_nonneg w579870.le _
      rcases lt_or_ge i m with hi | hi
      · rw [w264725 g i fun y hy hyz => (w740289 i hi y hy hyz).2]
        have : ((S.d ^ (i * S.n) : ℕ) : ℝ) ≤ {y | S.w662836 y ∧ S.v987712^[i] y = z}.ncard := by
          exact_mod_cast w800715 i hi.le
        push_cast at this
        linarith
      · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hi
        have h1 := w539582 t
        have h2 := hb2 (m + t)
        have hrm : r ^ (m + t) ≤ r ^ m := pow_le_pow_of_le_one hr0 (by linarith) (by omega)
        have w150084 : 0 ≤ r ^ (m + t) := pow_nonneg hr0 _
        have hK : (2 * (2 * C1 + w171972) : ℝ) ≤ (S.d : ℝ) ^ m := by
          have w271595 : (2 : ℝ) ^ m ≤ (S.d : ℝ) ^ m := pow_le_pow_left₀ (by norm_num) w469865 m
          have hlt : (2 * C1 + w171972 : ℕ) < 2 ^ (2 * C1 + w171972) := Nat.lt_two_pow_self
          have hlt' : ((2 * C1 + w171972 : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ (2 * C1 + w171972) := by exact_mod_cast hlt
          have : (2 : ℝ) ^ m = 2 * 2 ^ (2 * C1 + w171972) := by rw [hm, pow_succ, mul_comm]
          push_cast at hlt'
          nlinarith
        have hKr := mul_le_mul_of_nonneg_right hK (pow_nonneg hr0 m)
        rw [w895930] at hKr
        have f1 := mul_le_mul_of_nonneg_left hrm (mul_nonneg (Nat.cast_nonneg w171972) w876650)
        have f2 := mul_le_mul_of_nonneg_left hKr w876650
        have w207706 := mul_nonneg (mul_nonneg w876650 (Nat.cast_nonneg C1)) w150084
        nlinarith [f1, f2, w207706, h1, h2, w217862]
    exact_mod_cast w137697
theorem w508416 {O : ValuationSubring Ω} (hO : Over k O) {y : S.ι → Ω} (hy : ∀ i, y i ∈ O)
    (P : S.R) : aeval y P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hO a
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (hy i)

theorem w348396 {O : ValuationSubring Ω} {a b c : Ω} (h₁ : O.valuation (a - b) < 1)
    (h₂ : O.valuation (c - b) < 1) : O.valuation (a - c) < 1 := by
  have : a - c = (a - b) - (c - b) := by ring
  rw [this]
  exact Valuation.map_sub_lt _ h₁ h₂

theorem w245220 {O : ValuationSubring Ω} (hO : Over k O) {y y' : S.ι → Ω}
    (hy : ∀ i, y i ∈ O) (hc : ∀ i, O.valuation (y' i - y i) < 1) (P : S.R) :
    O.valuation (aeval y' P - aeval y P) < 1 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    have : aeval y' (p + q) - aeval y (p + q) =
        (aeval y' p - aeval y p) + (aeval y' q - aeval y q) := by
      simp only [map_add]; ring
    rw [this]
    exact Valuation.map_add_lt _ hp hq
  | mul_X p i hp =>
    have hy' : O.valuation (y' i) ≤ 1 := by
      have : y' i = (y' i - y i) + y i := by ring
      rw [this]
      exact (O.valuation_le_one_iff _).2 (add_mem (O.mem_of_valuation_le_one _ (hc i).le) (hy i))
    have hp1 : O.valuation (aeval y p) ≤ 1 :=
      (O.valuation_le_one_iff _).2 (S.w508416 hS hO hy p)
    have : aeval y' (p * X i) - aeval y (p * X i) =
        (aeval y' p - aeval y p) * y' i + aeval y p * (y' i - y i) := by
      simp only [map_mul, aeval_X]; ring
    rw [this]
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hy') hp
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' hp1) (hc i)

theorem w079028 {O : ValuationSubring Ω} {y y' : S.ι → Ω} {D : Ideal S.R} (h : w082618 O y D)
    (hc : ∀ i, O.valuation (y' i - y i) < 1) : w082618 O y' D := by
  obtain ⟨hO, hy, hD⟩ := h
  refine ⟨hO, fun i => ?_, fun P => ?_⟩
  · have : y' i = (y' i - y i) + y i := by ring
    rw [this]
    exact add_mem (O.mem_of_valuation_le_one _ (hc i).le) (hy i)
  · have hd := S.w245220 hS hO hy hc P
    rw [hD P]
    constructor
    · intro h1
      have : aeval y' P = (aeval y' P - aeval y P) + aeval y P := by ring
      rw [this]
      exact Valuation.map_add_lt _ hd h1
    · intro h1
      have : aeval y P = aeval y' P - (aeval y' P - aeval y P) := by ring
      rw [this]
      exact Valuation.map_sub_lt _ h1 hd

theorem w673969 {O : ValuationSubring Ω} {y : S.ι → Ω} {D : Ideal S.R} (h : w082618 O y D) :
    w082618 O (S.v987712 y) (S.push D) := by
  obtain ⟨hO, hy, hD⟩ := h
  refine ⟨hO, fun i => S.w508416 hS hO hy (S.F i), fun P => ?_⟩
  rw [push, Ideal.mem_comap, hD, aeval_bind₁]
  rfl

theorem w280462 {O : ValuationSubring Ω} {y : S.ι → Ω} {D : Ideal S.R} (h : w082618 O y D)
    (n : ℕ) : w082618 O (S.v987712^[n] y) (S.push^[n] D) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact S.w673969 hS ih

theorem w665198 {O : ValuationSubring Ω} {y y' : S.ι → Ω} {D : Ideal S.R} (h : w082618 O y D)
    (hc : ∀ i, O.valuation (y' i - y i) < 1) (n : ℕ) :
    ∀ i, O.valuation (S.v987712^[n] y' i - S.v987712^[n] y i) < 1 := by
  induction n with
  | zero => simpa using hc
  | succ n ih =>
    intro i
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    obtain ⟨hO, hy, -⟩ := S.w280462 hS h n
    exact S.w245220 hS hO hy ih (S.F i)

theorem w306885 {y : S.ι → Ω} (h : S.w662836 y) (n : ℕ) : S.w662836 (S.v987712^[n] y) := by
  induction n with
  | zero => simpa using h
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.v987712

theorem w108287 {y : S.ι → Ω} (h : S.w662836 y) (n : ℕ) : S.v893965 (S.v987712^[n] y) ↔ S.v893965 y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', S.w906702 (S.w306885 hS h n), ih]

theorem w735781 {l l' e e' : ℕ} {D : Ideal S.R} (h : S.Loc l D e) (h' : S.Loc l' (S.push^[l] D) e') :
    S.Loc (l + l') D (e * e') := by
  intro Ω _ _ _ y O hy hc
  have w327984 : S.w662836 y := hy.ge
  have w581501 : S.v893965 (S.v987712^[l] y) := (S.w108287 hS w327984 l).2 hy
  have w100591 : w082618 O (S.v987712^[l] y) (S.push^[l] D) := S.w280462 hS hc l
  have hB := h' Ω (S.v987712^[l] y) O w581501 w100591
  obtain ⟨hO, w598112, hD⟩ := hc
  have w052411 : (S.w305471 O (l + l') y).Finite := by
    refine (S.w467770 (l + l') (S.v987712^[l + l'] y)).subset fun y' hy' => ?_
    simp only [w305471, Set.mem_ofPred_eq] at hy' ⊢
    exact ⟨hy'.1, hy'.2.1⟩
  have w351976 : (S.w305471 O l' (S.v987712^[l] y)).Finite := by
    refine (S.w467770 l' (S.v987712^[l'] (S.v987712^[l] y))).subset fun y' hy' => ?_
    simp only [w305471, Set.mem_ofPred_eq] at hy' ⊢
    exact ⟨hy'.1, hy'.2.1⟩
  have w453135 : ∀ x : S.ι → Ω, S.v987712^[l + l'] x = S.v987712^[l'] (S.v987712^[l] x) := fun x => by
    rw [add_comm, Function.iterate_add_apply]
  classical
  rw [Set.ncard_eq_toFinset_card _ w052411,
    Finset.card_eq_sum_card_fiberwise (f := S.v987712^[l]) (t := w351976.toFinset)]
  · rw [Finset.sum_const_nat (m := e), ← Set.ncard_eq_toFinset_card _ w351976, hB, mul_comm]
    intro w hw
    rw [Set.Finite.mem_toFinset] at hw
    simp only [w305471, Set.mem_ofPred_eq] at hw
    obtain ⟨hw1, w503105, w466624⟩ := hw
    have w842568 : S.v893965 w := by
      rw [← S.w108287 hS hw1 l', w503105]
      exact (S.w108287 hS (S.w306885 hS w327984 l) l').2 w581501
    obtain ⟨y'', w528775, w848550, w207108⟩ := S.w808150 l w842568 O hO y w598112
      (fun P hP => by
        have : aeval y P = 0 := by
          have hP' : P ∈ w001567 k y := hy.ge hP
          exact hP'
        rw [this, map_zero]; exact zero_lt_one)
      (fun i => by rw [Valuation.map_sub_swap]; exact w466624 i)
    have w561256 : S.v893965 y'' := (S.w108287 hS w528775 l).1 (w848550 ▸ w842568)
    have w140628 : w082618 O y'' D := S.w079028 hS ⟨hO, w598112, hD⟩ w207108
    have hL := h Ω y'' O w561256 w140628
    rw [← hL, ← Set.ncard_coe_finset]
    congr 1
    ext y'
    simp only [Finset.coe_filter, Set.Finite.mem_toFinset, w305471, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨h1, -, h3⟩, h4⟩
      exact ⟨h1, h4.trans w848550.symm, fun i => S.w348396 hS (h3 i) (w207108 i)⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨h1, ?_, fun i => ?_⟩, h2.trans w848550⟩
      · rw [w453135, w453135, h2, w848550, w503105]
      · have : y' i - y i = (y' i - y'' i) + (y'' i - y i) := by ring
        rw [this]
        exact Valuation.map_add_lt _ (h3 i) (w207108 i)
  · intro y' hy'
    simp only [Finset.mem_coe, Set.Finite.mem_toFinset] at hy' ⊢
    simp only [w305471, Set.mem_ofPred_eq] at hy' ⊢
    obtain ⟨h1, h2, h3⟩ := hy'
    refine ⟨S.w306885 hS h1 l, ?_, S.w665198 hS ⟨hO, w598112, hD⟩ h3 l⟩
    rw [← w453135, ← w453135, h2]
omit hS in
theorem w315014 {K : Type} [Field K] (A : ValuationSubring K) (x : K) :
    A.valuation x < 1 ↔ x = 0 ∨ x⁻¹ ∉ A := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [← A.valuation_le_one_iff, not_le, Valuation.one_lt_val_iff _ (inv_ne_zero hx), inv_inv]
    simp [hx]

omit hS in
theorem w073297 (O : ValuationSubring Ω) {K : Type} [Field K] (ρ : O →+* K)
    (hρ : ∀ a : O, ρ a = 0 ↔ O.valuation (a : Ω) < 1) (w619450 : ValuationSubring K) :
    ∃ O' : ValuationSubring Ω, O' ≤ O ∧ ∀ a : O, ((a : Ω) ∈ O' ↔ ρ a ∈ w619450) := by
  have hmem : ∀ a : O, ((a : Ω) ∈ (w619450.toSubring.comap ρ).map O.subtype ↔ ρ a ∈ w619450) := by
    intro a
    constructor
    · rintro ⟨b, hb, hba⟩
      have : b = a := Subtype.ext hba
      subst this
      exact hb
    · intro ha
      exact ⟨a, ha, rfl⟩
  have w579418 : ∀ a : O, (a : Ω)⁻¹ ∉ O → ρ a = 0 := fun a ha =>
    (hρ a).2 ((w315014 O a).2 (Or.inr ha))
  refine ⟨{ toSubring := (w619450.toSubring.comap ρ).map O.subtype, mem_or_inv_mem' := ?_ }, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ O
    · by_cases hx' : x⁻¹ ∈ O
      · by_cases h0 : x = 0
        · left
          subst h0
          exact (w619450.toSubring.comap ρ).map O.subtype |>.zero_mem
        · rcases w619450.mem_or_inv_mem (ρ ⟨x, hx⟩) with h | h
          · left
            exact (hmem ⟨x, hx⟩).2 h
          · right
            refine (hmem ⟨x⁻¹, hx'⟩).2 ?_
            have hm : ρ ⟨x, hx⟩ * ρ ⟨x⁻¹, hx'⟩ = 1 := by
              rw [← map_mul, ← map_one ρ]
              congr 1
              exact Subtype.ext (mul_inv_cancel₀ h0)
            rwa [eq_inv_of_mul_eq_one_right hm]
      · left
        refine (hmem ⟨x, hx⟩).2 ?_
        rw [w579418 ⟨x, hx⟩ hx']
        exact w619450.zero_mem
    · right
      have hx' : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left hx
      refine (hmem ⟨x⁻¹, hx'⟩).2 ?_
      rw [w579418 ⟨x⁻¹, hx'⟩ (by simpa using hx)]
      exact w619450.zero_mem
  · rintro x ⟨b, -, rfl⟩
    exact b.2
  · exact hmem

omit hS in
theorem w544985 (O O' : ValuationSubring Ω) {K : Type} [Field K] (ρ : O →+* K)
    (hρ : ∀ a : O, ρ a = 0 ↔ O.valuation (a : Ω) < 1) (w619450 : ValuationSubring K) (hle : O' ≤ O)
    (hmem : ∀ a : O, ((a : Ω) ∈ O' ↔ ρ a ∈ w619450)) (a : O) :
    O'.valuation (a : Ω) < 1 ↔ w619450.valuation (ρ a) < 1 := by
  rw [w315014, w315014]
  by_cases hb : (a : Ω)⁻¹ ∈ O
  · by_cases h0 : (a : Ω) = 0
    · have : a = 0 := Subtype.ext h0
      simp [this]
    · have hm : ρ a * ρ ⟨_, hb⟩ = 1 := by
        rw [← map_mul, ← map_one ρ]
        congr 1
        exact Subtype.ext (mul_inv_cancel₀ h0)
      have w713276 : ρ a ≠ 0 := left_ne_zero_of_mul_eq_one hm
      rw [← eq_inv_of_mul_eq_one_right hm, ← hmem ⟨_, hb⟩]
      simp [h0, w713276]
  · have h1 : ρ a = 0 := (hρ a).2 ((w315014 O a).2 (Or.inr hb))
    simp only [h1, true_or, iff_true]
    exact Or.inr fun h => hb (hle h)


theorem w028530 {l e e' : ℕ} {D D' : Ideal S.R} (hD : D.IsPrime) (hD' : D'.IsPrime) (hI : S.I ≤ D) (hle : D ≤ D')
    (h : S.Loc l D e) (h' : S.Loc l D' e') : e ≤ e' := by
  obtain ⟨Ω, _, _, _, y, hy⟩ := w955610.D.v779970 (k := k) S.prime
  have hgen : S.v893965 y := hy
  obtain ⟨O, hO⟩ := w955610.D.w219048 y hD (hy ▸ hI)
  obtain ⟨K, _, _, ρ, -, hc, hz, hac⟩ := w955610.D.v711957 O hO.1
  have : IsAlgClosed K := hac ‹_›
  let c : k →+* O := (algebraMap k Ω).codRestrict O hO.1
  let ψ : S.R →+* O := MvPolynomial.eval₂Hom c fun i => ⟨y i, hO.2.1 i⟩
  let yb : S.ι → K := fun i => ρ ⟨y i, hO.2.1 i⟩
  have hψ : ∀ P : S.R, ((ψ P : O) : Ω) = aeval y P := by
    intro P
    have : O.subtype.comp ψ = (aeval y : S.R →ₐ[k] Ω).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp only [RingHom.comp_apply, ψ, MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, MvPolynomial.aeval_C]
        rfl
      · intro i
        simp only [RingHom.comp_apply, ψ, MvPolynomial.eval₂Hom_X', AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, MvPolynomial.aeval_X]
        rfl
    exact congrArg (fun f : S.R →+* Ω => f P) this
  have w975063 : ∀ P : S.R, ρ (ψ P) = aeval yb P := by
    intro P
    have : ρ.comp ψ = (aeval yb : S.R →ₐ[k] K).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp only [RingHom.comp_apply, ψ, MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, MvPolynomial.aeval_C]
        exact hc r
      · intro i
        simp [ψ, yb]
    exact congrArg (fun f : S.R →+* K => f P) this
  have hyb : w001567 k yb = D := by
    ext P
    simp only [w001567, RingHom.mem_ker]
    rw [← w975063, hz, hψ]
    exact ((hO.2.2 P)).symm
  obtain ⟨w619450, w398159⟩ := w955610.D.w219048 yb hD' (hyb ▸ hle)
  obtain ⟨O', w658611, w927347⟩ := w073297 O ρ hz w619450
  have w494166 : w082618 O' y D' := by
    refine ⟨fun r => (w927347 ⟨_, hO.1 r⟩).2 ?_, fun i => (w927347 ⟨_, hO.2.1 i⟩).2 (w398159.2.1 i), ?_⟩
    · have := hc r
      rw [this]
      exact w398159.1 r
    · intro P
      rw [← hψ, w544985 O O' ρ hz w619450 w658611 w927347, w975063]
      exact w398159.2.2 P
  rw [← h Ω y O hgen hO, ← h' Ω y O' hgen w494166]
  refine Set.ncard_le_ncard ?_ ((S.w467770 l (S.v987712^[l] y)).subset ?_)
  · rintro y' ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun i => ?_⟩
    have h4 := (w315014 O _).1 (h3 i)
    exact (w315014 O' _).2 (h4.imp id fun h hm => h (w658611 hm))
  · rintro y' ⟨h1, h2, -⟩
    exact ⟨h1, h2⟩
theorem w342543 [IsAlgClosed Ω] (l : ℕ) {z : S.ι → Ω} (hz : S.w662836 z) : ∃ y e, S.w662836 y ∧ S.v987712^[l] y = z ∧
    S.Loc l (w001567 k y) e ∧ S.d ^ (l * S.n) ≤ e * {y | S.w662836 y ∧ S.v987712^[l] y = z}.ncard := by
  classical
  set s := (S.w467770 l z).toFinset with hs
  let w445233 : (S.ι → Ω) → ℕ := fun y => if h : S.w662836 y then
    Classical.choose (S.w724722 hS l (RingHom.ker_isPrime _) h) else 0
  have w681325 : ∀ y, S.w662836 y → S.Loc l (w001567 k y) (w445233 y) := by
    intro y hy
    have := Classical.choose_spec (S.w724722 hS l (RingHom.ker_isPrime _) hy)
    simp only [w445233, hy, ↓reduceDIte]
    exact this.2.2.1
  obtain ⟨χ, w903800, w376265, hχ⟩ := S.w884967 hS l 0
  have w428092 := hχ Ω z w445233 hz (fun y hy _ => w681325 y hy)
  have hsum : ∑ y ∈ s, w445233 y = S.d ^ (l * S.n) := by
    have h1 := congrArg Polynomial.natDegree w428092
    rw [w903800.natDegree_map, w376265] at h1
    simp only [map_zero, sub_zero, Finset.prod_pow_eq_pow_sum,
      Polynomial.natDegree_X_pow] at h1
    rw [← hs] at h1
    exact h1.symm
  have hpos : 0 < S.d ^ (l * S.n) := pow_pos (by have := S.two_le; omega) _
  have w713276 : s.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro h
    rw [h, Finset.sum_empty] at hsum
    omega
  obtain ⟨y, hy, hmax⟩ := Finset.exists_max_image s w445233 w713276
  have hy' : S.w662836 y ∧ S.v987712^[l] y = z := by simpa [hs] using hy
  refine ⟨y, w445233 y, hy'.1, hy'.2, w681325 y hy'.1, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ (S.w467770 l z), ← hs, ← hsum, mul_comm]
  calc ∑ y ∈ s, w445233 y ≤ ∑ _y ∈ s, w445233 y := Finset.sum_le_sum hmax
    _ = s.card * w445233 y := by rw [Finset.sum_const, smul_eq_mul]
omit hS in
theorem w197041 {y : S.ι → Ω} (h : S.w662836 y) (l : ℕ) : S.w662836 (S.v987712^[l] y) ∧ (S.v893965 (S.v987712^[l] y) ↔ S.v893965 y) := by
  induction l with
  | zero => exact ⟨h, Iff.rfl⟩
  | succ l ih => rw [Function.iterate_succ_apply']; exact ⟨ih.1.v987712, (S.w906702 ih.1).trans ih.2⟩
theorem w406097 {l e : ℕ} {D : Ideal S.R} (hD : D.IsPrime) (hI : S.I ≤ D) (h : S.Loc l D e) :
    ∃ ρ ∉ D, ∀ D' : Ideal S.R, D'.IsPrime → D ≤ D' → ρ ∉ D' → S.Loc l D' e := by
  classical
  obtain ⟨K, _, _, _, z₀, rfl⟩ := w955610.D.v779970 hD
  obtain ⟨c, hc⟩ := w955610.D.w611696 (k := k) _ (S.w467770 l (S.v987712^[l] z₀))
  obtain ⟨χ, -, -, hχ⟩ := S.w884967 hS l (∑ i, C (c i) * X i)
  obtain ⟨G, hG⟩ := w803503.w190435 S l
  have hθ : ∀ y : S.ι → K, aeval y (∑ i, C (c i) * X i : S.R) = ∑ i, c i • y i := fun y => by simp [Algebra.smul_def]
  generalize (∑ i, C (c i) * X i : S.R) = θ at hχ hθ
  have key : ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (y : S.ι → Ω) (e' : ℕ), S.w662836 y →
      S.Loc l (w001567 k y) e' → ∃ ν : Polynomial Ω, aeval y (((χ.map (aeval G : S.R →ₐ[k] S.R).toRingHom).comp
        (Polynomial.X + Polynomial.C θ)).coeff e) = (Polynomial.X ^ e' * ν).coeff e ∧
        ((∀ y', S.w662836 y' → S.v987712^[l] y' = S.v987712^[l] y → aeval y θ = aeval y' θ → y' = y) → ν.coeff 0 ≠ 0) := by
    intro Ω _ _ _ y e' hy h'
    choose! e₁ he₁ using fun (y' : S.ι → Ω) (h : S.w662836 y') => S.w724722 hS l (D := w001567 k y') (RingHom.ker_isPrime _) h
    obtain rfl := (he₁ y hy).2.2.2 e' h'
    have h1 := hχ Ω _ e₁ (S.w197041 hy l).1 fun y' h _ => (he₁ y' h).2.2.1
    have h2 : (aeval y : S.R →ₐ[k] Ω).toRingHom.comp (aeval G : S.R →ₐ[k] S.R).toRingHom =
        (aeval (S.v987712^[l] y) : S.R →ₐ[k] Ω).toRingHom := RingHom.ext fun P => by
      rw [← hG Ω y]
      exact comp_aeval_apply (f := G) (aeval y : S.R →ₐ[k] Ω) P
    refine ⟨∏ y' ∈ (S.w467770 l (S.v987712^[l] y)).toFinset.erase y,
      ((Polynomial.X - Polynomial.C (aeval y' θ)) ^ e₁ y').comp (Polynomial.X + Polynomial.C (aeval y θ)), ?_, fun hs => ?_⟩
    · refine (Polynomial.coeff_map (aeval y : S.R →ₐ[k] Ω).toRingHom e).symm.trans (congrArg (fun p : Polynomial Ω => p.coeff e) ?_)
      have h3 : (Polynomial.X + Polynomial.C θ).map (aeval y : S.R →ₐ[k] Ω).toRingHom =
          Polynomial.X + Polynomial.C (aeval y θ) := by rw [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]; rfl
      rw [Polynomial.map_comp, Polynomial.map_map, h2, h1, h3, Polynomial.prod_comp,
        ← Finset.mul_prod_erase _ _ (((S.w467770 l (S.v987712^[l] y)).mem_toFinset (a := y)).2 ⟨hy, rfl⟩),
        Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, add_sub_cancel_right]
    · rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
      refine Finset.prod_ne_zero_iff.2 fun y' hy' e => ?_
      obtain ⟨a1, a2⟩ := Finset.mem_erase.1 hy'
      obtain ⟨a3, w560602⟩ := (Set.Finite.mem_toFinset _).1 a2
      rw [Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C, zero_add] at e
      exact a1 (hs y' a3 w560602 (sub_eq_zero.1 (pow_eq_zero_iff'.1 e).1))
  refine ⟨((χ.map (aeval G : S.R →ₐ[k] S.R).toRingHom).comp (Polynomial.X + Polynomial.C θ)).coeff e, fun hm => ?_,
    fun D' hD' hle hρ => ?_⟩
  · obtain ⟨ν, n1, w570428⟩ := key K z₀ e hI h
    rw [Polynomial.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self] at n1
    exact w570428 (fun y' a b c => hc ⟨a, b⟩ ⟨hI, rfl⟩ ((hθ y').symm.trans (c.symm.trans (hθ z₀)))) (n1.symm.trans hm)
  · obtain ⟨K', _, _, _, z, rfl⟩ := w955610.D.v779970 hD'
    obtain ⟨e', -, -, w681963, -⟩ := S.w724722 hS l hD' (hI.trans hle)
    obtain ⟨ν, n1, -⟩ := key K' z e' (hI.trans hle) w681963
    rw [le_antisymm (S.w028530 hS hD hD' hI hle h w681963) (not_lt.1 fun hlt => hρ (n1.trans ?_))]
    · exact w681963
    · rw [Polynomial.coeff_X_pow_mul', ite_eq_right hlt.not_ge]

omit hS in
theorem w162221 {y : S.ι → Ω} (hy : S.v893965 y) (ht : S.w397363 y = ⊤) {D} (hD : S.v445937 D) {O : ValuationSubring Ω}
    (hc : w082618 O y D) : (∃ w : w877358 k Ω, w770264 w = O) ∧ ∀ a, a ∈ O ↔ ∃ P Q : S.R, Q ∉ D ∧ a = aeval y P / aeval y Q := by
  refine w803503.w834430 (by rw [show w001567 k y = S.I from hy]; exact S.normal) ht hc (hD.2.2.trans ?_)
  rw [← (S.w023851 hy.ge).1 hy, v159054, show adjoin k (Set.range y) = ⊤ from ht]
  exact topEquiv.trdeg_eq
omit hS [IsAlgClosed k] in
theorem w511043 {E : Type} [Field E] [Algebra k E] (φ : E →ₐ[k] Ω) (y : S.ι → E) : S.w397363 (φ ∘ y) = (S.w397363 y).map φ := by
  rw [w397363, w397363, adjoin_map, Set.range_comp]
omit hS in
theorem w827462 {D} (hD : S.v445937 D) (l : ℕ) : S.v445937 (S.push^[l] D) := by
  induction l with
  | zero => exact hD
  | succ l ih => rw [Function.iterate_succ_apply']; exact (S.w027197 ih.1 ih.2.1).2 ih
theorem w568148 {y : S.ι → Ω} (hy : S.w662836 y) (ht : S.w397363 y = ⊤) (l : ℕ) :
    FiniteDimensional (S.w397363 (S.v987712^[l] y)) Ω ∧ Algebra.IsSeparable (S.w397363 (S.v987712^[l] y)) Ω := by
  have h1 : ∀ a ∈ Set.range y, IsSeparable (S.w397363 (S.v987712^[l] y)) a := by
    rintro _ ⟨i, rfl⟩; exact (S.w098043 hS hy l i).1
  have h2 : adjoin (S.w397363 (S.v987712^[l] y)) (Set.range y) = ⊤ := adjoin_eq_top_of_adjoin_eq_top k ht
  have h3 := finiteDimensional_adjoin fun a ha => (h1 a ha).isIntegral
  rw [h2] at h3
  exact ⟨topEquiv.toLinearEquiv.finiteDimensional, ⟨fun a => mem_separableClosure_iff.1
    ((h2.ge.trans (adjoin_le_iff.2 fun a ha => mem_separableClosure_iff.2 (h1 a ha))) (mem_top (x := a)))⟩⟩
theorem w439145 [IsAlgClosed Ω] {l e : ℕ} {y : S.ι → Ω} (hy : S.v893965 y) {D} (hI : S.I ≤ D) {O : ValuationSubring Ω}
    (hc : w082618 O y D) (h : S.Loc l D e) {K : Type} [Field K] [Algebra k K] [IsAlgClosed K] {r : Ω → K}
    (hr : w803503.w540751 k O r) (hs : ∀ b, ∃ a ∈ O, r a = b) : 0 < (S.w397363 (S.v987712^[l] (r ∘ y))).relfinrank (S.w397363 (r ∘ y)) ∧
    {y' | S.w662836 y' ∧ S.v987712^[l] y' = S.v987712^[l] y ∧ w082618 O y' D}.ncard =
      e * (S.w397363 (S.v987712^[l] (r ∘ y))).relfinrank (S.w397363 (r ∘ y)) := by
  have h0 := hr.w770325 hc
  have hY : {b | w001567 k b = w001567 k (r ∘ y) ∧ S.v987712^[l] b = S.v987712^[l] (r ∘ y)}.Finite :=
    (S.w467770 l _).subset fun b hb => ⟨hI.trans (hb.1.trans h0).ge, hb.2⟩
  have hg := (S.w197041 hy.ge l).2.2 hy
  rw [← S.w770642 hS (hI.trans h0.ge) l]
  refine ⟨(Set.ncard_pos hY).2 ⟨_, rfl, rfl⟩, w803503.w818806 ((S.w467770 l _).subset fun b hb => ⟨hb.1, hb.2.1⟩) hY
    (fun y' => r ∘ y') (fun y' hy' => ⟨(hr.w770325 hy'.2.2).trans h0.symm, ?_⟩) e fun b hb => ?_⟩
  · rw [(hr.v987712 hc.1 S hy'.2.2.2.1 l).1, (hr.v987712 hc.1 S hc.2.1 l).1, hy'.2.1]
  choose ζ w617143 w020316 using fun i => hs (b i)
  obtain rfl : r ∘ ζ = b := funext w020316
  have w305471 : ∀ {a b : S.ι → Ω}, (∀ i, b i ∈ O) → (∀ i, O.valuation (a i - b i) < 1) → (∀ i, a i ∈ O) ∧ r ∘ a = r ∘ b :=
    fun {a b} hb hab => by
      have ha : ∀ i, a i ∈ O := fun i => by simpa using add_mem ((O.valuation_le_one_iff _).1 (hab i).le) (hb i)
      exact ⟨ha, funext fun i => (hr.v453672 (ha i) (hb i)).2 (hab i)⟩
  obtain ⟨y', a1, a2, a3⟩ := S.w808150 l hg O hc.1 ζ w617143
    (fun P hP => ((hr.w219048 hc.1 w617143).2.2 P).1 ((hb.1.trans h0).ge (hI hP))) fun i =>
      (hr.v453672 ((hr.v987712 hc.1 S w617143 l).2 i) ((hr.v987712 hc.1 S hc.2.1 l).2 i)).1
        (congrFun ((hr.v987712 hc.1 S w617143 l).1.symm.trans (hb.2.trans (hr.v987712 hc.1 S hc.2.1 l).1)) i)
  obtain ⟨w560602, w531508⟩ := w305471 w617143 a3
  have w219048 : ∀ {a : S.ι → Ω}, (∀ i, a i ∈ O) → r ∘ a = r ∘ ζ → w082618 O a D := fun {a} ha e => by
    have := hr.w219048 hc.1 ha
    rwa [e, hb.1, h0] at this
  refine Eq.trans (congrArg Set.ncard ?_) (h Ω y' O ((S.w197041 a1 l).2.1 (by rw [a2]; exact hg)) (w219048 w560602 w531508))
  refine Set.ext fun a => ⟨fun ha => ⟨ha.1.1, ha.1.2.1.trans a2.symm, fun i => ?_⟩, fun ha => ?_⟩
  · exact (hr.v453672 (ha.1.2.2.2.1 i) (w560602 i)).1 (congrFun (ha.2.trans w531508.symm) i)
  · obtain ⟨w747348, w583709⟩ := w305471 w560602 ha.2.2
    exact ⟨⟨ha.1, ha.2.1.trans a2, w219048 w747348 (w583709.trans w531508)⟩, w583709.trans w531508⟩
theorem w754008 {l e e₀ : ℕ} {y : S.ι → Ω} (hy : S.v893965 y) (ht : S.w397363 y = ⊤) {D} (hD : S.v445937 D) {w : w877358 k Ω}
    (hc : w082618 (w770264 w) y D) (h : S.Loc l D e) {v : w877358 k (S.w397363 (S.v987712^[l] y))}
    (hl : w070328 (S.w397363 (S.v987712^[l] y)).val w v e₀) : e₀ = e := by
  classical
  obtain ⟨_, _⟩ := S.w568148 hS hy.ge ht l
  have hvw : (w770264 w).comap (algebraMap (S.w397363 (S.v987712^[l] y)) Ω) = w770264 v := by
    ext a
    refine (w.w000389 (u := (S.w397363 (S.v987712^[l] y)).val a)).symm.trans (Iff.trans ?_ v.w000389)
    rw [w.w520643, v.w520643, map_eq_zero, hl.2]
    exact or_congr_right (mul_nonneg_iff_of_pos_left (by exact_mod_cast hl.1))
  have w144612 : w082618 (w770264 v) (w803503.v105279 k (S.v987712^[l] y)) (S.push^[l] D) := by
    rw [← hvw]
    exact (w803503.w143463 (S.w397363 (S.v987712^[l] y)).val (w803503.v105279 k (S.v987712^[l] y)) _).2 (w803503.w554226 S hc l)
  have w514042 := (w803503.w596814 v).top (w803503.w032077 v) w144612 (S.w162221 ((w803503.w120061 _).trans ((S.w197041 hy.ge l).2.2 hy)) (w803503.v477553 (S.v987712^[l] y))
    (S.w827462 hD l) w144612).2
  have lw := (S.w162221 hy ht hD hc).2
  have w731930 := (w803503.w596814 w).top (w803503.w032077 w) hc lw
  obtain ⟨ψ, hψ⟩ := w802534 _ hl
  obtain ⟨O, hO, -⟩ := w776436 (L := AlgebraicClosure Ω) (w770264 w) (Empty.elim : Empty → AlgebraicClosure Ω)
    (algebraicIndependent_empty_type_iff.2 (algebraMap Ω (AlgebraicClosure Ω)).injective)
  let ι₀ := IsScalarTower.toAlgHom k Ω (AlgebraicClosure Ω)
  have w494166 : O.comap (ι₀ : Ω →+* AlgebraicClosure Ω) = w770264 w := hO
  have hc' : w082618 O (ι₀ ∘ y) D := (w803503.w143463 ι₀ y D).1 (by rw [w494166]; exact hc)
  obtain ⟨K, _, _, ρ, r1, r2, w080042, w773159⟩ := w955610.D.v711957 O hc'.1
  have := w773159 inferInstance
  obtain ⟨r, hr⟩ : ∃ r : AlgebraicClosure Ω → K, ∀ a (ha : a ∈ O), r a = ρ ⟨a, ha⟩ :=
    ⟨fun a => if h : a ∈ O then ρ ⟨a, h⟩ else 0, fun a ha => dite_eq_left ha⟩
  have hm : ∀ a : w770264 w, ((ι₀ : Ω →+* AlgebraicClosure Ω).comp (w770264 w).subtype) a ∈ O := fun a => w494166.ge a.2
  obtain ⟨j, hj⟩ : ∃ j : v949032 w →ₐ[k] K, j ∘ v040221 w ∘ y = r ∘ ι₀ ∘ y := by
    let j₀ : v949032 w →+* K := Ideal.Quotient.lift (IsLocalRing.maximalIdeal (w770264 w)) (ρ.comp (RingHom.codRestrict _ O hm))
      fun a ha => (w080042 _).2 ((w803503.w559312 (ι₀ : Ω →+* AlgebraicClosure Ω) (a : Ω)).1 (by
        rw [w494166]; exact ((w770264 w).valuation_lt_one_iff a).1 ha))
    have w095346 : ∀ a (ha : a ∈ w770264 w), j₀ (IsLocalRing.residue (w770264 w) ⟨a, ha⟩) = r (ι₀ a) := fun a ha =>
      (hr (ι₀ a) (hm ⟨a, ha⟩)).symm
    refine ⟨⟨j₀, fun c => (w095346 _ (w509576 w c)).trans ?_⟩, funext fun i => ?_⟩
    · rw [ι₀.commutes, hr _ (hc'.1 c), r2]
    · have e : v040221 w (y i) = IsLocalRing.residue (w770264 w) ⟨y i, hc.2.1 i⟩ := dite_eq_left (hc.2.1 i)
      exact (congrArg j₀ e).trans (w095346 _ _)
  obtain ⟨c1, c2⟩ := S.w439145 hS ((w803503.w879837 ι₀ y).trans hy) hD.2.1 hc' h (w803503.w692192 hc'.1 ρ r2 w080042 hr)
    fun b => by obtain ⟨a, rfl⟩ := r1 b; exact ⟨a, a.2, hr a a.2⟩
  have w915672 : S.w397363 (S.v987712^[l] (v040221 w ∘ y)) = ψ.fieldRange := by
    rw [((w803503.w596814 w).v987712 hc.1 S hc.2.1 l).1, show v040221 w ∘ S.v987712^[l] y = ψ ∘ v040221 v ∘ w803503.v105279 k (S.v987712^[l] y) from
      funext fun i => (hψ (w803503.v105279 k (S.v987712^[l] y) i)).symm, S.w511043, AlgHom.fieldRange_eq_map]
    exact congrArg (IntermediateField.map ψ) w514042
  rw [← hj, w803503.w173693 S j, S.w511043 j, S.w511043 j, relfinrank_map_map, w915672, show S.w397363 (v040221 w ∘ y) = ⊤ from w731930,
    relfinrank_top_right] at c1 c2
  have w905775 := w955610.D.w337984 O v (by
    rw [IsScalarTower.algebraMap_eq _ Ω (AlgebraicClosure Ω), ← ValuationSubring.comap_comap, hO, hvw]) w e₀ hl ψ hψ
  refine Nat.eq_of_mul_eq_mul_right c1 (w905775.symm.trans (Eq.trans ?_ c2))
  refine Set.ncard_congr (fun σ _ => σ.restrictScalars k ∘ y) (fun σ hσ => ⟨((w803503.w879837 _ y).trans hy).ge, ?_, ?_⟩)
    (fun σ σ' _ _ e => AlgHom.ext fun a => w803503.w390879 (σ.restrictScalars k) (σ'.restrictScalars k) e a (ht.ge mem_top))
    fun y' hy' => ?_
  · rw [w803503.w173693, w803503.w173693]
    exact funext fun i => (σ.commutes (w803503.v105279 k (S.v987712^[l] y) i)).trans (IsScalarTower.algebraMap_apply _ Ω _ _)
  · have e : O.comap (σ.restrictScalars k : Ω →+* AlgebraicClosure Ω) = w770264 w := hσ
    exact (w803503.w143463 _ y D).1 (by rw [e]; exact hc)
  · have w586492 : S.v893965 (ι₀ ∘ y) := (w803503.w879837 ι₀ y).trans hy
    have g1 : S.v893965 y' := (S.w197041 hy'.1 l).2.1 (by rw [hy'.2.1]; exact (S.w197041 w586492.ge l).2.2 w586492)
    obtain ⟨τ, hτ⟩ := w955610.D.v905798 (k := k) (w586492.trans g1.symm)
    obtain ⟨φ, hφ⟩ : ∃ φ : Ω →ₐ[k] AlgebraicClosure Ω, φ ∘ y = y' := ⟨τ.toAlgHom.comp ι₀, hτ⟩
    have g2 : φ ∘ S.v987712^[l] y = ι₀ ∘ S.v987712^[l] y := by rw [← w803503.w173693, ← w803503.w173693, hφ, hy'.2.1]
    refine ⟨⟨(φ : Ω →+* AlgebraicClosure Ω), fun a => (w803503.w390879 φ ι₀ g2 a a.2).trans
      (IsScalarTower.algebraMap_apply _ Ω _ a).symm⟩, ?_, hφ⟩
    have w731638 := (S.w162221 hy ht hD ((w803503.w143463 φ y D).2 (by rw [hφ]; exact hy'.2.2))).2
    exact SetLike.ext fun a => (w731638 a).trans (lw a).symm
theorem w642282 {l e : ℕ} {y : S.ι → Ω} (hy : S.v893965 y) {O : ValuationSubring Ω} {D} (hD : S.v445937 D) (hc : w082618 O y D)
    (h : S.Loc l D e) : ∃ u ∈ S.w397363 y, O.valuation u < 1 ∧ u ≠ 0 ∧
      (∀ a ∈ S.w397363 y, a ≠ 0 → ∃ n : ℤ, O.valuation a = O.valuation u ^ n) ∧
      (∀ a ∈ S.w397363 (S.v987712^[l] y), a ≠ 0 → ∃ n : ℤ, O.valuation a = O.valuation u ^ (e * n)) ∧
      ∃ a ∈ S.w397363 (S.v987712^[l] y), O.valuation a = O.valuation u ^ e := by
  obtain ⟨L, _, _, φ, y, rfl, ht⟩ : ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (φ : L →ₐ[k] Ω) (y' : S.ι → L),
      y = φ ∘ y' ∧ S.w397363 y' = ⊤ := ⟨adjoin k (Set.range y), _, _, (adjoin k (Set.range y)).val, w803503.v105279 k y, rfl, w803503.v477553 y⟩
  replace hy : S.v893965 y := (w803503.w879837 φ y).symm.trans hy
  replace hc := (w803503.w143463 φ y D).2 hc
  obtain ⟨w, hw⟩ := (S.w162221 hy ht hD hc).1
  have := (S.w568148 hS hy.ge ht l).1
  obtain ⟨⟨v, e₀⟩, hl, -⟩ := w171239 (S.w397363 (S.v987712^[l] y)).val (by
    rw [v857391, fieldRange_val]; exact Module.finrank_pos) w
  obtain rfl : e₀ = e := S.w754008 hS hy ht hD (by rw [hw]; exact hc) h hl
  have le : ∀ a b, w.val a ≤ w.val b → O.valuation (φ a) ≤ O.valuation (φ b) := fun a b hab =>
    (w803503.w042375 (φ : L →+* Ω) a b).1 (by rw [← hw]; exact (w.val.isEquiv_valuation_valuationSubring a b).1 hab)
  have key : ∀ a, a ≠ 0 → O.valuation (φ a) = O.valuation (φ w.w405995) ^ w.v121985 a := fun a ha => by
    have e : w.val a = w.val (w.w405995 ^ w.v121985 a) := by
      rw [w.v994837 ha, w.v994837 (zpow_ne_zero _ w.w366030), w.w674486, w.w732602, mul_one]
    rw [← map_zpow₀, ← map_zpow₀]
    exact le_antisymm (le _ _ e.le) (le _ _ e.ge)
  rw [w803503.w173693, S.w511043, S.w511043, ht]
  refine ⟨φ w.w405995, ⟨_, mem_top, rfl⟩, (w803503.w559312 (φ : L →+* Ω) _).1 (by
    rw [← hw]; exact (w803503.w748729 w).2 (w.w263539.1 w.w275531.le)), (map_ne_zero φ).2 w.w366030, ?_, ?_,
    φ v.w405995, ⟨_, v.w405995.2, rfl⟩, ?_⟩
  · rintro _ ⟨a, -, rfl⟩ ha
    exact ⟨_, key a ((map_ne_zero φ).1 ha)⟩
  · rintro _ ⟨a, ha', rfl⟩ ha
    exact ⟨v.v121985 ⟨a, ha'⟩, (key a ((map_ne_zero φ).1 ha)).trans (congrArg _ (hl.2 ⟨a, ha'⟩))⟩
  · have e1 : w.v121985 v.w405995 = e₀ * v.v121985 v.w405995 := hl.2 v.w405995
    rw [key _ fun e => v.w366030 (Subtype.ext e), e1, v.w732602, mul_one, zpow_natCast]

theorem w536584 : {D | S.v445937 D ∧ S.w103285 D}.Finite := by
  obtain ⟨Δ, hΔ, -, w854758, -⟩ := S.w083658 hS
  obtain ⟨Ω', _, _, y, hy, -⟩ := S.w211147
  have w489992 : S.push S.I = S.I := by
    have h1 := S.w623717 y
    have h2 : S.v893965 (S.v987712 y) := (S.w906702 hy.ge).2 hy
    rw [hy] at h1
    rw [← h1]
    exact h2
  have hg : bind₁ S.F Δ ∉ S.I := by
    intro h
    have h' : Δ ∈ S.push S.I := Ideal.mem_comap.2 h
    rw [w489992] at h'
    exact hΔ h'
  refine (S.w260724 hg).subset ?_
  rintro D ⟨hD, hc⟩
  exact ⟨hD, Ideal.mem_comap.1 (w854758 D hD.1 hD.2.1 hc)⟩
omit hS in
theorem w278237 {D : Ideal S.R} (h : S.v445937 D) (j : ℕ) : S.v445937 (S.push^[j] D) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact (S.w027197 ih.1 ih.2.1).2 ih

omit hS in
theorem w724034 {D : Ideal S.R} (h : S.v445937 D) : ∃ D', S.v445937 D' ∧ S.push D' = D := by
  obtain ⟨K, _, _, _, z, hz⟩ := w955610.D.v779970 (k := k) h.1
  have w083105 : S.w662836 z := by unfold w662836; rw [hz]; exact h.2.1
  obtain ⟨y, hy, rfl⟩ := S.w069986 w083105
  have hp : (w001567 k y).IsPrime := by unfold w001567; exact RingHom.ker_isPrime _
  refine ⟨w001567 k y, ?_, ?_⟩
  · exact (S.w027197 hp hy).1 (by rw [← S.w623717 y, hz]; exact h)
  · rw [← S.w623717 y, hz]

omit hS in
theorem w445198 {D : Ideal S.R} (h : S.v445937 D) :
    S.w767836 D ↔ ∃ π, 0 < π ∧ ∀ D', S.v445937 D' → (S.push^[π] D' = D ↔ D' = D) := by
  constructor
  · intro hE
    set B : Set (Ideal S.R) := {D' | S.v445937 D' ∧ ∃ j, S.push^[j] D' = D} with hB
    have hfin : B.Finite := hE
    have : Finite B := hfin.to_subtype
    have hpre : ∀ x : B, ∃ y : B, S.push y.1 = x.1 := by
      rintro ⟨x, hx, j, hj⟩
      obtain ⟨y, hy, hyx⟩ := S.w724034 hx
      exact ⟨⟨y, hy, j + 1, by rw [Function.iterate_succ_apply, hyx, hj]⟩, hyx⟩
    choose g hg using hpre
    have ginj : Function.Injective g := fun a b hab => Subtype.ext (by rw [← hg a, ← hg b, hab])
    have w204484 := Finite.injective_iff_surjective.1 ginj
    have hclosed : ∀ x : B, S.push x.1 ∈ B := by
      intro x
      obtain ⟨y, rfl⟩ := w204484 x
      rw [hg]
      exact y.2
    obtain ⟨f, hf⟩ : ∃ f : B → B, ∀ x, (f x).1 = S.push x.1 :=
      ⟨fun x => ⟨_, hclosed x⟩, fun _ => rfl⟩
    have finj : Function.Injective f := by
      intro a b hab
      obtain ⟨a', rfl⟩ := w204484 a
      obtain ⟨b', rfl⟩ := w204484 b
      have h1 := congrArg Subtype.val hab
      rw [hf, hf, hg, hg] at h1
      rw [Subtype.ext h1]
    have w435548 := Finite.injective_iff_surjective.1 finj
    obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm B, ⇑σ = f := ⟨Equiv.ofBijective f ⟨finj, w435548⟩, rfl⟩
    have w107972 : ∀ n (x : B), ((f^[n]) x).1 = S.push^[n] x.1 := by
      intro n
      induction n with
      | zero => intro x; rfl
      | succ n ih =>
        intro x
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hf, ih]
    have key : ∀ x : B, S.push^[orderOf σ] x.1 = x.1 := by
      intro x
      rw [← w107972, ← hσ, Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one]
      rfl
    refine ⟨orderOf σ, orderOf_pos σ, fun D' hD' => ⟨fun h' => ?_, fun h' => ?_⟩⟩
    · have h2 : S.push^[orderOf σ] D' = D' := key ⟨D', hD', _, h'⟩
      exact h2.symm.trans h'
    · rw [h']
      exact key ⟨D, h, 0, rfl⟩
  · rintro ⟨π, hπ, hD⟩
    have hper : Function.IsPeriodicPt S.push π D := (hD D h).2 rfl
    have h1 : ∀ q D', S.v445937 D' → S.push^[q * π] D' = D → D' = D := by
      intro q
      induction q with
      | zero => intro D' _ h'; simpa using h'
      | succ q ih =>
        intro D' hD' h'
        have h3 : S.push^[q * π] (S.push^[π] D') = D := by
          rw [← Function.iterate_add_apply]
          rw [show (q + 1) * π = q * π + π by ring] at h'
          exact h'
        exact (hD D' hD').1 (ih _ (S.w278237 hD' π) h3)
    have h2 : ∀ r D', S.v445937 D' → ∃ D'', S.v445937 D'' ∧ S.push^[r] D'' = D' := by
      intro r
      induction r with
      | zero => intro D' hD'; exact ⟨D', hD', rfl⟩
      | succ r ih =>
        intro D' hD'
        obtain ⟨E, hE, w745764⟩ := ih D' hD'
        obtain ⟨F, hF, rfl⟩ := S.w724034 hE
        exact ⟨F, hF, by rw [Function.iterate_succ_apply]; exact w745764⟩
    apply Set.Finite.subset (Set.finite_range (fun r : Fin π => S.push^[r] D))
    rintro D' ⟨hD', j, hj⟩
    obtain ⟨E, hE, w745764⟩ := h2 (j * π - j) D' hD'
    have w061180 : j ≤ j * π := Nat.le_mul_of_pos_right _ hπ
    have h4 : S.push^[j * π] E = D := by
      rw [show j * π = j + (j * π - j) by omega, Function.iterate_add_apply, w745764, hj]
    have w193190 : E = D := h1 j E hE h4
    refine ⟨⟨(j * π - j) % π, Nat.mod_lt _ hπ⟩, ?_⟩
    show S.push^[(j * π - j) % π] D = D'
    rw [hper.iterate_mod_apply, ← w193190, w745764]
omit [IsAlgClosed k] hS in
theorem w044565 (s : Set Ω) : v159054 (⊥ : IntermediateField k Ω) s = v159054 k s := by
  unfold v159054
  have h0 : Algebra.trdeg k (⊥ : IntermediateField k Ω) = 0 := by
    rw [trdeg_eq_zero_iff]; infer_instance
  have : FaithfulSMul (⊥ : IntermediateField k Ω) (adjoin (⊥ : IntermediateField k Ω) s) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (RingHom.injective _)
  have h1 := trdeg_add_eq k (⊥ : IntermediateField k Ω) (A := adjoin (⊥ : IntermediateField k Ω) s)
  rw [h0, zero_add] at h1
  rw [h1]
  have h2 : (adjoin (⊥ : IntermediateField k Ω) s).restrictScalars k = adjoin k s := by
    rw [restrictScalars_adjoin]
    refine le_antisymm (adjoin_le_iff.mpr (Set.union_subset ?_ (subset_adjoin k s)))
      (adjoin.mono _ _ _ Set.subset_union_right)
    intro x hx
    exact (bot_le : (⊥ : IntermediateField k Ω) ≤ adjoin k s) hx
  rw [← h2]
  rfl



omit hS in
theorem w003140 (l : ℕ) (y : S.ι → Ω) :
    w001567 k (S.v987712^[l] y) = S.push^[l] (w001567 k y) := by
  induction l generalizing y with
  | zero => rfl
  | succ l ih => rw [Function.iterate_succ_apply, ih, S.w623717, Function.iterate_succ_apply]

omit hS [IsAlgClosed k] in
theorem w571058 {Ω' : Type} [Field Ω'] [Algebra k Ω'] (τ : Ω →ₐ[k] Ω') (l : ℕ)
    (y : S.ι → Ω) : S.v987712^[l] (τ ∘ y) = τ ∘ S.v987712^[l] y := by
  induction l generalizing y with
  | zero => rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
    congr 1
    funext i
    show aeval (τ ∘ y) (S.F i) = τ (aeval y (S.F i))
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    rfl

omit hS [IsAlgClosed k] in
theorem w627504 {ι Ω' : Type} [Field Ω'] [Algebra k Ω'] (τ : Ω →ₐ[k] Ω')
    (y : ι → Ω) : w001567 k (τ ∘ y) = w001567 k y := by
  ext P
  simp only [w001567, RingHom.mem_ker]
  rw [show aeval (⇑τ ∘ y) P = τ (aeval y P) by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]; rfl]
  exact map_eq_zero_iff τ τ.toRingHom.injective

omit hS in
theorem w746466 [IsAlgClosed Ω] {D : Ideal S.R} {π : ℕ} (hπ : S.push^[π] D = D)
    {z : S.ι → Ω} (hz : w001567 k z = D) : ∃ y, w001567 k y = D ∧ S.v987712^[π] y = z := by
  obtain ⟨τ, hτ⟩ := w955610.D.v905798 (y := S.v987712^[π] z) (y' := z)
    (by rw [S.w003140, hz, hπ])
  refine ⟨(τ : Ω →ₐ[k] Ω) ∘ z, ?_, ?_⟩
  · rw [w627504, hz]
  · rw [S.w571058]
    exact hτ

theorem w263016 [IsAlgClosed Ω] {D : Ideal S.R} (h : S.v445937 D) {π : ℕ}
    (hπ : S.push^[π] D = D) {z : S.ι → Ω} (hz : w001567 k z = D) :
    {y | w001567 k y = D ∧ S.v987712^[π] y = z}.ncard * S.d ^ π = S.d ^ (π * S.n) := by
  obtain ⟨w253539, w354864, w378975⟩ := S.w746466 hπ hz
  have w408410 : S.w662836 w253539 := by
    show S.I ≤ w001567 k w253539
    rw [w354864]; exact h.2.1
  have hc := S.w770642 hS w408410 π
  rw [w354864, w378975] at hc
  rw [hc]
  have hlt : Algebra.trdeg k (S.R ⧸ D) < Cardinal.aleph0 :=
    lt_of_le_of_lt le_self_add (by rw [h.2.2]; exact Cardinal.natCast_lt_aleph0)
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.mp hlt
  have hmn : m + 1 = S.n := by
    have := h.2.2
    rw [hm] at this
    exact_mod_cast this
  have w592256 : v159054 (⊥ : IntermediateField k Ω) (Set.range w253539) = (m : Cardinal) := by
    rw [w044565, w955610.D.w911380, w354864, hm]
  have w571671 := S.w720527 ⊥ w408410 w592256 π
  rw [w378975, bot_sup_eq, bot_sup_eq] at w571671
  have w375690 : S.v201174 ⊥ z = S.v201174 ⊥ w253539 := S.w470578 (hz.trans w354864.symm)
  rw [w375690] at w571671
  have hr := Nat.eq_of_mul_eq_mul_right (S.w121720 ⊥ w408410) w571671
  rw [hr, ← pow_add, ← hmn]
  ring_nf


omit hS [IsAlgClosed k] in
theorem w678798 (x : S.ι → Ω) (P : S.R) : aeval x P ∈ S.w397363 x := by
  apply IntermediateField.algebra_adjoin_le_adjoin k (Set.range x)
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨P, rfl⟩

omit hS [IsAlgClosed k] in
theorem w032507 (l : ℕ) (y : S.ι → Ω) : S.w397363 (S.v987712^[l] y) ≤ S.w397363 y := by
  induction l with
  | zero => exact le_rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    refine le_trans ?_ ih
    rw [w397363, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact w678798 S _ _

omit hS in
theorem w845296 {y : S.ι → Ω} (hy : S.w662836 y) (l : ℕ) : S.w662836 (S.v987712^[l] y) := by
  induction l with
  | zero => exact hy
  | succ l ih => rw [Function.iterate_succ_apply']; exact ih.v987712

omit hS in
theorem w775966 {y : S.ι → Ω} (hy : S.v893965 y) (l : ℕ) : S.v893965 (S.v987712^[l] y) := by
  induction l with
  | zero => exact hy
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    exact (S.w906702 (w845296 S (le_of_eq hy.symm) l)).2 ih

omit hS in
theorem w638376 : Algebra.trdeg k (S.R ⧸ S.I) = S.n := by
  obtain ⟨Ω', _, _, y, hy, -⟩ := S.w211147
  rw [← hy, ← w955610.D.w911380]
  exact (S.w023851 (le_of_eq hy.symm)).1 hy

omit hS in
theorem w393046 {y : S.ι → Ω} (hy : S.w662836 y) {D : Ideal S.R} (h : S.v445937 D) {l : ℕ}
    (hl : w001567 k (S.v987712^[l] y) = D) : S.v445937 (w001567 k y) := by
  refine ⟨by unfold w001567; exact RingHom.ker_isPrime _, hy, ?_⟩
  have hD := h.2.2
  rw [← hl, ← w955610.D.w911380] at hD
  rw [← w955610.D.w911380]
  have h1 : v159054 k (Set.range (S.v987712^[l] y)) ≤ v159054 k (Set.range y) :=
    trdeg_le_of_injective (IntermediateField.inclusion (w032507 S l y))
      (IntermediateField.inclusion_injective _)
  have h2 : v159054 k (Set.range y) ≤ S.n := by
    rw [w955610.D.w911380, ← w638376 S]
    refine trdeg_le_of_surjective (Ideal.Quotient.factorₐ k hy) ?_
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨Ideal.Quotient.mk _ p, rfl⟩
  have h3 : v159054 k (Set.range y) ≠ S.n := by
    intro he
    have hg := w775966 S ((S.w023851 hy).2 he) l
    rw [w955610.D.w911380, hg, w638376 S] at hD
    norm_cast at hD
    omega
  obtain ⟨m, hm⟩ : ∃ m : ℕ, v159054 k (Set.range y) = m :=
    Cardinal.lt_aleph0.1 (lt_of_le_of_lt h2 (Cardinal.natCast_lt_aleph0))
  obtain ⟨j, hj⟩ : ∃ j : ℕ, v159054 k (Set.range (S.v987712^[l] y)) = j :=
    Cardinal.lt_aleph0.1 (lt_of_le_of_lt (h1.trans h2) (Cardinal.natCast_lt_aleph0))
  rw [hm] at h1 h2 h3 ⊢
  rw [hj] at h1 hD
  norm_cast at h1 h2 h3 hD ⊢
  omega

theorem w698061 [IsAlgClosed Ω] (l : ℕ) {z : S.ι → Ω} (hz : S.w662836 z) :
    ∃ f : (S.ι → Ω) → ℕ, ∑ y ∈ (S.w467770 l z).toFinset, f y = S.d ^ (l * S.n) ∧
      ∀ y, S.w662836 y → 0 < f y ∧ ∀ e', S.Loc l (w001567 k y) e' → e' = f y := by
  classical
  have hp : ∀ y : S.ι → Ω, (w001567 k y).IsPrime := fun y => RingHom.ker_isPrime _
  let f : (S.ι → Ω) → ℕ := fun y =>
    if hy : S.w662836 y then (S.w724722 hS l (hp y) hy).choose else 0
  have hf : ∀ y (hy : S.w662836 y), f y = (S.w724722 hS l (hp y) hy).choose := fun y hy => dif_pos hy
  obtain ⟨χ, hm, hd, hχ⟩ := S.w884967 hS l 0
  have hc := hχ Ω z f hz fun y hy _ => by
    rw [hf y hy]; exact (S.w724722 hS l (hp y) hy).choose_spec.2.2.1
  refine ⟨f, ?_, fun y hy => ?_⟩
  · have h2 := congrArg Polynomial.natDegree hc
    rw [hm.natDegree_map, hd, Polynomial.natDegree_prod_of_monic] at h2
    · rw [h2]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [(Polynomial.monic_X_sub_C _).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    · intro y _
      exact (Polynomial.monic_X_sub_C _).pow _
  · rw [hf y hy]
    exact ⟨(S.w724722 hS l (hp y) hy).choose_spec.1,
      (S.w724722 hS l (hp y) hy).choose_spec.2.2.2⟩

theorem w902924 [IsAlgClosed Ω] {D : Ideal S.R} (h : S.v445937 D) {π e : ℕ}
    (hπ : S.push^[π] D = D) (he : S.Loc π D e) {z : S.ι → Ω} (hz : w001567 k z = D) :
    ∃ c r : ℕ, 0 < c ∧ c * S.d ^ π = S.d ^ (π * S.n) ∧ e * c + r = S.d ^ (π * S.n) ∧
      (r = 0 ↔ ∀ y, S.w662836 y → S.v987712^[π] y = z → w001567 k y = D) := by
  classical
  have w408410 : S.w662836 z := show S.I ≤ w001567 k z by rw [hz]; exact h.2.1
  obtain ⟨f, hsum, hf⟩ := S.w698061 hS π w408410
  have hcard := S.w263016 hS h hπ hz
  set T := (S.w467770 π z).toFinset
  have hT : ∀ y, y ∈ T ↔ S.w662836 y ∧ S.v987712^[π] y = z := fun y => Set.Finite.mem_toFinset _
  have w107372 : ((T.filter fun y => w001567 k y = D : Finset _) : Set (S.ι → Ω)) =
      {y | w001567 k y = D ∧ S.v987712^[π] y = z} := by
    ext y
    simp only [Finset.coe_filter, hT, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
    · rintro ⟨h3, h2⟩; exact ⟨⟨show S.I ≤ w001567 k y by rw [h3]; exact h.2.1, h2⟩, h3⟩
  have hpos : 0 < S.d ^ (π * S.n) := pow_pos (by have := S.two_le; omega) _
  refine ⟨(T.filter fun y => w001567 k y = D).card, ∑ y ∈ T.filter (fun y => ¬ w001567 k y = D), f y,
    ?_, ?_, ?_, ?_⟩
  · rw [← Set.ncard_coe_finset, w107372]
    rcases Nat.eq_zero_or_pos {y | w001567 k y = D ∧ S.v987712^[π] y = z}.ncard with h0 | h0
    · rw [h0, zero_mul] at hcard; omega
    · exact h0
  · rw [← Set.ncard_coe_finset, w107372, hcard]
  · rw [← hsum, ← Finset.sum_filter_add_sum_filter_not T (fun y => w001567 k y = D)]
    congr 1
    rw [Finset.card_eq_sum_ones, Finset.mul_sum, mul_one]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [Finset.mem_filter, hT] at hy
    exact (hf y hy.1.1).2 e (hy.2 ▸ he)
  · rw [Finset.sum_eq_zero_iff]
    constructor
    · intro h0 y hy hyz
      by_contra w713276
      have := h0 y (by rw [Finset.mem_filter, hT]; exact ⟨⟨hy, hyz⟩, w713276⟩)
      have := (hf y hy).1
      omega
    · intro w264725 y hy
      rw [Finset.mem_filter, hT] at hy
      exact absurd (w264725 y hy.1.1 hy.1.2) hy.2

theorem w540715 {D : Ideal S.R} (h : S.v445937 D) {π e : ℕ} (hπ : S.push^[π] D = D) (he : S.Loc π D e) :
    e ≤ S.d ^ π ∧ (e = S.d ^ π ↔ ∀ D', S.v445937 D' → S.push^[π] D' = D → D' = D) := by
  obtain ⟨K, _, _, _, z, hz⟩ := w955610.D.v779970 (k := k) h.1
  obtain ⟨c, r, hc, hcd, hs, hr⟩ := S.w902924 hS h hπ he hz
  refine ⟨?_, ⟨fun hed D' hD' w489992 => ?_, fun w264725 => ?_⟩⟩
  · refine Nat.le_of_mul_le_mul_right ?_ hc
    rw [mul_comm (S.d ^ π), hcd, ← hs]
    exact Nat.le_add_right _ _
  · by_contra w713276
    obtain ⟨K', _, _, _, w, hw⟩ := w955610.D.v779970 (k := k) hD'.1
    have hz' : w001567 k (S.v987712^[π] w) = D := by rw [S.w003140, hw, w489992]
    obtain ⟨c', r', hc', w242439, hs', hr'⟩ := S.w902924 hS h hπ he hz'
    have hr0 : r' ≠ 0 := fun h0 => w713276 (hw ▸ hr'.1 h0 w
      (show S.I ≤ w001567 k w by rw [hw]; exact hD'.2.1) rfl)
    rw [hed] at hs'
    rw [mul_comm] at w242439
    omega
  · have : r = 0 := hr.2 fun y hy hyz => by
      have hl : w001567 k (S.v987712^[π] y) = D := by rw [hyz, hz]
      exact w264725 _ (S.w393046 hy h hl) (by rw [← S.w003140, hl])
    rw [this, add_zero, ← hcd] at hs
    exact Nat.eq_of_mul_eq_mul_right hc (hs.trans (mul_comm _ _))
theorem w522789 {D : Ideal S.R} (l : ℕ) (hc : ∀ j ≤ l, ¬ S.w103285 (S.push^[j] D)) :
    S.Loc (l + 1) D 1 := by
  induction l with
  | zero => simpa [w103285] using hc 0 le_rfl
  | succ l ih =>
    have h1 := ih (fun j hj => hc j (by omega))
    have h2 : S.Loc 1 (S.push^[l + 1] D) 1 := by
      have := hc (l + 1) le_rfl
      simpa [w103285] using this
    simpa using S.w735781 hS h1 h2

omit hS in
theorem w202307 {D : Ideal S.R} (hD : S.v445937 D) (j : ℕ) : S.v445937 (S.push^[j] D) := by
  induction j with
  | zero => simpa using hD
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨h1, h2, -⟩ := id ih
    exact (S.w027197 h1 h2).2 ih

theorem w982140 {D : Ideal S.R} (hD : S.v445937 D) (hE : S.w767836 D) :
    ∃ π, 0 < π ∧ S.push^[π] D = D ∧ ∃ j < π, S.w103285 (S.push^[j] D) := by
  obtain ⟨π, hπ, h⟩ := (S.w445198 hD).1 hE
  have hper : S.push^[π] D = D := (h D hD).2 rfl
  refine ⟨π, hπ, hper, ?_⟩
  by_contra hno
  push Not at hno
  obtain ⟨hP, hI, -⟩ := id hD
  obtain ⟨e, -, -, hl, hu⟩ := S.w724722 hS π hP hI
  have w491845 := (S.w540715 hS hD hper hl).2.2 (fun D' hD' h' => (h D' hD').1 h')
  have h1 : S.Loc π D 1 := by
    obtain ⟨l, rfl⟩ : ∃ l, π = l + 1 := ⟨π - 1, by omega⟩
    exact S.w522789 hS l (fun j hj => hno j (by omega))
  have he := hu 1 h1
  subst he
  have hd : 1 < S.d ^ π := Nat.one_lt_pow (by omega) (by have := S.two_le; omega)
  rw [← w491845] at hd
  exact lt_irrefl 1 hd

theorem w107926 : {D | S.v445937 D ∧ S.w767836 D}.Finite := by
  refine ((S.w536584 hS).biUnion fun c _ =>
    (Set.finite_Iio (Function.minimalPeriod S.push c)).image fun i => S.push^[i] c).subset ?_
  rintro D ⟨hD, hE⟩
  obtain ⟨π, hπ, hper, j, hj, hc⟩ := S.w982140 hS hD hE
  have hcp : Function.IsPeriodicPt S.push π (S.push^[j] D) := by
    show S.push^[π] (S.push^[j] D) = S.push^[j] D
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hper]
  have hmp := hcp.minimalPeriod_pos hπ
  refine Set.mem_biUnion (x := S.push^[j] D) ⟨S.w202307 hD j, hc⟩
    ⟨(π - j) % Function.minimalPeriod S.push (S.push^[j] D), Nat.mod_lt _ hmp, ?_⟩
  show S.push^[(π - j) % Function.minimalPeriod S.push (S.push^[j] D)] (S.push^[j] D) = D
  rw [Function.iterate_mod_minimalPeriod_eq, ← Function.iterate_add_apply,
    Nat.sub_add_cancel hj.le, hper]
theorem w784861 {D : Ideal S.R} (h : S.v445937 D) : S.w767836 (S.push D) ↔ S.w767836 D := by
  constructor
  · intro hE
    refine hE.subset ?_
    rintro D' ⟨hD', j, hj⟩
    exact ⟨hD', j + 1, by rw [Function.iterate_succ_apply', hj]⟩
  · intro hE
    obtain ⟨π, hπ, H⟩ := (S.w445198 h).1 hE
    have hper : S.push^[π] D = D := (H D h).2 rfl
    refine hE.subset ?_
    rintro D' ⟨hD', j, hj⟩
    refine ⟨hD', (π - 1) + j, ?_⟩
    have hπ' : π - 1 + 1 = π := Nat.sub_add_cancel hπ
    rw [Function.iterate_add_apply, hj, ← Function.iterate_succ_apply, Nat.succ_eq_add_one, hπ', hper]
omit hS in
theorem w297914 {D : Ideal S.R} (h : S.v445937 D) (j : ℕ) : S.v445937 (S.push^[j] D) := by
  induction j with
  | zero => simpa only [Function.iterate_zero, id] using h
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact (S.w027197 ih.1 ih.2.1).2 ih
theorem w805042 {D : Ideal S.R} (h : S.v445937 D) (hf : S.v810589 (S.push '' {c | S.v445937 c ∧ S.w103285 c}) D) :
    ¬ S.w767836 D := by
  intro hE
  obtain ⟨π, hπ, hu⟩ := (S.w445198 h).1 hE
  have hfix : S.push^[π] D = D := (hu D h).2 rfl
  have hnc : ∀ j, j < π → S.Loc 1 (S.push^[j] D) 1 := by
    intro j hj
    by_contra hc
    apply hf (π - j - 1) (S.push (S.push^[j] D)) ⟨_, ⟨S.w297914 h j, hc⟩, rfl⟩
    rw [← Function.iterate_succ_apply' S.push j D, ← Function.iterate_add_apply]
    rw [show π - j - 1 + (j + 1) = π by omega, hfix]
  have hloc : ∀ m, 1 ≤ m → m ≤ π → S.Loc m D 1 := by
    intro m h1 hm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · have h0 := hnc 0 (by omega)
        simpa only [Function.iterate_zero, id] using h0
      · have h2 := S.w735781 hS (ih hm0 (by omega)) (hnc m (by omega))
        rwa [one_mul] at h2
  have h1 : 1 = S.d ^ π :=
    (S.w540715 hS h hfix (hloc π hπ le_rfl)).2.2 (fun D' hD' hp => (hu D' hD').1 hp)
  have h2 : 1 < S.d ^ π := Nat.one_lt_pow (by omega) (by have := S.two_le; omega)
  omega
omit hS in
theorem w976911 {A B : Type*} [CommRing A] [CommRing B] [IsDomain A]
    [IsIntegrallyClosed A] [IsDomain B] (f : A →+* B) (hf : Function.Injective f)
    (hi : f.IsIntegral) {p : Ideal A} [p.IsPrime]
    (Q : Ideal B) [Q.IsPrime] (hle : p ≤ Q.comap f) : ∃ P ≤ Q, P.IsPrime ∧ P.comap f = p := by
  let _ := f.toAlgebra
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr hf
  have : Algebra.IsIntegral A B := ⟨hi⟩
  obtain ⟨P, hPQ, hP, hlo⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := p) (q := Q.under A) Q hle
  exact ⟨P, hPQ, hP, hlo.over.symm⟩

omit hS in
theorem w526164 : S.push S.I = S.I := by
  obtain ⟨Ω, _, _, y, hy, -⟩ := S.w211147
  have w408410 : S.w662836 y := hy.ge
  have h := (S.w906702 w408410).mpr hy
  unfold v893965 at h
  rwa [S.w623717, hy] at h

omit hS in
theorem w913110 (φ : S.R ⧸ S.I →ₐ[k] S.R ⧸ S.I)
    (hφ : ∀ a, φ (Ideal.Quotient.mk S.I a) = Ideal.Quotient.mk S.I (bind₁ S.F a)) :
    Function.Injective φ := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [hφ, Ideal.Quotient.eq_zero_iff_mem] at hx
  rw [Ideal.Quotient.eq_zero_iff_mem]
  have h : a ∈ S.push S.I := hx
  rwa [S.w526164] at h

omit hS in
theorem w816773 (φ : S.R ⧸ S.I →ₐ[k] S.R ⧸ S.I)
    (hφ : ∀ a, φ (Ideal.Quotient.mk S.I a) = Ideal.Quotient.mk S.I (bind₁ S.F a)) :
    φ.toRingHom.IsIntegral := by
  have := S.prime
  let ι : (S.R ⧸ S.I) →ₐ[k] FractionRing (S.R ⧸ S.I) :=
    IsScalarTower.toAlgHom k (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I))
  have hι : Function.Injective ι := IsFractionRing.injective (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I))
  let y : S.ι → FractionRing (S.R ⧸ S.I) := fun i => ι (Ideal.Quotient.mk S.I (X i))
  have hy : ∀ P : S.R, aeval y P = ι (Ideal.Quotient.mk S.I P) := by
    intro P
    have h : aeval y = ι.comp (Ideal.Quotient.mkₐ k S.I) :=
      MvPolynomial.algHom_ext (fun i => by simp [y])
    rw [h]
    rfl
  have w408410 : S.w662836 y := fun P hP => by
    show P ∈ RingHom.ker (aeval y : S.R →ₐ[k] FractionRing (S.R ⧸ S.I))
    rw [RingHom.mem_ker, hy, Ideal.Quotient.eq_zero_iff_mem.mpr hP, map_zero]
  have hX : ∀ i, φ.toRingHom.IsIntegralElem (Ideal.Quotient.mk S.I (X i)) := by
    intro i
    obtain ⟨p, w527694, hp⟩ := S.w757424 w408410 i
    let g : (S.R ⧸ S.I) →ₐ[k] FractionRing (S.R ⧸ S.I) := ι.comp φ
    have hT : Algebra.adjoin k (Set.range (S.v987712 y)) ≤ g.range := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨j, rfl⟩
      refine ⟨Ideal.Quotient.mk S.I (X j), ?_⟩
      show ι (φ _) = aeval y (S.F j)
      rw [hφ, bind₁_X_right, hy]
    have hlift :
        p.map (algebraMap (Algebra.adjoin k (Set.range (S.v987712 y))) (FractionRing (S.R ⧸ S.I)))
        ∈ Polynomial.lifts g.toRingHom := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      rw [Polynomial.coeff_map]
      obtain ⟨b, hb⟩ := hT (p.coeff n).2
      exact ⟨b, hb⟩
    obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift (w527694.map _)
    refine ⟨q, hqm, hι ?_⟩
    rw [map_zero]
    show ι.toRingHom (Polynomial.eval₂ φ.toRingHom (Ideal.Quotient.mk S.I (X i)) q) = 0
    rw [Polynomial.hom_eval₂]
    show Polynomial.eval₂ g.toRingHom (y i) q = 0
    rw [← Polynomial.eval_map, hq, Polynomial.eval_map]
    exact hp
  intro x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction a using MvPolynomial.induction_on with
  | C c =>
    have h : Ideal.Quotient.mk S.I (C c) = φ.toRingHom (Ideal.Quotient.mk S.I (C c)) := by
      show _ = φ _
      rw [hφ, bind₁_C_right]
    rw [h]
    exact φ.toRingHom.isIntegralElem_map
  | add p q hp hq =>
    rw [map_add]
    exact RingHom.IsIntegralElem.add _ hp hq
  | mul_X p i hp =>
    rw [map_mul]
    exact RingHom.IsIntegralElem.mul _ hp (hX i)

theorem w938872 {P : Ideal S.R} (hP : P.IsPrime) (hI : S.I ≤ P) {D} (h : S.v445937 D) (he : S.w767836 D) (hle : D ≤ S.push P) :
    ∃ D', S.v445937 D' ∧ S.w767836 D' ∧ D' ≤ P := by
  have := S.prime
  have := S.normal
  have := hP
  let φ : (S.R ⧸ S.I) →ₐ[k] (S.R ⧸ S.I) :=
    Ideal.Quotient.liftₐ S.I ((Ideal.Quotient.mkₐ k S.I).comp (bind₁ S.F))
      (fun a ha => by
        show Ideal.Quotient.mk S.I (bind₁ S.F a) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (S.maps a ha))
  have hφ : ∀ a, φ (Ideal.Quotient.mk S.I a) = Ideal.Quotient.mk S.I (bind₁ S.F a) := fun a => rfl
  have hinj := S.w913110 φ hφ
  have hint := S.w816773 φ hφ
  have : (P.map (Ideal.Quotient.mk S.I)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
  have : (D.map (Ideal.Quotient.mk S.I)).IsPrime := by
    have := h.1
    exact Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker]; exact h.2.1)
  have hle' :
      D.map (Ideal.Quotient.mk S.I) ≤ (P.map (Ideal.Quotient.mk S.I)).comap φ.toRingHom := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, Ideal.mem_comap]
    show φ (Ideal.Quotient.mk S.I a) ∈ _
    rw [hφ]
    exact Ideal.mem_map_of_mem _ (hle ha)
  obtain ⟨Q, hQP, hQ, w946606⟩ := w976911 φ.toRingHom hinj hint _ hle'
  have := hQ
  have w489992 : S.push (Q.comap (Ideal.Quotient.mk S.I)) = D := by
    ext a
    show Ideal.Quotient.mk S.I (bind₁ S.F a) ∈ Q ↔ a ∈ D
    rw [← hφ]
    show Ideal.Quotient.mk S.I a ∈ Q.comap φ.toRingHom ↔ a ∈ D
    rw [w946606, Ideal.mem_quotient_iff_mem h.2.1]
  have hIQ : S.I ≤ Q.comap (Ideal.Quotient.mk S.I) := fun a ha => by
    rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr ha]
    exact Q.zero_mem
  have hDiv : S.v445937 (Q.comap (Ideal.Quotient.mk S.I)) :=
    (S.w027197 (Ideal.comap_isPrime _ Q) hIQ).mp (w489992 ▸ h)
  refine ⟨_, hDiv, (S.w784861 hS hDiv).mp (w489992 ▸ he), fun a ha => ?_⟩
  exact (Ideal.mem_quotient_iff_mem hI).mp (hQP ha)
omit hS in
theorem w947502 {α : Type} (p : α → α) (K : Finset α) (φ : α → ℕ) (w : α → ℝ) (B Q : ℕ)
    (lam : ℝ)
    (hB : 1 ≤ B) (w605702 : 1 ≤ lam) (O : α → Prop) (hO : ∀ y, O y → O (p y)) (hw : ∀ y, 1 ≤ w y)
    (w540535 : ∀ y, O y → φ y ≤ B) (w285175 : ∀ y, O y → y ∉ K → φ y = 1)
    (hφw : ∀ y, O y → y ∈ K → Function.minimalPeriod p y = 0 → (φ y : ℝ) ≤ w y)
    (hQ : ∀ y ∈ K, Function.minimalPeriod p y ≤ Q)
    (hper : ∀ y, O y → y ∈ K → 0 < Function.minimalPeriod p y →
      ((∏ t ∈ Finset.range (Function.minimalPeriod p y), φ (p^[t] y) : ℕ) : ℝ) ≤
        lam ^ Function.minimalPeriod p y) (i : ℕ) :
    ∀ y, O y → ((∏ t ∈ Finset.range i, φ (p^[t] y) : ℕ) : ℝ) ≤
      (∏ t ∈ Finset.range i, w (p^[t] y)) * (B : ℝ) ^ Q * lam ^ i := by
  have hB' : (1 : ℝ) ≤ (B : ℝ) ^ Q := one_le_pow₀ (by exact_mod_cast hB)
  have hW : ∀ (j : ℕ) (z : α), 1 ≤ ∏ t ∈ Finset.range j, w (p^[t] z) := by
    intro j z
    induction j with
    | zero => simp
    | succ j ih => rw [Finset.prod_range_succ]; exact one_le_mul_of_one_le_of_one_le ih (hw _)
  have w963199 : ∀ (t : ℕ) (z : α), O z → O (p^[t] z) := by
    intro t
    induction t with
    | zero => intro z hz; simpa using hz
    | succ t ih => intro z hz; rw [Function.iterate_succ_apply']; exact hO _ (ih z hz)
  have key : ∀ (a W w926680 : ℝ) (m n : ℕ), a ≤ W * (B : ℝ) ^ Q * lam ^ m → 0 ≤ W → W ≤ w926680 → m ≤ n →
      a ≤ w926680 * (B : ℝ) ^ Q * lam ^ n := by
    intro a W w926680 m n ha w547309 w012486 hmn
    refine ha.trans ?_
    have h1 : lam ^ m ≤ lam ^ n := pow_le_pow_right₀ w605702 hmn
    have h2 : (0 : ℝ) ≤ (B : ℝ) ^ Q := by positivity
    have h3 : (0 : ℝ) ≤ lam ^ m := by positivity
    calc W * (B : ℝ) ^ Q * lam ^ m ≤ w926680 * (B : ℝ) ^ Q * lam ^ m :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right w012486 h2) h3
      _ ≤ w926680 * (B : ℝ) ^ Q * lam ^ n := mul_le_mul_of_nonneg_left h1 (mul_nonneg (w547309.trans w012486) h2)
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro y hy
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simpa using hB'
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hs : ∀ t, p^[t + 1] y = p^[t] (p y) := fun t => by
    rw [Function.iterate_add_apply, Function.iterate_one]
  by_cases hK : y ∈ K
  · by_cases hm : Function.minimalPeriod p y = 0
    · rw [Finset.prod_range_succ', Finset.prod_range_succ']
      simp only [hs, Function.iterate_zero_apply]
      push_cast
      have h1 := ih j (by omega) (p y) (hO y hy)
      have h2 := hφw y hy hK hm
      have h0 : (0 : ℝ) ≤ (∏ t ∈ Finset.range j, w (p^[t] (p y))) * (B : ℝ) ^ Q * lam ^ j := by
        have := hW j (p y); positivity
      push_cast at h1
      have h3 : (∏ t ∈ Finset.range j, (φ (p^[t] (p y)) : ℝ)) * (φ y : ℝ) ≤
          ((∏ t ∈ Finset.range j, w (p^[t] (p y))) * w y) * (B : ℝ) ^ Q * lam ^ j := by
        calc (∏ t ∈ Finset.range j, (φ (p^[t] (p y)) : ℝ)) * (φ y : ℝ)
            ≤ ((∏ t ∈ Finset.range j, w (p^[t] (p y))) * (B : ℝ) ^ Q * lam ^ j) * w y :=
              mul_le_mul h1 h2 (Nat.cast_nonneg _) h0
          _ = ((∏ t ∈ Finset.range j, w (p^[t] (p y))) * w y) * (B : ℝ) ^ Q * lam ^ j := by ring
      exact key _ _ _ j (j + 1) h3 (by have := hW j (p y); have := hw y; positivity) le_rfl
        (by omega)
    · have hπ : 0 < Function.minimalPeriod p y := Nat.pos_of_ne_zero hm
      set π := Function.minimalPeriod p y with w340954
      have hfix : p^[π] y = y := (Function.isPeriodicPt_minimalPeriod p y).eq
      by_cases hle : π ≤ j + 1
      · obtain ⟨r, hr⟩ : ∃ r, j + 1 = π + r := ⟨j + 1 - π, by omega⟩
        have hshift : ∀ t, p^[π + t] y = p^[t] y := fun t => by
          rw [add_comm, Function.iterate_add_apply, hfix]
        rw [hr, Finset.prod_range_add, Finset.prod_range_add]
        simp only [hshift]
        push_cast
        have h1 := hper y hy hK hπ
        have h2 := ih r (by omega) y hy
        push_cast at h1 h2
        have hr0 : (0 : ℝ) ≤ ∏ t ∈ Finset.range r, (φ (p^[t] y) : ℝ) := by positivity
        have hWr := hW r y
        have w138897 := hW π y
        have h3 : (∏ t ∈ Finset.range π, (φ (p^[t] y) : ℝ)) *
            ∏ t ∈ Finset.range r, (φ (p^[t] y) : ℝ) ≤
            (∏ t ∈ Finset.range r, w (p^[t] y)) * (B : ℝ) ^ Q * lam ^ (π + r) := by
          calc (∏ t ∈ Finset.range π, (φ (p^[t] y) : ℝ)) * ∏ t ∈ Finset.range r, (φ (p^[t] y) : ℝ)
              ≤ lam ^ π * ((∏ t ∈ Finset.range r, w (p^[t] y)) * (B : ℝ) ^ Q * lam ^ r) :=
                mul_le_mul h1 h2 hr0 (by positivity)
            _ = (∏ t ∈ Finset.range r, w (p^[t] y)) * (B : ℝ) ^ Q * lam ^ (π + r) := by ring
        exact key _ _ _ (π + r) (π + r) h3 (by positivity)
          (le_mul_of_one_le_left (by positivity) w138897) le_rfl
      · have hbound : (∏ t ∈ Finset.range (j + 1), φ (p^[t] y)) ≤ B ^ Q := by
          refine (Finset.prod_le_pow_card _ _ B (fun t _ => w540535 _ (w963199 t y hy))).trans ?_
          rw [Finset.card_range]
          exact Nat.pow_le_pow_right hB (by have := hQ y hK; omega)
        have h1 : ((∏ t ∈ Finset.range (j + 1), φ (p^[t] y) : ℕ) : ℝ) ≤
            1 * (B : ℝ) ^ Q * lam ^ 0 := by
          simp only [one_mul, pow_zero, mul_one]; exact_mod_cast hbound
        exact key _ _ _ 0 (j + 1) h1 zero_le_one (hW _ _) (Nat.zero_le _)
  · rw [Finset.prod_range_succ', Finset.prod_range_succ']
    simp only [hs, Function.iterate_zero_apply, w285175 y hy hK, mul_one]
    have h1 := ih j (by omega) (p y) (hO y hy)
    have hW' := hW j (p y)
    exact key _ _ _ j (j + 1) h1 (by positivity) (le_mul_of_one_le_right (by positivity) (hw y))
      (by omega)
theorem w671548 : ∃ C lam : ℝ, 0 < lam ∧ lam < S.d ∧ ∀ (i e : ℕ) (D), S.v445937 D → ¬ S.w767836 D → S.Loc i D e →
    (e : ℝ) ≤ C * lam ^ i := by
  classical
  have hd : (2 : ℝ) ≤ S.d := by exact_mod_cast S.two_le
  have hex : ∀ D, ∃ e, S.v445937 D → 0 < e ∧ e ≤ S.d ^ S.n ∧ S.Loc 1 D e := by
    intro D
    by_cases hD : S.v445937 D
    · obtain ⟨e, he0, hed, w298783, -⟩ := S.w724722 hS 1 hD.1 hD.2.1
      exact ⟨e, fun _ => ⟨he0, by simpa using hed, w298783⟩⟩
    · exact ⟨1, fun h => absurd h hD⟩
  choose φ hφ using hex
  have huniq : ∀ (l : ℕ) (D) (e e' : ℕ), S.v445937 D → S.Loc l D e → S.Loc l D e' → e = e' := by
    intro l D e e' hD he w681963
    obtain ⟨e0, -, -, -, h0⟩ := S.w724722 hS l hD.1 hD.2.1
    rw [h0 e he, h0 e' w681963]
  have hDiv : ∀ (t : ℕ) (D), S.v445937 D → S.v445937 (S.push^[t] D) := by
    intro t
    induction t with
    | zero => intro D hD; simpa using hD
    | succ t ih =>
      intro D hD
      rw [Function.iterate_succ_apply']
      exact (S.w027197 (ih D hD).1 (ih D hD).2.1).2 (ih D hD)
  have w399738 : ∀ (t : ℕ) (D), ¬ S.w767836 D → ¬ S.w767836 (S.push^[t] D) := by
    intro t D hD hE
    apply hD
    refine Set.Finite.subset hE ?_
    rintro D' ⟨hD', j, hj⟩
    exact ⟨hD', t + j, by rw [Function.iterate_add_apply, hj]⟩
  have w980083 : ∀ D, S.Loc 0 D 1 := by
    intro D Ω _ _ _ y O hy _
    have : S.w305471 O 0 y = {y} := by
      ext y'
      simp only [w305471, Function.iterate_zero_apply, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨-, h, -⟩; exact h
      · rintro rfl; exact ⟨hy.ge, rfl, fun i => by simp⟩
    rw [this, Set.ncard_singleton]
  have w728137 : ∀ (i : ℕ) (D), S.v445937 D → S.Loc i D (∏ t ∈ Finset.range i, φ (S.push^[t] D)) := by
    intro i
    induction i with
    | zero => intro D _; simpa using w980083 D
    | succ i ih =>
      intro D hD
      rw [Finset.prod_range_succ]
      exact S.w735781 hS (ih D hD) ((hφ _ (hDiv i D hD)).2.2)
  set K := (S.w536584 hS).toFinset with w423438
  have w298820 : ∀ D, D ∈ K ↔ S.v445937 D ∧ S.w103285 D := fun D => by
    rw [w423438, Set.Finite.mem_toFinset]; exact Iff.rfl
  set Q := ∑ c ∈ K, Function.minimalPeriod S.push c with w880091
  have hQ : ∀ c ∈ K, Function.minimalPeriod S.push c ≤ Q := fun c hc =>
    Finset.single_le_sum (f := fun c => Function.minimalPeriod S.push c) (fun _ _ => Nat.zero_le _)
      hc
  set B := S.d ^ S.n with w332491
  have hB : 1 ≤ B := Nat.one_le_pow _ _ (by have := S.two_le; omega)
  set ε : ℝ := 1 / (((Q : ℝ) + 1) * (S.d : ℝ) ^ Q) with w262948
  have hε0 : 0 < ε := by positivity
  have w316566 : ε ≤ 1 := by
    rw [w262948, div_le_one (by positivity)]
    have : (1 : ℝ) ≤ (S.d : ℝ) ^ Q := one_le_pow₀ (by linarith)
    nlinarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)]
  set lam : ℝ := S.d - ε with w821520
  have w585435 : 1 ≤ lam := by rw [w821520]; linarith
  have w078005 : lam < S.d := by rw [w821520]; linarith
  have w581103 : ∀ π : ℕ, π ≤ Q → (S.d : ℝ) ^ π - 1 ≤ lam ^ π := by
    intro π w899444
    have w579870 : (0 : ℝ) < S.d := by linarith
    have ha : (-2 : ℝ) ≤ -ε / S.d := by
      rw [le_div_iff₀ w579870]; nlinarith
    have hb := one_add_mul_le_pow ha π
    have hl : lam = S.d * (1 + -ε / S.d) := by
      rw [w821520]; field_simp; ring
    have w462571 : (S.d : ℝ) ^ π ≤ (S.d : ℝ) ^ Q := pow_le_pow_right₀ (by linarith) w899444
    have w842573 : (π : ℝ) * (S.d : ℝ) ^ π ≤ ((Q : ℝ) + 1) * (S.d : ℝ) ^ Q :=
      mul_le_mul (by exact_mod_cast (by omega : π ≤ Q + 1)) w462571 (by positivity) (by positivity)
    have w740289 : (π : ℝ) * ε * (S.d : ℝ) ^ π ≤ 1 := by
      rw [w262948]
      have hden : (0 : ℝ) < ((Q : ℝ) + 1) * (S.d : ℝ) ^ Q := by positivity
      rw [show (π : ℝ) * (1 / (((Q : ℝ) + 1) * (S.d : ℝ) ^ Q)) * (S.d : ℝ) ^ π =
        (π : ℝ) * (S.d : ℝ) ^ π / (((Q : ℝ) + 1) * (S.d : ℝ) ^ Q) by ring]
      rw [div_le_one hden]; exact w842573
    have w350140 : (0 : ℝ) ≤ (S.d : ℝ) ^ π := by positivity
    have e1 : lam ^ π = (S.d : ℝ) ^ π * (1 + -ε / S.d) ^ π := by rw [hl, mul_pow]
    have e2 : (S.d : ℝ) ^ π * (1 + π * (-ε / S.d)) =
        (S.d : ℝ) ^ π - π * ε * (S.d : ℝ) ^ π / S.d := by
      field_simp
      ring
    have w694113 : (π : ℝ) * ε * (S.d : ℝ) ^ π / S.d ≤ 1 := by
      rw [div_le_one w579870]; linarith
    calc (S.d : ℝ) ^ π - 1 ≤ (S.d : ℝ) ^ π - π * ε * (S.d : ℝ) ^ π / S.d := by linarith
      _ = (S.d : ℝ) ^ π * (1 + π * (-ε / S.d)) := e2.symm
      _ ≤ (S.d : ℝ) ^ π * (1 + -ε / S.d) ^ π := mul_le_mul_of_nonneg_left hb w350140
      _ = lam ^ π := e1.symm
  refine ⟨(B : ℝ) ^ K.card * (B : ℝ) ^ Q, lam, by linarith, w078005, ?_⟩
  intro i e D hD hE he
  have heq : e = ∏ t ∈ Finset.range i, φ (S.push^[t] D) := huniq i D _ _ hD he (w728137 i D hD)
  let O : Ideal S.R → Prop := fun y => S.v445937 y ∧ ¬ S.w767836 y
  have hO : ∀ y, O y → O (S.push y) := fun y hy => by
    refine ⟨?_, ?_⟩
    · simpa using hDiv 1 y hy.1
    · simpa using w399738 1 y hy.2
  let w : Ideal S.R → ℝ := fun y =>
    if y ∈ K ∧ Function.minimalPeriod S.push y = 0 then (B : ℝ) else 1
  have hw : ∀ y, 1 ≤ w y := fun y => by
    simp only [w]; split_ifs
    · exact_mod_cast hB
    · exact le_rfl
  have w540535 : ∀ y, O y → φ y ≤ B := fun y hy => (hφ y hy.1).2.1
  have w285175 : ∀ y, O y → y ∉ K → φ y = 1 := fun y hy w275887 => by
    have hnc : ¬ S.w103285 y := fun hc => w275887 ((w298820 y).2 ⟨hy.1, hc⟩)
    have h1 : S.Loc 1 y 1 := by simpa [w103285] using hnc
    exact huniq 1 y _ _ hy.1 (hφ y hy.1).2.2 h1
  have hφw : ∀ y, O y → y ∈ K → Function.minimalPeriod S.push y = 0 → (φ y : ℝ) ≤ w y := by
    intro y hy w275887 hm
    have hwy : w y = B := by simp [w, w275887, hm]
    rw [hwy]
    exact_mod_cast w540535 y hy
  have hper : ∀ y, O y → y ∈ K → 0 < Function.minimalPeriod S.push y →
      ((∏ t ∈ Finset.range (Function.minimalPeriod S.push y), φ (S.push^[t] y) : ℕ) : ℝ) ≤
        lam ^ Function.minimalPeriod S.push y := by
    intro y hy w275887 hπ
    set π := Function.minimalPeriod S.push y
    have hfix : S.push^[π] y = y := (Function.isPeriodicPt_minimalPeriod S.push y).eq
    have hl := w728137 π y hy.1
    obtain ⟨hle, hiff⟩ := S.w540715 hS hy.1 hfix hl
    have w713276 : (∏ t ∈ Finset.range π, φ (S.push^[t] y)) ≠ S.d ^ π := by
      intro h
      apply hy.2
      refine (S.w445198 hy.1).2 ⟨π, hπ, fun D' hD' => ⟨hiff.1 h D' hD', fun h' => h' ▸ hfix⟩⟩
    have hlt : (∏ t ∈ Finset.range π, φ (S.push^[t] y)) + 1 ≤ S.d ^ π := by
      have := lt_of_le_of_ne hle w713276; omega
    have hlt' : ((∏ t ∈ Finset.range π, φ (S.push^[t] y) : ℕ) : ℝ) + 1 ≤ (S.d : ℝ) ^ π := by
      exact_mod_cast hlt
    have := w581103 π (hQ y w275887)
    linarith
  have w137697 :=
    w947502 S.push K φ w B Q lam hB w585435 O hO hw w540535 w285175 hφw hQ hper i D ⟨hD, hE⟩
  have w571209 : (∏ t ∈ Finset.range i, w (S.push^[t] D)) ≤ (B : ℝ) ^ K.card := by
    have hsplit : (∏ t ∈ Finset.range i, w (S.push^[t] D)) = (B : ℝ) ^ ((Finset.range i).filter
        (fun t => S.push^[t] D ∈ K ∧ Function.minimalPeriod S.push (S.push^[t] D) = 0)).card := by
      simp only [w]
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    rw [hsplit]
    refine pow_le_pow_right₀ (by exact_mod_cast hB) ?_
    refine Finset.card_le_card_of_injOn (fun t => S.push^[t] D) ?_ ?_
    · intro t ht
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ht
      exact ht.2.1
    · intro t ht t' ht' w654578
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ht ht'
      simp only at w654578
      by_contra w713276
      rcases lt_or_gt_of_ne w713276 with hlt | hlt
      · have hp : Function.IsPeriodicPt S.push (t' - t) (S.push^[t] D) := by
          show S.push^[t' - t] (S.push^[t] D) = S.push^[t] D
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, w654578]
        exact absurd ht.2.2 (Nat.pos_iff_ne_zero.1 (hp.minimalPeriod_pos (by omega)))
      · have hp : Function.IsPeriodicPt S.push (t - t') (S.push^[t'] D) := by
          show S.push^[t - t'] (S.push^[t'] D) = S.push^[t'] D
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, w654578]
        exact absurd ht'.2.2 (Nat.pos_iff_ne_zero.1 (hp.minimalPeriod_pos (by omega)))
  rw [heq]
  refine w137697.trans ?_
  have h0 : (0 : ℝ) ≤ (B : ℝ) ^ Q * lam ^ i := by positivity
  calc (∏ t ∈ Finset.range i, w (S.push^[t] D)) * (B : ℝ) ^ Q * lam ^ i
      = (∏ t ∈ Finset.range i, w (S.push^[t] D)) * ((B : ℝ) ^ Q * lam ^ i) := by ring
    _ ≤ (B : ℝ) ^ K.card * ((B : ℝ) ^ Q * lam ^ i) := mul_le_mul_of_nonneg_right w571209 h0
    _ = (B : ℝ) ^ K.card * (B : ℝ) ^ Q * lam ^ i := by ring
theorem w940016 {D} (h : S.v445937 D) : ∃ c : ℕ, ∀ (l e : ℕ) (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    (y : S.ι → Ω) (O : ValuationSubring Ω), S.v893965 y → S.Loc l D e →
      {y' | S.w662836 y' ∧ S.v987712^[l] y' = y ∧ w082618 O y' D}.ncard * S.d ^ l ≤ c * e * S.d ^ (l * S.n) := by
  classical
  obtain ⟨w238492, hID, w592256⟩ := h
  obtain ⟨m, hm, hmn⟩ : ∃ m : ℕ, Algebra.trdeg k (S.R ⧸ D) = m ∧ m + 1 = S.n := by
    have hlt : Algebra.trdeg k (S.R ⧸ D) < Cardinal.aleph0 := by
      by_contra hc'
      have hc := not_lt.1 hc'
      rw [Cardinal.add_one_of_aleph0_le hc] at w592256
      exact absurd (w592256 ▸ hc) (not_le.2 (Cardinal.natCast_lt_aleph0 (n := S.n)))
    obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 hlt
    refine ⟨m, hm, ?_⟩
    rw [hm] at w592256
    exact_mod_cast w592256
  obtain ⟨C, hC⟩ := S.w638879 w238492 hID hm
  refine ⟨C, fun l e Ω _ _ _ y O hy hl => ?_⟩
  have w462571 : S.d ^ (l * S.n) = S.d ^ (l * m) * S.d ^ l := by
    rw [← hmn, mul_add, mul_one, pow_add]
  rw [w462571]
  set T := {y' | S.w662836 y' ∧ S.v987712^[l] y' = y ∧ w082618 O y' D} with hT
  rcases T.eq_empty_or_nonempty with w404670 | ⟨w253539, hy0⟩
  · rw [w404670]; simp
  have hO : Over k O := hy0.2.2.1
  let φ : k →+* O := (algebraMap k Ω).codRestrict O hO
  let res : O →+* IsLocalRing.ResidueField O := IsLocalRing.residue O
  let _ : Algebra k (IsLocalRing.ResidueField O) := (res.comp φ).toAlgebra
  let w515938 : (S.ι → O) → (S.ι → O) := fun w i => eval₂ φ w (S.F i)
  have hsub : ∀ (w : S.ι → O) (P : S.R),
      ((eval₂ φ w P : O) : Ω) = aeval (fun i => (w i : Ω)) P := by
    intro w P
    have := MvPolynomial.eval₂_comp_left O.subtype φ w P
    rw [ValuationSubring.subtype_apply] at this
    rw [this, aeval_def]
    rfl
  have hres : ∀ (w : S.ι → O) (P : S.R),
      res (eval₂ φ w P) = aeval (fun i => res (w i)) P := by
    intro w P
    rw [MvPolynomial.eval₂_comp_left, aeval_def]
    rfl
  have w933682 : ∀ (j : ℕ) (w : S.ι → O),
      S.v987712^[j] (fun i => (w i : Ω)) = fun i => ((w515938^[j] w i : O) : Ω) := by
    intro j
    induction j with
    | zero => intro w; rfl
    | succ j ih =>
      intro w
      have step : S.v987712 (fun i => (w i : Ω)) = fun i => ((w515938 w i : O) : Ω) :=
        funext fun i => (hsub w (S.F i)).symm
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, step, ih]
  have w288770 : ∀ (j : ℕ) (w : S.ι → O),
      S.v987712^[j] (fun i => res (w i)) = fun i => res (w515938^[j] w i) := by
    intro j
    induction j with
    | zero => intro w; rfl
    | succ j ih =>
      intro w
      have step : S.v987712 (fun i => res (w i)) = fun i => res (w515938 w i) :=
        funext fun i => (hres w (S.F i)).symm
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, step, ih]
  let lift : (S.ι → Ω) → (S.ι → O) := fun x i =>
    if hx : x i ∈ O then ⟨x i, hx⟩ else 0
  have hlift : ∀ x : S.ι → Ω, (∀ i, x i ∈ O) → (fun i => (lift x i : Ω)) = x := by
    intro x hx
    funext i
    simp [lift, hx i]
  have w598112 : ∀ y' ∈ T, ∀ i, y i ∈ O ∧ w515938^[l] (lift y') i = lift y i := by
    intro y' hy' i
    have h1 := w933682 l (lift y')
    rw [hlift y' hy'.2.2.2.1, hy'.2.1] at h1
    have h2 : y i = ((w515938^[l] (lift y') i : O) : Ω) := congrFun h1 i
    have hyi : y i ∈ O := h2 ▸ (w515938^[l] (lift y') i).2
    refine ⟨hyi, Subtype.ext ?_⟩
    rw [← h2]
    simp [lift, hyi]
  let red : (S.ι → Ω) → (S.ι → IsLocalRing.ResidueField O) := fun x i => res (lift x i)
  let z := red y
  let W := {w : S.ι → IsLocalRing.ResidueField O | D ≤ w001567 k w ∧ S.v987712^[l] w = z}
  have hW : ∀ y' ∈ T, red y' ∈ W := by
    intro y' hy'
    refine ⟨fun P hP => ?_, ?_⟩
    · show P ∈ RingHom.ker _
      rw [RingHom.mem_ker]
      have w573381 := (hy'.2.2.2.2 P).1 hP
      have e1 := hsub (lift y') P
      rw [hlift y' hy'.2.2.2.1] at e1
      rw [← e1] at w573381
      have hm' := (ValuationSubring.valuation_lt_one_iff O _).2 w573381
      show aeval (fun i => res (lift y' i)) P = 0
      rw [← hres]
      exact (Ideal.Quotient.eq_zero_iff_mem).2 hm'
    · show S.v987712^[l] (fun i => res (lift y' i)) = fun i => res (lift y i)
      rw [w288770]
      funext i
      rw [(w598112 y' hy' i).2]
  have hTfin : T.Finite := (S.w467770 l y).subset fun y' hy' => ⟨hy'.1, hy'.2.1⟩
  have w833597 : W.Finite := (S.w467770 l z).subset fun w hw => ⟨le_trans hID hw.1, hw.2⟩
  have hgen : ∀ (j : ℕ) (x : S.ι → Ω), S.w662836 x → S.v893965 (S.v987712^[j] x) → S.v893965 x := by
    intro j
    induction j with
    | zero => intro x _ hx; exact hx
    | succ j ih =>
      intro x hx hg
      rw [Function.iterate_succ_apply] at hg
      exact (S.w906702 hx).1 (ih _ hx.v987712 hg)
  have w423081 : ∀ y' ∈ hTfin.toFinset,
      (hTfin.toFinset.filter fun a => red a = red y').card ≤ e := by
    intro y' hy'
    rw [Set.Finite.mem_toFinset] at hy'
    have w752278 : (S.w305471 O l y').ncard = e :=
      hl Ω y' O (hgen l y' hy'.1 (by rw [hy'.2.1]; exact hy)) hy'.2.2
    have w633534 : (S.w305471 O l y').Finite :=
      (S.w467770 l (S.v987712^[l] y')).subset fun x hx => ⟨hx.1, hx.2.1⟩
    rw [← w752278, ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun a ha => ?_) w633534
    rw [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset] at ha
    obtain ⟨ha, hra⟩ := ha
    refine ⟨ha.1, by rw [ha.2.1, hy'.2.1], fun i => ?_⟩
    have hri : res (lift a i) = res (lift y' i) := congrFun hra i
    have w978027 := Ideal.Quotient.eq.1 hri
    have := (ValuationSubring.valuation_lt_one_iff O _).1 w978027
    have w986238 : ((lift a i : O) : Ω) = a i := congrFun (hlift a ha.2.2.2.1) i
    have w445233 : ((lift y' i : O) : Ω) = y' i := congrFun (hlift y' hy'.2.2.2.1) i
    simpa [w986238, w445233] using this
  have w102701 : ((hTfin.toFinset.image red : Finset _) : Set _) ⊆ W := by
    intro w hw
    rw [Finset.coe_image, Set.Finite.coe_toFinset] at hw
    obtain ⟨y', hy', rfl⟩ := hw
    exact hW y' hy'
  have hcard : T.ncard ≤ e * (C * S.d ^ (l * m)) := by
    rw [Set.ncard_eq_toFinset_card T hTfin]
    refine (Finset.card_le_mul_card_image (f := red) _ e fun b hb => ?_).trans
      (Nat.mul_le_mul_left e ?_)
    · obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hb
      exact w423081 y' hy'
    · calc (hTfin.toFinset.image red).card
          = (↑(hTfin.toFinset.image red) : Set (S.ι → IsLocalRing.ResidueField O)).ncard :=
            (Set.ncard_coe_finset _).symm
        _ ≤ W.ncard := Set.ncard_le_ncard w102701 w833597
        _ ≤ C * S.d ^ (l * m) := hC _ l z
  calc T.ncard * S.d ^ l ≤ e * (C * S.d ^ (l * m)) * S.d ^ l := Nat.mul_le_mul_right _ hcard
    _ = C * e * (S.d ^ (l * m) * S.d ^ l) := by ring
omit hS in
theorem w200555 {O : ValuationSubring Ω} (hO : Over k O) {y : S.ι → Ω} (hy : ∀ i, y i ∈ O) (P : S.R) :
    aeval y P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hO a
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (hy i)

omit hS in
theorem w651629 {O : ValuationSubring Ω} {y : S.ι → Ω} {D : Ideal S.R} (h : w082618 O y D) :
    w082618 O (S.v987712 y) (S.push D) := by
  obtain ⟨hO, hy, hD⟩ := h
  refine ⟨hO, fun i => S.w200555 hO hy _, fun P => ?_⟩
  rw [push, Ideal.mem_comap, hD, aeval_bind₁]
  rfl

omit hS in
theorem w093089 {O : ValuationSubring Ω} (l : ℕ) : ∀ {y : S.ι → Ω} {D : Ideal S.R}, w082618 O y D →
    w082618 O (S.v987712^[l] y) (S.push^[l] D) := by
  induction l with
  | zero => intro y D h; simpa using h
  | succ l ih =>
    intro y D h
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (S.w651629 h)

omit hS in
theorem w433818 {O : ValuationSubring Ω} {y : S.ι → Ω} {D D' : Ideal S.R} (h : w082618 O y D)
    (h' : w082618 O y D') : D = D' := by
  ext P
  rw [h.2.2, h'.2.2]

omit hS in
theorem w983397 {O : ValuationSubring Ω} {y : S.ι → Ω} {D : Ideal S.R} (hon : S.w662836 y)
    (h : w082618 O y D) : D.IsPrime ∧ S.I ≤ D := by
  obtain ⟨hO, hy, hD⟩ := h
  have hle : ∀ P : S.R, O.valuation (aeval y P) ≤ 1 := fun P =>
    (O.valuation_le_one_iff _).2 (S.w200555 hO hy P)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [Ne, Ideal.eq_top_iff_one, hD]
    simp
  · intro a b hab
    rw [hD, map_mul, Valuation.map_mul] at hab
    rw [hD, hD]
    by_contra hc
    push_neg at hc
    have ha : O.valuation (aeval y a) = 1 := le_antisymm (hle a) hc.1
    have hb : O.valuation (aeval y b) = 1 := le_antisymm (hle b) hc.2
    rw [ha, hb, one_mul] at hab
    exact lt_irrefl _ hab
  · intro P hP
    have h0 : aeval y P = 0 := RingHom.mem_ker.1 (hon hP)
    rw [hD, h0]
    simp

omit hS in
theorem w499374 {D : Ideal S.R} (h : D.IsPrime) (h' : S.I ≤ D) :
    (S.push D).IsPrime ∧ S.I ≤ S.push D :=
  ⟨Ideal.IsPrime.comap _, fun P hP => h' (S.maps P hP)⟩

omit hS in
theorem w863386 (l : ℕ) : ∀ {D : Ideal S.R}, D.IsPrime → S.I ≤ D →
    (S.v445937 (S.push^[l] D) ↔ S.v445937 D) := by
  induction l with
  | zero => intro D _ _; rfl
  | succ l ih =>
    intro D h h'
    obtain ⟨h1, h2⟩ := S.w499374 h h'
    rw [Function.iterate_succ_apply, ih h1 h2, S.w027197 h h']

theorem w274535 (l : ℕ) : ∀ {D : Ideal S.R}, S.v445937 D → (S.w767836 (S.push^[l] D) ↔ S.w767836 D) := by
  induction l with
  | zero => intro D _; rfl
  | succ l ih =>
    intro D h
    have hp : S.v445937 (S.push D) := (S.w027197 h.1 h.2.1).2 h
    rw [Function.iterate_succ_apply, ih hp, S.w784861 hS h]

omit hS in
theorem w050651 (c D : Ideal S.R) :
    {D' | ∃ j, S.push^[j] c = D' ∧ ∃ m, S.push^[m] D' = D}.Finite := by
  classical
  by_cases hT : ∃ t, S.push^[t] c = D
  swap
  · convert Set.finite_empty
    ext D'
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨j, rfl, m, hm⟩
    exact hT ⟨m + j, by rw [Function.iterate_add_apply]; exact hm⟩
  have w846707 : S.push^[Nat.find hT] c = D := Nat.find_spec hT
  by_cases hP : ∃ π, 0 < π ∧ S.push^[π] D = D
  · obtain ⟨π, hπ, w606562⟩ := hP
    have hper : Function.IsPeriodicPt S.push π D := w606562
    refine (((Set.finite_Iic (Nat.find hT)).image fun j => S.push^[j] c).union
      ((Set.finite_Iio π).image fun i => S.push^[i] D)).subset ?_
    rintro D' ⟨j, rfl, m, hm⟩
    by_cases hj : j ≤ Nat.find hT
    · exact Or.inl ⟨j, hj, rfl⟩
    · right
      refine ⟨(j - Nat.find hT) % π, Nat.mod_lt _ hπ, ?_⟩
      calc S.push^[(j - Nat.find hT) % π] D = S.push^[j - Nat.find hT] D := hper.iterate_mod_apply _
        _ = S.push^[j - Nat.find hT] (S.push^[Nat.find hT] c) := by rw [w846707]
        _ = S.push^[j] c := by rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
  · push_neg at hP
    refine ((Set.finite_Iic (Nat.find hT)).image fun j => S.push^[j] c).subset ?_
    rintro D' ⟨j, rfl, m, hm⟩
    refine ⟨j, ?_, rfl⟩
    rw [← Function.iterate_add_apply] at hm
    have hle : Nat.find hT ≤ m + j := Nat.find_min' hT hm
    by_contra hj
    simp only [Set.mem_Iic, not_le] at hj
    apply hP (m + j - Nat.find hT) (by omega)
    calc S.push^[m + j - Nat.find hT] D = S.push^[m + j - Nat.find hT] (S.push^[Nat.find hT] c) := by
          rw [w846707]
      _ = S.push^[m + j] c := by rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle]
      _ = D := hm

omit hS in
theorem w082924 {α β : Type} (s : Finset β) (T : β → Set α) :
    (⋃ b ∈ s, T b).ncard ≤ ∑ b ∈ s, (T b).ncard := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a s ha ih
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)

theorem w532543 [IsAlgClosed Ω] {y : S.ι → Ω} (hy : S.v893965 y) (O : ValuationSubring Ω) {D} (hD : S.v445937 D) (hc : w082618 O y D)
    (he : ¬ S.w767836 D) (C : Set (Ideal S.R)) (hC : C.Finite) (N : ℕ) : ∃ l₀, ∀ l ≥ l₀,
    N * {y' | S.w662836 y' ∧ S.v987712^[l] y' = y ∧ ∃ D', w082618 O y' D' ∧ ¬ S.v810589 C D'}.ncard < S.d ^ (l * S.n) := by
  classical
  obtain ⟨Cb, lam, w740422, w078005, hb⟩ := S.w671548 hS
  set Φ : Set (Ideal S.R) := {D' | D'.IsPrime ∧ S.I ≤ D' ∧ (∃ c ∈ C, ∃ j, S.push^[j] c = D') ∧
    ∃ m, S.push^[m] D' = D} with w149044
  have hΦ : Φ.Finite := by
    refine (hC.biUnion fun c _ => S.w050651 c D).subset ?_
    rintro D' ⟨-, -, ⟨c, hc, j, hj⟩, m, hm⟩
    exact Set.mem_biUnion hc ⟨j, hj, m, hm⟩
  have w157548 : ∀ D' ∈ Φ, S.v445937 D' ∧ ¬ S.w767836 D' := by
    rintro D' ⟨hp, hI, -, m, hm⟩
    have h1 : S.v445937 D' := (S.w863386 m hp hI).1 (by rw [hm]; exact hD)
    refine ⟨h1, fun h2 => he ?_⟩
    have h3 := (S.w274535 hS m h1).2 h2
    rwa [hm] at h3
  let cf : Ideal S.R → ℕ := fun D' => if h : S.v445937 D' then Classical.choose (S.w940016 hS h) else 0
  have w579870 : (0 : ℝ) < S.d := by
    have := S.two_le
    exact_mod_cast (show 0 < S.d by omega)
  set M0 : ℝ := max Cb 0 with w646646
  set r : ℝ := lam / S.d with hr
  have hr0 : 0 ≤ r := div_nonneg w740422.le w579870.le
  have hr1 : r < 1 := (div_lt_one w579870).2 w078005
  set K : ℝ := N * ((∑ D' ∈ hΦ.toFinset, cf D' : ℕ) : ℝ) * M0 with hK
  have hlim : Tendsto (fun l : ℕ => K * r ^ l) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul K
  obtain ⟨l₀, hl₀⟩ := eventually_atTop.1 (hlim.eventually (Iio_mem_nhds one_pos))
  refine ⟨l₀, fun l hl => ?_⟩
  let T : Ideal S.R → Set (S.ι → Ω) := fun D' => {y' | S.w662836 y' ∧ S.v987712^[l] y' = y ∧ w082618 O y' D'}
  have hsub : {y' | S.w662836 y' ∧ S.v987712^[l] y' = y ∧ ∃ D', w082618 O y' D' ∧ ¬ S.v810589 C D'} ⊆
      ⋃ D' ∈ hΦ.toFinset, T D' := by
    rintro y' ⟨hon, happ, D', hc', hf⟩
    have hpr := S.w983397 hon hc'
    have w489992 : S.push^[l] D' = D := by
      have h4 := S.w093089 l hc'
      rw [happ] at h4
      exact S.w433818 h4 hc
    simp only [v810589] at hf
    push_neg at hf
    obtain ⟨j, c, w772902, hj⟩ := hf
    exact Set.mem_iUnion₂.2 ⟨D', hΦ.mem_toFinset.2 ⟨hpr.1, hpr.2, ⟨c, w772902, j, hj⟩, l, w489992⟩,
      ⟨hon, happ, hc'⟩⟩
  have hfin : (⋃ D' ∈ hΦ.toFinset, T D').Finite :=
    (S.w467770 l y).subset (Set.iUnion₂_subset fun D' _ y' hy' => ⟨hy'.1, hy'.2.1⟩)
  have w725415 : {y' | S.w662836 y' ∧ S.v987712^[l] y' = y ∧ ∃ D', w082618 O y' D' ∧ ¬ S.v810589 C D'}.ncard ≤
      ∑ D' ∈ hΦ.toFinset, (T D').ncard :=
    (Set.ncard_le_ncard hsub hfin).trans (w082924 _ _)
  have hper : ∀ D' ∈ hΦ.toFinset,
      ((T D').ncard : ℝ) ≤ cf D' * M0 * r ^ l * (S.d : ℝ) ^ (l * S.n) := by
    intro D' hD'
    obtain ⟨w672845, w713276⟩ := w157548 D' (hΦ.mem_toFinset.1 hD')
    obtain ⟨e, -, -, hloc, -⟩ := S.w724722 hS l w672845.1 w672845.2.1
    have w621960 : cf D' = Classical.choose (S.w940016 hS w672845) := dif_pos w672845
    have h1 := Classical.choose_spec (S.w940016 hS w672845) l e Ω y O hy hloc
    rw [← w621960] at h1
    have w860464 : ((T D').ncard : ℝ) * (S.d : ℝ) ^ l ≤ cf D' * e * (S.d : ℝ) ^ (l * S.n) := by
      exact_mod_cast h1
    have h2 : (e : ℝ) ≤ M0 * lam ^ l :=
      (hb l e D' w672845 w713276 hloc).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg w740422.le _))
    have hdl : (0 : ℝ) < (S.d : ℝ) ^ l := pow_pos w579870 _
    have w573582 : r ^ l * (S.d : ℝ) ^ l = lam ^ l := by
      rw [← mul_pow, hr, div_mul_cancel₀ _ w579870.ne']
    have key : (cf D' : ℝ) * M0 * r ^ l * (S.d : ℝ) ^ (l * S.n) * (S.d : ℝ) ^ l =
        cf D' * (M0 * lam ^ l) * (S.d : ℝ) ^ (l * S.n) := by
      linear_combination ((cf D' : ℝ) * M0 * (S.d : ℝ) ^ (l * S.n)) * w573582
    refine le_of_mul_le_mul_right ?_ hdl
    rw [key]
    refine w860464.trans ?_
    have hM : (0 : ℝ) ≤ M0 := le_max_right _ _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
      (pow_nonneg w579870.le _)
  have hsum : (N : ℝ) * ({y' | S.w662836 y' ∧ S.v987712^[l] y' = y ∧ ∃ D', w082618 O y' D' ∧ ¬ S.v810589 C D'}.ncard : ℝ) ≤
      K * r ^ l * (S.d : ℝ) ^ (l * S.n) := by
    have hs : ∑ D' ∈ hΦ.toFinset, ((cf D' : ℝ) * M0 * r ^ l * (S.d : ℝ) ^ (l * S.n)) =
        (∑ D' ∈ hΦ.toFinset, (cf D' : ℝ)) * (M0 * r ^ l * (S.d : ℝ) ^ (l * S.n)) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    calc (N : ℝ) * ({y' | S.w662836 y' ∧ S.v987712^[l] y' = y ∧ ∃ D', w082618 O y' D' ∧ ¬ S.v810589 C D'}.ncard : ℝ)
        ≤ N * ∑ D' ∈ hΦ.toFinset, ((T D').ncard : ℝ) := by
          gcongr
          exact_mod_cast w725415
      _ ≤ N * ∑ D' ∈ hΦ.toFinset, ((cf D' : ℝ) * M0 * r ^ l * (S.d : ℝ) ^ (l * S.n)) := by
          gcongr with D' hD'
          exact hper D' hD'
      _ = K * r ^ l * (S.d : ℝ) ^ (l * S.n) := by
          rw [hs, hK]
          push_cast
          ring
  have hX : (0 : ℝ) < (S.d : ℝ) ^ (l * S.n) := pow_pos w579870 _
  have hlt : K * r ^ l < 1 := hl₀ l hl
  have w471838 := hsum.trans_lt (mul_lt_of_lt_one_left hX hlt)
  exact_mod_cast w471838
omit hS [IsAlgClosed k] in
theorem w040425 {ι : Type} {O : ValuationSubring Ω} (hO : Over k O) {y : ι → Ω}
    (h : ∀ i, y i ∈ O) (P : MvPolynomial ι k) : aeval y P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hO a
  | add p q hp hq => simpa [map_add] using add_mem hp hq
  | mul_X p i hp => simpa [map_mul] using mul_mem hp (h i)

omit hS [IsAlgClosed k] in
theorem w270248 {ι : Type} {O : ValuationSubring Ω} (hO : Over k O) {y : ι → Ω}
    (h : ∀ i, y i ∈ O) : ∃ P : Ideal (MvPolynomial ι k), w082618 O y P := by
  refine ⟨{ carrier := {P | O.valuation (aeval y P) < 1}
            zero_mem' := by simp
            add_mem' := fun {a b} ha hb => ?_
            smul_mem' := fun c a ha => ?_ }, hO, h, fun P => Iff.rfl⟩
  · show O.valuation (aeval y (a + b)) < 1
    rw [map_add]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ha hb)
  · show O.valuation (aeval y (c * a)) < 1
    rw [map_mul, Valuation.map_mul]
    exact lt_of_le_of_lt
      (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (w040425 hO h c))) ha

omit hS [IsAlgClosed k] in
theorem w060272 {ι : Type} {O : ValuationSubring Ω} {y : ι → Ω}
    {P : Ideal (MvPolynomial ι k)} (hc : w082618 O y P) : P.IsPrime := by
  refine ⟨fun h1 => ?_, fun {a b} hab => ?_⟩
  · have := (hc.2.2 1).1 (by rw [h1]; exact Submodule.mem_top)
    simp at this
  · rw [hc.2.2, map_mul, Valuation.map_mul] at hab
    rw [hc.2.2, hc.2.2]
    by_contra hn
    rw [not_or, not_lt, not_lt] at hn
    have ha := le_antisymm ((O.valuation_le_one_iff _).2 (w040425 hc.1 hc.2.1 a)) hn.1
    have hb := le_antisymm ((O.valuation_le_one_iff _).2 (w040425 hc.1 hc.2.1 b)) hn.2
    rw [ha, hb, one_mul] at hab
    exact lt_irrefl _ hab

omit hS [IsAlgClosed k] in
theorem w827583 {ι : Type} {O : ValuationSubring Ω} {y : ι → Ω}
    {P P' : Ideal (MvPolynomial ι k)} (hc : w082618 O y P) (hc' : w082618 O y P') : P = P' :=
  Ideal.ext fun Q => (hc.2.2 Q).trans (hc'.2.2 Q).symm

omit hS [IsAlgClosed k] in
theorem w977239 {O : ValuationSubring Ω} {y : S.ι → Ω} {P : Ideal S.R}
    (hc : w082618 O y P) : w082618 O (S.v987712 y) (S.push P) := by
  refine ⟨hc.1, fun i => w040425 hc.1 hc.2.1 (S.F i), fun Q => ?_⟩
  show Q ∈ P.comap (bind₁ S.F) ↔ _
  rw [Ideal.mem_comap, hc.2.2, MvPolynomial.aeval_bind₁]
  rfl

omit hS in
theorem w584202 {O : ValuationSubring Ω} (hO : Over k O) {y : S.ι → Ω}
    (hy : S.w662836 y) (h : ∀ i, S.v987712 y i ∈ O) (i : S.ι) : y i ∈ O := by
  refine (w955610.D.w466619 _ _).1 (S.w757424 hy i) O fun a ha => ?_
  rw [Algebra.adjoin_range_eq_range_aeval] at ha
  obtain ⟨P, rfl⟩ := (AlgHom.mem_range _).1 ha
  exact w040425 hO h P

omit hS in
theorem w789797 {y : S.ι → Ω} (hy : S.v893965 y) (l : ℕ) : S.v893965 (S.v987712^[l] y) := by
  induction l with
  | zero => exact hy
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    exact (S.w906702 (le_of_eq (Eq.symm ih))).2 ih

theorem w176823 {y : S.ι → Ω} (hy : S.v893965 y) {O : ValuationSubring Ω} (l : ℕ) :
    ∀ {D}, S.v445937 D → w082618 O (S.v987712^[l] y) D → S.v810589 (S.push '' {c | S.v445937 c ∧ S.w103285 c}) D →
      w972657 O (S.w397363 y) (S.w397363 (S.v987712^[l] y)) := by
  induction l with
  | zero => intro D _ _ _ a ha; exact ⟨a, ha, rfl⟩
  | succ l ih =>
    intro D hD hc hf
    have hz : S.v893965 (S.v987712^[l] y) := S.w789797 hy l
    rw [Function.iterate_succ_apply'] at hc ⊢
    have hmem : ∀ i, S.v987712^[l] y i ∈ O :=
      S.w584202 hc.1 (le_of_eq (Eq.symm hz)) hc.2.1
    obtain ⟨D', hc'⟩ := w270248 hc.1 hmem
    have w489992 : S.push D' = D := w827583 (S.w977239 hc') hc
    have hprime : D'.IsPrime := w060272 hc'
    have hI : S.I ≤ D' := fun P hP => by
      have h0 : P ∈ w001567 k (S.v987712^[l] y) := by
        rw [show w001567 k (S.v987712^[l] y) = S.I from hz]; exact hP
      have w918091 : aeval (S.v987712^[l] y) P = 0 := RingHom.mem_ker.1 h0
      rw [hc'.2.2, w918091, Valuation.map_zero]
      exact zero_lt_one
    have hD' : S.v445937 D' := (S.w027197 hprime hI).1 (w489992 ▸ hD)
    have hf' : S.v810589 (S.push '' {c | S.v445937 c ∧ S.w103285 c}) D' := fun j c w772902 hj =>
      hf (j + 1) c w772902 (by rw [Function.iterate_succ_apply', hj, w489992])
    have hnc : S.Loc 1 D' 1 := by
      by_contra hn
      exact hf 0 (S.push D') ⟨D', ⟨hD', hn⟩, rfl⟩ w489992
    obtain ⟨u, -, -, -, w264725, -, a, ha, hau⟩ := S.w642282 hS hz hD' hc' hnc
    intro x hx
    obtain ⟨b, hb, hxb⟩ := ih hD' hc' hf' x hx
    by_cases w055743 : b = 0
    · exact ⟨0, zero_mem _, by rw [hxb, w055743]⟩
    obtain ⟨n, hn⟩ := w264725 b hb w055743
    refine ⟨a ^ n, zpow_mem ha n, ?_⟩
    rw [hxb, hn, map_zpow₀, hau, pow_one]

theorem w379811 {l : ℕ} {y : S.ι → Ω} (hy : S.v893965 y) {O : ValuationSubring Ω} {D} (hD : S.v445937 D)
    (hc : w082618 O (S.v987712^[l] y) D) (hf : S.v810589 (S.push '' {c | S.v445937 c ∧ S.w103285 c}) D) :
    w972657 O (S.w397363 y) (S.w397363 (S.v987712^[l] y)) :=
  S.w176823 hS hy l hD hc hf
theorem w067955 (j : ℕ) (D : Ideal S.R) (h : D.IsPrime) (hI : S.I ≤ D) :
    (S.push^[j] D).IsPrime ∧ S.I ≤ S.push^[j] D ∧ (S.v445937 (S.push^[j] D) ↔ S.v445937 D) ∧
      (S.v445937 D → (S.w767836 (S.push^[j] D) ↔ S.w767836 D)) := by
  induction j with
  | zero => exact ⟨h, hI, Iff.rfl, fun _ => Iff.rfl⟩
  | succ j ih =>
    obtain ⟨hp, hI', hd, he⟩ := ih
    rw [Function.iterate_succ_apply']
    have hp2 : (S.push (S.push^[j] D)).IsPrime := by
      have := hp
      show (Ideal.comap (bind₁ S.F) (S.push^[j] D)).IsPrime
      exact Ideal.comap_isPrime _ _
    have hI2 : S.I ≤ S.push (S.push^[j] D) := fun P hP => Ideal.mem_comap.mpr (hI' (S.maps P hP))
    refine ⟨hp2, hI2, (S.w027197 hp hI').trans hd, fun hD => ?_⟩
    exact (S.w784861 hS (hd.2 hD)).trans (he hD)

theorem w700842 : ∃ C lam : ℝ, 0 < lam ∧ lam < S.d ∧ ∀ (i : ℕ) (D), S.v445937 D → ¬ S.w767836 D → ∃ ρ ∉ D,
    ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω) (O : ValuationSubring Ω) (P), S.w662836 y → w082618 O y P →
      ρ ∉ S.push^[i] P → ((S.w305471 O i y).ncard : ℝ) ≤ C * lam ^ i := by
  obtain ⟨C, lam, h0, hd, hb⟩ := S.w671548 hS
  refine ⟨max C 0, lam, h0, hd, fun i D hD hE => ?_⟩
  have hx : 0 ≤ max C 0 * lam ^ i := mul_nonneg (le_max_right _ _) (pow_nonneg h0.le _)
  obtain ⟨ρ, hρ, H⟩ := S.w144403 hS (l := i) (Λ := ⌊max C 0 * lam ^ i⌋₊) hD.1 hD.2.1 (by
    intro D' e hp hI w489992 hloc
    obtain ⟨-, -, w157548, w647923⟩ := S.w067955 hS i D' hp hI
    have hD' : S.v445937 D' := w157548.1 (by rw [w489992]; exact hD)
    have w745764 : ¬ S.w767836 D' := fun h => by
      have h2 := (w647923 hD').2 h
      rw [w489992] at h2
      exact hE h2
    apply Nat.le_floor
    exact (hb i e D' hD' w745764 hloc).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg h0.le _)))
  refine ⟨ρ, hρ, fun Ω _ _ y O P hy hc hP => ?_⟩
  have h1 := H Ω y O P hy hc hP
  calc ((S.w305471 O i y).ncard : ℝ) ≤ (⌊max C 0 * lam ^ i⌋₊ : ℝ) := by exact_mod_cast h1
    _ ≤ max C 0 * lam ^ i := Nat.floor_le hx
omit hS in
theorem w878919 {y : ℤ → S.ι → Ω} (hy : S.w323147 y) (a : ℤ) (l : ℕ) :
    S.v987712^[l] (y (a + l)) = y a := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply]
    have h : S.v987712 (y (a + ((l + 1 : ℕ) : ℤ))) = y (a + l) := by
      rw [show a + ((l + 1 : ℕ) : ℤ) = a + l + 1 by push_cast; ring]
      exact hy.2 (a + l)
    rw [h, ih]

omit hS in
theorem w367049 (τ : Ω ≃ₐ[k] Ω) (Y : S.ι → Ω) (l : ℕ) :
    τ ∘ S.v987712^[l] Y = S.v987712^[l] (τ ∘ Y) := by
  induction l generalizing Y with
  | zero => rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
    congr 1
    funext i
    exact MvPolynomial.comp_aeval_apply Y τ.toAlgHom (S.F i)

omit hS in
theorem w563762 (τ : Ω ≃ₐ[k] Ω) (Y : S.ι → Ω) : w001567 k (τ ∘ Y) = w001567 k Y := by
  ext P
  simp only [w001567, RingHom.mem_ker]
  rw [show (aeval (τ ∘ Y) : S.R →ₐ[k] Ω) P = τ (aeval Y P) from
    (MvPolynomial.comp_aeval_apply Y τ.toAlgHom P).symm]
  exact map_eq_zero_iff τ τ.injective

omit hS in
theorem w859091 (l : ℕ) {Y : S.ι → Ω} (h : S.w662836 Y) (hg : S.v893965 (S.v987712^[l] Y)) :
    S.v893965 Y := by
  induction l generalizing Y with
  | zero => exact hg
  | succ l ih =>
    rw [Function.iterate_succ_apply] at hg
    exact (S.w906702 h).1 (ih h.v987712 hg)

omit hS in
theorem w637868 (O : ValuationSubring Ω) (hO : Over k O) (l : ℕ) {Y : S.ι → Ω}
    (h : S.w662836 Y) (hY : ∀ i, S.v987712^[l] Y i ∈ O) : ∀ i, Y i ∈ O := by
  induction l generalizing Y with
  | zero => exact hY
  | succ l ih =>
    simp only [Function.iterate_succ_apply] at hY
    have h1 : ∀ j, S.v987712 Y j ∈ O := ih h.v987712 hY
    intro i
    let A : Subalgebra k Ω := { O.toSubring with algebraMap_mem' := hO }
    have hA : Algebra.adjoin k (Set.range (S.v987712 Y)) ≤ A :=
      Algebra.adjoin_le (by rintro _ ⟨j, rfl⟩; exact h1 j)
    exact (w955610.D.w466619 _ (Y i)).1 (S.w757424 h i) O (fun x hx => hA hx)

omit hS in
theorem w285863 (O : ValuationSubring Ω) (hO : Over k O) {Y : S.ι → Ω}
    (hY : ∀ i, Y i ∈ O) : ∃ D' : Ideal S.R, w082618 O Y D' := by
  let A : Subalgebra k Ω := { O.toSubring with algebraMap_mem' := hO }
  have hA : Algebra.adjoin k (Set.range Y) ≤ A :=
    Algebra.adjoin_le (by rintro _ ⟨j, rfl⟩; exact hY j)
  have hm : ∀ P : S.R, aeval Y P ∈ O := fun P =>
    hA (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P, rfl⟩)
  refine ⟨
    { carrier := {P | O.valuation (aeval Y P) < 1}
      add_mem' := ?_
      zero_mem' := ?_
      smul_mem' := ?_ }, hO, hY, fun P => Iff.rfl⟩
  · intro P Q hP hQ
    simp only [Set.mem_ofPred_eq, map_add] at *
    exact lt_of_le_of_lt (O.valuation.map_add _ _) (max_lt hP hQ)
  · simp
  · intro c P hP
    simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul] at *
    have h1 : O.valuation (aeval Y c) ≤ 1 := (O.valuation_le_one_iff _).2 (hm c)
    exact lt_of_le_of_lt (mul_le_of_le_one_left' h1) hP

omit hS in
theorem w667082 {K' : Type} [Field K'] [Algebra K' Ω] (σ : Ω ≃ₐ[K'] Ω)
    (h : ∀ c : k, ∃ c' : K', algebraMap K' Ω c' = algebraMap k Ω c) :
    ∃ τ : Ω ≃ₐ[k] Ω, ∀ x, τ x = σ x :=
  ⟨AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) (fun c => by
      obtain ⟨c', hc'⟩ := h c
      rw [← hc']
      exact σ.commutes c'), fun _ => rfl⟩

omit hS in
theorem w984783 (E : IntermediateField k Ω) (τ : Ω ≃ₐ[k] Ω) (h : ∀ x ∈ E, τ x = x) :
    ∃ σ : Ω ≃ₐ[E] Ω, ∀ x, σ x = τ x :=
  ⟨AlgEquiv.ofRingEquiv (f := τ.toRingEquiv) (fun c => h _ c.2), fun _ => rfl⟩

omit hS in
theorem w833135 (τ : Ω ≃ₐ[k] Ω) (s : Set Ω) (h : ∀ x ∈ s, τ x = x) :
    ∀ x ∈ adjoin k s, τ x = x := by
  have hle : adjoin k s ≤ fixedField (Subgroup.zpowers τ) := by
    rw [adjoin_le_iff]
    intro x hx
    rw [SetLike.mem_coe, mem_fixedField_iff]
    intro f hf
    have hτ : τ ∈ MulAction.stabilizer (Ω ≃ₐ[k] Ω) x := by
      rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]
      exact h x hx
    have := MulAction.mem_stabilizer_iff.1 (Subgroup.zpowers_le.2 hτ hf)
    rwa [AlgEquiv.smul_def] at this
  intro x hx
  exact (mem_fixedField_iff _ x).1 (hle hx) τ (Subgroup.mem_zpowers τ)

theorem w445927 [IsAlgClosed Ω] {y : ℤ → S.ι → Ω} (hy : S.w323147 y) (a : ℤ) (O : ValuationSubring Ω) {D} (hD : S.v445937 D)
    (hc : w082618 O (y a) D) (he : ¬ S.w767836 D) (L : Finset Ω) (C : Set (Ideal S.R)) (hC : C.Finite) : ∃ b₀, ∀ b ≥ b₀,
    ∃ (τ : Ω ≃ₐ[k] Ω) (D' : Ideal S.R), (∀ x ∈ L, τ x = x) ∧ (∀ i, τ (y a i) = y a i) ∧ w082618 O (τ ∘ y b) D' ∧
      S.v810589 C D' := by
  classical
  obtain ⟨N, -, hN⟩ := w955610.D.w076331 (k := S.w397363 (y a)) L
  obtain ⟨l₀, hl₀⟩ := S.w532543 hS (hy.1 a) O hD hc he C hC N
  refine ⟨a + l₀, fun b hb => ?_⟩
  obtain ⟨l, rfl⟩ : ∃ l : ℕ, b = a + l := ⟨(b - a).toNat, by omega⟩
  have hll : l₀ ≤ l := by omega
  have w817816 : S.v987712^[l] (y (a + l)) = y a := S.w878919 hy a l
  have w047278 : S.w662836 (y (a + l)) := (hy.1 (a + l)).ge
  have hsep : ∀ i, IsSeparable (S.w397363 (y a)) (y (a + l) i) := fun i => by
    have := (S.w098043 hS w047278 l i).1
    rwa [w817816] at this
  have hint : ∀ x ∈ Set.range (y (a + l)), IsIntegral (S.w397363 (y a)) x := by
    rintro _ ⟨i, rfl⟩
    exact (hsep i).isIntegral
  have : FiniteDimensional (S.w397363 (y a)) (adjoin (S.w397363 (y a)) (Set.range (y (a + l)))) :=
    IntermediateField.finiteDimensional_adjoin hint
  have : Algebra.IsSeparable (S.w397363 (y a)) (adjoin (S.w397363 (y a)) (Set.range (y (a + l)))) :=
    (IntermediateField.isSeparable_adjoin_iff_isSeparable _ _).2
      (by rintro _ ⟨i, rfl⟩; exact hsep i)
  have w986768 := hN (adjoin (S.w397363 (y a)) (Set.range (y (a + l)))) inferInstance inferInstance
  have w318921 := w955610.D.w770642 (k := S.w397363 (y a)) (y (a + l)) hsep
  have w771277 : ∀ i, IsSeparable (adjoin (S.w397363 (y a)) (L : Set Ω)) (y (a + l) i) :=
    fun i => (hsep i).tower_top _
  have w601450 := w955610.D.w770642 (k := adjoin (S.w397363 (y a)) (L : Set Ω)) (y (a + l)) w771277
  have hrel : (adjoin (S.w397363 (y a)) (L : Set Ω)).relfinrank (adjoin (S.w397363 (y a)) (L : Set Ω) ⊔
      adjoin (S.w397363 (y a)) (Set.range (y (a + l)))) = Module.finrank
      (adjoin (S.w397363 (y a)) (L : Set Ω)) (adjoin (adjoin (S.w397363 (y a)) (L : Set Ω))
        (Set.range (y (a + l)))) := by
    rw [relfinrank_eq_finrank_of_le le_sup_left]
    have heq : extendScalars (le_sup_left : adjoin (S.w397363 (y a)) (L : Set Ω) ≤
        adjoin (S.w397363 (y a)) (L : Set Ω) ⊔ adjoin (S.w397363 (y a)) (Set.range (y (a + l)))) =
        adjoin (adjoin (S.w397363 (y a)) (L : Set Ω)) (Set.range (y (a + l))) :=
      restrictScalars_injective (S.w397363 (y a)) (by
        rw [extendScalars_restrictScalars, restrictScalars_adjoin_eq_sup])
    rw [heq]
  have w423081 : {y' | S.w662836 y' ∧ S.v987712^[l] y' = y a} ⊆
      {y' | ∃ τ : Ω ≃ₐ[S.w397363 (y a)] Ω, y' = τ ∘ y (a + l)} := by
    rintro y' ⟨hon, hap⟩
    have hg : S.v893965 y' := S.w859091 l hon (by rw [hap]; exact hy.1 a)
    obtain ⟨τ, hτ⟩ := w955610.D.v905798 (k := k) (show w001567 k (y (a + l)) = w001567 k y' by
      rw [hy.1 (a + l), hg])
    have w563232 : ∀ x ∈ Set.range (y a), τ x = x := by
      rintro _ ⟨i, rfl⟩
      have h1 := S.w367049 τ (y (a + l)) l
      rw [w817816, hτ, hap] at h1
      exact congrFun h1 i
    obtain ⟨σ, hσ⟩ := w984783 (S.w397363 (y a)) τ (w833135 τ _ w563232)
    exact ⟨σ, by rw [← hτ]; funext i; exact (hσ _).symm⟩
  have w243387 : {y' | ∃ τ : Ω ≃ₐ[S.w397363 (y a)] Ω, y' = τ ∘ y (a + l)}.Finite := by
    apply Set.finite_of_ncard_pos
    rw [w318921]
    exact Module.finrank_pos
  have w239387 : {y' | S.w662836 y' ∧ S.v987712^[l] y' = y a ∧ ∃ D', w082618 O y' D' ∧ ¬ S.v810589 C D'}.Finite :=
    (S.w467770 l (y a)).subset (fun y' h => ⟨h.1, h.2.1⟩)
  by_contra hno
  push Not at hno
  have hsub : {y' | ∃ σ : Ω ≃ₐ[adjoin (S.w397363 (y a)) (L : Set Ω)] Ω, y' = σ ∘ y (a + l)} ⊆
      {y' | S.w662836 y' ∧ S.v987712^[l] y' = y a ∧ ∃ D', w082618 O y' D' ∧ ¬ S.v810589 C D'} := by
    rintro y' ⟨σ, rfl⟩
    obtain ⟨τ, hτ⟩ := w667082 σ
      (fun c => ⟨algebraMap (S.w397363 (y a)) (adjoin (S.w397363 (y a)) (L : Set Ω))
        (algebraMap k (S.w397363 (y a)) c), rfl⟩)
    have w990265 : ⇑τ ∘ y (a + l) = ⇑σ ∘ y (a + l) := funext fun i => hτ _
    have w115891 : ∀ x ∈ adjoin (S.w397363 (y a)) (L : Set Ω), σ x = x :=
      fun x hx => σ.commutes ⟨x, hx⟩
    have hL : ∀ x ∈ L, τ x = x := fun x hx => by
      rw [hτ]; exact w115891 x (subset_adjoin _ _ (Finset.mem_coe.2 hx))
    have ha : ∀ i, τ (y a i) = y a i := fun i => by
      rw [hτ]
      exact w115891 _ ((adjoin (S.w397363 (y a)) (L : Set Ω)).algebraMap_mem
        ⟨y a i, subset_adjoin k _ ⟨i, rfl⟩⟩)
    have hon : S.w662836 (⇑τ ∘ y (a + l)) := by
      unfold w662836
      rw [S.w563762 τ]
      exact (hy.1 _).ge
    have hap : S.v987712^[l] (⇑τ ∘ y (a + l)) = y a := by
      rw [← S.w367049 τ, w817816]
      exact funext ha
    have hmem : ∀ i, (⇑τ ∘ y (a + l)) i ∈ O :=
      S.w637868 O hc.1 l hon (by rw [hap]; exact hc.2.1)
    obtain ⟨D', hD'⟩ := S.w285863 O hc.1 hmem
    rw [Set.mem_ofPred_eq, ← w990265]
    exact ⟨hon, hap, D', hD', hno τ D' hL ha hD'⟩
  have h1 := hl₀ l hll
  have h2 := Set.ncard_le_ncard hsub w239387
  have h3 : S.d ^ (l * S.n) ≤ {y' | ∃ τ : Ω ≃ₐ[S.w397363 (y a)] Ω, y' = τ ∘ y (a + l)}.ncard := by
    rw [← S.w986397 hS l (hy.1 a)]
    exact Set.ncard_le_ncard w423081 w243387
  rw [w318921] at h3
  rw [hrel, ← w601450] at w986768
  have h4 := Nat.mul_le_mul_left N h2
  exact absurd (lt_of_le_of_lt (h3.trans (w986768.trans h4)) h1) (lt_irrefl _)
omit hS in
theorem w558171 {K L : Type} [Field K] [Field L] (O : ValuationSubring L) (f : K →+* L)
    (x y : K) :
    (O.comap f).valuation x ≤ (O.comap f).valuation y ↔ O.valuation (f x) ≤ O.valuation (f y) := by
  rw [ValuationSubring.valuation_le_iff, ValuationSubring.valuation_le_iff]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨⟨f a, ValuationSubring.mem_comap.1 a.2⟩, by simp⟩
  · rintro ⟨a, ha⟩
    by_cases hy : y = 0
    · subst hy
      refine ⟨0, ?_⟩
      have : f x = 0 := by simpa using ha.symm
      simp [(map_eq_zero f).1 this]
    · have hfy : f y ≠ 0 := (map_ne_zero f).2 hy
      refine ⟨⟨x / y, ValuationSubring.mem_comap.2 ?_⟩, ?_⟩
      · rw [map_div₀, ← ha, mul_div_assoc, div_self hfy, mul_one]
        exact a.2
      · simp [div_mul_cancel₀ _ hy]

omit hS in
theorem w720331 {K L : Type} [Field K] [Field L] (O : ValuationSubring L) (f : K →+* L)
    (x : K) : (O.comap f).valuation x < 1 ↔ O.valuation (f x) < 1 := by
  have h := w558171 O f 1 x
  simp only [map_one] at h
  rw [← not_le, ← not_le, h]

omit hS in
theorem w785778 {K L : Type} [Field K] [Field L] (O : ValuationSubring L) (f : K →+* L)
    (x y : K) :
    (O.comap f).valuation x = (O.comap f).valuation y ↔ O.valuation (f x) = O.valuation (f y) := by
  rw [le_antisymm_iff, le_antisymm_iff, w558171, w558171]

omit hS in
theorem w281433 {ι : Type} (O : ValuationSubring Ω) (hO : Over k O) {z : ι → Ω}
    (hz : ∀ i, z i ∈ O) (P : MvPolynomial ι k) : aeval z P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hO a
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (hz i)

omit hS in
theorem w174689 {O : ValuationSubring Ω} {y : S.ι → Ω} {D : Ideal S.R} (h : w082618 O y D) :
    w082618 O (S.v987712 y) (S.push D) := by
  refine ⟨h.1, fun i => w281433 O h.1 h.2.1 _, fun P => ?_⟩
  rw [w593071.push, Ideal.mem_comap, h.2.2]
  simp only [MvPolynomial.aeval_bind₁]
  rfl

omit hS in
theorem w054141 {O : ValuationSubring Ω} {y : S.ι → Ω} {D : Ideal S.R} (h : w082618 O y D)
    (j : ℕ) : w082618 O (S.v987712^[j] y) (S.push^[j] D) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact S.w174689 ih

omit hS in
theorem w071895 {ι : Type} {O : ValuationSubring Ω} {y : ι → Ω}
    {D D' : Ideal (MvPolynomial ι k)} (h : w082618 O y D) (h' : w082618 O y D') : D = D' :=
  Ideal.ext fun P => (h.2.2 P).trans (h'.2.2 P).symm

omit hS in
theorem w539012 {ι : Type} {O : ValuationSubring Ω} {y : ι → Ω}
    {D : Ideal (MvPolynomial ι k)} (h : w082618 O y D) : D.IsPrime := by
  refine ⟨fun htop => ?_, fun {P Q} hPQ => ?_⟩
  · have h1 : (1 : MvPolynomial ι k) ∈ D := by rw [htop]; trivial
    have := (h.2.2 1).1 h1
    simp at this
  · rw [h.2.2, map_mul, map_mul] at hPQ
    rw [h.2.2, h.2.2]
    have hP := (O.valuation_le_one_iff _).2 (w281433 O h.1 h.2.1 P)
    have hQ := (O.valuation_le_one_iff _).2 (w281433 O h.1 h.2.1 Q)
    by_contra hc
    push Not at hc
    have h1 : O.valuation (aeval y P) = 1 := le_antisymm hP hc.1
    have h2 : O.valuation (aeval y Q) = 1 := le_antisymm hQ hc.2
    rw [h1, h2, one_mul] at hPQ
    exact lt_irrefl _ hPQ

omit hS in
theorem w341383 {ι : Type} (O : ValuationSubring Ω) (hO : Over k O) {y : ι → Ω}
    (hy : ∀ i, y i ∈ O) : ∃ D : Ideal (MvPolynomial ι k), w082618 O y D := by
  let D : Ideal (MvPolynomial ι k) :=
    { carrier := {P | O.valuation (aeval y P) < 1}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq, map_add] at *
        exact Valuation.map_add_lt _ ha hb
      zero_mem' := by simp
      smul_mem' := fun c P hP => by
        simp only [Set.mem_setOf_eq, smul_eq_mul, map_mul] at *
        calc _ ≤ O.valuation (aeval y P) :=
              mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (w281433 O hO hy c))
          _ < 1 := hP }
  exact ⟨D, hO, hy, fun P => Iff.rfl⟩

omit hS in
theorem w278714 {y : ℤ → S.ι → Ω} (h : S.w323147 y) (c : ℤ) (j : ℕ) :
    S.v987712^[j] (y (c + j)) = y c := by
  induction j with
  | zero => simp
  | succ j ih =>
    push_cast
    rw [Function.iterate_succ_apply, ← add_assoc, h.2, ih]

omit hS in
theorem w217218 {y : ℤ → S.ι → Ω} (h : S.w323147 y) {c b : ℤ} (hcb : c ≤ b) :
    S.v987712^[(b - c).toNat] (y b) = y c := by
  have := S.w278714 h c (b - c).toNat
  have e : c + ((b - c).toNat : ℤ) = b := by omega
  rwa [e] at this

omit hS in
theorem w280976 {O : ValuationSubring Ω} (hO : Over k O) {y : S.ι → Ω} (h : S.w662836 y)
    (hy : ∀ i, S.v987712 y i ∈ O) (i : S.ι) : y i ∈ O := by
  refine (w955610.D.w466619 _ (y i)).1 (S.w757424 h i) O ?_
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨j, rfl⟩ := hx; exact hy j
  | algebraMap r => exact hO r
  | add x z _ _ hx hz => exact add_mem hx hz
  | mul x z _ _ hx hz => exact mul_mem hx hz

omit hS in
theorem w175617 {O : ValuationSubring Ω} (hO : Over k O) {y : ℤ → S.ι → Ω} (h : S.w323147 y)
    (c : ℤ) (hc : ∀ i, y c i ∈ O) (j : ℕ) (i : S.ι) : y (c + j) i ∈ O := by
  induction j generalizing i with
  | zero => simpa using hc i
  | succ j ih =>
    have e : c + ((j + 1 : ℕ) : ℤ) = c + j + 1 := by push_cast; ring
    rw [e]
    refine S.w280976 hO (h.1 _).ge ?_ i
    rw [h.2]
    exact ih

omit hS in
theorem w756102 {D : Ideal S.R} (hD : D.IsPrime) (hI : S.I ≤ D) (j : ℕ) :
    (S.push^[j] D).IsPrime ∧ S.I ≤ S.push^[j] D := by
  induction j with
  | zero => exact ⟨hD, hI⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have := ih.1
    exact ⟨show (Ideal.comap (bind₁ S.F) (S.push^[j] D)).IsPrime from Ideal.IsPrime.comap _,
      fun P hP => show P ∈ Ideal.comap (bind₁ S.F) (S.push^[j] D) from
        Ideal.mem_comap.2 (ih.2 (S.maps P hP))⟩

omit hS in
theorem w230887 {D : Ideal S.R} (hD : D.IsPrime) (hI : S.I ≤ D) (j : ℕ) :
    S.v445937 (S.push^[j] D) ↔ S.v445937 D := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', S.w027197 (S.w756102 hD hI j).1
      (S.w756102 hD hI j).2, ih]

theorem w377665 {D : Ideal S.R} (hD : S.v445937 D) (j : ℕ) : S.w767836 (S.push^[j] D) ↔ S.w767836 D := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', S.w784861 hS ((S.w230887 hD.1 hD.2.1 j).2 hD), ih]

omit hS in
theorem w875279 {C : Set (Ideal S.R)} {D₁ D₂ : Ideal S.R} (h : S.v810589 C D₁) (j : ℕ)
    (he : S.push^[j] D₂ = D₁) : S.v810589 C D₂ := by
  intro m c hc hm
  apply h (j + m) c hc
  rw [Function.iterate_add_apply, hm, he]

omit hS in
theorem w436145 {y : S.ι → Ω} : S.w397363 (S.v987712 y) ≤ S.w397363 y := by
  refine IntermediateField.adjoin_le_iff.2 ?_
  rintro _ ⟨i, rfl⟩
  refine IntermediateField.algebra_adjoin_le_adjoin k (Set.range y) ?_
  rw [← MvPolynomial.aeval_range]
  exact AlgHom.mem_range_self _ _

omit hS in
theorem w254157 {y : S.ι → Ω} (j : ℕ) : S.w397363 (S.v987712^[j] y) ≤ S.w397363 y := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => rw [Function.iterate_succ_apply']; exact S.w436145.trans ih

omit hS in
theorem w065781 {ι : Type} {z : ι → Ω} (τ : Ω ≃ₐ[k] Ω) (hτ : ∀ i, τ (z i) = z i) :
    ∀ x ∈ IntermediateField.adjoin k (Set.range z), τ x = x := by
  intro x hx
  have := IntermediateField.adjoin_algHom_ext k (s := Set.range z)
    (φ₁ := (τ : Ω →ₐ[k] Ω).comp (IntermediateField.val _)) (φ₂ := IntermediateField.val _)
    (by rintro _ ⟨i, rfl⟩; simp [hτ])
  simpa using DFunLike.congr_fun this ⟨x, hx⟩

omit hS in
theorem w624268 {ι : Type} (O : ValuationSubring Ω) (τ : Ω ≃ₐ[k] Ω) (z : ι → Ω)
    (D : Ideal (MvPolynomial ι k)) : w082618 (O.comap (τ : Ω →+* Ω)) z D ↔ w082618 O (τ ∘ z) D := by
  have e : ∀ P : MvPolynomial ι k, (τ : Ω →+* Ω) (aeval z P) = aeval (τ ∘ z) P := fun P => by
    rw [RingHom.coe_coe, Function.comp_def]
    exact DFunLike.congr_fun (MvPolynomial.comp_aeval (f := z) (τ : Ω →ₐ[k] Ω)) P
  unfold w082618 Over
  simp only [ValuationSubring.mem_comap, w720331, e]
  simp

omit hS in
theorem w167863 {O : ValuationSubring Ω} (hO : Over k O) {z : S.ι → Ω} (hz : S.v893965 z)
    {D : Ideal S.R} (hD : S.v445937 D) (hc : w082618 O z D) :
    ∃ v : w877358 k (S.w397363 z), O.comap (algebraMap (S.w397363 z) Ω) = w770264 v := by
  let t : S.ι → S.w397363 z := fun i => ⟨z i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩
  have htop : IntermediateField.adjoin k (Set.range t) = ⊤ := by
    rw [eq_top_iff]
    rintro x -
    have hx : (x : Ω) ∈ (IntermediateField.adjoin k (Set.range t)).map (S.w397363 z).val := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp]
      exact x.2
    obtain ⟨w, hw, hwx⟩ := hx
    have : w = x := Subtype.ext hwx
    exact this ▸ hw
  have : FiniteDimensional (IntermediateField.adjoin k (Set.range t)) (S.w397363 z) := by
    refine ⟨⟨{1}, ?_⟩⟩
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ IntermediateField.adjoin k (Set.range t) := htop ▸ IntermediateField.mem_top
    have : x = (⟨x, hx⟩ : IntermediateField.adjoin k (Set.range t)) • (1 : S.w397363 z) := by
      rw [Algebra.smul_def, mul_one]; rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have hct : w082618 (O.comap (algebraMap (S.w397363 z) Ω)) t D := by
    refine ⟨fun r => ?_, fun i => ?_, fun P => ?_⟩
    · rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]; exact hO r
    · rw [ValuationSubring.mem_comap]; exact hc.2.1 i
    · rw [w720331, hc.2.2]
      have : algebraMap (S.w397363 z) Ω (aeval t P) = aeval z P :=
        DFunLike.congr_fun (MvPolynomial.comp_aeval (f := t) (S.w397363 z).val) P
      rw [this]
  have w592256 : Algebra.trdeg k (S.R ⧸ D) + 1 = Algebra.trdeg k (S.w397363 z) :=
    hD.2.2.trans ((S.w023851 hz.ge).1 hz).symm
  obtain ⟨v, w573381, -⟩ := w955610.w923763 t _ D hct w592256
  exact ⟨v, w573381.symm⟩

theorem v307400.w002671 [IsAlgClosed Ω] {y y' : ℤ → S.ι → Ω} (h : S.v307400 y y') (b : ℤ) (O : ValuationSubring Ω) {D}
    (hD : S.v445937 D) (hc : w082618 O (y b) D) (hf : S.v810589 (S.push '' {c | S.v445937 c ∧ S.w103285 c}) D) :
    w972657 O (S.w397363 (y b) ⊔ S.w397363 (y' b) : IntermediateField k Ω) (S.w397363 (y b)) := by
  classical
  obtain ⟨a, ha⟩ := h.meet
  obtain ⟨C₀, hC₀, hex⟩ := h.exact
  have w190810 : (S.push '' {c | S.v445937 c ∧ S.w103285 c}).Finite := (S.w536584 hS).image _
  have hC₁ : (C₀ ∪ S.push '' {c | S.v445937 c ∧ S.w103285 c}).Finite := hC₀.union w190810
  have hO : Over k O := hc.1
  have he : ¬ S.w767836 D := S.w805042 hS hD hf
  have hcb : min a b ≤ b := min_le_right _ _
  have hca : min a b ≤ a := min_le_left _ _
  have hyc : y (min a b) = y' (min a b) := by
    rw [← S.w217218 h.w403974 hca, ← S.w217218 h.w798946 hca, ha]
  have w352298 : S.v987712^[(b - min a b).toNat] (y b) = y (min a b) := S.w217218 h.w403974 hcb
  have w035596 : S.v987712^[(b - min a b).toNat] (y' b) = y (min a b) := by
    rw [hyc]; exact S.w217218 h.w798946 hcb
  have hcc : w082618 O (y (min a b)) (S.push^[(b - min a b).toNat] D) := by
    have := S.w054141 hc (b - min a b).toNat
    rwa [w352298] at this
  have w452849 : ∀ i, y' b i ∈ O := by
    intro i
    have := S.w175617 hO h.w798946 (min a b) (hyc ▸ hcc.2.1) (b - min a b).toNat i
    have e : min a b + ((b - min a b).toNat : ℤ) = b := by omega
    rwa [e] at this
  obtain ⟨D₂, w027689⟩ := w341383 O hO w452849
  have w366192 := w539012 w027689
  have w484709 : S.push^[(b - min a b).toNat] D₂ = S.push^[(b - min a b).toNat] D := by
    have := S.w054141 w027689 (b - min a b).toNat
    rw [w035596] at this
    exact w071895 this hcc
  have w464026 : S.I ≤ D₂ := fun P hP => (w027689.2.2 P).2 (by
    have : aeval (y' b) P = 0 := RingHom.mem_ker.1 ((h.w798946.1 b).ge hP)
    simp [this])
  have w149960 : S.v445937 D₂ := (S.w230887 w366192 w464026 _).1
    (w484709 ▸ (S.w230887 hD.1 hD.2.1 _).2 hD)
  have he₂ : ¬ S.w767836 D₂ := by
    intro hx
    apply he
    rw [← S.w377665 hS hD (b - min a b).toNat, ← w484709, S.w377665 hS w149960]
    exact hx
  obtain ⟨b₁, hb₁⟩ := S.w445927 hS h.w403974 b O hD hc he (Finset.univ.image (y' b)) _ hC₁
  obtain ⟨τ₁, D₁, w924269, w790520, w516384, w481735⟩ := hb₁ (max b₁ b) (le_max_left _ _)
  have w056986 : ∀ i, τ₁ (y' b i) = y' b i := fun i =>
    w924269 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have w301812 : w082618 (O.comap (τ₁ : Ω →+* Ω)) (y b) D := by
    rw [w624268, show (τ₁ ∘ y b) = y b from funext w790520]; exact hc
  have w586209 : w082618 (O.comap (τ₁ : Ω →+* Ω)) (y' b) D₂ := by
    rw [w624268, show (τ₁ ∘ y' b) = y' b from funext w056986]; exact w027689
  have w826747 : w082618 (O.comap (τ₁ : Ω →+* Ω)) (y (max b₁ b)) D₁ := (w624268 _ _ _ _).2 w516384
  obtain ⟨b₂, hb₂⟩ := S.w445927 hS h.w798946 b (O.comap (τ₁ : Ω →+* Ω)) w149960 w586209 he₂
    (Finset.univ.image (y (max b₁ b)) ∪ Finset.univ.image (y b)) _ hC₁
  obtain ⟨τ₂, D₃, w910308, w374739, w920799, w100077⟩ := hb₂ (max b₂ (max b₁ b)) (le_max_left _ _)
  have w761028 : ∀ i, τ₂ (y (max b₁ b) i) = y (max b₁ b) i := fun i =>
    w910308 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have w737950 : ∀ i, τ₂ (y b i) = y b i := fun i =>
    w910308 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have w162820 : w082618 ((O.comap (τ₁ : Ω →+* Ω)).comap (τ₂ : Ω →+* Ω)) (y' (max b₂ (max b₁ b))) D₃ :=
    (w624268 _ _ _ _).2 w920799
  have w599997 : w082618 ((O.comap (τ₁ : Ω →+* Ω)).comap (τ₂ : Ω →+* Ω)) (y (max b₁ b)) D₁ := by
    rw [w624268, show (τ₂ ∘ y (max b₁ b)) = y (max b₁ b) from funext w761028]; exact w826747
  have w080404 : w082618 ((O.comap (τ₁ : Ω →+* Ω)).comap (τ₂ : Ω →+* Ω)) (y b) D := by
    rw [w624268, show (τ₂ ∘ y b) = y b from funext w737950]; exact w301812
  have hle₁ : max b₁ b ≤ max b₂ (max b₁ b) := le_max_right _ _
  have hle : b ≤ max b₂ (max b₁ b) := (le_max_right _ _).trans hle₁
  have hmem : ∀ i, y (max b₂ (max b₁ b)) i ∈ (O.comap (τ₁ : Ω →+* Ω)).comap (τ₂ : Ω →+* Ω) := by
    intro i
    have := S.w175617 w080404.1 h.w403974 (max b₁ b) w599997.2.1
      (max b₂ (max b₁ b) - max b₁ b).toNat i
    have e : max b₁ b + ((max b₂ (max b₁ b) - max b₁ b).toNat : ℤ) = max b₂ (max b₁ b) := by omega
    rwa [e] at this
  obtain ⟨D₄, w214590⟩ := w341383 _ w080404.1 hmem
  have w218408 : S.push^[(max b₂ (max b₁ b) - max b₁ b).toNat] D₄ = D₁ := by
    have := S.w054141 w214590 (max b₂ (max b₁ b) - max b₁ b).toNat
    rw [S.w217218 h.w403974 hle₁] at this
    exact w071895 this w599997
  have w655125 : S.push^[(max b₂ (max b₁ b) - b).toNat] D₄ = D := by
    have := S.w054141 w214590 (max b₂ (max b₁ b) - b).toNat
    rw [S.w217218 h.w403974 hle] at this
    exact w071895 this w080404
  have w279458 : S.I ≤ D₄ := fun P hP => (w214590.2.2 P).2 (by
    have : aeval (y (max b₂ (max b₁ b))) P = 0 := RingHom.mem_ker.1 ((h.w403974.1 _).ge hP)
    simp [this])
  have w103496 : S.v445937 D₄ :=
    (S.w230887 (w539012 w214590) w279458 _).1 (w655125 ▸ hD)
  have w298678 := S.w875279 w481735 _ w218408
  have hx := (hex (max b₂ (max b₁ b)) _ D₄ D₃ w103496 w214590 w162820
    (fun j c hc => w298678 j c (Set.mem_union_left _ hc))
    (fun j c hc => w100077 j c (Set.mem_union_left _ hc))).1
  have w573381 := S.w379811 hS (l := (max b₂ (max b₁ b) - b).toNat) (h.w403974.1 _) hD
    (by rw [S.w217218 h.w403974 hle]; exact w080404) hf
  rw [S.w217218 h.w403974 hle] at w573381
  have hB₂ : w972657 ((O.comap (τ₁ : Ω →+* Ω)).comap (τ₂ : Ω →+* Ω)) (S.w397363 (y' b))
      (S.w397363 (y b)) := by
    intro x hx'
    have hx'' : x ∈ S.w397363 (y' (max b₂ (max b₁ b))) := by
      have := S.w254157 (y := y' (max b₂ (max b₁ b))) (max b₂ (max b₁ b) - b).toNat
      rw [S.w217218 h.w798946 hle] at this
      exact this hx'
    obtain ⟨x₁, hx₁, e₁⟩ := hx x hx''
    obtain ⟨x₂, hx₂, e₂⟩ := w573381 x₁ hx₁
    exact ⟨x₂, hx₂, e₁.trans e₂⟩
  have hB : w972657 O (S.w397363 (y' b)) (S.w397363 (y b)) := by
    intro x hx'
    obtain ⟨x₂, hx₂, e⟩ := hB₂ x hx'
    refine ⟨x₂, hx₂, ?_⟩
    rw [w785778, w785778] at e
    have f1 := w065781 τ₂ w374739 x hx'
    have f2 := w065781 τ₂ w737950 x₂ hx₂
    have w207706 := w065781 τ₁ w056986 x hx'
    have w816711 := w065781 τ₁ w790520 x₂ hx₂
    simp only [RingHom.coe_coe] at e
    rwa [f1, f2, w207706, w816711] at e
  obtain ⟨M, hM, hG, hp, hw⟩ := S.w196243 hS (b - min a b).toNat (z := y (min a b)) (h.w403974.1 _).ge
  have h₁ : S.w397363 (y (min a b)) ≤ S.w397363 (y b) := by
    have := S.w254157 (y := y b) (b - min a b).toNat
    rwa [w352298] at this
  have h₂ : S.w397363 (y (min a b)) ≤ S.w397363 (y' b) := by
    have := S.w254157 (y := y' b) (b - min a b).toNat
    rwa [w035596] at this
  have h₁' : S.w397363 (y b) ≤ M := hw _ (h.w403974.1 b).ge w352298
  have h₂' : S.w397363 (y' b) ≤ M := hw _ (h.w798946.1 b).ge w035596
  obtain ⟨v, w573381⟩ : ∃ v : w877358 k (S.w397363 (y (min a b))),
      O.comap (algebraMap (S.w397363 (y (min a b))) Ω) = w770264 v :=
    w167863 S hO (h.w403974.1 _) ((S.w230887 hD.1 hD.2.1 _).2 hD) hcc
  have := hG
  exact w582509 O hO (S.w397363 (y (min a b))) (S.w397363 (y b)) (S.w397363 (y' b)) M h₁ h₂ h₁' h₂' hp v w573381 hB
omit hS in
theorem w978487 {ι : Type} {z : ι → Ω} {O : ValuationSubring Ω} (hO : Over k O)
    (hz : ∀ i, z i ∈ O) (P : MvPolynomial ι k) : aeval z P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [aeval_C]; exact hO c
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hz i)

omit hS in
theorem w838446 {ι : Type} {z : ι → Ω} {O : ValuationSubring Ω}
    {E E' : Ideal (MvPolynomial ι k)} (h : w082618 O z E) (h' : w082618 O z E') : E = E' :=
  Ideal.ext fun P => (h.2.2 P).trans (h'.2.2 P).symm

omit hS in
theorem w583635 {z : S.ι → Ω} {O : ValuationSubring Ω} {E : Ideal S.R} (h : w082618 O z E) :
    w082618 O (S.v987712 z) (S.push E) := by
  refine ⟨h.1, fun i => w978487 h.1 h.2.1 (S.F i), fun P => ?_⟩
  show P ∈ E.comap (bind₁ S.F) ↔ _
  rw [Ideal.mem_comap, h.2.2, MvPolynomial.aeval_bind₁]
  rfl

omit hS in
theorem w205724 {z : S.ι → Ω} {O : ValuationSubring Ω} {E : Ideal S.R} (hz : S.v893965 z)
    (h : w082618 O z E) : E.IsPrime ∧ S.I ≤ E := by
  have hz' : w001567 k z = S.I := hz
  refine ⟨⟨fun hE => ?_, fun {P Q} hPQ => ?_⟩, fun P hP => ?_⟩
  · have h1 : (1 : S.R) ∈ E := by rw [hE]; exact Submodule.mem_top
    have := (h.2.2 1).1 h1
    simp at this
  · rw [h.2.2, map_mul, map_mul] at hPQ
    rw [h.2.2, h.2.2]
    have hP := (O.valuation_le_one_iff _).2 (w978487 h.1 h.2.1 P)
    have hQ := (O.valuation_le_one_iff _).2 (w978487 h.1 h.2.1 Q)
    by_contra hn
    push_neg at hn
    rw [le_antisymm hP hn.1, le_antisymm hQ hn.2, one_mul] at hPQ
    exact lt_irrefl _ hPQ
  · have hP' : P ∈ w001567 k z := by rw [hz']; exact hP
    have h0 : aeval z P = 0 := RingHom.mem_ker.1 hP'
    rw [h.2.2, h0, map_zero]
    exact zero_lt_one

omit hS in
theorem w800838 {y : ℤ → S.ι → Ω} (hy : S.w323147 y) (j : ℕ) (b : ℤ) :
    S.v987712^[j] (y b) = y (b - j) := by
  induction j generalizing b with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    have := hy.2 (b - ((j + 1 : ℕ) : ℤ))
    rwa [show b - ((j + 1 : ℕ) : ℤ) + 1 = b - j by push_cast; ring] at this

omit hS in
theorem w100155 {y y' : ℤ → S.ι → Ω} (hy : S.w323147 y) (hy' : S.w323147 y') {a : ℤ}
    (ha : y a = y' a) {c : ℤ} (hc : c ≤ a) : y c = y' c := by
  have h1 := S.w800838 hy (a - c).toNat a
  have h2 := S.w800838 hy' (a - c).toNat a
  have e : a - ((a - c).toNat : ℤ) = c := by omega
  rw [ha, h2, e] at h1
  exact h1.symm

omit hS in
theorem w556768 {y : ℤ → S.ι → Ω} (hy : S.w323147 y) {O : ValuationSubring Ω} (j : ℕ) :
    ∀ (b : ℤ) (E : Ideal S.R), w082618 O (y b) E →
      w082618 O (y (b - j)) (S.push^[j] E) ∧ (S.v445937 (S.push^[j] E) ↔ S.v445937 E) := by
  induction j with
  | zero => intro b E h; simpa using h
  | succ j ih =>
    intro b E h
    have hb : S.v987712 (y b) = y (b - 1) := by
      have := hy.2 (b - 1)
      rwa [sub_add_cancel] at this
    have h1 : w082618 O (y (b - 1)) (S.push E) := by rw [← hb]; exact S.w583635 h
    obtain ⟨h2, h3⟩ := ih (b - 1) (S.push E) h1
    have hp := S.w205724 (hy.1 b) h
    rw [Function.iterate_succ_apply]
    refine ⟨?_, h3.trans (S.w027197 hp.1 hp.2)⟩
    rwa [show b - ((j + 1 : ℕ) : ℤ) = b - 1 - j by push_cast; ring]

theorem v307400.symm {y y' : ℤ → S.ι → Ω} (h : S.v307400 y y') : S.v307400 y' y := by
  obtain ⟨a, ha⟩ := h.meet
  obtain ⟨C, hC, hx⟩ := h.exact
  refine ⟨h.w798946, h.w403974, ⟨a, ha.symm⟩, ⟨C, hC, ?_⟩⟩
  intro b O D D' hD hc hc' hf hf'
  have hD' : S.v445937 D' := by
    obtain ⟨c1, d1⟩ := S.w556768 h.w798946 (b - a).toNat b D hc
    obtain ⟨c2, d2⟩ := S.w556768 h.w403974 (b - a).toNat b D' hc'
    have he : y (b - ((b - a).toNat : ℤ)) = y' (b - ((b - a).toNat : ℤ)) :=
      S.w100155 h.w403974 h.w798946 ha (by omega)
    rw [he] at c2
    rw [← d2, w838446 c2 c1, d1]
    exact hD
  exact (hx b O D' D hD' hc' hc hf' hf).symm
omit [IsAlgClosed k] hS in
theorem w058970 {ι : Type} {O : ValuationSubring Ω} (hO : Over k O) {y : ι → Ω}
    (hy : ∀ i, y i ∈ O) (P : MvPolynomial ι k) : aeval y P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hO a
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (hy i)

omit [IsAlgClosed k] hS in
theorem w878322 {ι : Type} {O : ValuationSubring Ω} (hO : Over k O) {y : ι → Ω}
    (hy : ∀ i, y i ∈ O) : ∃ D : Ideal (MvPolynomial ι k), w082618 O y D := by
  refine ⟨{ carrier := {P | O.valuation (aeval y P) < 1}
            add_mem' := fun {a b} ha hb => ?_
            zero_mem' := by simp
            smul_mem' := fun c P hP => ?_ }, hO, hy, fun P => Iff.rfl⟩
  · change O.valuation (aeval y a) < 1 at ha
    change O.valuation (aeval y b) < 1 at hb
    show O.valuation (aeval y (a + b)) < 1
    rw [map_add]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ha hb)
  · change O.valuation (aeval y P) < 1 at hP
    show O.valuation (aeval y (c • P)) < 1
    rw [smul_eq_mul, map_mul, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2
      (w058970 hO hy c))) hP

omit [IsAlgClosed k] hS in
theorem w331222 {ι : Type} {O : ValuationSubring Ω} {y : ι → Ω}
    {D : Ideal (MvPolynomial ι k)} (h : w082618 O y D) : D.IsPrime := by
  obtain ⟨hO, hy, hD⟩ := h
  have hle : ∀ P, O.valuation (aeval y P) ≤ 1 := fun P =>
    (O.valuation_le_one_iff _).2 (w058970 hO hy P)
  refine ⟨fun htop => ?_, fun {P Q} hPQ => ?_⟩
  · have h1 : (1 : MvPolynomial ι k) ∈ D := by rw [htop]; exact Submodule.mem_top
    have := (hD 1).1 h1
    simp at this
  · rw [hD, hD]
    rw [hD, map_mul, map_mul] at hPQ
    by_contra hc
    rw [not_or, not_lt, not_lt] at hc
    have h1 := le_antisymm (hle P) hc.1
    have h2 := le_antisymm (hle Q) hc.2
    rw [h1, h2, one_mul] at hPQ
    exact lt_irrefl _ hPQ

omit [IsAlgClosed k] hS in
theorem w303615 {ι : Type} {O : ValuationSubring Ω} {y : ι → Ω}
    {D D' : Ideal (MvPolynomial ι k)} (h : w082618 O y D) (h' : w082618 O y D') : D = D' := by
  ext P
  rw [h.2.2, h'.2.2]

omit [IsAlgClosed k] hS in
theorem w015017 {O : ValuationSubring Ω} {y : S.ι → Ω} {D : Ideal S.R} (h : w082618 O y D)
    (hy : S.w662836 y) : S.I ≤ D := by
  intro P hP
  have h0 : aeval y P = 0 := RingHom.mem_ker.1 (hy hP)
  rw [h.2.2, h0]
  simp

omit [IsAlgClosed k] hS in
theorem w513603 {O : ValuationSubring Ω} {y : S.ι → Ω} {D : Ideal S.R} (h : w082618 O y D)
    (l : ℕ) : w082618 O (S.v987712^[l] y) (S.push^[l] D) := by
  induction l with
  | zero => simpa using h
  | succ l ih =>
    obtain ⟨hO, hy, hD⟩ := ih
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine ⟨hO, fun i => w058970 hO hy (S.F i), fun P => ?_⟩
    rw [w593071.push, Ideal.mem_comap, hD, aeval_bind₁]
    rfl

omit [IsAlgClosed k] hS in
theorem w133382 {y : ℤ → S.ι → Ω} (hy : S.w323147 y) (c : ℤ) (j : ℕ) :
    S.v987712^[j] (y (c + j)) = y c := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, show c + ((j + 1 : ℕ) : ℤ) = c + j + 1 by push_cast; ring,
      hy.2]
    exact ih

omit [IsAlgClosed k] hS in
theorem w874175 {y y' : ℤ → S.ι → Ω} (hy : S.w323147 y) (hy' : S.w323147 y') {a : ℤ}
    (h : y a = y' a) {m : ℤ} (hm : m ≤ a) : y m = y' m := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, a = m + j := ⟨(a - m).toNat, by omega⟩
  rw [← w133382 S hy m j, ← w133382 S hy' m j, h]

omit [IsAlgClosed k] hS in
theorem w414853 (y : S.ι → Ω) (l : ℕ) : S.w397363 (S.v987712^[l] y) ≤ S.w397363 y := by
  induction l generalizing y with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply]
    refine le_trans (ih _) ?_
    rw [w593071.w397363, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    refine IntermediateField.algebra_adjoin_le_adjoin k _ ?_
    rw [← MvPolynomial.aeval_range]
    exact (AlgHom.mem_range _).2 ⟨S.F i, rfl⟩

omit [IsAlgClosed k] hS in
theorem w408903 {τ : Ω ≃ₐ[k] Ω} {y : S.ι → Ω} (h : ∀ i, τ (y i) = y i) {x : Ω}
    (hx : x ∈ S.w397363 y) : τ x = x := by
  unfold w593071.w397363 at hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h i
  | algebraMap c => exact τ.commutes c
  | add a b _ _ ha hb => rw [map_add, ha, hb]
  | inv a _ ha => rw [map_inv₀, ha]
  | mul a b _ _ ha hb => rw [map_mul, ha, hb]

omit [IsAlgClosed k] hS in
theorem w038337 (O : ValuationSubring Ω) (τ : Ω ≃ₐ[k] Ω) (x z : Ω) :
    (O.comap (τ : Ω →+* Ω)).valuation x ≤ (O.comap (τ : Ω →+* Ω)).valuation z ↔
      O.valuation (τ x) ≤ O.valuation (τ z) := by
  rw [ValuationSubring.valuation_le_iff, ValuationSubring.valuation_le_iff]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨⟨τ a, ValuationSubring.mem_comap.1 a.2⟩, by rw [← ha, map_mul]⟩
  · rintro ⟨a, ha⟩
    refine ⟨⟨τ.symm a, ValuationSubring.mem_comap.2 (by simp)⟩, τ.injective ?_⟩
    rw [map_mul, AlgEquiv.apply_symm_apply, ha]

omit [IsAlgClosed k] hS in
theorem w933507 (O : ValuationSubring Ω) (τ : Ω ≃ₐ[k] Ω) (x z : Ω) :
    (O.comap (τ : Ω →+* Ω)).valuation x = (O.comap (τ : Ω →+* Ω)).valuation z ↔
      O.valuation (τ x) = O.valuation (τ z) := by
  rw [le_antisymm_iff, le_antisymm_iff, w038337, w038337]

omit [IsAlgClosed k] hS in
theorem w106192 (O : ValuationSubring Ω) (τ : Ω ≃ₐ[k] Ω) (x : Ω) :
    (O.comap (τ : Ω →+* Ω)).valuation x < 1 ↔ O.valuation (τ x) < 1 := by
  have := w038337 O τ 1 x
  simp only [map_one] at this
  rw [← not_le, ← not_le, this]

omit [IsAlgClosed k] hS in
theorem w215306 {ι : Type} {O : ValuationSubring Ω} {τ : Ω ≃ₐ[k] Ω} {z : ι → Ω}
    {E : Ideal (MvPolynomial ι k)} (h : w082618 O (τ ∘ z) E) :
    w082618 (O.comap (τ : Ω →+* Ω)) z E := by
  obtain ⟨hO, hz, hE⟩ := h
  have key : ∀ P : MvPolynomial ι k, aeval (τ ∘ z) P = τ (aeval z P) := fun P => by
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp]
  refine ⟨fun c => ValuationSubring.mem_comap.2 ?_, fun i => ValuationSubring.mem_comap.2 ?_,
    fun P => ?_⟩
  · simpa using hO c
  · simpa using hz i
  · rw [hE, key, w106192]

omit hS in
theorem w120387 {y : ℤ → S.ι → Ω} (hy : S.w323147 y) {O : ValuationSubring Ω} (hO : Over k O)
    {c : ℤ} (hc : ∀ i, y c i ∈ O) (j : ℕ) : ∀ i, y (c + j) i ∈ O := by
  induction j with
  | zero => simpa using hc
  | succ j ih =>
    intro i
    have hon : S.w662836 (y (c + (j + 1 : ℕ))) := (hy.1 _).ge
    have happ : S.v987712 (y (c + (j + 1 : ℕ))) = y (c + j) := by
      rw [show c + ((j + 1 : ℕ) : ℤ) = c + j + 1 by push_cast; ring]
      exact hy.2 _
    have hint := S.w757424 hon i
    have hle : ∀ b ∈ Algebra.adjoin k (Set.range (S.v987712 (y (c + (j + 1 : ℕ))))), b ∈ O := by
      intro b hb
      rw [← MvPolynomial.aeval_range] at hb
      obtain ⟨P, rfl⟩ := (AlgHom.mem_range _).1 hb
      exact w058970 hO (by rw [happ]; exact ih) P
    let φ : Algebra.adjoin k (Set.range (S.v987712 (y (c + (j + 1 : ℕ))))) →+* O :=
      { toFun := fun b => ⟨b, hle b b.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
        map_zero' := rfl, map_add' := fun _ _ => rfl }
    have h2 := IsIntegral.map_of_comp_eq φ (RingHom.id Ω) (RingHom.ext fun _ => rfl) hint
    obtain ⟨x, hx⟩ := IsIntegrallyClosed.isIntegral_iff.1 h2
    have hx' : (x : Ω) = y (c + ((j + 1 : ℕ) : ℤ)) i := hx
    rw [← hx']
    exact x.2

omit hS in
theorem w738405 {y : ℤ → S.ι → Ω} (hy : S.w323147 y) {O : ValuationSubring Ω} (c : ℤ) (j : ℕ)
    {E : Ideal S.R} (hE : w082618 O (y (c + j)) E) (hD : S.v445937 (S.push^[j] E)) : S.v445937 E := by
  induction j generalizing E with
  | zero => simpa using hD
  | succ j ih =>
    have h1 : w082618 O (y (c + j)) (S.push E) := by
      have := w513603 S hE 1
      simp only [Function.iterate_one] at this
      rwa [show c + ((j + 1 : ℕ) : ℤ) = c + j + 1 by push_cast; ring, hy.2] at this
    rw [Function.iterate_succ_apply] at hD
    exact (S.w027197 (w331222 hE) (w015017 S hE (hy.1 _).ge)).1 (ih h1 hD)

omit [IsAlgClosed k] hS in
theorem w751378 {C : Set (Ideal S.R)} {E : Ideal S.R} (l : ℕ) (h : S.v810589 C (S.push^[l] E)) :
    S.v810589 C E := by
  intro j c hc he
  apply h (l + j) c hc
  rw [Function.iterate_add_apply, he]

theorem w654607 {D : Ideal S.R} (hD : S.v445937 D) (he : ¬ S.w767836 D) (j : ℕ) :
    S.v445937 (S.push^[j] D) ∧ ¬ S.w767836 (S.push^[j] D) := by
  induction j with
  | zero => simpa using ⟨hD, he⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨(S.w027197 ih.1.1 ih.1.2.1).2 ih.1, ?_⟩
    rw [S.w784861 hS ih.1]
    exact ih.2

omit [IsAlgClosed k] hS in
theorem w823255 {O : ValuationSubring Ω} {A B C : Set Ω} (h1 : w972657 O A B)
    (h2 : w972657 O B C) : w972657 O A C := by
  intro x hx
  obtain ⟨b, hb, e⟩ := h1 x hx
  obtain ⟨c, hc, e'⟩ := h2 b hb
  exact ⟨c, hc, e.trans e'⟩

omit [IsAlgClosed k] hS in
theorem w621912 {O : ValuationSubring Ω} {τ : Ω ≃ₐ[k] Ω} {A A' B B' : Set Ω} (hA : A ⊆ A')
    (h1 : w972657 (O.comap (τ : Ω →+* Ω)) A' B') (h2 : w972657 (O.comap (τ : Ω →+* Ω)) B' B)
    (hfA : ∀ x ∈ A, τ x = x) (hfB : ∀ x ∈ B, τ x = x) : w972657 O A B := by
  intro x hx
  obtain ⟨c, hc, e⟩ := h1 x (hA hx)
  obtain ⟨c', hc', e'⟩ := h2 c hc
  refine ⟨c', hc', ?_⟩
  have := (w933507 O τ x c').1 (e.trans e')
  rwa [hfA x hx, hfB c' hc'] at this

theorem v307400.trans [IsAlgClosed Ω] {y y' y'' : ℤ → S.ι → Ω} (h : S.v307400 y y') (h' : S.v307400 y' y'') :
    S.v307400 y y'' := by
  classical
  obtain ⟨hy, hy', ⟨a, ha⟩, C, hC, hE⟩ := h
  obtain ⟨-, w417329, ⟨a', ha'⟩, C', hC', w745764⟩ := h'
  have hKf : (S.push '' {c | S.v445937 c ∧ S.w103285 c}).Finite := (S.w536584 hS).image _
  refine ⟨hy, w417329, ⟨min a a', ?_⟩, C ∪ C' ∪ S.push '' {c | S.v445937 c ∧ S.w103285 c},
    (hC.union hC').union hKf, ?_⟩
  · rw [w874175 S hy hy' ha (min_le_left _ _), w874175 S hy' w417329 ha' (min_le_right _ _)]
  intro b O D D'' hD hc w120835 hf hf''
  have hfr : ∀ {E : Ideal S.R}, S.v810589 (C ∪ C' ∪ S.push '' {c | S.v445937 c ∧ S.w103285 c}) E →
      S.v810589 (C ∪ C') E ∧ S.v810589 (S.push '' {c | S.v445937 c ∧ S.w103285 c}) E :=
    fun hE => ⟨fun j c hc => hE j c (Or.inl hc), fun j c hc => hE j c (Or.inr hc)⟩
  obtain ⟨m, w960052, w234025, hmb⟩ : ∃ m, m ≤ a ∧ m ≤ a' ∧ m ≤ b :=
    ⟨min (min a a') b, by omega, by omega, by omega⟩
  have hm : y m = y' m := w874175 S hy hy' ha w960052
  obtain ⟨w271445, rfl⟩ : ∃ j : ℕ, b = m + j := ⟨(b - m).toNat, by omega⟩
  have w672386 : w082618 O (y m) (S.push^[w271445] D) := by
    have := w513603 S hc w271445
    rwa [w133382 S hy] at this
  obtain ⟨w866059, hXm⟩ := w654607 S hS hD (S.w805042 hS hD (hfr hf).2) w271445
  have w882862 : w082618 O (y' m) (S.push^[w271445] D) := by rw [← hm]; exact w672386
  let L : Finset Ω := Finset.univ.image (y (m + w271445)) ∪ Finset.univ.image (y'' (m + w271445))
  obtain ⟨b₀, hb₀⟩ := S.w445927 hS hy' m O w866059 w882862 hXm L (C ∪ C') (hC.union hC')
  obtain ⟨l, hl⟩ : ∃ l : ℕ, max b₀ (m + w271445) = m + w271445 + l :=
    ⟨(max b₀ (m + w271445) - (m + w271445)).toNat, by omega⟩
  obtain ⟨τ, E', hL, w770460, w747792, w825749⟩ := hb₀ (m + w271445 + l) (by omega)
  have hfix : ∀ i, τ (y (m + w271445) i) = y (m + w271445) i := fun i => hL _ (by simp [L])
  have w891131 : ∀ i, τ (y'' (m + w271445) i) = y'' (m + w271445) i := fun i => hL _ (by simp [L])
  have w594065 : Over k (O.comap (τ : Ω →+* Ω)) := fun c =>
    ValuationSubring.mem_comap.2 (by simpa using hc.1 c)
  have w660186 : ∀ i, y (m + w271445) i ∈ O.comap (τ : Ω →+* Ω) := fun i =>
    ValuationSubring.mem_comap.2 (by simpa [hfix i] using hc.2.1 i)
  have w726506 : ∀ i, y'' (m + w271445) i ∈ O.comap (τ : Ω →+* Ω) := fun i =>
    ValuationSubring.mem_comap.2 (by simpa [w891131 i] using w120835.2.1 i)
  obtain ⟨E, w613851⟩ := w878322 w594065 (w120387 S hy w594065 w660186 l)
  obtain ⟨E'', w341655⟩ := w878322 w594065 (w120387 S w417329 w594065 w726506 l)
  have w285049 : w082618 (O.comap (τ : Ω →+* Ω)) (y' (m + w271445 + l)) E' := w215306 w747792
  have w036437 : w082618 (O.comap (τ : Ω →+* Ω)) (y (m + w271445)) D :=
    w215306 (by rwa [show (τ ∘ y (m + w271445)) = y (m + w271445) from funext hfix])
  have w176356 : w082618 (O.comap (τ : Ω →+* Ω)) (y'' (m + w271445)) D'' :=
    w215306 (by rwa [show (τ ∘ y'' (m + w271445)) = y'' (m + w271445) from funext w891131])
  have w322431 : w082618 (O.comap (τ : Ω →+* Ω)) (y' m) (S.push^[w271445] D) :=
    w215306 (by rwa [show (τ ∘ y' m) = y' m from funext w770460])
  have w772245 : S.push^[l] E = D := by
    have := w513603 S w613851 l
    rw [w133382 S hy] at this
    exact w303615 this w036437
  have w877706 : S.push^[l] E'' = D'' := by
    have := w513603 S w341655 l
    rw [w133382 S w417329] at this
    exact w303615 this w176356
  have w378092 : m + w271445 + l = m + ((w271445 + l : ℕ) : ℤ) := by push_cast; ring
  have w416439 : w082618 (O.comap (τ : Ω →+* Ω)) (y' (m + ((w271445 + l : ℕ) : ℤ))) E' := by
    rw [← w378092]; exact w285049
  have w028070 : S.push^[w271445 + l] E' = S.push^[w271445] D := by
    have := w513603 S w416439 (w271445 + l)
    rw [w133382 S hy'] at this
    exact w303615 this w322431
  have hDE : S.v445937 E := w738405 S hy (m + w271445) l w613851 (by rw [w772245]; exact hD)
  have w331868 : S.v445937 E' := w738405 S hy' m (w271445 + l) w416439 (by rw [w028070]; exact w866059)
  have hfE := hfr (w751378 S l (by rw [w772245]; exact hf))
  have w584711 := hfr (w751378 S l (by rw [w877706]; exact hf''))
  obtain ⟨e1, e2⟩ := hE (m + w271445 + l) _ E E' hDE w613851 w285049
    (fun j c hc => hfE.1 j c (Or.inl hc)) (fun j c hc => w825749 j c (Or.inl hc))
  obtain ⟨w694113, w033666⟩ := w745764 (m + w271445 + l) _ E' E'' w331868 w285049 w341655
    (fun j c hc => w825749 j c (Or.inr hc)) (fun j c hc => w584711.1 j c (Or.inr hc))
  have hd := S.w379811 hS (l := l) (hy.1 (m + w271445 + l)) hD
    (by rw [w133382 S hy]; exact w036437) (hfr hf).2
  have hm' : y' m = y'' m := w874175 S hy' w417329 ha' w234025
  have w895213 : S.push^[w271445] D'' = S.push^[w271445] D := by
    have := w513603 S w120835 w271445
    rw [w133382 S w417329, ← hm', ← hm] at this
    exact w303615 this w672386
  have w431364 : S.v445937 D'' := w738405 S w417329 m w271445 w120835 (by rw [w895213]; exact w866059)
  have w836134 := S.w379811 hS (l := l) (w417329.1 (m + w271445 + l)) w431364
    (by rw [w133382 S w417329]; exact w176356) (hfr hf'').2
  rw [w133382 S hy] at hd
  rw [w133382 S w417329] at w836134
  refine ⟨w621912 (fun x hx => ?_) (w823255 w694113 e1) hd
      (fun x hx => w408903 S w891131 hx) (fun x hx => w408903 S hfix hx),
    w621912 (fun x hx => ?_) (w823255 e2 w033666) w836134
      (fun x hx => w408903 S hfix hx) (fun x hx => w408903 S w891131 hx)⟩
  · have h1 := w414853 S (y'' (m + w271445 + l)) l
    rw [w133382 S w417329] at h1
    exact h1 hx
  · have h1 := w414853 S (y (m + w271445 + l)) l
    rw [w133382 S hy] at h1
    exact h1 hx
omit [IsAlgClosed k] hS in
theorem w043347 {L L' J : Type} [Field L] [Algebra k L] [Field L'] [Algebra k L']
    {u : J → L'} {w : J → L} (hq : w001567 k u = w001567 k w) (P : MvPolynomial J k) :
    aeval u P = 0 ↔ aeval w P = 0 := by
  have h1 : P ∈ w001567 k u ↔ P ∈ w001567 k w := by rw [hq]
  simpa [w001567, RingHom.mem_ker] using h1

omit [IsAlgClosed k] hS in
theorem w559980 {L : Type} [Field L] (V : ValuationSubring L) (a b : L) :
    V.valuation a = V.valuation b ↔ (a = 0 ↔ b = 0) ∧ a / b ∈ V ∧ b / a ∈ V := by
  rcases eq_or_ne a 0 with rfl | ha <;> rcases eq_or_ne b 0 with rfl | hb
  · simp
  · constructor
    · intro h; exact absurd h.symm ((Valuation.ne_zero_iff _).2 hb)
    · rintro ⟨h, -⟩; exact absurd (h.1 rfl) hb
  · constructor
    · intro h; exact absurd h ((Valuation.ne_zero_iff _).2 ha)
    · rintro ⟨h, -⟩; exact absurd (h.2 rfl) ha
  · have pa : 0 < V.valuation a := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ha)
    have pb : 0 < V.valuation b := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hb)
    rw [← V.valuation_le_one_iff, ← V.valuation_le_one_iff, map_div₀, map_div₀,
      div_le_one₀ pb, div_le_one₀ pa, le_antisymm_iff]
    simp [ha, hb]

omit [IsAlgClosed k] hS in
theorem w859966 {L : Type} [Field L] (V : ValuationSubring L) (a : L) :
    V.valuation a < 1 ↔ a = 0 ∨ a⁻¹ ∉ V := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · have pa : 0 < V.valuation a := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ha)
    rw [← V.valuation_le_one_iff, map_inv₀, inv_le_one₀ pa]
    simp [ha]

omit [IsAlgClosed k] hS in
theorem w308966 {L L' J : Type} [Field L] [Algebra k L] [Field L'] [Algebra k L']
    (u : J → L') (w : J → L) (hq : w001567 k u = w001567 k w) (O : ValuationSubring L') :
    ∃ O₁ : ValuationSubring L, ∀ P Q : MvPolynomial J k,
      (aeval u P / aeval u Q ∈ O ↔ aeval w P / aeval w Q ∈ O₁) := by
  classical
  have : (w001567 k u).IsPrime := RingHom.ker_isPrime _
  let w884060 : (MvPolynomial J k ⧸ w001567 k u) →+* L' :=
    Ideal.Quotient.lift (w001567 k u) (aeval u : MvPolynomial J k →ₐ[k] L').toRingHom
      (fun a ha => (RingHom.mem_ker).1 ha)
  let w942977 : (MvPolynomial J k ⧸ w001567 k u) →+* L :=
    Ideal.Quotient.lift (w001567 k u) (aeval w : MvPolynomial J k →ₐ[k] L).toRingHom
      (fun a ha => (RingHom.mem_ker).1 (show a ∈ w001567 k w from hq ▸ ha))
  have hgu : Function.Injective w884060 := by
    refine (injective_iff_map_eq_zero w884060).2 fun a ha => ?_
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact Ideal.Quotient.eq_zero_iff_mem.2 ((RingHom.mem_ker).2 ha)
  have w731111 : Function.Injective w942977 := by
    refine (injective_iff_map_eq_zero w942977).2 fun a ha => ?_
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hq ▸ (RingHom.mem_ker).2 ha)
  let K := FractionRing (MvPolynomial J k ⧸ w001567 k u)
  let w338389 : K →+* L' := IsFractionRing.lift hgu
  let w665339 : K →+* L := IsFractionRing.lift w731111
  have hu : ∀ P : MvPolynomial J k,
      w338389 (algebraMap _ K (Ideal.Quotient.mk (w001567 k u) P)) = aeval u P := fun P => by
    show IsFractionRing.lift hgu _ = _
    rw [IsFractionRing.lift_algebraMap]; rfl
  have hw : ∀ P : MvPolynomial J k,
      w665339 (algebraMap _ K (Ideal.Quotient.mk (w001567 k u) P)) = aeval w P := fun P => by
    show IsFractionRing.lift w731111 _ = _
    rw [IsFractionRing.lift_algebraMap]; rfl
  let R := O.comap w338389
  obtain ⟨O₁, w465270, hloc⟩ := IsLocalRing.exists_factor_valuationRing (w665339.comp (algebraMap R K))
  have key : ∀ x : K, x ∈ R ↔ w665339 x ∈ O₁ := by
    intro x
    refine ⟨fun hx => w465270 ⟨x, hx⟩, fun hx => ?_⟩
    by_contra hxR
    have hx0 : x ≠ 0 := fun h => hxR (h ▸ R.zero_mem)
    have hi : x⁻¹ ∈ R := (R.mem_or_inv_mem x).resolve_left hxR
    have hunit : IsUnit (⟨x⁻¹, hi⟩ : R) := by
      refine hloc.map_nonunit _ (isUnit_iff_exists_inv.2 ⟨⟨w665339 x, hx⟩, Subtype.ext ?_⟩)
      show w665339 x⁻¹ * w665339 x = 1
      rw [map_inv₀, inv_mul_cancel₀ ((map_ne_zero w665339).2 hx0)]
    obtain ⟨s, hs⟩ := isUnit_iff_exists_inv.1 hunit
    have hs' : x⁻¹ * (s : K) = 1 := congrArg Subtype.val hs
    have hsx : (s : K) = x := by
      calc (s : K) = x * (x⁻¹ * s) := by rw [← mul_assoc, mul_inv_cancel₀ hx0, one_mul]
        _ = x := by rw [hs', mul_one]
    exact hxR (hsx ▸ s.2)
  refine ⟨O₁, fun P Q => ?_⟩
  rw [← hu P, ← hu Q, ← hw P, ← hw Q, ← map_div₀ w338389, ← map_div₀ w665339, ← key]
  exact ValuationSubring.mem_comap.symm

omit [IsAlgClosed k] hS in
theorem w290601 {L L' J : Type} [Field L] [Algebra k L] [Field L'] [Algebra k L']
    {u : J → L'} {w : J → L} (hq : w001567 k u = w001567 k w) {O : ValuationSubring L'}
    {O₁ : ValuationSubring L}
    (T : ∀ P Q : MvPolynomial J k, (aeval u P / aeval u Q ∈ O ↔ aeval w P / aeval w Q ∈ O₁))
    (P Q P' Q' : MvPolynomial J k) :
    O.valuation (aeval u P / aeval u Q) = O.valuation (aeval u P' / aeval u Q') ↔
      O₁.valuation (aeval w P / aeval w Q) = O₁.valuation (aeval w P' / aeval w Q') := by
  have w512847 := w043347 hq
  have e1 := T (P * Q') (Q * P')
  have e2 := T (P' * Q) (Q' * P)
  simp only [map_mul] at e1 e2
  rw [w559980, w559980]
  simp only [div_div_div_eq]
  rw [e1, e2, div_eq_zero_iff, div_eq_zero_iff, div_eq_zero_iff, div_eq_zero_iff, w512847, w512847, w512847, w512847]

omit [IsAlgClosed k] hS in
theorem w770753 {L L' J σ : Type} [Field L] [Algebra k L] [Field L'] [Algebra k L']
    {u : J → L'} {w : J → L} (hq : w001567 k u = w001567 k w) {O : ValuationSubring L'}
    {O₁ : ValuationSubring L}
    (T : ∀ P Q : MvPolynomial J k, (aeval u P / aeval u Q ∈ O ↔ aeval w P / aeval w Q ∈ O₁))
    (f : σ → J) (D : Ideal (MvPolynomial σ k)) (hc : w082618 O (u ∘ f) D) : w082618 O₁ (w ∘ f) D := by
  have w512847 := w043347 hq
  have hle : ∀ P : MvPolynomial J k, aeval u P ∈ O ↔ aeval w P ∈ O₁ := fun P => by simpa using T P 1
  have hlt : ∀ P : MvPolynomial J k,
      O.valuation (aeval u P) < 1 ↔ O₁.valuation (aeval w P) < 1 := fun P => by
    have h1 : (aeval u P)⁻¹ ∈ O ↔ (aeval w P)⁻¹ ∈ O₁ := by simpa using T 1 P
    rw [w859966, w859966, w512847 P, h1]
  unfold w082618 Over at hc ⊢
  refine ⟨fun a => ?_, fun i => ?_, fun P => ?_⟩
  · simpa using (hle (C a)).1 (by simpa using hc.1 a)
  · simpa using (hle (X (f i))).1 (by simpa using hc.2.1 i)
  · rw [hc.2.2 P, ← aeval_rename, ← aeval_rename]
    exact hlt _

omit [IsAlgClosed k] hS in
theorem w479459 {L L' J σ τ : Type} [Field L] [Algebra k L] [Field L'] [Algebra k L']
    {u : J → L'} {w : J → L} (hq : w001567 k u = w001567 k w) {O : ValuationSubring L'}
    {O₁ : ValuationSubring L}
    (T : ∀ P Q : MvPolynomial J k, (aeval u P / aeval u Q ∈ O ↔ aeval w P / aeval w Q ∈ O₁))
    (f : σ → J) (g : τ → J)
    (h : w972657 O₁ (adjoin k (Set.range (w ∘ f)) : IntermediateField k L)
      (adjoin k (Set.range (w ∘ g)) : IntermediateField k L)) :
    w972657 O (adjoin k (Set.range (u ∘ f)) : IntermediateField k L')
      (adjoin k (Set.range (u ∘ g)) : IntermediateField k L') := by
  intro a ha
  obtain ⟨P, Q, rfl⟩ := (IntermediateField.mem_adjoin_range_iff k _ a).1 ha
  obtain ⟨b, hb, w573381⟩ := h (aeval w (rename f P) / aeval w (rename f Q))
    ((IntermediateField.mem_adjoin_range_iff k _ _).2 ⟨P, Q, by simp [aeval_rename]⟩)
  obtain ⟨P', Q', rfl⟩ := (IntermediateField.mem_adjoin_range_iff k _ b).1 hb
  refine ⟨aeval (u ∘ g) P' / aeval (u ∘ g) Q',
    (IntermediateField.mem_adjoin_range_iff k _ _).2 ⟨P', Q', rfl⟩, ?_⟩
  have := (w290601 hq T (rename f P) (rename f Q) (rename g P') (rename g Q')).2
    (by simpa [aeval_rename] using w573381)
  simpa [aeval_rename] using this

theorem v307400.w790660 {Ω' : Type} [Field Ω'] [Algebra k Ω'] {y y' : ℤ → S.ι → Ω} {z z' : ℤ → S.ι → Ω'} (h : S.v307400 y y')
    (hz : S.w323147 z) (hz' : S.w323147 z') (c : ℤ)
    (hi : ∀ b, w001567 k (Sum.elim (z b) (z' b)) = w001567 k (Sum.elim (y (b + c)) (y' (b + c)))) : S.v307400 z z' := by
  obtain ⟨C, hC, hE⟩ := h.exact
  refine ⟨hz, hz', ?_, C, hC, ?_⟩
  · obtain ⟨a, ha⟩ := h.meet
    refine ⟨a - c, funext fun i => ?_⟩
    have hmem : (X (Sum.inl i) - X (Sum.inr i) : MvPolynomial (S.ι ⊕ S.ι) k) ∈
        w001567 k (Sum.elim (z (a - c)) (z' (a - c))) := by
      rw [hi, sub_add_cancel]
      simp [w001567, RingHom.mem_ker, ha]
    simpa [w001567, RingHom.mem_ker, sub_eq_zero] using hmem
  · intro b O D D' hD hc hc' hf hf'
    obtain ⟨O₁, T⟩ := w308966 (Sum.elim (z b) (z' b))
      (Sum.elim (y (b + c)) (y' (b + c))) (hi b) O
    have h₁ := w770753 (hi b) T Sum.inl D hc
    have h₂ := w770753 (hi b) T Sum.inr D' hc'
    obtain ⟨e₁, e₂⟩ := hE (b + c) O₁ D D' hD h₁ h₂ hf hf'
    exact ⟨w479459 (hi b) T Sum.inr Sum.inl e₁, w479459 (hi b) T Sum.inl Sum.inr e₂⟩

end
end w955610.w593071

namespace w955610.w911996
variable {k : Type} [Field k] [IsAlgClosed k] (S : w911996 k) {D : Ideal S.R}
theorem w328123 {σ : Type} {d : ℕ} (F : σ → MvPolynomial σ k)
    (hF : ∀ i, (F i).IsHomogeneous d) {P : MvPolynomial σ k} {m : ℕ} (hP : P.IsHomogeneous m) :
    (MvPolynomial.bind₁ F P).IsHomogeneous (d * m) :=
  hP.eval₂ (algebraMap k (MvPolynomial σ k)) F
    (fun r => by rw [MvPolynomial.algebraMap_eq]; exact MvPolynomial.isHomogeneous_C _ r) hF

theorem w964958 {σ : Type} {d : ℕ} (hd : 0 < d) (F : σ → MvPolynomial σ k)
    (hF : ∀ i, (F i).IsHomogeneous d) (P : MvPolynomial σ k) (m : ℕ) :
    MvPolynomial.homogeneousComponent (d * m) (MvPolynomial.bind₁ F P) =
      MvPolynomial.bind₁ F (MvPolynomial.homogeneousComponent m P) := by
  classical
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent P]
  simp only [map_sum]
  have h : ∀ i ∈ Finset.range (P.totalDegree + 1),
      MvPolynomial.homogeneousComponent (d * m)
          (MvPolynomial.bind₁ F (MvPolynomial.homogeneousComponent i P)) =
        if m = i then MvPolynomial.bind₁ F (MvPolynomial.homogeneousComponent i P) else 0 := by
    intro i _
    rw [MvPolynomial.homogeneousComponent_of_mem ((MvPolynomial.mem_homogeneousSubmodule _ _).2
      (w328123 F hF (MvPolynomial.homogeneousComponent_isHomogeneous i P)))]
    by_cases hmi : m = i
    · simp [hmi]
    · have w713276 : d * m ≠ d * i := fun h => hmi (Nat.eq_of_mul_eq_mul_left hd h)
      simp [hmi, w713276]
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq]
  split_ifs with hm
  · rfl
  · rw [MvPolynomial.homogeneousComponent_eq_zero, map_zero]
    rw [Finset.mem_range, not_lt] at hm
    omega

theorem w669320 {σ : Type} (A : Ideal (MvPolynomial σ k)) (hA : A.IsPrime) :
    ∃ E : Ideal (MvPolynomial σ k), E.IsPrime ∧ E ≤ A ∧ Hom E ∧
      ∀ (P : MvPolynomial σ k) (m : ℕ), P.IsHomogeneous m → P ∈ A → P ∈ E := by
  classical
  let _ := MvPolynomial.gradedAlgebra (σ := σ) (R := k)
  refine ⟨(A.homogeneousCore (MvPolynomial.homogeneousSubmodule σ k)).toIdeal,
    hA.homogeneousCore, A.toIdeal_homogeneousCore_le _, ?_, ?_⟩
  · intro P hP m
    have h1 := (A.homogeneousCore (MvPolynomial.homogeneousSubmodule σ k)).isHomogeneous m hP
    have h2 : (DirectSum.decompose (MvPolynomial.homogeneousSubmodule σ k) P m :
        MvPolynomial σ k) = MvPolynomial.homogeneousComponent m P :=
      MvPolynomial.decomposition.decompose'_apply P m
    rwa [h2] at h1
  · intro P m hP w239323
    exact Ideal.mem_homogeneousCore_of_homogeneous_of_mem
      ⟨m, (MvPolynomial.mem_homogeneousSubmodule _ _).2 hP⟩ w239323

theorem w086488 (P : S.R) : ∃ (N : ℕ) (a : ℕ → S.R),
    P ^ N + ∑ j ∈ Finset.range N, MvPolynomial.bind₁ S.F (a j) * P ^ j ∈ S.I := by
  obtain ⟨Ω, _, _, y, hy, -⟩ := S.tow593071.w211147
  have w408410 : S.w662836 y := hy.ge
  have hint := S.tow593071.w757424 w408410
  have hx : IsIntegral (Algebra.adjoin k (Set.range (S.v987712 y))) (MvPolynomial.aeval y P) := by
    have hle : Algebra.adjoin k (Set.range y) ≤
        (integralClosure (Algebra.adjoin k (Set.range (S.v987712 y))) Ω).restrictScalars k :=
      Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact hint i)
    have hmem : MvPolynomial.aeval y P ∈ Algebra.adjoin k (Set.range y) := by
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨P, rfl⟩
    exact hle hmem
  obtain ⟨p, w527694, hp⟩ := hx
  have hc : ∀ j, ∃ a : S.R,
      MvPolynomial.aeval y (MvPolynomial.bind₁ S.F a) = ((p.coeff j : _) : Ω) := by
    intro j
    have hj : ((p.coeff j : _) : Ω) ∈ (MvPolynomial.aeval (R := k) (S.v987712 y)).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact (p.coeff j).2
    obtain ⟨a, ha⟩ := hj
    exact ⟨a, by rw [MvPolynomial.aeval_bind₁]; exact ha⟩
  choose a ha using hc
  refine ⟨p.natDegree, a, ?_⟩
  rw [← hy]
  show _ ∈ RingHom.ker _
  rw [RingHom.mem_ker]
  simp only [map_add, map_sum, map_mul, map_pow, ha]
  rw [w527694.as_sum] at hp
  simpa [Polynomial.eval₂_finsetSum] using hp

theorem w266706 {E : Ideal S.R} (hE : E.IsPrime) (hI : S.I ≤ E) (w193190 : E ≤ D)
    (hc : ∀ P, MvPolynomial.bind₁ S.F P ∈ D → MvPolynomial.bind₁ S.F P ∈ E) : D ≤ E := by
  intro x hx
  by_contra hxE
  obtain ⟨N, a, hN⟩ := w086488 S x
  have key : ∀ (N : ℕ) (a : ℕ → S.R),
      x ^ N + ∑ j ∈ Finset.range N, MvPolynomial.bind₁ S.F (a j) * x ^ j ∈ E → False := by
    intro N
    induction N with
    | zero =>
      intro a h
      simp only [pow_zero, Finset.range_zero, Finset.sum_empty, add_zero] at h
      exact hE.ne_top ((Ideal.eq_top_iff_one _).2 h)
    | succ N ih =>
      intro a h
      have hsplit : x ^ (N + 1) + ∑ j ∈ Finset.range (N + 1),
          MvPolynomial.bind₁ S.F (a j) * x ^ j =
          x * (x ^ N + ∑ j ∈ Finset.range N, MvPolynomial.bind₁ S.F (a (j + 1)) * x ^ j) +
            MvPolynomial.bind₁ S.F (a 0) := by
        rw [Finset.sum_range_succ', mul_add, Finset.mul_sum]
        have e : ∀ j ∈ Finset.range N, MvPolynomial.bind₁ S.F (a (j + 1)) * x ^ (j + 1) =
            x * (MvPolynomial.bind₁ S.F (a (j + 1)) * x ^ j) := fun j _ => by ring
        rw [Finset.sum_congr rfl e]
        ring
      rw [hsplit] at h
      have w997120 : MvPolynomial.bind₁ S.F (a 0) ∈ D := by
        have h1 := D.sub_mem (w193190 h) (D.mul_mem_right
          (x ^ N + ∑ j ∈ Finset.range N, MvPolynomial.bind₁ S.F (a (j + 1)) * x ^ j) hx)
        simpa using h1
      have h1 := E.sub_mem h (hc _ w997120)
      simp only [add_sub_cancel_right] at h1
      rcases hE.mem_or_mem h1 with h2 | h2
      · exact hxE h2
      · exact ih (fun j => a (j + 1)) h2
  exact key N a (hI hN)

theorem w960729 (h : D.IsPrime) (h' : S.I ≤ D) : Hom (S.push D) ↔ Hom D := by
  have hd : 0 < S.d := by have := S.two_le; omega
  constructor
  · intro hQ
    obtain ⟨E, hE, w193190, w081075, w558622⟩ := w669320 D h
    have hsum : ∀ P : S.R, (∀ m, MvPolynomial.homogeneousComponent m P ∈ E) → P ∈ E :=
      fun P hP => by
        rw [← MvPolynomial.sum_homogeneousComponent P]
        exact E.sum_mem fun m _ => hP m
    have hIE : S.I ≤ E := fun P hP => hsum P fun m =>
      w558622 _ m (MvPolynomial.homogeneousComponent_isHomogeneous m P) (h' (S.hom P hP m))
    have hc : ∀ P, MvPolynomial.bind₁ S.F P ∈ D → MvPolynomial.bind₁ S.F P ∈ E := by
      intro P hP
      have hPQ : P ∈ S.push D := hP
      rw [← MvPolynomial.sum_homogeneousComponent P, map_sum]
      exact E.sum_mem fun m _ => w558622 _ (S.d * m)
        (w328123 S.F S.w169362 (MvPolynomial.homogeneousComponent_isHomogeneous m P))
        (hQ P hPQ m)
    have hDE := w266706 S hE hIE w193190 hc
    intro P hP m
    exact w193190 (w081075 P (hDE hP) m)
  · intro hD P hP m
    show MvPolynomial.bind₁ S.F (MvPolynomial.homogeneousComponent m P) ∈ D
    rw [← w964958 hd S.F S.w169362]
    exact hD _ hP _
theorem w542360 {κ A : Type} [Field κ] [CommRing A] [IsDomain A] [Algebra κ A]
    [Algebra.FiniteType κ A] (P : Ideal A) [P.IsPrime] (hP : P ≠ ⊥) :
    Algebra.trdeg κ (A ⧸ P) < Algebra.trdeg κ A := by
  classical
  have hft : Algebra.FiniteType κ (A ⧸ P) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ κ P) (Ideal.Quotient.mkₐ_surjective κ P)
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis κ (A ⧸ P)
  have hfin : Algebra.trdeg κ (A ⧸ P) < Cardinal.aleph0 := trdeg_lt_aleph0_of_finiteType
  have hcard : Cardinal.mk s = Algebra.trdeg κ (A ⧸ P) := by
    simpa using hs.lift_cardinalMk_eq_trdeg
  have hsfin : s.Finite := Cardinal.lt_aleph0_iff_set_finite.mp (hcard ▸ hfin)
  have : Finite s := hsfin.to_subtype
  have hx : ∀ a : s, ∃ b : A, Ideal.Quotient.mk P b = a := fun a => Ideal.Quotient.mk_surjective _
  choose x hx using hx
  have hcomp : (Ideal.Quotient.mkₐ κ P) ∘ x = ((↑) : s → A ⧸ P) := funext fun a => hx a
  have hind : AlgebraicIndependent κ x :=
    AlgebraicIndependent.of_comp (Ideal.Quotient.mkₐ κ P) (by rw [hcomp]; exact hs.1)
  by_contra hle
  rw [not_lt] at hle
  have hb : IsTranscendenceBasis κ x :=
    hind.isTranscendenceBasis_of_trdeg_le_of_finite (hle.trans hcard.ge)
  have := hb.isAlgebraic
  obtain ⟨p, hpP, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP
  have w713276 : P.under (Algebra.adjoin κ (Set.range x)) ≠ ⊥ :=
    Ideal.under_ne_bot_of_algebraic_mem hp0 hpP (Algebra.IsAlgebraic.isAlgebraic p)
  obtain ⟨b, w523364, w055743⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w713276
  have w203463 : (b : A) ∈ (MvPolynomial.aeval (R := κ) x).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]; exact b.2
  obtain ⟨f, hf⟩ := w203463
  change MvPolynomial.aeval x f = (b : A) at hf
  have w062960 : MvPolynomial.aeval ((Ideal.Quotient.mkₐ κ P) ∘ x) f = 0 := by
    rw [show ((Ideal.Quotient.mkₐ κ P) ∘ x) = fun i => Ideal.Quotient.mkₐ κ P (x i) from rfl,
      ← MvPolynomial.comp_aeval_apply, hf]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr w523364
  rw [hcomp] at w062960
  have w029106 : f = 0 := hs.1 (by rw [w062960, map_zero])
  apply w055743
  apply Subtype.ext
  simp [← hf, w029106]

theorem w075909 {κ σ : Type} [Field κ] [Finite σ] {P Q : Ideal (MvPolynomial σ κ)}
    [P.IsPrime] [Q.IsPrime] (h : P < Q) :
    Algebra.trdeg κ (MvPolynomial σ κ ⧸ Q) < Algebra.trdeg κ (MvPolynomial σ κ ⧸ P) := by
  classical
  have hft : Algebra.FiniteType κ (MvPolynomial σ κ ⧸ P) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ κ P) (Ideal.Quotient.mkₐ_surjective κ P)
  have hprime : (Q.map (Ideal.Quotient.mkₐ κ P)).IsPrime :=
    Ideal.map_isPrime_of_surjective (Ideal.Quotient.mkₐ_surjective κ P)
      (by show RingHom.ker (Ideal.Quotient.mk P) ≤ Q; rw [Ideal.mk_ker]; exact h.le)
  obtain ⟨q, w071167, w681560⟩ := SetLike.exists_of_lt h
  have hbot : Q.map (Ideal.Quotient.mkₐ κ P) ≠ ⊥ := by
    intro hq
    have : Ideal.Quotient.mkₐ κ P q ∈ Q.map (Ideal.Quotient.mkₐ κ P) := Ideal.mem_map_of_mem _ w071167
    rw [hq, Ideal.mem_bot, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at this
    exact w681560 this
  have := w542360 (κ := κ) (Q.map (Ideal.Quotient.mkₐ κ P)) hbot
  rwa [(DoubleQuot.quotQuotEquivQuotOfLEₐ κ h.le).trdeg_eq] at this


theorem w174049 (h : S.v445937 D) {g : S.R} {m : ℕ} (hg : g.IsHomogeneous m) (hI : g ∉ S.I) (hD : g ∈ D) : Hom D := by
  classical
  let _ := MvPolynomial.gradedAlgebra (σ := S.ι) (R := k)
  obtain ⟨w238492, hID, w378312⟩ := h
  have w554030 : ∀ (r : S.R) (i : ℕ),
      (DirectSum.decompose (MvPolynomial.homogeneousSubmodule S.ι k) r i : S.R) =
        MvPolynomial.homogeneousComponent i r :=
    fun r i => MvPolynomial.decomposition.decompose'_apply r i
  have w060340 : S.I.IsHomogeneous (MvPolynomial.homogeneousSubmodule S.ι k) := by
    intro i r hr
    rw [w554030]
    exact S.hom r hr i
  set C := (D.homogeneousCore (MvPolynomial.homogeneousSubmodule S.ι k)).toIdeal with w517777
  have w222260 : C.IsPrime := w238492.homogeneousCore
  have w140992 : S.I ≤ C := by
    have := Ideal.homogeneousCore_mono (MvPolynomial.homogeneousSubmodule S.ι k) hID
    rw [← w060340.toIdeal_homogeneousCore_eq_self]
    exact this
  have w822889 : g ∈ C :=
    Ideal.mem_homogeneousCore_of_homogeneous_of_mem
      ⟨m, (MvPolynomial.mem_homogeneousSubmodule m g).mpr hg⟩ hD
  have hCD : C ≤ D := Ideal.toIdeal_homogeneousCore_le _ D
  have w794002 : C = D := by
    by_contra w713276
    have w242314 : C < D := lt_of_le_of_ne hCD w713276
    have w501449 : S.I < C := lt_of_le_of_ne w140992 (fun he => hI (he ▸ w822889))
    have := S.prime
    have h1 := w075909 w242314
    have h2 := w075909 w501449
    obtain ⟨K, _, _, _, z, hz⟩ := w955610.D.v779970 (k := k) S.prime
    have w408410 : S.w662836 z := hz.ge
    have hgen := (S.tow593071.w023851 w408410).mp hz
    rw [w955610.D.w911380, hz] at hgen
    rw [hgen] at h2
    obtain ⟨b, hb⟩ := Cardinal.lt_aleph0.mp (h2.trans Cardinal.natCast_lt_aleph0)
    obtain ⟨a, ha⟩ := Cardinal.lt_aleph0.mp (h1.trans (hb ▸ Cardinal.natCast_lt_aleph0))
    rw [ha, hb] at h1
    rw [hb] at h2
    rw [ha] at w378312
    have e1 : a < b := by exact_mod_cast h1
    have e2 : b < S.n := by exact_mod_cast h2
    have w694113 : a + 1 = S.n := by exact_mod_cast w378312
    omega
  intro P hP i
  have := ((Ideal.IsHomogeneous.iff_eq _ D).mpr w794002) i hP
  rwa [w554030] at this
open MvPolynomial in
theorem w761639 {K ι : Type} [Field K] (a : K) {Q : MvPolynomial ι K} {m : ℕ}
    (hQ : Q.IsHomogeneous m) : bind₁ (fun i => C a * X i) Q = C (a ^ m) * Q := by
  conv_lhs => rw [Q.as_sum]
  conv_rhs => rw [Q.as_sum]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have w795580 : s.degree = m := by
    have := hQ (mem_support_iff.mp hs)
    rw [Finsupp.degree_eq_weight_one]
    exact this
  rw [bind₁_monomial, monomial_eq, Finsupp.prod]
  simp only [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod, Finset.prod_pow_eq_pow_sum]
  rw [← Finsupp.degree_apply, w795580, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul,
    mul_comm (Q.coeff s)]

open MvPolynomial in
theorem w044490 {K ι : Type} [Field K] (a : K) (P : MvPolynomial ι K) :
    bind₁ (fun i => C a * X i) P =
      ∑ j ∈ Finset.range (P.totalDegree + 1), C (a ^ j) * homogeneousComponent j P := by
  conv_lhs => rw [← sum_homogeneousComponent P]
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ =>
    w761639 a (homogeneousComponent_isHomogeneous j P)

open MvPolynomial in
theorem w206602 {K ι : Type} [Field K] (a b : K) (P : MvPolynomial ι K) :
    bind₁ (fun i => C a * X i) (bind₁ (fun i => C b * X i) P) =
      bind₁ (fun i => C (a * b) * X i) P := by
  rw [bind₁_bind₁]
  refine congrArg (fun f => bind₁ f P) (funext fun i => ?_)
  simp only [map_mul, bind₁_C_right, bind₁_X_right]
  ring

open MvPolynomial in
theorem w801761 {K ι : Type} [Field K] (P : MvPolynomial ι K) :
    bind₁ (fun i => C (1 : K) * X i) P = P := by
  simp only [map_one, one_mul]
  exact congrArg (fun f : MvPolynomial ι K →ₐ[K] MvPolynomial ι K => f P) bind₁_X_left

open MvPolynomial in
theorem w847513 {K ι Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (a : K) (y : ι → Ω)
    (P : MvPolynomial ι K) :
    aeval y (bind₁ (fun i => C a * X i) P) = aeval (fun i => algebraMap K Ω a * y i) P := by
  rw [aeval_bind₁]
  refine congrArg (fun f => aeval f P) (funext fun i => ?_)
  simp

omit [IsAlgClosed k] in
open MvPolynomial in
theorem w357798 (S : w911996 k) (a : k) {P : S.R} (hP : P ∈ S.I) :
    bind₁ (fun i => C a * X i) P ∈ S.I := by
  rw [w044490]
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (S.hom P hP j)

omit [IsAlgClosed k] in
open MvPolynomial in
theorem w068447 (S : w911996 k) {a : k} (ha : a ≠ 0) :
    S.I.comap (bind₁ (fun i => C a * X i) : S.R →ₐ[k] S.R) = S.I := by
  ext P
  rw [Ideal.mem_comap]
  refine ⟨fun h => ?_, w357798 S a⟩
  have := w357798 S a⁻¹ h
  rwa [w206602, inv_mul_cancel₀ ha, w801761] at this

open MvPolynomial in
theorem w458733 {K ι Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (a : K) (y : ι → Ω) :
    w001567 K (fun i => algebraMap K Ω a * y i) =
      (w001567 K y).comap (bind₁ (fun i => C a * X i) : MvPolynomial ι K →ₐ[K] MvPolynomial ι K) := by
  ext P
  simp only [w001567, RingHom.mem_ker, Ideal.mem_comap, w847513]

omit [IsAlgClosed k] in
theorem w301909 (S : w911996 k) {Ω : Type} [Field Ω] [Algebra k Ω] (a : k) {w : S.ι → Ω}
    (h : S.w662836 w) : S.w662836 (fun i => algebraMap k Ω a * w i) := by
  intro P hP
  show P ∈ w001567 k (fun i => algebraMap k Ω a * w i)
  rw [w458733, Ideal.mem_comap]
  exact h (w357798 S a hP)

omit [IsAlgClosed k] in
open MvPolynomial in
theorem w045513 (S : w911996 k) {Ω : Type} [Field Ω] [Algebra k Ω] (a : k) (w : S.ι → Ω) :
    S.v987712 (fun i => algebraMap k Ω a * w i) = fun i => algebraMap k Ω (a ^ S.d) * S.v987712 w i := by
  funext i
  simp only [w593071.v987712]
  rw [← w847513, w761639 a (S.w169362 i), map_mul, aeval_C]

omit [IsAlgClosed k] in
theorem w163862 (S : w911996 k) {Ω : Type} [Field Ω] [Algebra k Ω] (a : k) (l : ℕ) (w : S.ι → Ω) :
    S.v987712^[l] (fun i => algebraMap k Ω a * w i) =
      fun i => algebraMap k Ω (a ^ (S.d ^ l)) * S.v987712^[l] w i := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, w045513, ← pow_mul,
      pow_succ]

omit [IsAlgClosed k] in
theorem w487930 (S : w911996 k) {Ω : Type} [Field Ω] [Algebra k Ω] (a : k)
    (O : ValuationSubring Ω) (hO : Over k O) (l : ℕ) (y : S.ι → Ω) :
    (fun w i => algebraMap k Ω a * w i) '' S.w305471 O l y ⊆
      S.w305471 O l (fun i => algebraMap k Ω a * y i) := by
  rintro _ ⟨w, ⟨hw, happ, w573381⟩, rfl⟩
  refine ⟨w301909 S a hw, ?_, fun i => ?_⟩
  · rw [w163862, w163862, happ]
  · have hva : O.valuation (algebraMap k Ω a) ≤ 1 := (O.valuation_le_one_iff _).mpr (hO a)
    rw [← mul_sub, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' hva) (w573381 i)

omit [IsAlgClosed k] in
open MvPolynomial in
theorem w396743 (S : w911996 k) {a : k} (ha : a ≠ 0) {l e : ℕ} {D : Ideal S.R}
    (h : S.Loc l (D.comap (bind₁ (fun i => C a * X i) : S.R →ₐ[k] S.R)) e) : S.Loc l D e := by
  intro Ω _ _ _ y O hy hc
  have ha' : algebraMap k Ω a ≠ 0 := (map_ne_zero _).mpr ha
  have hy' : S.v893965 (fun i => algebraMap k Ω a * y i) := by
    show w001567 k _ = S.I
    rw [w458733, show w001567 k y = S.I from hy, w068447 S ha]
  have hc' : w082618 O (fun i => algebraMap k Ω a * y i)
      (D.comap (bind₁ (fun i => C a * X i) : S.R →ₐ[k] S.R)) :=
    ⟨hc.1, fun i => O.mul_mem _ _ (hc.1 a) (hc.2.1 i), fun P => by
      rw [Ideal.mem_comap, hc.2.2, w847513]⟩
  have w266882 : (fun i => algebraMap k Ω a⁻¹ * (algebraMap k Ω a * y i)) = y := by
    funext i
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul]
  have w181343 : S.w305471 O l (fun i => algebraMap k Ω a * y i) =
      (fun w i => algebraMap k Ω a * w i) '' S.w305471 O l y := by
    refine Set.Subset.antisymm (fun w' hw' => ?_) (w487930 S a O hc.1 l y)
    have := w487930 S a⁻¹ O hc.1 l _ ⟨w', hw', rfl⟩
    rw [w266882] at this
    refine ⟨_, this, ?_⟩
    funext i
    show algebraMap k Ω a * (algebraMap k Ω a⁻¹ * w' i) = w' i
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul]
  have hinj : Function.Injective (fun (w : S.ι → Ω) i => algebraMap k Ω a * w i) := by
    intro w w' hww
    funext i
    exact mul_left_cancel₀ ha' (congrFun hww i)
  rw [← h Ω _ O hy' hc', w181343, Set.ncard_image_of_injective _ hinj]

omit [IsAlgClosed k] in
open MvPolynomial in
theorem w059828 (S : w911996 k) {a : k} (ha : a ≠ 0) {D : Ideal S.R} (h : S.v445937 D) :
    S.v445937 (D.comap (bind₁ (fun i => C a * X i) : S.R →ₐ[k] S.R)) := by
  have := h.1
  set σ : S.R →ₐ[k] S.R := bind₁ (fun i => C a * X i)
  set τ : S.R →ₐ[k] S.R := bind₁ (fun i => C a⁻¹ * X i)
  have hσ : Function.Surjective σ := fun P => ⟨τ P, by
    simp only [σ, τ]; rw [w206602, mul_inv_cancel₀ ha, w801761]⟩
  have hτ : Function.Surjective τ := fun P => ⟨σ P, by
    simp only [σ, τ]; rw [w206602, inv_mul_cancel₀ ha, w801761]⟩
  have hle : D ≤ (D.comap σ).comap τ := fun P hP => by
    simp only [Ideal.mem_comap, σ, τ]
    rwa [w206602, mul_inv_cancel₀ ha, w801761]
  have surj : ∀ {I : Ideal S.R} (J : Ideal S.R) (f : S.R →ₐ[k] S.R) (hf : Function.Surjective f)
      (H : I ≤ J.comap f), Function.Surjective (Ideal.quotientMapₐ J f H) := by
    intro I J f hf H x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨c, rfl⟩ := hf b
    exact ⟨Ideal.Quotient.mk I c, rfl⟩
  refine ⟨Ideal.comap_isPrime _ _,
    fun P hP => Ideal.mem_comap.mpr (h.2.1 (w357798 S a hP)), ?_⟩
  rw [← h.2.2]
  congr 1
  exact le_antisymm (trdeg_le_of_surjective _ (surj _ τ hτ hle))
    (trdeg_le_of_surjective _ (surj D σ hσ le_rfl))

theorem w689885 {K β : Type} [Field K] [IsAlgClosed K] (T : Set β) (hT : T.Finite)
    (act : K → β → β) (hmul : ∀ a b x, act a (act b x) = act (a * b) x) (w313712 : ∀ x, act 1 x = x)
    (x : β) (hx : ∀ a, a ≠ 0 → act a x ∈ T) (a : K) (ha : a ≠ 0) : act a x = x := by
  classical
  set N := hT.toFinset.card
  have w443008 : ∀ μ : K, μ ≠ 0 → ∀ i j, i < j → j ≤ N → act (μ ^ i) x = act (μ ^ j) x →
      act (μ ^ N.factorial) x = x := by
    intro μ hμ i j hij hj he
    have hp : act (μ ^ (j - i)) x = x := by
      have h1 := congrArg (act (μ⁻¹ ^ i)) he
      rw [hmul, hmul, ← mul_pow, inv_mul_cancel₀ hμ, one_pow, w313712] at h1
      have e : μ ^ (j - i) = μ⁻¹ ^ i * μ ^ j := by rw [pow_sub₀ _ hμ hij.le, inv_pow, mul_comm]
      rw [e]
      exact h1.symm
    obtain ⟨q, hq⟩ := Nat.dvd_factorial (Nat.sub_pos_of_lt hij) (le_trans (Nat.sub_le j i) hj)
    rw [hq]
    clear hq
    induction q with
    | zero => simp [w313712]
    | succ q ih => rw [Nat.mul_succ, pow_add, ← hmul, hp, ih]
  have key : ∀ μ : K, μ ≠ 0 → act (μ ^ N.factorial) x = x := by
    intro μ hμ
    obtain ⟨i, hi, j, hj, hij, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := Finset.range (N + 1)) (t := hT.toFinset) (by simp [N]) (f := fun j => act (μ ^ j) x)
      (fun j _ => by simpa using hx _ (pow_ne_zero j hμ))
    rw [Finset.mem_range] at hi hj
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact w443008 μ hμ i j hlt (by omega) he
    · exact w443008 μ hμ j i hlt (by omega) he.symm
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq a (Nat.factorial_pos N)
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    exact ha (by rw [← hμ, zero_pow (Nat.factorial_pos N).ne'])
  rw [← hμ]
  exact key μ hμ0
theorem w285905 (hS : S.w733139) (h : S.v445937 D) (hc : S.w103285 D) : Hom D := by
  classical
  have hfix : ∀ a : k, a ≠ 0 →
      D.comap (MvPolynomial.bind₁ (fun i => MvPolynomial.C a * MvPolynomial.X i) :
        S.R →ₐ[k] S.R) = D :=
    w689885 _ (S.w536584 hS)
      (fun a D' => D'.comap (MvPolynomial.bind₁ (fun i => MvPolynomial.C a * MvPolynomial.X i) :
        S.R →ₐ[k] S.R))
      (fun a b D' => by
        ext P
        simp only [Ideal.mem_comap]
        rw [w206602, mul_comm])
      (fun D' => by
        ext P
        simp only [Ideal.mem_comap]
        rw [w801761])
      D (fun a ha => ⟨w059828 S ha h, fun hl => hc (w396743 S ha hl)⟩)
  intro P hP m
  have := h.1
  let Q : Polynomial (S.R ⧸ D) := ∑ j ∈ Finset.range (P.totalDegree + 1),
    Polynomial.monomial j (Ideal.Quotient.mk D (MvPolynomial.homogeneousComponent j P))
  let w994948 : k →+* S.R ⧸ D := (Ideal.Quotient.mk D).comp MvPolynomial.C
  have w432456 : ∀ a : k, a ≠ 0 → Q.IsRoot (w994948 a) := by
    intro a ha
    have h1 : MvPolynomial.bind₁ (fun i => MvPolynomial.C a * MvPolynomial.X i) P ∈ D := by
      have : P ∈ D.comap (MvPolynomial.bind₁ (fun i => MvPolynomial.C a * MvPolynomial.X i) :
        S.R →ₐ[k] S.R) := (hfix a ha).symm ▸ hP
      exact Ideal.mem_comap.mp this
    rw [w044490] at h1
    have h2 := Ideal.Quotient.eq_zero_iff_mem.mpr h1
    rw [Polynomial.IsRoot, Polynomial.eval_finsetSum, ← h2, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Polynomial.eval_monomial, map_mul, map_pow, w994948, RingHom.comp_apply]
    ring
  have hinf : Set.Infinite {x | Q.IsRoot x} := by
    have h0 : ({0}ᶜ : Set k).Infinite := (Set.finite_singleton 0).infinite_compl
    refine Set.Infinite.mono ?_ (h0.image w994948.injective.injOn)
    rintro _ ⟨a, ha, rfl⟩
    exact w432456 a ha
  have hQ : Q = 0 := Polynomial.eq_zero_of_infinite_isRoot Q hinf
  by_cases hm : m ≤ P.totalDegree
  · have h3 := congrArg (fun q : Polynomial (S.R ⧸ D) => q.coeff m) hQ
    simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero,
      Finset.sum_ite_eq', Finset.mem_range] at h3
    split_ifs at h3 with hlt
    · exact Ideal.Quotient.eq_zero_iff_mem.mp h3
    · omega
  · rw [MvPolynomial.homogeneousComponent_eq_zero m P (by omega)]
    exact D.zero_mem
open MvPolynomial in
theorem w183863 {ι : Type} {P : MvPolynomial ι k} {m : ℕ} (hP : P.IsHomogeneous m)
    (c : k) : bind₁ (fun i => C c * X i) P = C (c ^ m) * P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum, Finset.mul_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [bind₁_monomial]
  have w795580 : ∑ i ∈ s.support, s i = m := by
    have := hP (mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [Finset.prod_congr rfl (fun i _ => mul_pow (C c) (X i) (s i)), Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, w795580, monomial_eq, Finsupp.prod, ← map_pow]
  ring

open MvPolynomial in
theorem w844561 {ι : Type} (P : MvPolynomial ι k) (c : k) :
    bind₁ (fun i => C c * X i) P =
      ∑ j ∈ Finset.range (P.totalDegree + 1), C (c ^ j) * homogeneousComponent j P := by
  conv_lhs => rw [← sum_homogeneousComponent P]
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ =>
    w183863 (homogeneousComponent_isHomogeneous j P) c

open MvPolynomial in
theorem w336036 {ι : Type} (J : Ideal (MvPolynomial ι k)) (U : Set k)
    (hU : U.Infinite) (h : ∀ c ∈ U, ∀ P ∈ J, bind₁ (fun i => C c * X i) P ∈ J) : Hom J := by
  intro P hP m
  by_cases hm : m < P.totalDegree + 1
  swap
  · rw [homogeneousComponent_eq_zero _ _ (by omega)]
    exact J.zero_mem
  by_contra hn
  let q := (Ideal.Quotient.mkₐ k J).toLinearMap
  have hq : q (homogeneousComponent m P) ≠ 0 := by
    simpa [q, Ideal.Quotient.eq_zero_iff_mem] using hn
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual k (MvPolynomial ι k ⧸ J),
      f (q (homogeneousComponent m P)) ≠ 0 := by
    by_contra H
    push Not at H
    exact hq ((Module.forall_dual_apply_eq_zero_iff k _).mp H)
  let Q : Polynomial k := ∑ j ∈ Finset.range (P.totalDegree + 1),
    Polynomial.C (f (q (homogeneousComponent j P))) * Polynomial.X ^ j
  have hQ : Q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine hU.mono fun c hc => ?_
    have h1 := h c hc P hP
    rw [w844561] at h1
    have h2 : f (q (∑ j ∈ Finset.range (P.totalDegree + 1),
        C (c ^ j) * homogeneousComponent j P)) = 0 := by
      have : q (∑ j ∈ Finset.range (P.totalDegree + 1),
          C (c ^ j) * homogeneousComponent j P) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr h1
      rw [this, map_zero]
    simp only [Set.mem_setOf_eq, Polynomial.IsRoot, Q, Polynomial.eval_finset_sum,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [← h2, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [C_mul', map_smul, map_smul, smul_eq_mul, mul_comm]
  have hc := congrArg (fun R => Polynomial.coeff R m) hQ
  simp only [Q, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero] at hc
  rw [Finset.sum_ite_eq] at hc
  simp only [Finset.mem_range, hm, if_true] at hc
  exact hf hc

open MvPolynomial in
theorem w846114 (c : k) {P : S.R} (hP : P ∈ S.I) :
    bind₁ (fun i => C c * X i) P ∈ S.I := by
  rw [w844561]
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (S.hom P hP j)

open MvPolynomial in
theorem w069373 (c : k) :
    (bind₁ (fun i => C c * X i) : S.R →ₐ[k] S.R).comp (bind₁ S.F) =
      (bind₁ S.F).comp (bind₁ (fun i => C (c ^ S.d) * X i)) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, bind₁_X_right, map_mul, algHom_C, algebraMap_eq]
  exact w183863 (S.w169362 i) c

open MvPolynomial in
theorem w305408 (c : k) (J : Ideal S.R) :
    S.push (J.comap (bind₁ fun i => C c * X i)) =
      (S.push J).comap (bind₁ fun i => C (c ^ S.d) * X i) := by
  ext P
  simp only [w593071.push, Ideal.mem_comap]
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, w069373]

open MvPolynomial in
theorem w286414 (c : k) (J : Ideal S.R) (j : ℕ) :
    S.push^[j] (J.comap (bind₁ fun i => C c * X i)) =
      (S.push^[j] J).comap (bind₁ fun i => C (c ^ S.d ^ j) * X i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, w305408,
      ← pow_mul, ← pow_succ]

theorem w357570 {J : Ideal S.R} (w513829 : J.IsPrime) (hI : S.I ≤ J) :
    (S.push J).IsPrime ∧ S.I ≤ S.push J := by
  refine ⟨Ideal.IsPrime.comap _, fun P hP => ?_⟩
  exact hI (S.maps P hP)

theorem w952644 {J : Ideal S.R} (w513829 : J.IsPrime) (hI : S.I ≤ J) (j : ℕ) :
    (S.push^[j] J).IsPrime ∧ S.I ≤ S.push^[j] J := by
  induction j with
  | zero => exact ⟨w513829, hI⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact @w357570 _ _ _ S _ ih.1 ih.2

theorem w364970 {J : Ideal S.R} (w513829 : J.IsPrime) (hI : S.I ≤ J) (j : ℕ) :
    S.v445937 (S.push^[j] J) ↔ S.v445937 J := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', S.tow593071.w027197 (w952644 S w513829 hI j).1
      (w952644 S w513829 hI j).2, ih]

theorem w984099 {Ω : Type} [Field Ω] [Algebra k Ω] {y : S.ι → Ω} (hy : S.w662836 y) :
    0 < (IntermediateField.adjoin k (Set.range fun i => y (.inl i))).relfinrank (S.w397363 y) := by
  set A := IntermediateField.adjoin k (Set.range fun i => y (.inl i))
  have hAB : A ≤ S.w397363 y := IntermediateField.adjoin.mono _ _ _ (by
    rintro _ ⟨i, rfl⟩
    exact ⟨_, rfl⟩)
  have hmem : ∀ a, y (.inl a) ∈ A := fun a => IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩
  let φ : MvPolynomial (Fin S.n) k →+* A :=
    (MvPolynomial.aeval fun a => (⟨y (.inl a), hmem a⟩ : A)).toRingHom
  have hint : ∀ x ∈ Set.range y, IsIntegral A x := by
    rintro _ ⟨i, rfl⟩
    rcases i with a | j
    · exact (isIntegral_algebraMap (x := (⟨y (.inl a), hmem a⟩ : A)))
    · obtain ⟨χ, w903800, hχ⟩ := S.integral j
      refine ⟨χ.map φ, w903800.map φ, ?_⟩
      have h0 := hy hχ
      simp only [w001567, RingHom.mem_ker] at h0
      rw [← AlgHom.coe_toRingHom, Polynomial.hom_eval₂] at h0
      have hφ : ((MvPolynomial.aeval y : MvPolynomial S.ι k →ₐ[k] Ω) :
          MvPolynomial S.ι k →+* Ω).comp
          (MvPolynomial.rename Sum.inl).toRingHom = (algebraMap A Ω).comp φ := by
        apply MvPolynomial.ringHom_ext
        · intro r
          simp [φ]
        · intro a
          simp [φ]
      rw [hφ] at h0
      rw [Polynomial.eval₂_map]
      simpa using h0
  have hfin : FiniteDimensional A (IntermediateField.adjoin A (Set.range y)) :=
    IntermediateField.finiteDimensional_adjoin hint
  have hle : IntermediateField.extendScalars hAB ≤ IntermediateField.adjoin A (Set.range y) := by
    rw [IntermediateField.extendScalars_le_iff]
    exact IntermediateField.adjoin_le_iff.mpr fun x hx =>
      IntermediateField.subset_adjoin A (Set.range y) hx
  have : FiniteDimensional A (IntermediateField.extendScalars hAB) :=
    Module.Finite.of_injective (IntermediateField.inclusion hle).toLinearMap
      (IntermediateField.inclusion_injective hle)
  rw [IntermediateField.relfinrank_eq_finrank_of_le hAB]
  exact Module.finrank_pos

theorem w052963 (hS : S.w733139) : (S.d : k) ≠ 0 := by
  intro h0
  obtain ⟨Ω, _, _, y, hy, -⟩ := S.tow593071.w211147
  have hpd : ringChar k ∣ S.d := (CharP.cast_eq_zero_iff k (ringChar k) _).mp h0
  have hd := S.two_le
  have hp0 : ringChar k ≠ 0 := fun hp => by
    rw [hp, zero_dvd_iff] at hpd
    omega
  have hpr : (ringChar k).Prime := (CharP.char_is_prime_or_zero k (ringChar k)).resolve_right hp0
  have ht := hS (ringChar k) hpr (ringChar.Nat.cast_ringChar) Ω y hy
  have hpos := w984099 S (le_of_eq hy.symm)
  have hn := S.pos
  have h1 : ringChar k ≤ S.d ^ S.n :=
    le_trans (Nat.le_of_dvd (by omega) hpd) (Nat.le_self_pow (by omega) _)
  nlinarith

theorem w870166 (N : ℕ) (hN : (N : k) ≠ 0) (U : Set k) (hU : U.Finite)
    (h : ∀ c : k, c ^ N = 1 → c ∈ U) : N ≤ U.ncard := by
  have hsep : (Polynomial.X ^ N - Polynomial.C (1 : k)).Separable :=
    Polynomial.separable_X_pow_sub_C 1 hN one_ne_zero
  have hcard := Polynomial.card_rootSet_eq_natDegree (K := k) hsep (IsAlgClosed.splits _)
  rw [Polynomial.natDegree_X_pow_sub_C] at hcard
  have hsub : (Polynomial.X ^ N - Polynomial.C (1 : k)).rootSet k ⊆ U := by
    intro c hc
    rw [Polynomial.mem_rootSet] at hc
    apply h
    simpa [sub_eq_zero] using hc.2
  have := Set.ncard_le_ncard hsub hU
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, hcard] at this
  exact this

theorem w700337 (hS : S.w733139) (h : S.v445937 D) (hc : S.w767836 D) : Hom D := by
  obtain ⟨π, hπ, hu⟩ := (S.tow593071.w445198 h).mp hc
  have hfix : S.push^[π] D = D := (hu D h).mpr rfl
  have huniq : ∀ m, ∀ X, S.v445937 X → S.push^[π * m] X = D → X = D := by
    intro m
    induction m with
    | zero => intro X _ hX; simpa using hX
    | succ m ih =>
      intro X hX hXD
      have hY : S.v445937 (S.push^[π * m] X) :=
        (w364970 S hX.1 hX.2.1 _).mpr hX
      rw [Nat.mul_succ, Nat.add_comm, Function.iterate_add_apply] at hXD
      exact ih X hX ((hu _ hY).mp hXD)
  have hdk := w052963 S hS
  let U : Set k := {c | ∃ m, c ^ S.d ^ (π * m) = 1}
  apply w336036 D U
  · intro hfin
    have hd := S.two_le
    have hle := w870166 (S.d ^ (π * (U.ncard + 1))) (by exact_mod_cast pow_ne_zero _ hdk) U
      hfin (fun c hc => ⟨_, hc⟩)
    have h2 : U.ncard + 1 ≤ S.d ^ (π * (U.ncard + 1)) :=
      le_trans (Nat.lt_two_pow_self).le
        (le_trans (Nat.pow_le_pow_left hd _)
          (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_left _ hπ)))
    omega
  · rintro c ⟨m, hm⟩ P hP
    have hX : (D.comap (MvPolynomial.bind₁ fun i => MvPolynomial.C c * MvPolynomial.X i)) = D := by
      have hpr :
          (D.comap (MvPolynomial.bind₁ fun i => MvPolynomial.C c * MvPolynomial.X i)).IsPrime :=
        Ideal.IsPrime.comap _ (hK := h.1)
      have hI : S.I ≤ D.comap (MvPolynomial.bind₁ fun i => MvPolynomial.C c * MvPolynomial.X i) :=
        fun Q hQ => h.2.1 (w846114 S c hQ)
      have w489992 : S.push^[π * m]
          (D.comap (MvPolynomial.bind₁ fun i => MvPolynomial.C c * MvPolynomial.X i)) = D := by
        rw [w286414, hm, Function.iterate_mul, Function.iterate_fixed hfix]
        ext Q
        simp
      refine huniq m _ ?_ w489992
      exact (w364970 S hpr hI _).mp (w489992 ▸ h)
    rw [← hX] at hP
    exact hP
theorem w804944 {ι K : Type} [Field K] [Algebra k K] {P : MvPolynomial ι k} {m : ℕ}
    (hP : P.IsHomogeneous m) (c : K) (y : ι → K) :
    MvPolynomial.aeval (c • y) P = c ^ m * MvPolynomial.aeval y P := by
  classical
  simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [hP.degree_eq_sum_deg_support hd, ← Finset.prod_pow_eq_pow_sum]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib]
  ring

theorem w589445 {K : Type} [Field K] [Algebra k K] {y : S.ι → K} (h : S.w662836 y) (c : K) :
    S.w662836 (c • y) := by
  classical
  intro P hP
  rw [w955610.w001567, RingHom.mem_ker, ← MvPolynomial.sum_homogeneousComponent P, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [w804944 (MvPolynomial.homogeneousComponent_isHomogeneous i P)]
  have h2 := h (S.hom P hP i)
  rw [w955610.w001567, RingHom.mem_ker] at h2
  rw [h2, mul_zero]

theorem w302916 {ι Ω : Type} [Fintype ι] [Field Ω] (O : ValuationSubring Ω) (y : ι → Ω)
    (i : ι) : O.valuation (y i) ≤ w955610.w874281 O y :=
  Finset.le_sup (f := fun i => O.valuation (y i)) (Finset.mem_univ i)

theorem w722018 {ι Ω : Type} [Fintype ι] [Field Ω] [Algebra k Ω] (O : ValuationSubring Ω)
    (hO : w955610.Over k O) {P : MvPolynomial ι k} {m : ℕ} (hP : P.IsHomogeneous m) (y : ι → Ω) :
    O.valuation (MvPolynomial.aeval y P) ≤ w955610.w874281 O y ^ m := by
  classical
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine Valuation.map_sum_le _ fun d hd => ?_
  rw [map_mul, map_prod, hP.degree_eq_sum_deg_support hd, ← Finset.prod_pow_eq_pow_sum]
  have h1 : O.valuation (algebraMap k Ω (P.coeff d)) ≤ 1 :=
    (O.valuation_le_one_iff _).mpr (hO _)
  have h2 : ∏ i ∈ d.support, O.valuation (y i ^ d i) ≤ ∏ i ∈ d.support, w955610.w874281 O y ^ d i :=
    Finset.prod_le_prod fun i _ => by
      rw [map_pow]; exact pow_le_pow_left' (w302916 O y i) _
  calc _ ≤ 1 * ∏ i ∈ d.support, w955610.w874281 O y ^ d i := mul_le_mul' h1 h2
    _ = _ := one_mul _

theorem w737298 {K : Type} [Field K] [Algebra k K] {w : S.ι → K} (h : S.w662836 w)
    (h0 : ∀ i, w (.inl i) = 0) : w = 0 := by
  classical
  funext i
  rcases i with i | j
  · exact h0 i
  show w (.inr j) = 0
  by_contra hj
  obtain ⟨χ, hχ, w277272⟩ := S.integral j
  have w527694 : (χ.map ((algebraMap k K).comp MvPolynomial.constantCoeff)).Monic := hχ.map _
  have w432456 : ∀ c : K,
      (χ.map ((algebraMap k K).comp MvPolynomial.constantCoeff)).IsRoot (c * w (.inr j)) := by
    intro c
    have hc := w589445 S h c w277272
    rw [w955610.w001567, RingHom.mem_ker] at hc
    have hcomp : ((MvPolynomial.aeval (c • w)).toRingHom.comp
        (MvPolynomial.rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom) =
        (algebraMap k K).comp MvPolynomial.constantCoeff := by
      refine RingHom.ext fun P => ?_
      have hz : (c • w) ∘ Sum.inl = (0 : Fin S.n → K) := funext fun i => by simp [h0]
      simp [MvPolynomial.aeval_rename, hz]
    have key := Polynomial.hom_eval₂ χ
      (MvPolynomial.rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom
      (MvPolynomial.aeval (c • w)).toRingHom (MvPolynomial.X (Sum.inr j))
    rw [hcomp] at key
    have e1 : (MvPolynomial.aeval (c • w)).toRingHom (χ.eval₂
        (MvPolynomial.rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom
        (MvPolynomial.X (Sum.inr j))) = 0 := hc
    have e2 : (MvPolynomial.aeval (R := k) (c • w)).toRingHom (MvPolynomial.X (Sum.inr j)) =
        c * w (.inr j) := by simp
    rw [e1, e2] at key
    rw [Polynomial.IsRoot.def, Polynomial.eval_map]
    exact key.symm
  haveI : Infinite K := Infinite.of_injective (algebraMap k K) (algebraMap k K).injective
  have hinj : Function.Injective fun c : K => c * w (.inr j) :=
    fun a b hab => mul_right_cancel₀ hj hab
  exact (Set.infinite_range_of_injective hinj).mono (by rintro _ ⟨c, rfl⟩; exact w432456 c)
    (Polynomial.finite_setOfPred_isRoot w527694.ne_zero)

theorem w784968 {K : Type} [Field K] [Algebra k K] {w : S.ι → K} (h : S.w662836 w) (hw : w ≠ 0) :
    ∃ i, S.v987712 w (.inl i) ≠ 0 := by
  classical
  obtain ⟨i₀, hi₀⟩ : ∃ i, w (.inl i) ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hw (w737298 S h hc)
  by_contra hc
  push_neg at hc
  let O' : ValuationSubring (RatFunc K) := (RatFunc.inftyValuation K).valuationSubring
  have hC : ∀ a : K, a ≠ 0 → RatFunc.inftyValuation K (algebraMap K (RatFunc K) a) = 1 :=
    fun a ha => by rw [RatFunc.algebraMap_eq_C]; exact RatFunc.inftyValuation.C K ha
  have w494166 : w955610.Over k O' := fun c => by
    rw [Valuation.mem_valuationSubring_iff, IsScalarTower.algebraMap_apply k K (RatFunc K)]
    by_cases hc0 : c = 0
    · simp [hc0]
    · exact (hC _ ((map_ne_zero (algebraMap k K)).mpr hc0)).le
  let w' : S.ι → RatFunc K := (RatFunc.X : RatFunc K) • fun i => algebraMap K (RatFunc K) (w i)
  have hw' : S.w662836 w' := by
    refine w589445 S ?_ _
    intro P hP
    have := h hP
    rw [w955610.w001567, RingHom.mem_ker] at this ⊢
    rw [show (fun i => algebraMap K (RatFunc K) (w i)) = algebraMap K (RatFunc K) ∘ w from rfl,
      MvPolynomial.aeval_algebraMap_apply, this, map_zero]
  have w937357 := S.pole (RatFunc K) w' O' w494166 hw'
  have hl : w955610.w874281 O' (fun i => MvPolynomial.aeval w' (S.F (.inl i))) ≤ 1 := by
    refine Finset.sup_le fun i _ => ?_
    show O'.valuation (MvPolynomial.aeval ((RatFunc.X : RatFunc K) •
      fun i => algebraMap K (RatFunc K) (w i)) (S.F (.inl i))) ≤ 1
    rw [w804944 (S.w169362 _),
      show (fun i => algebraMap K (RatFunc K) (w i)) = algebraMap K (RatFunc K) ∘ w from rfl,
      MvPolynomial.aeval_algebraMap_apply]
    have : MvPolynomial.aeval w (S.F (.inl i)) = 0 := hc i
    rw [this, map_zero, mul_zero, map_zero]
    exact zero_le'
  have hr : 1 < O'.valuation (w' (.inl i₀)) := by
    rw [← not_le, O'.valuation_le_one_iff, Valuation.mem_valuationSubring_iff]
    simp only [w', Pi.smul_apply, smul_eq_mul, map_mul, RatFunc.inftyValuation.X, hC _ hi₀, mul_one]
    simp
  have hr' : 1 < w955610.w874281 O' fun i => w' (.inl i) :=
    hr.trans_le (w302916 O' (fun i => w' (.inl i)) i₀)
  rw [max_eq_left hl, max_eq_right hr'.le] at w937357
  exact (one_lt_pow' hr' (by have := S.two_le; omega)).ne w937357

theorem w797741 {ι Ω : Type} [Field Ω] [Algebra k Ω] (O : ValuationSubring Ω)
    (hO : w955610.Over k O) (z : ι → Ω) (hz : ∀ i, z i ∈ O) :
    ∃ (κ : Type) (_ : Field κ) (_ : Algebra k κ) (w : ι → κ), ∀ P : MvPolynomial ι k,
      MvPolynomial.aeval w P = 0 ↔ O.valuation (MvPolynomial.aeval z P) < 1 := by
  let φ : k →+* O := (algebraMap k Ω).codRestrict O hO
  let r : O →+* IsLocalRing.ResidueField O := IsLocalRing.residue O
  letI : Algebra k (IsLocalRing.ResidueField O) := (r.comp φ).toAlgebra
  let z' : ι → O := fun i => ⟨z i, hz i⟩
  refine ⟨IsLocalRing.ResidueField O, inferInstance, this, fun i => r (z' i), fun P => ?_⟩
  have e1 : MvPolynomial.aeval (fun i => r (z' i)) P = r (MvPolynomial.eval₂ φ z' P) := by
    rw [MvPolynomial.eval₂_comp_left]; rfl
  have e2 : ((MvPolynomial.eval₂ φ z' P : O) : Ω) = MvPolynomial.aeval z P := by
    rw [MvPolynomial.aeval_def]
    exact MvPolynomial.eval₂_comp_left O.subtype φ z' P
  rw [e1, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff, e2]

theorem w791757 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {a b : Γ} (ha : a ≠ 0) :
    (a⁻¹ * b ≤ 1 ↔ b ≤ a) ∧ (1 ≤ a⁻¹ * b ↔ a ≤ b) := by
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · calc b = a * (a⁻¹ * b) := by rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]
      _ ≤ a * 1 := mul_le_mul' le_rfl h
      _ = a := mul_one a
  · calc a⁻¹ * b ≤ a⁻¹ * a := mul_le_mul' le_rfl h
      _ = 1 := inv_mul_cancel₀ ha
  · calc a = a * 1 := (mul_one a).symm
      _ ≤ a * (a⁻¹ * b) := mul_le_mul' le_rfl h
      _ = b := by rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]
  · calc 1 = a⁻¹ * a := (inv_mul_cancel₀ ha).symm
      _ ≤ a⁻¹ * b := mul_le_mul' le_rfl h

theorem w358306 {Ω : Type} [Field Ω] [Algebra k Ω] {y : S.ι → Ω} (h : S.w662836 y) (O : ValuationSubring Ω) (hO : Over k O) :
    w874281 O (S.v987712 y) = w874281 O y ^ S.d ∧ w874281 O (fun i => y (.inl i)) = w874281 O y := by
  classical
  haveI : Nonempty S.ι := ⟨.inl ⟨0, S.pos⟩⟩
  have hsup : ∀ z : S.ι → Ω, ∃ i, O.valuation (z i) = w955610.w874281 O z := fun z => by
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => O.valuation (z i))
    exact ⟨i, hi.symm⟩
  obtain ⟨i, hi⟩ := hsup y
  have hnorm : y i ≠ 0 → ∃ (κ : Type) (_ : Field κ) (_ : Algebra k κ) (w : S.ι → κ), S.w662836 w ∧
      (∀ j, w j = 0 ↔ O.valuation (y j) < O.valuation (y i)) ∧ ∀ j,
        (S.v987712 w j = 0 ↔ O.valuation (S.v987712 y j) < O.valuation (y i) ^ S.d) := by
    intro hyi
    have w573381 : O.valuation (y i) ≠ 0 := by simpa using hyi
    have w107972 : ∀ j, O.valuation (((y i)⁻¹ • y) j) = (O.valuation (y i))⁻¹ * O.valuation (y j) :=
      fun j => by simp
    have hz : ∀ j, ((y i)⁻¹ • y) j ∈ O := fun j => by
      rw [← O.valuation_le_one_iff, w107972, (w791757 w573381).1]
      exact hi ▸ w302916 O y j
    obtain ⟨κ, _, _, w, hw⟩ := w797741 O hO _ hz
    have w408410 : S.w662836 w := fun P hP => by
      have h1 := w589445 S h (y i)⁻¹ hP
      rw [w955610.w001567, RingHom.mem_ker] at h1 ⊢
      rw [hw, h1, map_zero]
      exact zero_lt_one
    refine ⟨κ, inferInstance, inferInstance, w, w408410, fun j => ?_, fun j => ?_⟩
    · have := hw (MvPolynomial.X j)
      rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X, w107972] at this
      rw [this, ← not_le, ← not_le, (w791757 w573381).2]
    · have := hw (S.F j)
      have hs : MvPolynomial.aeval ((y i)⁻¹ • y) (S.F j) = (y i)⁻¹ ^ S.d * S.v987712 y j :=
        w804944 (S.w169362 j) _ _
      have hv' : O.valuation (y i) ^ S.d ≠ 0 := pow_ne_zero _ w573381
      rw [hs, map_mul, map_pow, map_inv₀, inv_pow] at this
      exact this.trans (by rw [← not_le, ← not_le, (w791757 hv').2])
  have h2 : w955610.w874281 O (fun i => y (.inl i)) = w955610.w874281 O y := by
    refine le_antisymm (Finset.sup_le fun j _ => w302916 O y (.inl j)) ?_
    rw [← hi]
    by_contra hlt
    push_neg at hlt
    have hyi : y i ≠ 0 := fun h0 => by simp [h0] at hlt
    obtain ⟨κ, _, _, w, w408410, hw, -⟩ := hnorm hyi
    have h0 : w = 0 := w737298 S w408410 fun j =>
      (hw _).mpr ((w302916 O (fun i => y (.inl i)) j).trans_lt hlt)
    exact lt_irrefl _ ((hw i).mp (by rw [h0]; rfl))
  refine ⟨le_antisymm (Finset.sup_le fun j _ => w722018 O hO (S.w169362 j) y) ?_, h2⟩
  rw [← hi]
  by_cases hyi : y i = 0
  · rw [hyi, map_zero, zero_pow (by have := S.two_le; omega)]
    exact zero_le'
  obtain ⟨κ, _, _, w, w408410, hw, hF⟩ := hnorm hyi
  have hw0 : w ≠ 0 := fun h0 => lt_irrefl _ ((hw i).mp (by rw [h0]; rfl))
  obtain ⟨j, hj⟩ := w784968 S w408410 hw0
  exact (not_lt.mp fun hlt => hj ((hF _).mpr hlt)).trans (w302916 O _ _)
end w955610.w911996
