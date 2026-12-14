import P.M65371

noncomputable section

namespace w439130.w285463

open w705092


namespace w712510

open Polynomial TensorProduct IntermediateField

theorem w938263 {T : Type} [CommRing T] [IsArtinianRing T] [IsReduced T]
    (I : Ideal T) : ∃ f, IsIdempotentElem f ∧ I = Ideal.span {f} := by
  refine (I.isIdempotentElem_iff_of_fg (IsNoetherian.noetherian I)).1 ?_
  show I * I = I
  refine le_antisymm Ideal.mul_le_left fun x hx => ?_
  obtain ⟨n, y, hy⟩ := IsArtinian.exists_pow_succ_smul_dvd x (1 : T)
  simp only [Nat.succ_eq_add_one, smul_eq_mul, mul_one] at hy
  have h0 : x * (1 - x * y) = 0 := by
    apply IsReduced.eq_zero
    refine ⟨n + 1, ?_⟩
    calc (x * (1 - x * y)) ^ (n + 1) = (x ^ n - x ^ (n + 1) * y) * (x * (1 - x * y) ^ n) := by
          rw [mul_pow]; ring
      _ = 0 := by rw [hy, sub_self, zero_mul]
  have : x = x * (x * y) := by linear_combination h0
  rw [this]
  exact Ideal.mul_mem_mul hx (I.mul_mem_right y hx)

theorem w114200 {R S K : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [CommRing S] [Algebra R S] [Algebra.Smooth R S] [Field K] [Algebra R K] [IsFractionRing R K]
    (t : K ⊗[R] S) (p : S[X]) (hp : p.Monic)
    (h : p.eval₂ (Algebra.TensorProduct.includeRight : S →ₐ[R] K ⊗[R] S).toRingHom t = 0) :
    ∃ s : S, t = 1 ⊗ₜ s := by
  have w428092 : algebraMap S (S ⊗[R] K) = (Algebra.TensorProduct.comm R K S).toRingHom.comp
      (Algebra.TensorProduct.includeRight : S →ₐ[R] K ⊗[R] S).toRingHom :=
    RingHom.ext fun s => by simp
  have w000881 := Polynomial.hom_eval₂ (p := p)
    (f := (Algebra.TensorProduct.includeRight : S →ₐ[R] K ⊗[R] S).toRingHom)
    (g := (Algebra.TensorProduct.comm R K S).toRingHom) t
  have hint : IsIntegral S (Algebra.TensorProduct.comm R K S t) := ⟨p, hp, by
    rw [w428092]
    exact w000881.symm.trans (by rw [h, map_zero])⟩
  obtain ⟨y, hy⟩ := (TensorProduct.toIntegralClosure_bijective_of_smooth (R := R) (S := S)
    (B := K)).2 ⟨_, hint⟩
  have key : ∀ y : S ⊗[R] integralClosure R K, ∃ s : S,
      ((TensorProduct.toIntegralClosure R S K y : integralClosure S (S ⊗[R] K)) : S ⊗[R] K) =
        s ⊗ₜ 1 := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul s q =>
      obtain ⟨r, hr⟩ := (IsIntegrallyClosed.isIntegral_iff (R := R) (K := K)).1 q.2
      refine ⟨r • s, ?_⟩
      simp only [TensorProduct.toIntegralClosure, AlgHom.coe_codRestrict,
        Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, Subalgebra.coe_val]
      rw [← hr, Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul]
    | add a b ha hb =>
      obtain ⟨s₁, h₁⟩ := ha
      obtain ⟨s₂, h₂⟩ := hb
      exact ⟨s₁ + s₂, by simp [h₁, h₂, TensorProduct.add_tmul]⟩
  obtain ⟨s, hs⟩ := key y
  refine ⟨s, (Algebra.TensorProduct.comm R K S).injective ?_⟩
  have : Algebra.TensorProduct.comm R K S t = s ⊗ₜ 1 := by rw [← hs, hy]
  rw [this]
  simp

theorem v044035 {k B L : Type} [Field k] [CommRing B] [Algebra k B] [Algebra k[X] B]
    [IsScalarTower k k[X] B] [Algebra.Etale k[X] B] [Field L] [Algebra k L] (χ : B →ₐ[k] L)
    (w592256 : Transcendental k (χ (algebraMap k[X] B Polynomial.X))) (hfr : IsFractionRing χ.range L) :
    w967832 χ.range ∧ w903725 k (χ (algebraMap k[X] B Polynomial.X)) ∧
      FiniteDimensional k⟮χ (algebraMap k[X] B Polynomial.X)⟯ L ∧
        ∃ e, IsIdempotentElem e ∧ RingHom.ker χ = Ideal.span {e} := by
  set x := χ (algebraMap k[X] B Polynomial.X) with hx
  have hinj : Function.Injective (aeval x : k[X] →ₐ[k] L) := transcendental_iff_injective.1 w592256
  letI : Algebra k[X] k⟮x⟯ := (aeval (AdjoinSimple.gen k x)).toRingHom.toAlgebra
  letI : Algebra k[X] L := (aeval x).toRingHom.toAlgebra
  have hcoe : ∀ p : k[X], ((algebraMap k[X] k⟮x⟯ p : k⟮x⟯) : L) = aeval x p := fun p =>
    (Polynomial.aeval_algHom_apply k⟮x⟯.val (AdjoinSimple.gen k x) p).symm
  haveI : IsScalarTower k[X] k⟮x⟯ L := IsScalarTower.of_algebraMap_eq fun p => (hcoe p).symm
  have w645393 : Function.Injective (algebraMap k[X] k⟮x⟯) := fun p q h =>
    hinj (by rw [← hcoe, ← hcoe, h])
  haveI : FaithfulSMul k[X] k⟮x⟯ := (faithfulSMul_iff_algebraMap_injective _ _).2 w645393
  haveI : IsFractionRing k[X] k⟮x⟯ := IsFractionRing.of_field _ _ fun y => by
    obtain ⟨r, hr, s, hs, e⟩ := IntermediateField.mem_adjoin_iff_div.1 y.2
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hr hs
    obtain ⟨p, rfl⟩ := hr
    obtain ⟨q, rfl⟩ := hs
    refine ⟨p, q, Subtype.ext ?_⟩
    rw [IntermediateField.coe_div, hcoe, hcoe]
    exact e
  have hχ : ∀ p : k[X], χ (algebraMap k[X] B p) = aeval x p := fun p => by
    have := Polynomial.aeval_algHom_apply (χ.comp (IsScalarTower.toAlgHom k k[X] B)) Polynomial.X p
    simp only [aeval_X_left_apply, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom'] at this
    exact this.symm
  let w113164 : B →ₐ[k[X]] L := { χ.toRingHom with commutes' := fun p => hχ p }
  let φ : k⟮x⟯ ⊗[k[X]] B →ₐ[k⟮x⟯] L :=
    Algebra.TensorProduct.lift (Algebra.ofId _ _) w113164 fun _ _ => Commute.all _ _
  have hφ : ∀ b, φ (1 ⊗ₜ b) = χ b := fun b => by simp [φ, w113164]
  haveI : Module.Finite k⟮x⟯ (k⟮x⟯ ⊗[k[X]] B) := Algebra.FormallyUnramified.finite_of_free _ _
  haveI : IsReduced (k⟮x⟯ ⊗[k[X]] B) := Algebra.FormallyUnramified.isReduced_of_field k⟮x⟯ _
  haveI : IsArtinianRing (k⟮x⟯ ⊗[k[X]] B) := IsArtinianRing.of_finite k⟮x⟯ _
  obtain ⟨f, hf, w441061⟩ := w938263 (RingHom.ker φ)
  have hsurj : Function.Surjective φ := by
    intro y
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := χ.range) y
    have mem : ∀ c : χ.range, (c : L) ∈ φ.range := fun c => by
      obtain ⟨b', hb'⟩ := c.2
      exact ⟨1 ⊗ₜ b', (hφ b').trans hb'⟩
    have alg : ∀ c ∈ φ.range, IsAlgebraic k⟮x⟯ c := by
      rintro _ ⟨t, rfl⟩
      exact ((Algebra.IsIntegral.isIntegral (R := k⟮x⟯) t).map φ).isAlgebraic
    obtain ⟨t, ht⟩ := φ.range.mul_mem (mem a)
      (Subalgebra.inv_mem_of_algebraic (A := φ.range) (x := ⟨_, mem b⟩) (alg _ (mem b)))
    exact ⟨t, ht.trans (div_eq_mul_inv _ _).symm⟩
  haveI : FiniteDimensional k⟮x⟯ L := Module.Finite.of_surjective φ.toLinearMap hsurj
  haveI : Algebra.FormallyUnramified k⟮x⟯ L := .of_surjective φ hsurj
  haveI : Algebra.IsSeparable k⟮x⟯ L := Algebra.FormallyUnramified.isSeparable k⟮x⟯ L
  have incl : Function.Injective
      (Algebra.TensorProduct.includeRight : B →ₐ[k[X]] k⟮x⟯ ⊗[k[X]] B) :=
    Algebra.TensorProduct.includeRight_injective w645393
  obtain ⟨e, rfl⟩ := w114200 f (Polynomial.X * (Polynomial.X - C 1))
    (monic_X.mul (monic_X_sub_C 1)) (by
    simp only [eval₂_mul, eval₂_X, eval₂_sub, eval₂_one, map_one]
    rw [mul_sub, hf.eq, mul_one, sub_self])
  have he : IsIdempotentElem e := incl (by
    have := hf.eq
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one] at this
    simpa using this)
  have hmem : ∀ t, t ∈ RingHom.ker φ ↔ t = (1 ⊗ₜ e) * t := fun t => by
    rw [w441061, Ideal.mem_span_singleton']
    constructor
    · rintro ⟨a, rfl⟩
      rw [mul_comm a, ← mul_assoc, hf.eq]
    · intro h
      exact ⟨t, by rw [mul_comm]; exact h.symm⟩
  have w815635 : χ e = 0 := by
    have := (hmem (1 ⊗ₜ e)).2 hf.eq.symm
    rwa [RingHom.mem_ker, hφ] at this
  have w561262 : RingHom.ker χ = Ideal.span {e} := by
    ext b
    rw [RingHom.mem_ker, Ideal.mem_span_singleton']
    constructor
    · intro hb
      have h1 : (1 ⊗ₜ b : k⟮x⟯ ⊗[k[X]] B) ∈ RingHom.ker φ := by rw [RingHom.mem_ker, hφ, hb]
      rw [hmem, Algebra.TensorProduct.tmul_mul_tmul, one_mul] at h1
      exact ⟨b, by rw [mul_comm]; exact (incl (by simpa using h1)).symm⟩
    · rintro ⟨a, rfl⟩
      rw [map_mul, w815635, mul_zero]
  haveI : Algebra.FiniteType k B := Algebra.FiniteType.trans (S := k[X]) inferInstance inferInstance
  haveI w785716 : Algebra.FiniteType k χ.range :=
    Algebra.FiniteType.of_surjective χ.rangeRestrict χ.rangeRestrict_surjective
  haveI := hfr
  have hr : Function.Surjective χ.rangeRestrict := χ.rangeRestrict_surjective
  have hk : RingHom.ker χ = (⊥ : Ideal χ.range).comap χ.rangeRestrict := by
    rw [← RingHom.ker_eq_comap_bot, AlgHom.ker_rangeRestrict]
  haveI : (RingHom.ker χ).IsPrime := RingHom.ker_isPrime χ
  have hP : (RingHom.ker χ).under k[X] = ⊥ := by
    ext p
    simp only [Ideal.under, Ideal.mem_comap, RingHom.mem_ker, hχ, Ideal.mem_bot]
    exact ⟨fun h => hinj (by rw [h, map_zero]), fun h => by rw [h, map_zero]⟩
  have dim : Ring.DimensionLEOne χ.range := ⟨fun {Q} hQ hQp => by
    obtain ⟨M, hM, w187120⟩ := Ideal.exists_le_maximal Q hQp.ne_top
    haveI := hQp.comap χ.rangeRestrict
    haveI : (M.comap χ.rangeRestrict).IsPrime := hM.isPrime.comap _
    have w360603 := Ideal.comap_mono (f := χ.rangeRestrict) w187120
    have w373900 : RingHom.ker χ ≤ Q.comap χ.rangeRestrict := hk ▸ Ideal.comap_mono bot_le
    have w713276 : RingHom.ker χ ≠ Q.comap χ.rangeRestrict := fun h =>
      hQ (Ideal.comap_injective_of_surjective _ hr (hk ▸ h).symm)
    have w659561 : (Q.comap χ.rangeRestrict).under k[X] ≠ ⊥ := fun h =>
      w713276 (Algebra.QuasiFinite.eq_of_le_of_under_eq (R := k[X]) _ _ w373900 (by rw [hP, h]))
    have hmax : ((Q.comap χ.rangeRestrict).under k[X]).IsMaximal :=
      Ideal.IsPrime.isMaximal inferInstance w659561
    have heq := hmax.eq_of_le (Ideal.IsPrime.ne_top inferInstance)
      (Ideal.comap_mono (f := algebraMap k[X] B) w360603)
    have := Algebra.QuasiFinite.eq_of_le_of_under_eq (R := k[X]) _ _ w360603 heq
    rw [Ideal.comap_injective_of_surjective _ hr this]
    exact hM⟩
  have w925706 : ∀ {y : L}, IsIntegral χ.range y → ∃ c : χ.range, algebraMap χ.range L c = y := by
    rintro y ⟨p, hp, hpy⟩
    obtain ⟨t, rfl⟩ := hsurj y
    obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
      (f := χ.rangeRestrict.toRingHom) ((mem_lifts p).2 (map_surjective _ hr p)) hp
    set E : k⟮x⟯ ⊗[k[X]] B := 1 ⊗ₜ e with hE
    have w730344 : φ E = 0 := by rw [hE, hφ, w815635]
    have hφt : φ ((1 - E) * t) = φ t := by rw [map_mul, map_sub, map_one, w730344, sub_zero, one_mul]
    set u := q.eval₂ (Algebra.TensorProduct.includeRight : B →ₐ[k[X]] k⟮x⟯ ⊗[k[X]] B).toRingHom
      ((1 - E) * t) with hu
    have w196696 : u ∈ RingHom.ker φ := by
      rw [RingHom.mem_ker, hu]
      have hcomp : φ.toRingHom.comp
          (Algebra.TensorProduct.includeRight : B →ₐ[k[X]] k⟮x⟯ ⊗[k[X]] B).toRingHom =
            (algebraMap χ.range L).comp χ.rangeRestrict.toRingHom :=
        RingHom.ext fun b => by simp [hφ]
      have := Polynomial.hom_eval₂ q
        (Algebra.TensorProduct.includeRight : B →ₐ[k[X]] k⟮x⟯ ⊗[k[X]] B).toRingHom
        φ.toRingHom ((1 - E) * t)
      rw [hcomp, ← Polynomial.eval₂_map, hq] at this
      have h2 : φ.toRingHom ((1 - E) * t) = φ t := hφt
      rw [h2, hpy] at this
      exact this
    have w004449 : (1 - E) * E = 0 := by rw [sub_mul, one_mul, hf.eq, sub_self]
    have hu' : u = E * u := (hmem u).1 w196696
    obtain ⟨b, hb⟩ := w114200 ((1 - E) * t) (Polynomial.X * q) (monic_X.mul hqm) (by
      rw [eval₂_mul, eval₂_X, ← hu]
      linear_combination ((1 - E) * t) * hu' + (t * u) * w004449)
    refine ⟨χ.rangeRestrict b, ?_⟩
    rw [← hφt, hb, hφ]
    rfl
  refine ⟨⟨w785716, (isDedekindDomain_iff χ.range L).2
    ⟨inferInstance, Algebra.FiniteType.isNoetherianRing k _, dim, w925706⟩, hfr⟩,
    ⟨w592256, inferInstance⟩, inferInstance, e, he, w561262⟩

end w712510

theorem w712510 : w167254 := by
  intro k B L _ _ _ _ _ z χ hz w592256 hfr
  let _ : Algebra (Polynomial k) B := (Polynomial.aeval z).toRingHom.toAlgebra
  have _ : Algebra.Etale (Polynomial k) B := hz
  have _ : IsScalarTower k (Polynomial k) B :=
    IsScalarTower.of_algebraMap_eq fun c => by simp [RingHom.algebraMap_toAlgebra]
  have hz' : algebraMap (Polynomial k) B Polynomial.X = z := Polynomial.aeval_X z
  have := w712510.v044035 χ (hz' ▸ w592256) hfr
  rwa [hz'] at this

end w439130.w285463
