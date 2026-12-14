import P.M31223
import P.M60283

noncomputable section
namespace w439130.w906888
open w357961 NumberField Module Polynomial

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]

private lemma w893607 {R n o : Type*} [CommRing R] [Fintype n]
    [DecidableEq n] [Fintype o] [DecidableEq o] (M : o → Matrix n n R) :
    (Matrix.blockDiagonal M).charpoly = ∏ k, (M k).charpoly := by
  have h : (Matrix.blockDiagonal M).charmatrix = Matrix.blockDiagonal fun k =>
      (M k).charmatrix := by
    ext ⟨i, k⟩ ⟨j, k'⟩
    simp only [Matrix.charmatrix_apply, Matrix.blockDiagonal_apply, Matrix.diagonal_apply]
    by_cases hk : k = k'
    · subst hk
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    · simp [hk]
  rw [Matrix.charpoly, h, Matrix.det_blockDiagonal]
  rfl

open IntermediateField in
private lemma w260497 (x : 𝔽) :
    ∃ r : ℕ, (LinearMap.mul ℚ 𝔽 x).charpoly = minpoly ℚ x ^ r := by
  have hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  let pb := IntermediateField.adjoin.powerBasis hx
  let c := Module.Free.chooseBasis ℚ⟮x⟯ 𝔽
  refine ⟨Fintype.card (Module.Free.ChooseBasisIndex ℚ⟮x⟯ 𝔽), ?_⟩
  have hgen : algebraMap ℚ⟮x⟯ 𝔽 pb.gen = x := by
    simp [pb, IntermediateField.adjoin.powerBasis_gen]
  have w159613 : minpoly ℚ pb.gen = minpoly ℚ x := by
    simp [pb, IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen]
  rw [← LinearMap.charpoly_toMatrix _ (pb.basis.smulTower c)]
  have w841431 : LinearMap.toMatrix (pb.basis.smulTower c) (pb.basis.smulTower c)
      (LinearMap.mul ℚ 𝔽 x) = Algebra.leftMulMatrix (pb.basis.smulTower c) x := rfl
  have w150941 : Algebra.leftMulMatrix (pb.basis.smulTower c) x =
      Matrix.blockDiagonal fun _ => Algebra.leftMulMatrix pb.basis pb.gen := by
    rw [← Algebra.smulTower_leftMulMatrix_algebraMap (S := ℚ⟮x⟯) (T := 𝔽), hgen]
  rw [w841431, w150941, w893607, Finset.prod_const, Finset.card_univ,
    charpoly_leftMulMatrix, w159613]

private lemma w903677 (θ : 𝓞 𝔽) :
    (LinearMap.mul ℤ (𝓞 𝔽) θ).charpoly.map (Int.castRingHom ℚ) =
      (LinearMap.mul ℚ 𝔽 (θ : 𝔽)).charpoly := by
  rw [← LinearMap.charpoly_toMatrix _ (RingOfIntegers.basis 𝔽),
    ← LinearMap.charpoly_toMatrix _ (integralBasis 𝔽), ← Matrix.charpoly_map]
  congr 1
  ext i j
  simp only [Matrix.map_apply, LinearMap.toMatrix_apply, LinearMap.mul_apply', integralBasis_apply]
  rw [show (θ : 𝔽) * algebraMap (𝓞 𝔽) 𝔽 (RingOfIntegers.basis 𝔽 j) =
      algebraMap (𝓞 𝔽) 𝔽 (θ * RingOfIntegers.basis 𝔽 j) by simp, integralBasis_repr_apply]
  simp

theorem w232303 (P : Nat.Primes) (θ : 𝓞 𝔽) (y : w637941 P)
    (hy : ((LinearMap.mul ℤ (𝓞 𝔽) θ).charpoly.map (Int.castRingHom (w637941 P))).IsRoot y)
    (hy' : ((LinearMap.mul ℤ (𝓞 𝔽) θ).charpoly.map (Int.castRingHom (w637941 P))).derivative.eval
        y ≠ 0) :
    (minpoly ℚ (θ : 𝔽)).natDegree = finrank ℚ 𝔽 := by
  obtain ⟨r, hr⟩ := w260497 (θ : 𝔽)
  set m := minpoly ℤ (θ : 𝔽)
  have w710219 : minpoly ℚ (θ : 𝔽) = m.map (Int.castRingHom ℚ) := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (RingOfIntegers.isIntegral_coe θ)]
    rfl
  have hχ : (LinearMap.mul ℤ (𝓞 𝔽) θ).charpoly = m ^ r := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) (RingHom.injective_int _)
    rw [w903677, hr, w710219, Polynomial.map_pow]
  rw [hχ, Polynomial.map_pow] at hy hy'
  set w841755 := m.map (Int.castRingHom (w637941 P))
  have hr1 : r = 1 := by
    rcases Nat.lt_or_ge r 2 with h | h
    · interval_cases r
      · simp at hy
      · rfl
    · exfalso
      apply hy'
      have w508645 : w841755.eval y = 0 := by
        rw [IsRoot, eval_pow] at hy
        exact pow_eq_zero_iff (by omega) |>.mp hy
      obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
      simp [derivative_pow, w508645]
  subst hr1
  rw [← LinearMap.charpoly_natDegree (LinearMap.mul ℚ 𝔽 (θ : 𝔽)), hr, pow_one]

end w439130.w906888

end

noncomputable section
namespace w439130.w906888
open w357961 NumberField Module Polynomial

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]

private lemma w487136 (P : Nat.Primes) : CharZero (v608917 P) := by
  refine ⟨fun m n h => ?_⟩
  have hf : Function.Injective (WittVector.map (algebraMap (ZMod P) _) : WittVector P (ZMod P) →
      v608917 P) :=
    WittVector.map_injective _ (algebraMap (ZMod P) _).injective
  apply Nat.cast_injective (R := ℤ_[(P : ℕ)])
  apply (WittVector.equiv (P : ℕ)).symm.injective
  apply hf
  simpa only [map_natCast] using h

private lemma w022154 (θ : 𝓞 𝔽) (hθ : (minpoly ℚ (θ : 𝔽)).natDegree = finrank ℚ 𝔽) :
    (LinearMap.mul ℤ (𝓞 𝔽) θ).charpoly.map (algebraMap ℤ ℚ) = minpoly ℚ (θ : 𝔽) := by
  set χ := (LinearMap.mul ℤ (𝓞 𝔽) θ).charpoly with w153302
  have hχ : χ.Monic := LinearMap.charpoly_monic _
  have w432456 : aeval θ χ = 0 := by
    have h := LinearMap.aeval_self_charpoly (LinearMap.mul ℤ (𝓞 𝔽) θ)
    have h' : Algebra.lmul ℤ (𝓞 𝔽) (aeval θ χ) = 0 := by
      rw [← aeval_algHom_apply]
      exact h
    simpa using congrArg (fun g => g 1) h'
  have hint : IsIntegral ℚ (θ : 𝔽) := Algebra.IsIntegral.isIntegral _
  refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) (hχ.map _) ?_ ?_
  · apply minpoly.dvd
    rw [aeval_map_algebraMap, aeval_algebraMap_apply, w432456, map_zero]
  · rw [hχ.natDegree_map, LinearMap.charpoly_natDegree, RingOfIntegers.rank, hθ]

theorem w180630 (P : Nat.Primes) (θ : 𝓞 𝔽)
    (hθ : (minpoly ℚ (θ : 𝔽)).natDegree = finrank ℚ 𝔽)
    (β : v608917 P) (hβ : aeval β (LinearMap.mul ℤ (𝓞 𝔽) θ).charpoly = 0) : ∃ τ : 𝓞 𝔽 →+* v608917 P,
        τ θ = β := by
  have := w487136 P
  let L := FractionRing (v608917 P)
  have hint : IsIntegral ℚ (θ : 𝔽) := Algebra.IsIntegral.isIntegral _
  have htop : Algebra.adjoin ℚ {(θ : 𝔽)} = ⊤ := by
    have h1 : IntermediateField.adjoin ℚ {(θ : 𝔽)} = ⊤ :=
      (Field.primitive_element_iff_minpoly_natDegree_eq ℚ (θ : 𝔽)).2 hθ
    rw [← IntermediateField.adjoin_toSubalgebra, h1, IntermediateField.top_toSubalgebra]
  let pb := PowerBasis.ofAdjoinEqTop' hint htop
  have hgen : pb.gen = θ := PowerBasis.ofAdjoinEqTop'_gen hint htop
  have w859765 : aeval (algebraMap (v608917 P) L β) (minpoly ℚ pb.gen) = 0 := by
    rw [hgen, ← w022154 θ hθ, aeval_def, eval₂_map,
      Subsingleton.elim ((algebraMap ℚ L).comp (algebraMap ℤ ℚ)) (algebraMap ℤ L), ← aeval_def,
      aeval_algebraMap_apply, hβ, map_zero]
  let φ : 𝔽 →ₐ[ℚ] L := pb.lift _ w859765
  have w543679 : φ θ = algebraMap (v608917 P) L β := by
    rw [← hgen]
    exact pb.lift_gen _ w859765
  have hmem : ∀ x : 𝓞 𝔽, ∃ w : v608917 P, algebraMap (v608917 P) L w = φ x := by
    intro x
    obtain ⟨p, hp, hpx⟩ := RingOfIntegers.isIntegral_coe x
    refine IsIntegrallyClosed.isIntegral_iff.mp ⟨p.map (Int.castRingHom (v608917 P)), hp.map _, ?_⟩
    have h := Polynomial.hom_eval₂ p (algebraMap ℤ 𝔽) (φ : 𝔽 →+* L) (x : 𝔽)
    rw [hpx, map_zero] at h
    rw [eval₂_map, Subsingleton.elim ((algebraMap (v608917 P) L).comp (Int.castRingHom (v608917 P)))
      ((φ : 𝔽 →+* L).comp (algebraMap ℤ 𝔽))]
    exact h.symm
  choose g hg using hmem
  have inj := IsFractionRing.injective (v608917 P) L
  refine ⟨{ toFun := g,
             map_one' := inj (by rw [hg]; simp),
             map_mul' := fun x y => inj (by rw [map_mul, hg, hg, hg]; simp),
             map_zero' := inj (by rw [hg]; simp),
             map_add' := fun x y => inj (by rw [map_add, hg, hg, hg]; simp) }, inj ?_⟩
  change algebraMap (v608917 P) L (g θ) = _
  rw [hg, w543679]

end w439130.w906888

end

noncomputable section
namespace w439130.w906888
open w357961 NumberField Module Polynomial

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]

omit [NumberField 𝔽] in
theorem w716502 (P : Nat.Primes) (φ ψ : 𝓞 𝔽 →+* w637941 P) (J : Ideal (𝓞 𝔽)) (θ : 𝓞 𝔽)
    (w513829 : Ideal.span {((P : ℕ) : 𝓞 𝔽)} = RingHom.ker ψ * J) (hθ : θ ∈ J) (w653527 : ψ θ ≠ 0)
    (hgen : ∀ x, ∃ q : ℤ[X], ψ x = ψ (aeval θ q)) (h : φ θ = ψ θ) : φ = ψ := by
  have hP : φ ((P : ℕ) : 𝓞 𝔽) = 0 := by
    rw [map_natCast]
    exact CharP.cast_eq_zero (w637941 P) (P : ℕ)
  have hprime : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  have w477261 : Ideal.span {((P : ℕ) : 𝓞 𝔽)} ≤ RingHom.ker φ := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact (RingHom.mem_ker).2 hP
  rw [w513829, hprime.mul_le] at w477261
  have hle : RingHom.ker ψ ≤ RingHom.ker φ := by
    rcases w477261 with h1 | h2
    · exact h1
    · exact absurd (h ▸ (RingHom.mem_ker).1 (h2 hθ)).symm (Ne.symm w653527)
  have hcomm : ∀ q : ℤ[X], φ (aeval θ q) = ψ (aeval θ q) := by
    intro q
    rw [show φ (aeval θ q) = φ.toIntAlgHom (aeval θ q) from rfl,
      ← aeval_algHom_apply, show ψ (aeval θ q) = ψ.toIntAlgHom (aeval θ q) from rfl,
      ← aeval_algHom_apply]
    exact congrArg (fun t => aeval t q) h
  ext x
  obtain ⟨q, hq⟩ := hgen x
  have hmem : x - aeval θ q ∈ RingHom.ker φ :=
      hle ((RingHom.mem_ker).2 (by rw [map_sub, hq, sub_self]))
  rw [RingHom.mem_ker, map_sub, sub_eq_zero] at hmem
  rw [hmem, hcomm, hq]

end w439130.w906888

end

noncomputable section
namespace w439130.w906888
open w357961 NumberField Module Polynomial

theorem w688988 : w699353 := by
  intro 𝔽 _ _ P ψ hP
  obtain ⟨J, θ, w513829, w520174, hθ, w653527, hgen⟩ := w736489 P ψ hP
  obtain ⟨hr, hd⟩ := w872043 P ψ J θ w513829 w520174 hθ w653527 hgen
  obtain ⟨β, hβ, w814361⟩ := w561361 P _ (LinearMap.charpoly_monic _) (ψ θ) hr hd
  obtain ⟨τ, hτ⟩ := w180630 P θ (w232303 P θ (ψ θ) hr hd) β hβ
  refine ⟨τ, w716502 P _ ψ J θ w513829 hθ w653527 hgen ?_⟩
  change (τ θ).coeff 0 = ψ θ
  rw [hτ, w814361]

end w439130.w906888

end

noncomputable section
namespace w439130.w906888
open w357961 NumberField Module Polynomial

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]

theorem w883866 (P : Nat.Primes) (s : Finset (𝓞 𝔽 →+* v608917 P)) : s.card ≤
    finrank ℚ 𝔽 := by
  have e : (𝓞 𝔽 →+* v608917 P) ≃ (𝓞 𝔽 →ₐ[ℤ] v608917 P) := RingHom.equivIntAlgHom _ _
  have : Finite (𝓞 𝔽 →+* v608917 P) := Finite.of_equiv _ e.symm
  calc s.card ≤ Nat.card (𝓞 𝔽 →+* v608917 P) :=
        (Nat.card_eq_finsetCard s).symm.trans_le (Finite.card_subtype_le _)
    _ = Nat.card (𝓞 𝔽 →ₐ[ℤ] v608917 P) := Nat.card_congr e
    _ ≤ finrank ℤ (𝓞 𝔽) := card_algHom_le_finrank ℤ (𝓞 𝔽) (v608917 P)
    _ = finrank ℚ 𝔽 := RingOfIntegers.rank 𝔽

end w439130.w906888

end

noncomputable section
namespace w439130.w906888
open w357961 NumberField Module Polynomial

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]

theorem w808876 (P : Nat.Primes) (𝔭 : Ideal (𝓞 𝔽)) (s : Finset (𝓞 𝔽 →+* w637941 P))
    (hs : ∀ ψ ∈ s, RingHom.ker ψ = 𝔭) : (P : ℕ) ^ s.card ∣ Ideal.absNorm 𝔭 := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨w652736, w807459⟩
  · simp
  have hPf : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hle : ∀ ψ ∈ s, 𝔭 ≤ RingHom.ker ψ := fun ψ hψ => (hs ψ hψ).ge
  set g₀ : 𝓞 𝔽 ⧸ 𝔭 →+* w637941 P := Ideal.Quotient.lift 𝔭 w652736 (fun a ha => hle w652736 w807459 ha)
  have w145106 : Function.Injective g₀ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.eq_zero_iff_mem, ← hs w652736 w807459]
    exact hx
  have hchar : CharP (𝓞 𝔽 ⧸ 𝔭) (P : ℕ) := ⟨fun x => by
    rw [← map_eq_zero_iff g₀ w145106, map_natCast, CharP.cast_eq_zero_iff (w637941 P) (P : ℕ)]⟩
  have w224487 : ((P : ℕ) : 𝓞 𝔽) ∈ 𝔭 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, CharP.cast_eq_zero]
  have w713276 : 𝔭 ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot, Nat.cast_eq_zero] at w224487
    exact P.2.ne_zero w224487
  have hnorm : Ideal.absNorm 𝔭 = Nat.card (𝓞 𝔽 ⧸ 𝔭) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have : Finite (𝓞 𝔽 ⧸ 𝔭) := Nat.finite_of_card_ne_zero (by
    rw [← hnorm]; exact (Ideal.absNorm_eq_zero_iff).not.mpr w713276)
  let : Algebra (ZMod (P : ℕ)) (𝓞 𝔽 ⧸ 𝔭) := (ZMod.castHom dvd_rfl (𝓞 𝔽 ⧸ 𝔭)).toAlgebra
  have : Module.Finite (ZMod (P : ℕ)) (𝓞 𝔽 ⧸ 𝔭) := Module.Finite.of_finite
  let F : s → (𝓞 𝔽 ⧸ 𝔭) →ₐ[ZMod (P : ℕ)] w637941 P := fun ψ =>
    { Ideal.Quotient.lift 𝔭 ψ.1 (fun a ha => hle ψ.1 ψ.2 ha) with
      commutes' := fun r => RingHom.congr_fun (RingHom.ext_zmod
        ((Ideal.Quotient.lift 𝔭 ψ.1 (fun a ha => hle ψ.1 ψ.2 ha)).comp
          (algebraMap (ZMod (P : ℕ)) (𝓞 𝔽 ⧸ 𝔭))) (algebraMap (ZMod (P : ℕ)) (w637941 P))) r }
  have hF : Function.Injective F := by
    intro ψ φ h
    apply Subtype.ext
    ext a
    have := congrArg (fun f : (𝓞 𝔽 ⧸ 𝔭) →ₐ[ZMod (P : ℕ)] w637941 P => f (Ideal.Quotient.mk 𝔭 a)) h
    exact this
  have hcard : s.card ≤ Module.finrank (ZMod (P : ℕ)) (𝓞 𝔽 ⧸ 𝔭) := by
    rw [← Nat.card_eq_finsetCard]
    exact (Nat.card_le_card_of_injective F hF).trans (card_algHom_le_finrank _ _ _)
  rw [hnorm, Module.natCard_eq_pow_finrank (K := ZMod (P : ℕ)), Nat.card_zmod]
  exact Nat.pow_dvd_pow _ hcard

end w439130.w906888

end

noncomputable section
namespace w439130.w906888
open w357961 NumberField Module Polynomial

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]

omit [NumberField 𝔽] in
private lemma w952923 (P : Nat.Primes) (τ : 𝓞 𝔽 →+* v608917 P) (a : 𝓞 𝔽)
    (h : ¬ IsUnit (τ a)) : Pair.v163401 ⟨P, τ⟩ a = 0 := by
  by_contra h'
  exact h (WittVector.isUnit_of_coeff_zero_ne_zero (τ a) (by simpa [Pair.v163401] using h'))

theorem w319853 (prime : w112421) (P : Nat.Primes) (a : 𝓞 𝔽)
    (s : Finset (𝓞 𝔽 →+* v608917 P))
    (ha : a ≠ 0) (hs : ∀ τ ∈ s, ¬ IsUnit (τ a)) : s.card ≤ padicValInt P (Algebra.norm ℤ a) := by
  classical
  let ψ : (𝓞 𝔽 →+* v608917 P) → (𝓞 𝔽 →+* w637941 P) := fun τ => Pair.v163401 ⟨P, τ⟩
  have hinj : Set.InjOn ψ s := fun τ _ τ' _ h => (prime 𝔽 P).2 τ τ' fun x => by
    simpa [ψ, Pair.v163401] using congrArg (fun f => f x) h
  let K := s.image fun τ => RingHom.ker (ψ τ)
  have hmem : ∀ 𝔭 ∈ K, a ∈ 𝔭 ∧ Prime 𝔭 := by
    intro 𝔭 w233979
    obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 w233979
    have w288061 : a ∈ RingHom.ker (ψ τ) := RingHom.mem_ker.2
        (w952923 P τ a (hs τ hτ))
    refine ⟨w288061, Ideal.prime_of_isPrime ?_ (RingHom.ker_isPrime _)⟩
    intro hbot
    rw [hbot, Ideal.mem_bot] at w288061
    exact ha w288061
  have hcard : s.card = ∑ 𝔭 ∈ K, (s.filter fun τ => RingHom.ker (ψ τ) = 𝔭).card :=
    Finset.card_eq_sum_card_image _ s
  have w157548 : ∀ 𝔭 ∈ K, (P : ℕ) ^ (s.filter fun τ => RingHom.ker (ψ τ) = 𝔭).card ∣
      Ideal.absNorm 𝔭 := by
    intro 𝔭 _
    have h := w808876 P 𝔭 ((s.filter fun τ => RingHom.ker (ψ τ) = 𝔭).image ψ) (by
      intro φ hφ
      obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 hφ
      exact (Finset.mem_filter.1 hτ).2)
    rwa [Finset.card_image_of_injOn (hinj.mono fun τ hτ => (Finset.mem_filter.1 hτ).1)] at h
  have w728137 : ∏ 𝔭 ∈ K, 𝔭 ∣ Ideal.span {a} :=
    Finset.prod_primes_dvd _ (fun 𝔭 h => (hmem 𝔭 h).2)
      fun 𝔭 h => Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 (hmem 𝔭 h).1)
  have hnorm : (P : ℕ) ^ s.card ∣ (Algebra.norm ℤ a).natAbs := by
    rw [hcard, ← Finset.prod_pow_eq_pow_sum, ← Ideal.absNorm_span_singleton]
    refine (Finset.prod_dvd_prod_of_dvd _ _ w157548).trans ?_
    rw [← map_prod]
    exact map_dvd Ideal.absNorm w728137
  have w713276 : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  exact ((padicValInt_dvd_iff s.card _).1
      (Int.natCast_dvd.2 (by simpa using hnorm))).resolve_left w713276

end w439130.w906888

end

noncomputable section
namespace w439130.w906888
open w357961 NumberField Module Polynomial

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]

private lemma w154985 (P : Nat.Primes) :
    ((P : ℕ) : ℤ) ^ (∑ q ∈ IsDedekindDomain.primesOverFinset (Ideal.span {((P : ℕ) : ℤ)}) (𝓞 𝔽),
      q.inertiaDeg ℤ * (q.ramificationIdx ℤ - 1)) ∣ discr 𝔽 := by
  set p : Ideal ℤ := Ideal.span {((P : ℕ) : ℤ)} with w218842
  have hp0 : p ≠ ⊥ := by simpa [w218842] using P.2.ne_zero
  have w271331 : p.IsMaximal :=
    (Ideal.span_singleton_prime (by simpa using P.2.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp P.2) |>.isMaximal hp0
  have hmem : ∀ q ∈ IsDedekindDomain.primesOverFinset p (𝓞 𝔽), q.IsPrime ∧ q.LiesOver p :=
    fun q hq => (IsDedekindDomain.mem_primesOverFinset_iff hp0 (𝓞 𝔽)).mp hq
  have w713276 : ∀ q ∈ IsDedekindDomain.primesOverFinset p (𝓞 𝔽), q ≠ ⊥ := fun q hq => by
    obtain ⟨_, _⟩ := hmem q hq
    exact Ideal.ne_bot_of_liesOver_of_ne_bot hp0 q
  have hmax : ∀ q ∈ IsDedekindDomain.primesOverFinset p (𝓞 𝔽), q.IsMaximal := fun q hq =>
    (hmem q hq).1.isMaximal (w713276 q hq)
  have hdvd : ∏ q ∈ IsDedekindDomain.primesOverFinset p (𝓞 𝔽), q ^ (q.ramificationIdx ℤ - 1) ∣
      differentIdeal ℤ (𝓞 𝔽) := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro a ha b hb hab
      have := hmax a ha
      have := hmax b hb
      exact (Ideal.isCoprime_of_isMaximal hab).pow
    · intro q hq
      obtain ⟨_, _⟩ := hmem q hq
      refine pow_sub_one_dvd_differentIdeal ℤ q _ hp0 ?_
      rw [Ideal.dvd_iff_le, ← Ideal.ramificationIdx'_eq_ramificationIdx p q hp0]
      exact Ideal.le_pow_ramificationIdx'
  have hnorm := Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hdvd)
  rw [NumberField.absNorm_differentIdeal 𝔽 (𝓞 𝔽), map_prod] at hnorm
  rw [Finset.prod_congr rfl (g := fun q => (P : ℕ) ^ (q.inertiaDeg ℤ * (q.ramificationIdx ℤ - 1)))
    (fun q hq => by
      obtain ⟨_, hlo⟩ := hmem q hq
      have : q.LiesOver (Ideal.span {(((P : ℕ) : ℕ) : ℤ)}) := hlo
      rw [map_pow, ← Ideal.pow_inertiaDeg (P : ℕ) q, ← pow_mul]),
    Finset.prod_pow_eq_pow_sum] at hnorm
  exact_mod_cast Int.natCast_dvd.mpr hnorm

theorem w974569 (P : Nat.Primes) :
    ∑ q ∈ IsDedekindDomain.primesOverFinset (Ideal.span {((P : ℕ) : ℤ)}) (𝓞 𝔽),
      (if q.ramificationIdx ℤ = 1 then 0 else q.ramificationIdx ℤ * q.inertiaDeg ℤ) ≤
          2 * padicValInt P (discr 𝔽) := by
  set p : Ideal ℤ := Ideal.span {((P : ℕ) : ℤ)} with w218842
  have hp0 : p ≠ ⊥ := by simpa [w218842] using P.2.ne_zero
  have w271331 : p.IsMaximal :=
    (Ideal.span_singleton_prime (by simpa using P.2.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp P.2) |>.isMaximal hp0
  have hpS : p.map (algebraMap ℤ (𝓞 𝔽)) ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot hp0
  have w107972 : ∑ q ∈ IsDedekindDomain.primesOverFinset p (𝓞 𝔽),
      q.inertiaDeg ℤ * (q.ramificationIdx ℤ - 1) ≤ padicValInt P (discr 𝔽) := by
    have : Fact (P : ℕ).Prime := ⟨P.2⟩
    exact ((padicValInt_dvd_iff _ _).mp (w154985 P)).resolve_left
      (NumberField.discr_ne_zero 𝔽)
  refine le_trans (Finset.sum_le_sum fun q hq => ?_) ((Finset.mul_sum _ _ _).symm.le.trans
    (Nat.mul_le_mul_left 2 w107972))
  have : q.LiesOver p := ((IsDedekindDomain.mem_primesOverFinset_iff hp0 (𝓞 𝔽)).mp hq).2
  have he : q.ramificationIdx ℤ ≠ 0 := by
    rw [Ideal.IsDedekindDomain.ramificationIdx_eq_factors_count p q hpS]
    exact (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hq)).ne'
  generalize q.ramificationIdx ℤ = e at *
  split_ifs with h
  · exact Nat.zero_le _
  · obtain ⟨k, rfl⟩ : ∃ k, e = k + 2 := ⟨e - 2, by omega⟩
    rw [show k + 2 - 1 = k + 1 by omega]
    nlinarith [Nat.zero_le (k * q.inertiaDeg ℤ)]

end w439130.w906888

end
