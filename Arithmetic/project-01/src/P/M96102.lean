import P.M77827
import P.M02018

set_option autoImplicit false
noncomputable section

open Module NumberField IsDedekindDomain w341306

namespace w675311.L.w881752
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]

section
variable {y : L} (hy : ∀ z : L, IsIntegral ℤ z → IsIntegral ℤ (∑ σ : L ≃ₐ[K] L, σ (z * y)))
include hy

omit [IsGalois K L] in
theorem v757872 (O : ValuationSubring L) (hI : ∀ σ : L ≃ₐ[K] L, w827422 O σ → σ = 1) : y ∈ O := by
  have hi : ∀ (σ : L ≃ₐ[K] L) (z : 𝓞 L), IsIntegral ℤ (σ z) := fun σ z =>
    z.isIntegral_coe.map (σ : L →+* L).toIntAlgHom
  let ι : (L ≃ₐ[K] L) → 𝓞 L →+* O := fun σ => ((σ : L →+* L).comp (algebraMap (𝓞 L) L)).codRestrict O fun z =>
    w355143.v509008 O (hi σ z)
  let χ : (L ≃ₐ[K] L) → 𝓞 L →* IsLocalRing.ResidueField O := fun σ => ((IsLocalRing.residue O).comp (ι σ) : 𝓞 L →+* _)
  have hz : ∀ a : O, IsLocalRing.residue O a = 0 ↔ O.valuation (a : L) < 1 := fun a =>
    (IsLocalRing.residue_eq_zero_iff a).trans (O.valuation_lt_one_iff a)
  have hχ : Function.Injective χ := fun σ τ h => by
    have h1 := hI (τ.symm.trans σ) (w355143.w967193 O (τ.symm.trans σ).toRingEquiv fun z => by
      have h2 : IsLocalRing.residue O (ι σ ⟨_, hi τ.symm z⟩) = IsLocalRing.residue O (ι τ ⟨_, hi τ.symm z⟩) :=
        DFunLike.congr_fun h ⟨_, hi τ.symm z⟩
      rw [← sub_eq_zero, ← map_sub, hz] at h2
      have h3 : O.valuation (σ (τ.symm z) - τ (τ.symm z)) < 1 := h2
      rwa [τ.apply_symm_apply] at h3)
    refine AlgEquiv.ext fun x => ?_
    have h4 : σ (τ.symm (τ x)) = τ x := AlgEquiv.congr_fun h1 (τ x)
    rwa [τ.symm_apply_apply] at h4
  obtain ⟨σ₀, h0⟩ := Finite.exists_max fun σ : L ≃ₐ[K] L => O.valuation (σ y)
  refine (O.valuation_le_one_iff y).1 (le_trans (h0 1) (not_lt.1 fun h1 => ?_))
  have hp := zero_lt_one.trans h1
  have w713276 : σ₀ y ≠ 0 := O.valuation.pos_iff.1 hp
  let c : (L ≃ₐ[K] L) → O := fun σ => ⟨σ y / σ₀ y, (O.valuation_le_one_iff _).1 (by
    rw [map_div₀]
    exact (div_le_one₀ hp).2 (h0 σ))⟩
  have h2 := Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom (𝓞 L) (IsLocalRing.ResidueField O)).comp χ hχ)
    (fun σ => IsLocalRing.residue O (c σ)) (funext fun z => by
      have h4 : ((∑ σ, c σ * ι σ z : O) : L) = (∑ σ : L ≃ₐ[K] L, σ (z * y)) / σ₀ y := by
        rw [Finset.sum_div, AddSubmonoidClass.coe_finsetSum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        show σ y / σ₀ y * σ z = _
        rw [map_mul]
        ring
      have h5 : IsLocalRing.residue O (∑ σ, c σ * ι σ z) = 0 := by
        rw [hz, h4, map_div₀, div_lt_one₀ hp]
        exact ((O.valuation_le_one_iff _).2 (w355143.v509008 O (hy z z.isIntegral_coe))).trans_lt h1
      rw [map_sum] at h5
      rw [Finset.sum_apply]
      exact h5) σ₀
  have w911673 : O.valuation (σ₀ y / σ₀ y) < 1 := (hz _).1 h2
  rw [div_self w713276, map_one] at w911673
  exact lt_irrefl _ w911673

theorem v224196 {M : ℕ} (M0 : 0 < M) (hI : ∀ O : ValuationSubring L, (M : L)⁻¹ ∈ O → ∀ σ : L ≃ₐ[K] L, w827422 O σ → σ = 1) :
    ((finrank K L * M : ℕ) : L) * y ∈ (algebraMap (𝓞 L) L).range := by
  refine HeightOneSpectrum.mem_integers_of_valuation_le_one L _ fun v => not_lt.1 fun c => ?_
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = finrank K L * M := ⟨_, rfl⟩
  have q0 : q ≠ 0 := hq ▸ (Nat.mul_pos finrank_pos M0).ne'
  have w087246 : (q : L) ≠ 0 := Nat.cast_ne_zero.2 q0
  rw [← hq] at c
  let O := (v.valuation L).valuationSubring
  have w830720 : (M : L)⁻¹ ∉ O := fun m => c.not_ge (O.mul_mem _ _ (natCast_mem O q) (v757872 hy O (hI O m)))
  have w253539 : y ≠ 0 := fun z => by simp [z] at c
  obtain ⟨s, d, u⟩ := v.exists_primeCompl_mul_eq_of_integer ((q : L) * y)⁻¹ (by
    rw [map_inv₀]; exact inv_le_one_of_one_le₀ c.le)
  let J : Ideal (𝓞 L) :=
    { carrier := {x | ∀ z : L, IsIntegral ℤ z → ∑ σ : L ≃ₐ[K] L, σ (z * algebraMap (𝓞 L) L x / q) ∈ O}
      add_mem' := fun f g z i => by
        simp only [map_add, mul_add, add_div, Finset.sum_add_distrib]
        exact add_mem (f z i) (g z i)
      zero_mem' := fun z _ => by simp
      smul_mem' := fun c x f z i => by
        rw [smul_eq_mul, map_mul, ← mul_assoc]
        exact f _ (i.mul c.isIntegral_coe) }
  obtain ⟨Q, hQ, l, w732350⟩ := J.exists_le_prime_disjoint
    ((v.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L))).primeCompl.map (algebraMap (𝓞 K) (𝓞 L))) (Set.disjoint_left.2 (by
      rintro _ m ⟨a, n, rfl⟩
      have e : algebraMap (𝓞 L) L (algebraMap (𝓞 K) (𝓞 L) a) = algebraMap K L a := rfl
      have v1 : v.valuation L (algebraMap K L a) = 1 := e ▸ v.valuation_eq_one_iff_notMem.2 n
      have := m 1 isIntegral_one
      simp only [one_mul, e, map_div₀, map_natCast, AlgEquiv.commutes, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank] at this
      rw [hq, Nat.cast_mul, ← mul_div_assoc, mul_div_mul_left _ _ (Nat.cast_ne_zero.2 finrank_pos.ne'), div_eq_mul_inv,
        Valuation.mem_valuationSubring_iff, map_mul, v1, one_mul] at this
      exact w830720 this))
  have w246276 : (q : 𝓞 L) ∈ J := fun z i => by
    rw [map_natCast, mul_div_cancel_right₀ _ w087246]
    exact sum_mem fun σ _ => w355143.v509008 O (i.map (σ : L →+* L).toIntAlgHom)
  have eq : Q.comap (algebraMap (𝓞 K) (𝓞 L)) = v.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) :=
    (Ring.DimensionLEOne.maximalOfPrime (fun z => Nat.cast_ne_zero.2 q0 (Ideal.mem_bot.1 (z.le (show (q : 𝓞 K) ∈ _ from
      Ideal.mem_comap.2 (by rw [map_natCast]; exact l w246276))))) inferInstance).eq_of_le (Ideal.comap_ne_top _ v.isPrime.ne_top)
      fun a m => by_contra fun n => Set.disjoint_left.1 w732350 m ⟨a, n, rfl⟩
  obtain ⟨σ, hσ⟩ := Ideal.exists_comap_galRestrict_eq (𝓞 K) K L (𝓞 L) (p := v.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)))
    ⟨hQ, ⟨eq.symm⟩⟩ ⟨v.isPrime, ⟨rfl⟩⟩
  refine d.2 (hσ.le (l fun z i => ?_))
  have w : algebraMap (𝓞 L) L s * y = algebraMap (𝓞 L) L d / q := by
    rw [← u]
    field_simp
  have e : σ (σ.symm z * algebraMap (𝓞 L) L s * y) = z * σ (algebraMap (𝓞 L) L d) / q := by
    rw [mul_assoc, w, map_mul, map_div₀, map_natCast, mul_div_assoc, σ.apply_symm_apply]
  have : ∑ τ : L ≃ₐ[K] L, τ (σ.symm z * algebraMap (𝓞 L) L s * y) ∈ O :=
    w355143.v509008 O (hy _ ((i.map (σ.symm : L →+* L).toIntAlgHom).mul s.isIntegral_coe))
  rw [← Equiv.sum_comp (Equiv.mulRight σ)] at this
  simp only [Equiv.coe_mulRight, AlgEquiv.mul_apply, e, ← algebraMap_galRestrict_apply (𝓞 K) σ d.1] at this
  exact this

end

theorem w739387 {M : ℕ} (M0 : 0 < M) (hI : ∀ O : ValuationSubring L, (M : L)⁻¹ ∈ O → ∀ σ : L ≃ₐ[K] L, w827422 O σ → σ = 1) :
    (discr L).natAbs ≤ (discr K).natAbs ^ finrank K L * (finrank K L * M) ^ finrank ℚ L := by
  have m : ((finrank K L * M : ℕ) : 𝓞 L) ∈ differentIdeal (𝓞 K) (𝓞 L) := by
    have : ((finrank K L * M : ℕ) : L) ∈ IsLocalization.coeSubmodule L (differentIdeal (𝓞 K) (𝓞 L)) := by
      rw [coeSubmodule_differentIdeal (𝓞 K) K, Submodule.mem_div_iff_forall_mul_mem]
      refine fun y h => Submodule.mem_one.2 (v224196 (fun z i => ?_) M0 hI)
      obtain ⟨t, e⟩ := Submodule.mem_traceDual.1 h z (Submodule.mem_one.2 ⟨⟨z, i⟩, rfl⟩)
      rw [← trace_eq_sum_automorphisms, mul_comm, ← Algebra.traceForm_apply, ← e]
      exact t.isIntegral_coe.map (algebraMap K L).toIntAlgHom
    obtain ⟨x, a, e⟩ := (IsLocalization.mem_coeSubmodule _ _).1 this
    rwa [← IsFractionRing.injective (𝓞 L) L (e.trans (map_natCast _ _).symm)]
  have n := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 m)
  rw [Ideal.absNorm_span_singleton, ← map_natCast (algebraMap ℤ (𝓞 L)), Algebra.norm_algebraMap, RingOfIntegers.rank,
    Int.natAbs_pow, Int.natAbs_natCast] at n
  rw [natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) L (𝓞 L), mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.le_of_dvd (pow_pos (Nat.mul_pos finrank_pos M0) _) n)

open IntermediateField Polynomial w675311.C.w116260 in
theorem v044035 (hull : v212767) {Ω : Type} [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (s : ℕ) {M : ℕ} (p : 0 < M) :
    ∃ T : Finset (IntermediateField K Ω), (T.card : ℝ) ≤ (2 * M * |(discr K : ℝ)|) ^ (2 * finrank ℚ K) ^
      ((1 + s.factorial + 2 + 1) * 4) ∧ ∀ E : IntermediateField K Ω, Module.rank K E ≤ s →
        (∀ y ∈ E, w581013 {(M : K)⁻¹} y) → E ∈ T := by
  classical
  have := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have w109557 := Int.natAbs_pos.2 (discr_ne_zero K)
  have n : 0 < M * (discr K).natAbs := Nat.mul_pos p w109557
  have r1 : 1 ≤ finrank ℚ K := finrank_pos
  have r2 : 2 ≤ 2 * finrank ℚ K := by omega
  obtain ⟨R, hR⟩ : ∃ R, R = finrank ℚ K * s.factorial := ⟨_, rfl⟩
  obtain ⟨T, c, t⟩ := w361913 (Ω := Ω) R ((R * (M * (discr K).natAbs)) ^ R * 2 ^ R)
  refine ⟨T.image fun a => K⟮a⟯, ?_, fun E r u => ?_⟩
  · rw [← Int.cast_abs, ← Nat.cast_natAbs, mul_assoc]
    exact_mod_cast Finset.card_image_le.trans (c.trans ((v952775 _ n).trans (Nat.pow_le_pow_right (by omega)
      (hR ▸ v132881.w857491 (v132881.ad r2 (v132881.v665522 (v132881.v153280 _) (v132881.v015092 r2 _)) (v132881.v015092 r2 2)) 4))))
  have : Module.Finite K E := Module.rank_lt_aleph0_iff.1 (r.trans_lt Cardinal.natCast_lt_aleph0)
  have := NumberField.of_module_finite K E
  have d : finrank ℚ E ≤ R := hR ▸ (finrank_mul_finrank ℚ K E).ge.trans
    (Nat.mul_le_mul_left _ ((finrank_le_of_rank_le r).trans s.self_le_factorial))
  obtain ⟨y, g⟩ := Field.exists_primitive_element ℚ E
  obtain ⟨F, h1, h2, h3, h4, -, h5⟩ := hull K Ω _ {(y : Ω)} fun z hz => Finset.mem_singleton.1 hz ▸ u y y.2
  have := NumberField.of_module_finite K F
  have m : algebraMap E Ω y ∈ F := h1.ge (subset_adjoin K _ (Set.mem_iUnion₂.2 ⟨y, Finset.mem_singleton_self _,
    mem_rootSet.2 ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral _), minpoly.aeval K _⟩⟩))
  rw [Finset.prod_singleton, show minpoly K (y : Ω) = minpoly K y from minpoly.algHom_eq E.val E.val.injective y] at h4
  have f1 := h4.trans (Nat.factorial_le ((minpoly.natDegree_le y).trans (finrank_le_of_rank_le r)))
  have f2 : finrank ℚ F ≤ R := hR ▸ (finrank_mul_finrank ℚ K F).ge.trans (Nat.mul_le_mul_left _ f1)
  have w207706 : finrank K F ≤ R := hR ▸ f1.trans (Nat.le_mul_of_pos_left _ r1)
  have w669257 : 0 < R := finrank_pos.trans_le w207706
  have w506766 := (w739387 (K := K) (L := F) p fun O o => h5 O fun t ht => by
    rwa [Set.mem_singleton_iff.1 ht, map_inv₀, map_natCast]).trans (Nat.mul_le_mul (Nat.pow_le_pow_right w109557 w207706)
      ((Nat.pow_le_pow_left (Nat.mul_le_mul_right M w207706) _).trans (Nat.pow_le_pow_right (Nat.mul_pos w669257 p) f2)))
  rw [← mul_pow, mul_comm, mul_assoc] at w506766
  have w544493 : |discr E| ≤ ((R * (M * (discr K).natAbs)) ^ R : ℕ) := by
    let _ := ((algebraMap E Ω).codRestrict F (gen _ g (S := F.toSubfield) m)).toAlgebra
    refine (Int.le_of_dvd (abs_pos.2 (discr_ne_zero F)) ((abs_dvd_abs _ _).2 (discr_dvd_discr E F))).trans ?_
    rw [Int.abs_eq_natAbs]
    exact Int.ofNat_le.2 w506766
  obtain ⟨a, g, b⟩ := v418731 w544493 d
  exact Finset.mem_image.2 ⟨_, t E (algebraMap E Ω) a d b, le_antisymm (adjoin_simple_le_iff.2 (a : E).2) fun z m =>
    gen (algebraMap E Ω) g (S := K⟮algebraMap E Ω a⟯.toSubfield) (mem_adjoin_simple_self K _) ⟨z, m⟩⟩

end w675311.L.w881752
