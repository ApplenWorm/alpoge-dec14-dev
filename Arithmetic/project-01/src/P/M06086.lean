module
public import P.M53833
public import P.M69471
public import P.M84462
public import P.M99019
public import P.M15725

@[expose] public section

noncomputable section

namespace w439130.w611278.w561494

namespace w073935

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain IsLocalRing w681870 w681870.w042521

variable {L R : Type} [Field L] [CommRing R] [Algebra R L] {A : w864268 L} (𝒩 : w611878 A R)

theorem w560542 (z : 𝒩.left) :
    𝒩.left.fromSpecStalk z ≫ 𝒩.hom = Spec.map (w783205 𝒩 z) := by
  rw [← cancel_mono (Spec (.of R)).toSpecΓ, Category.assoc, Scheme.toSpecΓ_naturality,
    ← Category.assoc, Scheme.fromSpecStalk_toSpecΓ, ← SpecMap_ΓSpecIso_hom, ← Spec.map_comp,
    ← Spec.map_comp]
  simp [w783205]

theorem w270418 (z : 𝒩.left) (p : PrimeSpectrum (𝒩.left.presheaf.stalk z)) :
    (𝒩.hom (𝒩.left.fromSpecStalk z p)).asIdeal = p.asIdeal.comap (w783205 𝒩 z).hom := by
  show ((𝒩.left.fromSpecStalk z ≫ 𝒩.hom) p).asIdeal = _
  rw [w560542]
  rfl

end w073935

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain IsLocalRing w681870 w681870.w042521
  w073935

public theorem w451476 : w060708 := by
  intro _ K _ _ A 𝒩 w z hz hgen
  have h := w170248 𝒩 (IsFractionRing.injective (𝓞 K) K) z
  let φ := (w199089 𝒩 h).hom
  have hinj : Function.Injective φ := w238186 K (𝓞 K) A 𝒩 z h
  have hc (r : 𝓞 K) : φ ((w783205 𝒩 z).hom r) = algebraMap (𝓞 K) A.v777681 r := by
    rw [w026580 K (𝓞 K) A 𝒩 z h r, ← IsScalarTower.algebraMap_apply]
  let O : Subalgebra (𝓞 K) A.v777681 := { φ.range with algebraMap_mem' := fun c => ⟨_, hc c⟩ }
  have hmem (t : 𝒩.left.presheaf.stalk z) : φ t ∈ O := ⟨t, rfl⟩
  let g : 𝒩.left.presheaf.stalk z →+* O := φ.codRestrict O hmem
  have hg : Function.Bijective g :=
    ⟨fun a b hab => hinj (congrArg Subtype.val hab), fun ⟨_, t, ht⟩ => ⟨t, Subtype.ext ht⟩⟩
  let e : 𝒩.left.presheaf.stalk z ≃+* O := RingEquiv.ofBijective g hg
  have w783857 (r : 𝓞 K) : e ((w783205 𝒩 z).hom r) = algebraMap (𝓞 K) O r := Subtype.ext (hc r)
  haveI : IsLocalRing O := .of_surjective' g hg.2
  letI := v053626 𝒩 z
  obtain ⟨hE, w875129⟩ := w091503 K (𝓞 K) A 𝒩 z
  let eA : 𝒩.left.presheaf.stalk z ≃ₐ[𝓞 K] O := AlgEquiv.ofRingEquiv (f := e) w783857
  haveI w431747 : Algebra.EssFiniteType (𝓞 K) O := .of_surjective eA.toAlgHom eA.surjective
  haveI w538962 : Algebra.FormallySmooth (𝓞 K) O := .of_equiv eA
  have hmax : (maximalIdeal (𝒩.left.presheaf.stalk z)).comap (w783205 𝒩 z).hom = w.asIdeal := by
    have := w270418 𝒩 z (closedPoint _)
    rw [Scheme.fromSpecStalk_closedPoint, hz] at this
    exact this.symm
  have w322930 (r : 𝓞 K) (hr : r ∈ w.asIdeal) : algebraMap (𝓞 K) O r ∈ maximalIdeal O := by
    rw [← hmax, Ideal.mem_comap] at hr
    rw [← w783857, mem_maximalIdeal, mem_nonunits_iff, isUnit_map_iff]
    exact hr
  have w713276 : w.asIdeal.map (algebraMap (𝓞 K) O) ≠ ⊤ :=
    ne_top_of_le_ne_top (maximalIdeal.isMaximal O).ne_top (Ideal.map_le_iff_le_comap.mpr w322930)
  have w950038 : Function.Injective (algebraMap (𝓞 K) A.v777681) := by
    rw [IsScalarTower.algebraMap_eq (𝓞 K) K A.v777681]
    exact (algebraMap K _).injective.comp (IsFractionRing.injective (𝓞 K) K)
  obtain ⟨P, hP, w106157, w161318⟩ := w398652.w041001 w398652.w435770 (𝓞 K) A.v777681 O
    w.asIdeal w950038 w.isMaximal w.ne_bot (Ideal.finiteQuotientOfFreeOfNeBot w.asIdeal w.ne_bot) w538962 w431747 w713276
  have w022361 : P = maximalIdeal O := by
    refine le_antisymm (le_maximalIdeal hP.ne_top) fun x hx => ?_
    obtain ⟨s, rfl⟩ := e.surjective x
    let p : PrimeSpectrum (𝒩.left.presheaf.stalk z) := ⟨P.comap (e : 𝒩.left.presheaf.stalk z →+* O), Ideal.comap_isPrime _ _⟩
    have hpz : 𝒩.left.fromSpecStalk z p ⤳ z := by
      have : 𝒩.left.fromSpecStalk z p ∈ Set.range (𝒩.left.fromSpecStalk z) := ⟨p, rfl⟩
      rwa [Scheme.range_fromSpecStalk] at this
    have w683248 : 𝒩.hom (𝒩.left.fromSpecStalk z p) = 𝒩.hom z := by
      apply PrimeSpectrum.ext
      rw [w270418, hz, ← w106157, Ideal.comap_comap]
      congr 1
      exact RingHom.ext w783857
    have hyz : 𝒩.left.fromSpecStalk z p = 𝒩.left.fromSpecStalk z (closedPoint _) :=
      (hgen _ hpz w683248).trans Scheme.fromSpecStalk_closedPoint.symm
    have hp : P.comap (e : 𝒩.left.presheaf.stalk z →+* O) = maximalIdeal (𝒩.left.presheaf.stalk z) :=
      congrArg PrimeSpectrum.asIdeal ((𝒩.left.fromSpecStalk z).isEmbedding.injective hyz)
    have hs : s ∈ maximalIdeal (𝒩.left.presheaf.stalk z) := by
      rw [mem_maximalIdeal, mem_nonunits_iff, ← isUnit_map_iff e]
      exact hx
    rw [← hp] at hs
    exact hs
  subst w022361
  have w459090 : (maximalIdeal O).primeCompl ≤ IsUnit.submonoid O := fun x hx => by
    simpa [IsUnit.mem_submonoid_iff, Ideal.primeCompl, mem_maximalIdeal, mem_nonunits_iff] using hx
  let eL : O ≃ₐ[O] Localization.AtPrime (maximalIdeal O) := IsLocalization.atUnits O _ w459090
  haveI : ValuationRing O :=
    { cond' := fun a b => by
        obtain ⟨c, hc⟩ := PreValuationRing.cond' (eL a) (eL b)
        refine ⟨eL.symm c, ?_⟩
        rcases hc with hc | hc
        · left; apply eL.injective; simpa using hc
        · right; apply eL.injective; simpa using hc }
  haveI : IsFractionRing O A.v777681 := by
    refine (_root_.isLocalization_iff _ _).mpr ⟨?_, fun x => ?_, fun {a b} hab => ⟨1, ?_⟩⟩
    · rintro ⟨y, hy⟩
      exact IsUnit.mk0 _ fun h0 => nonZeroDivisors.ne_zero hy (Subtype.ext h0)
    · obtain ⟨a, b, hb, hab⟩ := w777838 K (𝓞 K) A 𝒩 z h x
      exact ⟨⟨g a, g b, mem_nonZeroDivisors_of_ne_zero fun h0 => hb (congrArg Subtype.val h0)⟩, hab⟩
    · rw [Subtype.ext hab]
  have w107972 (x : A.v777681) : x ∈ O ∨ x⁻¹ ∈ O := by
    rcases ValuationRing.isInteger_or_isInteger O x with ⟨y, hy⟩ | ⟨y, hy⟩
    · left; rw [← hy]; exact y.2
    · right; rw [← hy]; exact y.2
  let V : ValuationSubring K :=
    { O.toSubring.comap (algebraMap K A.v777681) with
      mem_or_inv_mem' := fun c => by
        change algebraMap K A.v777681 c ∈ O ∨ algebraMap K A.v777681 c⁻¹ ∈ O
        rw [map_inv₀]
        exact w107972 _ }
  have hV : ∀ c : K, c ∈ V ↔ w.valuation K c ≤ 1 := by
    refine w398652.w968185 K w V (fun r => ?_) fun r hr x hx hrx => ?_
    · change algebraMap K A.v777681 (algebraMap (𝓞 K) K r) ∈ O
      rw [← IsScalarTower.algebraMap_apply]
      exact O.algebraMap_mem r
    · have hx' : algebraMap K A.v777681 x ∈ O := hx
      refine w322930 r hr (isUnit_iff_exists_inv.mpr ⟨⟨_, hx'⟩, Subtype.ext ?_⟩)
      change algebraMap (𝓞 K) A.v777681 r * algebraMap K A.v777681 x = 1
      rw [IsScalarTower.algebraMap_apply (𝓞 K) K, ← map_mul,
        show algebraMap (𝓞 K) K r * x = 1 from hrx, map_one]
  refine ⟨O, ?_, ⟨w107972, w431747, w538962⟩, hV⟩
  rw [w858741 𝒩 h]
  rfl

end w439130.w611278.w561494
