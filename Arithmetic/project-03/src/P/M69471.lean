module
public import P.M70173
public import P.M40792
public import P.M11776
public import P.M23571

@[expose] public section

noncomputable section

namespace w439130.w611278.w681870

namespace w042521

open CategoryTheory AlgebraicGeometry Limits NumberField

variable {L R : Type} [Field L] [CommRing R] [Algebra R L] {A : w864268 L} (𝒩 : w611878 A R)

theorem w170248 [IsDomain R] (w333706 : Function.Injective (algebraMap R L)) (z : 𝒩.left) :
    w422649 𝒩 ⤳ z := by
  have : Smooth 𝒩.hom := 𝒩.smooth
  have hbot : (⊥ : PrimeSpectrum R) ⤳ 𝒩.hom z := (PrimeSpectrum.le_iff_specializes _ _).mp bot_le
  obtain ⟨z', w731401, hz'⟩ := Flat.generalizingMap 𝒩.hom hbot
  let η : Spec (.of L) := (⊥ : PrimeSpectrum L)
  have hη : Spec.map (CommRingCat.ofHom (algebraMap R L)) η = 𝒩.hom z' := by
    rw [hz']
    apply PrimeSpectrum.ext
    exact Ideal.comap_bot_of_injective _ w333706
  obtain ⟨w, hw, -⟩ := Scheme.Pullback.exists_preimage_pullback z' η hη.symm
  let e := 𝒩.isPullback.isoPullback
  have hy : 𝒩.w630204 (e.inv w) = z' := by
    rw [← Scheme.Hom.comp_apply, IsPullback.isoPullback_inv_fst, hw]
  rw [← hy] at w731401
  exact ((genericPoint_specializes (e.inv w)).map 𝒩.w630204.continuous).trans w731401

theorem w858741 {z : 𝒩.left} (h : w422649 𝒩 ⤳ z) :
    𝒩.w461946 z = Set.range (w199089 𝒩 h).hom := by
  ext x
  constructor
  · rintro ⟨U, hz, w713276, s, rfl⟩
    exact ⟨_, w503651 𝒩 h U hz s⟩
  · rintro ⟨t, rfl⟩
    obtain ⟨U, hz, s, rfl⟩ := TopCat.Presheaf.germ_exist _ t
    exact ⟨U, hz, ⟨⟨genericPoint _, h.mem_open U.isOpen hz⟩⟩, s, w503651 𝒩 h U hz s⟩

theorem w708520 (hI : w150976) (hF : w138085) (hS : w501136) (hC : w044162) :
    w042521 := by
  intro L R _ _ _ _ _ _ S _ A 𝒩 z
  have : Nontrivial R := (algebraMap R L).domain_nontrivial
  have h0 : (0 : 𝓞 L) ∉ S := fun h =>
    not_isUnit_zero (M₀ := R) (by simpa using IsLocalization.map_units R (⟨0, h⟩ : S))
  have hS0 : S ≤ nonZeroDivisors (𝓞 L) := le_nonZeroDivisors_of_noZeroDivisors h0
  have : IsDomain R := IsLocalization.isDomain_of_le_nonZeroDivisors R hS0
  have : IsFractionRing R L := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization S R L
  have h := w170248 𝒩 (IsFractionRing.injective R L) z
  let φ := (w199089 𝒩 h).hom
  have hc (r : R) : φ ((w783205 𝒩 z).hom r) = algebraMap L A.v777681 (algebraMap R L r) :=
    hC L R A 𝒩 z h r
  have w515693 (c : 𝓞 L) :
      φ ((w783205 𝒩 z).hom (algebraMap (𝓞 L) R c)) = algebraMap (𝓞 L) A.v777681 c := by
    rw [hc, ← IsScalarTower.algebraMap_apply (𝓞 L) R L, ← IsScalarTower.algebraMap_apply (𝓞 L) L]
  let O : Subalgebra (𝓞 L) A.v777681 :=
    { φ.range with algebraMap_mem' := fun c => ⟨_, w515693 c⟩ }
  have hmem (t : 𝒩.left.presheaf.stalk z) : φ t ∈ O := ⟨t, rfl⟩
  let g : 𝒩.left.presheaf.stalk z →+* O := φ.codRestrict O hmem
  have hg : Function.Bijective g :=
    ⟨fun a b hab => hI L R A 𝒩 z h (congrArg Subtype.val hab), fun ⟨_, t, ht⟩ => ⟨t, Subtype.ext ht⟩⟩
  letI := v053626 𝒩 z
  letI : Algebra (𝓞 L) (𝒩.left.presheaf.stalk z) :=
    ((algebraMap R (𝒩.left.presheaf.stalk z)).comp (algebraMap (𝓞 L) R)).toAlgebra
  haveI : IsScalarTower (𝓞 L) R (𝒩.left.presheaf.stalk z) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨hE, w875129⟩ := hS L R A 𝒩 z
  haveI : Algebra.EssFiniteType (𝓞 L) R := .of_isLocalization R S
  haveI : Algebra.FormallySmooth (𝓞 L) R := .of_isLocalization S
  haveI := Algebra.EssFiniteType.comp (𝓞 L) R (𝒩.left.presheaf.stalk z)
  haveI := Algebra.FormallySmooth.comp (𝓞 L) R (𝒩.left.presheaf.stalk z)
  let e : 𝒩.left.presheaf.stalk z ≃ₐ[𝓞 L] O :=
    AlgEquiv.ofRingEquiv (f := RingEquiv.ofBijective g hg) fun c => Subtype.ext (w515693 c)
  refine ⟨O, ⟨IsLocalRing.of_surjective' g hg.2, ?_, .of_surjective e.toAlgHom e.surjective, .of_equiv e⟩,
    ?_, fun r => ⟨_, hc r⟩⟩
  · refine (_root_.isLocalization_iff _ _).mpr ⟨?_, fun x => ?_, fun {a b} hab => ⟨1, ?_⟩⟩
    · rintro ⟨y, hy⟩
      exact IsUnit.mk0 _ fun h0 => nonZeroDivisors.ne_zero hy (Subtype.ext h0)
    · obtain ⟨a, b, hb, hab⟩ := hF L R A 𝒩 z h x
      exact ⟨⟨g a, g b, mem_nonZeroDivisors_of_ne_zero fun h0 => hb (congrArg Subtype.val h0)⟩, hab⟩
    · rw [Subtype.ext hab]
  · rw [w858741 𝒩 h]
    rfl

end w042521

public theorem w965191 : w042521 :=
  w042521.w708520 w042521.w238186 w042521.w777838
    w042521.w091503 w042521.w026580

end w439130.w611278.w681870
