import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.FieldTheory.IsAlgClosed.Classification
import P.M84457

namespace w595962

open TensorProduct IsLocalRing Algebra.TensorProduct

theorem w698701 (K F : Type) [Field K] [Field F] [Algebra K F] [Algebra K ℂ]
    [Countable F] :
    Nonempty (F →ₐ[K] ℂ) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K F
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis K ℂ
  have : Countable K := (algebraMap K F).injective.countable
  have w641148 : Cardinal.aleph0 < Cardinal.mk ℂ := Cardinal.mk_complex ▸ Cardinal.aleph0_lt_continuum
  obtain ⟨j⟩ : Nonempty (s ↪ t) :=
    (Cardinal.le_def _ _).1 (Cardinal.mk_le_aleph0.trans (w641148.le.trans_eq
    (IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht Cardinal.mk_le_aleph0
      w641148)))
  let φ := (MvPolynomial.aeval (((↑) : t → ℂ) ∘ j)).comp hs.1.aevalEquiv.symm.toAlgHom
  have inj : Function.Injective φ :=
    (algebraicIndependent_iff_injective_aeval.1 (ht.1.comp j j.injective)).comp
      hs.1.aevalEquiv.symm.injective
  let := φ.toAlgebra
  have := IsScalarTower.of_algHom φ
  have := hs.isAlgebraic
  have := (faithfulSMul_iff_algebraMap_injective _ _).2 inj
  exact ⟨(IsAlgClosed.lift : F →ₐ[Algebra.adjoin K (Set.range ((↑) : s → F))] ℂ).restrictScalars K⟩

variable {O : Type} [CommRing O]

theorem w060659 (R S : Type) [CommRing R] [CommRing S] [Algebra O R] [Algebra O S]
    [IsLocalRing O]
    [IsLocalRing R] [IsLocalRing S] [IsLocalHom (algebraMap O R)] [IsLocalHom (algebraMap O S)] :
    ∃ P : Ideal (R ⊗[O] S), P.IsPrime ∧ ∀ r s, ¬ IsUnit r ∨ ¬ IsUnit s → r ⊗ₜ s ∈ P := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (ResidueField R ⊗[ResidueField O] ResidueField S)
  let χ : R ⊗[O] S →ₐ[O] ResidueField R ⊗[ResidueField O] ResidueField S :=
    productMap (includeLeft.comp (IsScalarTower.toAlgHom O R _))
      ((includeRight.restrictScalars O).comp (IsScalarTower.toAlgHom O S _))
  refine ⟨M.comap χ, Ideal.comap_isPrime _ _, fun r s h => Ideal.mem_comap.2 ?_⟩
  rcases h with h | h <;> simp [χ, (residue_eq_zero_iff _).2 h]

theorem w038127 {F S : Type} [CommRing F] [CommRing S] [Algebra O F] [Algebra O S]
    [Module.Flat O S]
    {R : Subalgebra O F} {P : Ideal (R ⊗[O] S)} (hP : ∀ r s, ¬ IsUnit r →
      r ⊗ₜ s ∈ P) {f : F} {s t : R ⊗[O] S}
    (hs : s ∉ P) (h : map R.val (.id O S) t = map R.val (.id O S) s * f ⊗ₜ 1) : f ∈ R := by
  by_contra hf
  let μ := R.toSubmodule.mkQ ∘ₗ LinearMap.mulRight O f ∘ₗ R.val.toLinearMap
  have one : ∀ s, μ.rTensor S s = R.toSubmodule.mkQ.rTensor S (map R.val (.id O S) s * f ⊗ₜ 1) :=
    fun s => by
    induction s <;> simp [μ, add_mul, *]
  have two : ∀ t, R.toSubmodule.mkQ.rTensor S (map R.val (.id O S) t) = 0 := fun t => by
    induction t with
    | tmul r s => simp [(Submodule.Quotient.mk_eq_zero R.toSubmodule).2 r.2]
    | _ => simp [*]
  obtain ⟨u, rfl⟩ := (Module.Flat.rTensor_exact S μ.exact_subtype_ker_map s).1 (by
    rw [one, ← h, two])
  refine hs ?_
  clear hs h
  induction u with
  | add a b ha hb => simpa only [map_add] using add_mem ha hb
  | tmul r b =>
    refine hP _ _ fun unit => hf ?_
    obtain ⟨v, w573381⟩ := unit.exists_left_inv
    have := mul_mem v.2 ((Submodule.Quotient.mk_eq_zero R.toSubmodule).1 r.2 : r.1.1 * f ∈ R)
    rwa [← mul_assoc, show v.1 * r.1.1 = 1 from congrArg Subtype.val w573381, one_mul] at this

theorem w357320 {Ω : Type} [Field Ω] {η : O →+* Ω} (inj : Function.Injective η)
    (P : Ideal O) [P.IsPrime] :
    ∃ T : Subring Ω, IsLocalRing T ∧ (∀ t, η t ∈ T) ∧ ∀ x ∈ T, ∃ s ∉ P, ∃ t, η t = η s * x := by
  let l : Localization.AtPrime P →+* Ω := IsLocalization.lift (M := P.primeCompl) (g := η) fun s =>
    Ne.isUnit fun z => s.2 (((map_eq_zero_iff _ inj).1 z).symm ▸ P.zero_mem)
  refine ⟨l.range, .of_surjective' _ l.rangeRestrict_surjective, fun t =>
    ⟨_, IsLocalization.lift_eq _ _⟩, ?_⟩
  rintro _ ⟨y, rfl⟩
  obtain ⟨⟨t, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl y
  exact ⟨s, s.2, t, (IsLocalization.lift_mk'_spec _ _ _ _).1 rfl⟩

theorem w401566 {K F L Ω : Type} [Field K] [Field F] [Field L] [Field Ω] [Algebra K F]
    [Algebra K L]
    [Algebra K Ω] [Algebra.IsAlgebraic K L] [IsDomain (F ⊗[K] L)] (ψ : F →ₐ[K] Ω) (e : L →ₐ[K] Ω)
    {O : ValuationSubring K} {R : Subring F} [IsLocalRing R] {S : ValuationSubring L}
    (hR : R.comap (algebraMap K F) = O.toSubring) (hS : S.toSubring.comap
      (algebraMap K L) = O.toSubring) :
    ∃ T : Subring Ω, IsLocalRing T ∧ T.comap (ψ : F →+* Ω) = R ∧
      T.comap (e : L →+* Ω) = S.toSubring := by
  have loc : ∀ {M : Type} [Field M] [Algebra K M] (A : Subalgebra O M), (∀ z, algebraMap K M z ∈ A →
    z ∈ O) →
      IsLocalHom (algebraMap O A) := fun A h => ⟨fun z u => by
    obtain ⟨v, w573381⟩ := u.exists_right_inv
    have w573381 : algebraMap K _ z * v.1 = 1 := congrArg Subtype.val w573381
    exact .of_mul_eq_one ⟨z⁻¹, h _ (by rw [map_inv₀, inv_eq_of_mul_eq_one_right w573381]; exact v.2)⟩
      (Subtype.ext (mul_inv_cancel₀ ((map_ne_zero _).1 (left_ne_zero_of_mul_eq_one w573381))))⟩
  let R' : Subalgebra O F := { R with algebraMap_mem' z := hR.ge z.2 }
  let S' : Subalgebra O L := { S.toSubring with algebraMap_mem' z := hS.ge z.2 }
  have : IsLocalRing R' := ‹IsLocalRing R›
  have : IsLocalRing S' := inferInstanceAs (IsLocalRing S)
  have := loc R' fun z h => hR.le h
  have := loc S' fun z h => hS.le h
  obtain ⟨P, _, hP⟩ := w060659 (O := O) R' S'
  have flat (M : Type) [AddCommGroup M] [Module O M] [Module.IsTorsionFree O M] : Module.Flat O M :=
    Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.2
      (Submodule.isTorsionFree_iff_torsion_eq_bot.1 ‹_›)
  have := flat F
  have := flat S'
  let θ := (productMap (ψ.restrictScalars O) (e.restrictScalars O)).comp (map (.id O F) S'.val)
  have inj : Function.Injective θ := by
    let := ((IsLocalization.algebraTensorEquiv (nonZeroDivisors O) K F L).symm.toMulEquiv.isField
      (isField_of_isAlgebraic K F L (.inr ‹_›))).toField
    exact (RingHom.injective (productMap (ψ.restrictScalars O)
      (e.restrictScalars O)).toRingHom).comp
      (Module.Flat.lTensor_preserves_injective_linearMap
        (M := F) S'.val.toLinearMap Subtype.val_injective)
  let η := (θ.comp (map R'.val (.id O S'))).toRingHom
  have inj' : Function.Injective η :=
    inj.comp (Module.Flat.rTensor_preserves_injective_linearMap
      (M := S') R'.val.toLinearMap Subtype.val_injective)
  have val : ∀ r s, η (r ⊗ₜ s) = ψ r * e s := fun r s => rfl
  obtain ⟨T, loc, mem', mem⟩ := w357320 inj' P
  refine ⟨T, loc, le_antisymm (fun f h => ?_) fun r h => ?_,
    le_antisymm (fun z h => by_contra fun hz => ?_) fun s h => ?_⟩
  · obtain ⟨s, hs, t, h⟩ := mem _ h
    exact w038127 (R := R') (fun r s h => hP r s (.inl h)) hs (inj (h.trans (by
      simp [η, θ])))
  · simpa [val] using mem' (⟨r, h⟩ ⊗ₜ 1)
  · obtain ⟨s, hs, t, h⟩ := mem _ h
    have z₀ : z ≠ 0 := fun k => hz (k ▸ S.zero_mem)
    let y : S' := ⟨z⁻¹, (S.mem_or_inv_mem z).resolve_left hz⟩
    refine hs (inj' (?_ : η (t * 1 ⊗ₜ y) = η s) ▸ P.mul_mem_left t (hP 1 y (.inr fun u => hz ?_)))
    · simp [h, val, y, z₀]
    · obtain ⟨v, w573381⟩ := u.exists_right_inv
      exact (inv_mul_eq_one₀ z₀).1 (congrArg Subtype.val w573381) ▸ v.2
  · simpa [val] using mem' (1 ⊗ₜ ⟨s, h⟩)

end w595962

section

open w403962.v724242
namespace w595962

open NumberField CategoryTheory AlgebraicGeometry

def v718286 {K : w158202} [NumberField K] (A : w440208 K) (w : w745039 K) :
    Prop :=
  ∃ G : Grp (Over (Spec (.of (w461946 w)))), IsProper G.X.hom ∧ Smooth G.X.hom ∧
    GeometricallyConnected G.X.hom ∧
    Nonempty (Grp.mk A.X ≅ (Over.pullback (w134788 (w461946 w).subtype)).mapGrp.obj G)

def w604223 : Prop :=
  ∀ (K : w158202) [NumberField K] (A : w440208 K) (w : w745039 K),
  w145920 A w ↔ v718286 A w

end w595962

end
