import P.M83666
import P.M92041

open w403962.v724242 w403962.w730781
namespace w595962

open CategoryTheory Limits AlgebraicGeometry MvPolynomial HomogeneousLocalization

structure w405970 {O ι : Type} [CommRing O] (I : Ideal (MvPolynomial ι O)) where
  space : Over (Spec (.of O))
  ring : ι → Type
  [commRing : ∀ k, CommRing (ring k)]
  w667821 : ∀ k, Spec (.of (ring k)) ⟶ space.left
  [w688376 : ∀ k, IsOpenImmersion (w667821 k)]
  w754557 : ∀ k, MvPolynomial ι O →+* ring k
  proper : IsProper space.hom
  cover : ∀ y, ∃ k z, w667821 k z = y
  w474781 : ∀ k, w667821 k ≫ space.hom = w134788 ((w754557 k).comp C)
  preimage : ∀ k l, w667821 l ⁻¹ᵁ (w667821 k).opensRange = PrimeSpectrum.basicOpen (w754557 l (X k))
  w069986 : ∀ k s, ∃ n p, IsHomogeneous p n ∧ w754557 k p = s
  w659158 : ∀ k, w754557 k (X k) = 1
  w018069 : ∀ k, ∀ p ∈ I, w754557 k p = 0
  lift : ∀ k (R : Type) [CommRing R] (ψ : MvPolynomial ι O →+* R), ψ (X k) = 1 →
    (∀ p ∈ I, ψ p = 0) →
    ∃ α : ring k →+* R, α.comp (w754557 k) = ψ
  glue : ∀ k l (R : Type) [CommRing R] (a : ring k →+* R) (b : ring l →+* R) (u : R), IsUnit u →
    (∀ o, a (w754557 k (C o)) = b (w754557 l (C o))) →
      (∀ i, a (w754557 k (X i)) = u * b (w754557 l (X i))) →
    w134788 a ≫ w667821 k = w134788 b ≫ w667821 l

attribute [instance] w405970.commRing w405970.w688376

namespace w405970

variable {O B ι R : Type} [CommRing O] [CommRing B] [CommRing R] [Algebra O B]

private theorem w270991 {π : MvPolynomial ι O →ₐ[O] B} (hπ : Function.Surjective π)
    (hk : ∀ p n, π p = 0 → π (homogeneousComponent n p) = 0) :
    Nonempty (GradedAlgebra fun n => (homogeneousSubmodule ι O n).map π.toLinearMap) := by
  classical
  have h : DirectSum.IsInternal fun n => (homogeneousSubmodule ι O n).map π.toLinearMap := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => DFinsupp.ext fun m => Subtype.ext ?_,
      fun a => ?_⟩
    · choose p hp e using fun n => (z n).2
      by_contra c
      have h1 := hk (∑ n ∈ DFinsupp.support z, p n) m (by
        rw [map_sum, ← hz, DirectSum.coeAddMonoidHom_eq_dfinsuppSum]
        exact Finset.sum_congr rfl fun n _ => e n)
      simp only [map_sum, fun n => homogeneousComponent_of_mem (m := m) (hp n), apply_ite π,
        map_zero, Finset.sum_ite_eq] at h1
      rw [ite_eq_left (DFinsupp.mem_support_iff.2 fun k => c (congrArg _ k))] at h1
      exact c ((e m).symm.trans h1)
    · obtain ⟨p, rfl⟩ := hπ a
      refine ⟨∑ n ∈ Finset.range (p.totalDegree + 1), DirectSum.of _ n
        ⟨_, _, homogeneousComponent_mem n p, rfl⟩, ?_⟩
      rw [map_sum, ← congrArg π (sum_homogeneousComponent p), map_sum]
      exact Finset.sum_congr rfl fun n _ => DirectSum.coeAddMonoidHom_of _ _ _
  exact ⟨{ h.chooseDecomposition with
    one_mem := ⟨1, isHomogeneous_one ι O, map_one π⟩
    mul_mem := fun _ _ _ _ ⟨p, hp, e⟩ ⟨q, hq, e'⟩ => ⟨p * q, IsHomogeneous.mul hp hq,
      e ▸ e' ▸ map_mul π p q⟩ }⟩

variable (𝒜 : ℕ → Submodule O B) [GradedAlgebra 𝒜]

private noncomputable def v738131 (ψ : B →+* R) {f : B} (u : IsUnit (ψ f)) : Away 𝒜 f →+* R :=
  (IsLocalization.Away.lift (S := Localization.Away f) f u).comp (algebraMap _ _)

private theorem w320281 (ψ : B →+* R) {f : B} (u : IsUnit (ψ f)) {d : ℕ} (hf : f ∈ 𝒜 d) (n : ℕ)
    (a : B) (ha) :
    ψ f ^ n * v738131 𝒜 ψ u (Away.mk 𝒜 hf n a ha) = ψ a := by
  have := congrArg (IsLocalization.Away.lift (S := Localization.Away f) f u)
    (IsLocalization.mk'_spec' (Localization.Away f) a (⟨f ^ n, n, rfl⟩ : Submonoid.powers f))
  rw [map_mul, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq, map_pow] at this
  rw [v738131, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply, Away.val_mk,
    Localization.mk_eq_mk']
  exact this

private noncomputable def w614997 (f : B) : O →+* Away 𝒜 f :=
  (fromZeroRingHom 𝒜 _).comp (algebraMap O (𝒜 0))

private theorem w757855 (ψ : B →+* R) {f : B} (u : IsUnit (ψ f)) (o : O) :
    v738131 𝒜 ψ u (w614997 𝒜 f o) = ψ (algebraMap O B o) :=
  (congrArg (IsLocalization.Away.lift (S := Localization.Away f) f u)
    (Localization.mk_one_eq_algebraMap _)).trans
    (IsLocalization.Away.lift_eq f u _)

variable {𝒜} {π : MvPolynomial ι O →ₐ[O] B}
  (h : ∀ n a, a ∈ 𝒜 n ↔ ∃ p : MvPolynomial ι O, p.IsHomogeneous n ∧ π p = a)
include h

omit [GradedAlgebra 𝒜] in
private theorem w598701 (i : ι) : π (X i) ∈ 𝒜 1 := (h _ _).2 ⟨_, isHomogeneous_X O i, rfl⟩

private noncomputable def w258714 (k : ι) : MvPolynomial ι O →+* Away 𝒜 (π (X k)) :=
  eval₂Hom (w614997 𝒜 _) fun i => Away.isLocalizationElem (w598701 h k) (w598701 h i)

private theorem w891775 (ψ : B →+* R) {k : ι} (u : IsUnit (ψ (π (X k)))) (i : ι) :
    ψ (π (X k)) * v738131 𝒜 ψ u (w258714 h k (X i)) = ψ (π (X i)) := by
  have := w320281 𝒜 ψ u (w598701 h k) 1 (π (X i) ^ 1) (by simpa using w598701 h i)
  rw [pow_one] at this
  rw [w258714, coe_eval₂Hom, eval₂_X]
  exact this.trans (by rw [pow_one])

private theorem w545865 (k : ι) {p : MvPolynomial ι O} {n : ℕ} (hp : p.IsHomogeneous n) (ha) :
    w258714 h k p = Away.mk 𝒜 (w598701 h k) n (π p) ha := by
  have u := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (π (X k))) (π (X k))
  have e : v738131 𝒜 _ u = algebraMap _ _ := by
    ext s
    exact IsLocalization.lift_id _
  refine val_injective _ ((u.pow n).mul_left_cancel ?_)
  rw [← HomogeneousLocalization.algebraMap_apply, ← HomogeneousLocalization.algebraMap_apply, ← e,
    w320281,
    w258714, coe_eval₂Hom, eval₂_comp_left, ← w926304 hp,
    show π p = eval₂ (algebraMap O B) (π ∘ X) p from AlgHom.congr_fun (aeval_unique π) p,
      eval₂_comp_left]
  congr 1
  · exact RingHom.ext (w757855 𝒜 _ u)
  · funext i
    simpa [w258714] using w891775 h _ u i

private theorem w314254 (hk : ∀ p n, π p = 0 → π (homogeneousComponent n p) = 0) (k : ι)
    {p : MvPolynomial ι O} (hp : π p = 0) : w258714 h k p = 0 := by
  rw [← sum_homogeneousComponent p, map_sum]
  refine Finset.sum_eq_zero fun n _ => ?_
  rw [w545865 h k (homogeneousComponent_isHomogeneous n p) (hk p n hp ▸ zero_mem _)]
  exact val_injective _ (by simp [hk p n hp, Localization.mk_zero])

private theorem w675342 (k : ι) (s : Away 𝒜 (π (X k))) :
    ∃ n p, IsHomogeneous p n ∧ w258714 h k p = s := by
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective 𝒜 (w598701 h k) s
  obtain ⟨p, hp, rfl⟩ := (h n a).1 (by simpa using ha)
  exact ⟨n, p, hp, w545865 h k hp ha⟩

private theorem w160932 (k : ι) : w258714 h k (X k) = 1 := by
  rw [w258714, coe_eval₂Hom, eval₂_X]
  exact val_injective _ ((Localization.mk_self (⟨_, 1, rfl⟩ : Submonoid.powers (π (X k)))).trans
    val_one.symm)

private theorem v849161 {k : ι} {a b : Away 𝒜 (π (X k)) →+* R} (hC : ∀ o,
    a (w614997 𝒜 _ o) = b (w614997 𝒜 _ o))
    (hX : ∀ i, a (w258714 h k (X i)) = b (w258714 h k (X i))) : a = b := by
  have : a.comp (w258714 h k) = b.comp (w258714 h k) :=
    ringHom_ext (fun o => by simpa [w258714] using hC o) hX
  ext s
  obtain ⟨n, p, -, rfl⟩ := w675342 h k s
  exact RingHom.congr_fun this p

private theorem v592162 [Finite ι] (hπ : Function.Surjective π) :
    IsProper (Proj.toSpecZero 𝒜 ≫ w134788 (algebraMap O (𝒜 0))) := by
  have : Algebra.FiniteType O B := .of_surjective π hπ
  have : IsScalarTower O (𝒜 0) B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.FiniteType (𝒜 0) B := .of_restrictScalars_finiteType O _ _
  have : IsClosedImmersion (w134788 (algebraMap O (𝒜 0))) :=
    IsClosedImmersion.spec_of_surjective _ fun a => by
      obtain ⟨p, hp, e⟩ := (h _ _).1 a.2
      rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hp
      exact ⟨_, Subtype.ext ((π.commutes _).symm.trans ((congrArg π hp.symm).trans e))⟩
  infer_instance

private theorem w411876 (hπ : Function.Surjective π) :
    ⨆ k, Proj.basicOpen 𝒜 (π (X k)) = ⊤ := by
  refine Proj.iSup_basicOpen_eq_top' 𝒜 _ (fun i => ⟨1, w598701 h i⟩) (eq_top_iff.2 fun a _ => ?_)
  obtain ⟨p, rfl⟩ := hπ a
  induction p using MvPolynomial.induction_on with
  | C a => exact (π.commutes a).symm ▸ Subalgebra.algebraMap_mem _ (algebraMap O (𝒜 0) a)
  | add p q hp hq => exact map_add π p q ▸ add_mem (hp trivial) (hq trivial)
  | mul_X p i hp => exact map_mul π p _ ▸ mul_mem (hp trivial) (Algebra.subset_adjoin ⟨i, rfl⟩)

private theorem w749517 (ψ : B →+* R) {k l : ι} {x : B} (hx : x = π (X k) * π (X l))
    (u : IsUnit (ψ x)) {a : Away 𝒜 (π (X k)) →+* R} (hC : ∀ o,
      a (w614997 𝒜 _ o) = ψ (algebraMap O B o))
    (hX : ∀ i, ψ (π (X k)) * a (w258714 h k (X i)) = ψ (π (X i))) :
    (v738131 𝒜 ψ u).comp (awayMap 𝒜 (w598701 h l) hx) = a := by
  refine v849161 h (fun o => ?_) fun i => u.mul_left_cancel ?_
  · rw [hC, ← w757855 𝒜 ψ u]
    exact congrArg (v738131 𝒜 ψ u) (awayMap_fromZeroRingHom 𝒜 (w598701 h l) hx _)
  · have := w320281 𝒜 ψ u (hx ▸ SetLike.mul_mem_graded (w598701 h k) (w598701 h l)) 1
      (π (X i) * π (X l) ^ 1)
      (by simpa using SetLike.mul_mem_graded (w598701 h i) (w598701 h l))
    rw [← awayMap_mk 𝒜 (w598701 h l) hx 1 (w598701 h k) _ (by simpa using w598701 h i),
      ← w545865 h k (isHomogeneous_X O i), pow_one] at this
    rw [RingHom.comp_apply, this, pow_one, hx, map_mul, map_mul, ← hX i]
    ring

omit h in
theorem v221347 [Finite ι] (I : Ideal (MvPolynomial ι O)) (hI : ∀ p ∈ I, ∀ n,
    homogeneousComponent n p ∈ I) :
    Nonempty (w405970 I) := by
  let π := Ideal.Quotient.mkₐ O I
  have hπ : Function.Surjective π := Ideal.Quotient.mkₐ_surjective O I
  have h0 : ∀ p, π p = 0 ↔ p ∈ I := fun p => Ideal.Quotient.eq_zero_iff_mem
  have hk : ∀ p n, π p = 0 → π (homogeneousComponent n p) = 0 :=
    fun p n e => (h0 _).2 (hI p ((h0 p).1 e) n)
  obtain ⟨inst⟩ := w270991 hπ hk
  generalize hA : (fun n => (homogeneousSubmodule ι O n).map π.toLinearMap) = 𝒜 at inst
  have h : ∀ n a, a ∈ 𝒜 n ↔ ∃ p : MvPolynomial ι O, p.IsHomogeneous n ∧ π p = a :=
    hA ▸ fun _ _ => Iff.rfl
  refine ⟨{
    space := Over.mk (Proj.toSpecZero 𝒜 ≫ w134788 (algebraMap O (𝒜 0)))
    ring := fun k => Away 𝒜 (π (X k))
    w667821 := fun k => Proj.awayι 𝒜 _ (w598701 h k) one_pos
    w688376 :=
      fun k => inferInstanceAs (IsOpenImmersion (Proj.awayι 𝒜 _ (w598701 h k) one_pos))
    w754557 := w258714 h
    proper := v592162 h hπ
    cover := fun y => ?_
    w474781 := fun k => ?_
    preimage := fun k l => ?_
    w069986 := w675342 h
    w659158 := w160932 h
    w018069 := fun k p hp => w314254 h hk k ((h0 p).2 hp)
    lift := fun k R _ ψ h1 hψ => ?_
    glue := fun k l R _ a b u hu hC hX => ?_ }⟩
  · obtain ⟨k, hy⟩ := TopologicalSpace.Opens.mem_iSup.1 ((w411876 h hπ).ge (Set.mem_univ y))
    exact ⟨k, (Proj.opensRange_awayι 𝒜 _ (w598701 h k) one_pos).ge hy⟩
  · refine (Proj.awayι_toSpecZero_assoc 𝒜 _ (w598701 h k) one_pos _).trans
      ((Spec.map_comp _ _).symm.trans ?_)
    exact congrArg w134788 (RingHom.ext fun o => (eval₂Hom_C _ _ o).symm)
  · refine (congrArg _ (Proj.opensRange_awayι 𝒜 _ (w598701 h k) one_pos)).trans
      ((Proj.awayι_preimage_basicOpen 𝒜 (w598701 h l) one_pos (w598701 h k) one_pos).trans ?_)
    rw [w258714, coe_eval₂Hom, eval₂_X]
  · have u : IsUnit (Ideal.Quotient.lift I ψ hψ (π (X k))) :=
      (show ψ (X k) = 1 from h1) ▸ isUnit_one
    refine ⟨v738131 𝒜 _ u, ringHom_ext (fun o => ?_) fun i => ?_⟩
    · rw [RingHom.comp_apply, w258714, eval₂Hom_C, w757855]
      rfl
    · have : ψ (X k) * _ = ψ (X i) := w891775 h _ u i
      rwa [h1, one_mul] at this
  · let ψ := Ideal.Quotient.lift I (a.comp (w258714 h k)) fun p hp => by
      rw [RingHom.comp_apply, w314254 h hk k ((h0 p).2 hp), map_zero]
    have hψ : ∀ p, ψ (π p) = a (w258714 h k p) := fun _ => rfl
    have h1 : ψ (π (X k)) = 1 := by rw [hψ, w160932, map_one]
    have h2 : ψ (π (X l)) = u := by rw [hψ, hX, w160932, map_one, mul_one]
    have hc : ∀ o, a (w614997 𝒜 _ o) = ψ (algebraMap O _ o) :=
      fun o => congrArg a (eval₂Hom_C _ _ o).symm
    have v : IsUnit (ψ (π (X k) * π (X l))) := by rwa [map_mul, h1, h2, one_mul]
    have e1 := w749517 h ψ rfl v hc fun i => by rw [h1, one_mul, hψ]
    have e2 := w749517 h ψ (mul_comm _ _) v (a := b)
      (fun o => ((congrArg b (eval₂Hom_C _ _ o)).symm.trans (hC o).symm).trans
        ((congrArg a (eval₂Hom_C _ _ o)).trans (hc o))) fun i => by rw [h2, hψ, hX]
    rw [← e1, ← e2]
    simp only [w134788, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
    exact congrArg _ ((Proj.SpecMap_awayMap_awayι 𝒜 (w598701 h k) one_pos (w598701 h l) rfl).trans
      (Proj.SpecMap_awayMap_awayι 𝒜 (w598701 h l) one_pos (w598701 h k) (mul_comm _ _)).symm)

end w405970

end w595962
