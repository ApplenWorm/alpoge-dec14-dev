module
public import P.M31310
public import P.M23106
public import P.M26263
public import P.M89517

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial

variable {g M : ℕ}

abbrev w626806 (M : ℕ) (f : Frame g M) : w666587 g M :=
  ⟨w725268 M f, w616626 M f⟩

abbrev w361824 (M : ℕ) (a : w935068 g M) : w666587 g M :=
  ⟨w252331 M a, w343485 M a⟩

private def v341367 (g M : ℕ) : w666587 g M →ₐ[ℚ] w951984 g :=
  (IsScalarTower.toAlgHom ℚ (w034115 g) (w951984 g)).comp (w666587 g M).val

private theorem w972257 (r : w666587 g M) :
    v341367 g M r = algebraMap (w034115 g) (w951984 g) r.1 := rfl

private theorem w188425 (g M : ℕ) : Function.Injective (v341367 g M) :=
  (IsFractionRing.injective (w034115 g) (w951984 g)).comp Subtype.val_injective

private theorem w520596 (r : w666587 g M) : v341367 g M r ∈ w407475 g M :=
  ⟨r.1, r.2, rfl⟩

private theorem w967109 {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    {f : R →+* S} (hf : f.Etale) (e : S ≃+* T) : (e.toRingHom.comp f).Etale := by
  algebraize [f, e.toRingHom.comp f]
  exact Algebra.Etale.of_equiv (AlgEquiv.ofRingEquiv (f := e) fun _ ↦ rfl)

private theorem w869749 (hfin : w399623 g M) :
    ∃ s : Set (w666587 g M), s.Finite ∧ Algebra.adjoin ℚ s = ⊤ := by
  obtain ⟨s, hs⟩ := hfin
  refine ⟨Subtype.val ⁻¹' (s : Set (w034115 g)) ∪ Set.range (w361824 M), ?_, ?_⟩
  · exact (s.finite_toSet.preimage Subtype.val_injective.injOn).union (Set.finite_range _)
  refine eq_top_iff.mpr fun r _ ↦ ?_
  have hr : r.1 ∈ (Algebra.adjoin ℚ (Subtype.val ⁻¹' (s : Set (w034115 g)) ∪
      Set.range (w361824 M))).map (w666587 g M).val := by
    rw [← Algebra.adjoin_image]
    have hmem : r.1 ∈ Submodule.span (Algebra.adjoin ℚ (Set.range (w252331 (g := g) M)))
        (s : Set (w034115 g)) := by
      have h := r.2
      rw [← SetLike.mem_coe, hs] at h
      exact h
    suffices h : ∀ z ∈ Submodule.span (Algebra.adjoin ℚ (Set.range (w252331 (g := g) M)))
        (s : Set (w034115 g)), z ∈ Algebra.adjoin ℚ (Subtype.val '' (Subtype.val ⁻¹' (s : Set (w034115 g)) ∪
          Set.range (w361824 M))) from h _ hmem
    intro z hz
    induction hz using Submodule.span_induction with
    | mem y hy =>
      have hyR : y ∈ w666587 g M := by
        rw [← SetLike.mem_coe, hs]
        exact Submodule.subset_span hy
      exact Algebra.subset_adjoin ⟨⟨y, hyR⟩, Or.inl hy, rfl⟩
    | zero => exact zero_mem _
    | add _ _ _ _ ha hb => exact add_mem ha hb
    | smul a y _ hy =>
      rw [Algebra.smul_def]
      refine mul_mem (Algebra.adjoin_mono ?_ a.2) hy
      rintro _ ⟨c, rfl⟩
      exact ⟨w361824 M c, Or.inr ⟨c, rfl⟩, rfl⟩
  obtain ⟨r', hr', he⟩ := hr
  obtain rfl : r' = r := Subtype.ext he
  exact hr'

private theorem w346721 : v341367 g M 0 = 0 := map_zero (v341367 g M)

private theorem w182363 (a b : w666587 g M) : v341367 g M (a + b) = v341367 g M a + v341367 g M b :=
  map_add (v341367 g M) a b

private theorem w395745 (a b : w666587 g M) : v341367 g M (a * b) = v341367 g M a * v341367 g M b :=
  map_mul (v341367 g M) a b

private theorem w972380 (a : w666587 g M) (k : ℕ) : v341367 g M (a ^ k) = v341367 g M a ^ k :=
  map_pow (v341367 g M) a k

private theorem w007505 {P S : Type*} [CommRing P] [CommRing S] [Subsingleton S] (φ : P →+* S) :
    φ.Etale := by
  let : Algebra P S := φ.toAlgebra
  have : IsLocalization.Away (0 : P) S :=
    IsLocalization.Away.mk 0 (isUnit_of_subsingleton _) (fun _ ↦ ⟨0, 0, Subsingleton.elim _ _⟩)
      (fun _ _ _ ↦ ⟨1, by simp⟩)
  exact Algebra.Etale.of_isLocalizationAway (0 : P)

private theorem w939717 {R ι : Type*} [CommRing R] [Algebra ℚ R] {u t : R} (hu : IsUnit u)
    (x : ι → R)
    (h : (aeval fun i ↦ algebraMap R (Localization.Away (u * t)) (x i) :
      MvPolynomial ι ℚ →ₐ[ℚ] Localization.Away (u * t)).toRingHom.Etale) :
    (aeval fun i ↦ algebraMap R (Localization.Away t) (x i) :
      MvPolynomial ι ℚ →ₐ[ℚ] Localization.Away t).toRingHom.Etale := by
  have : IsLocalization.Away (u * t) (Localization.Away t) :=
    IsLocalization.Away.of_associated (r := t) ⟨hu.unit, by rw [IsUnit.unit_spec, mul_comm]⟩
  let e₀ := IsLocalization.algEquiv (Submonoid.powers (u * t)) (Localization.Away (u * t)) (Localization.Away t)
  let e := e₀.restrictScalars ℚ
  have hcomp : e.toAlgHom.comp (aeval fun i ↦ algebraMap R (Localization.Away (u * t)) (x i)) =
      aeval fun i ↦ algebraMap R (Localization.Away t) (x i) :=
    MvPolynomial.algHom_ext fun i ↦ by
      rw [AlgHom.comp_apply, aeval_X, aeval_X]
      exact e₀.commutes (x i)
  rw [← hcomp]
  exact w967109 h e.toRingEquiv

private theorem w460901 {s : Set (w666587 g M)} (w264030 : Algebra.adjoin ℚ s = ⊤)
    (t' : w951984 g) (c : w666587 g M) :
    v341367 g M c ∈ Algebra.adjoin ℚ (insert t' (v341367 g M '' s)) := by
  refine Algebra.adjoin_mono (Set.subset_insert _ _) ?_
  rw [Algebra.adjoin_image, w264030]
  exact ⟨c, Algebra.mem_top, rfl⟩

private theorem w106092 (f : Frame g M) :
    (Matrix.of fun a j ↦ w200425 (g := g) a (v341367 g M (w361824 M (f j)))).det =
      v341367 g M (w626806 M f) :=
  w772568 fun j ↦ w252331 M (f j)

private theorem w449152 {s : Set (w666587 g M)} (w264030 : Algebra.adjoin ℚ s = ⊤)
    (t' : w951984 g) (f : Frame g M) (y : w666587 g M) (i : w594081 g) :
    ((Matrix.of fun a j ↦ w200425 (g := g) a (v341367 g M (w361824 M (f j)))).updateCol i
      fun a ↦ w200425 a (v341367 g M y)).det ∈ Algebra.adjoin ℚ (insert t' (v341367 g M '' s)) := by
  have w841431 : (Matrix.of fun a j ↦ w200425 (g := g) a
      (v341367 g M (w361824 M (f j)))).updateCol i (fun a ↦ w200425 a (v341367 g M y)) =
      Matrix.of fun a j ↦ w200425 a (algebraMap (w034115 g) (w951984 g)
        (Function.update (fun s ↦ w252331 M (f s)) i y.1 j)) := by
    ext a j
    simp only [Matrix.updateCol_apply, Matrix.of_apply, Function.update_apply]
    split_ifs <;> rfl
  rw [w841431, w772568]
  exact w460901 w264030 t' ⟨_, w233715 y.2 f i⟩

private theorem w507625 (hfin : w399623 g M) (w592256 : w555918 g M)
    (f : Frame g M) (h0 : w725268 M f ≠ 0) :
    ∃ a : ℚ, a ≠ 0 ∧ (aeval (fun i ↦ algebraMap (w666587 g M)
      (Localization.Away (algebraMap ℚ (w666587 g M) a * w626806 M f)) (w361824 M (f i))) :
        MvPolynomial (w594081 g) ℚ →ₐ[ℚ] _).toRingHom.Etale := by
  have w713276 : v341367 g M (w626806 M f) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (w034115 g) (w951984 g))).mpr h0
  obtain ⟨s, hsfin, w264030⟩ := w869749 hfin
  exact w729997.w315564 (A := ℚ) (K := ℚ) (H := w951984 g) (v341367 g M)
    (w188425 g M) s hsfin w264030 (w626806 M f) (v341367 g M (w626806 M f))⁻¹
    (mul_inv_cancel₀ w713276) (fun i ↦ w361824 M (f i)) (fun i ↦ w200425 i)
    (v341367 g M (w626806 M f))⁻¹ (Algebra.subset_adjoin (Set.mem_insert _ _))
    (by rw [w106092]; exact inv_mul_cancel₀ w713276) (fun y _ i ↦ w449152 w264030 _ f y i) w592256

theorem w139054 (hfin : w399623 g M) (w592256 : w555918 g M) (f : Frame g M) :
    (aeval (fun i => algebraMap (w666587 g M) (Localization.Away (w626806 M f)) (w361824 M (f i))) :
      MvPolynomial (w594081 g) ℚ →ₐ[ℚ] Localization.Away (w626806 M f)).toRingHom.Etale := by
  by_cases h0 : w725268 M f = 0
  · have ht : w626806 M f = 0 := Subtype.ext h0
    have hu := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (w626806 M f))
      (w626806 M f)
    have h1 : algebraMap (w666587 g M) (Localization.Away (w626806 M f)) (w626806 M f) = 0 :=
      (congrArg (algebraMap (w666587 g M) (Localization.Away (w626806 M f))) ht).trans (map_zero _)
    rw [h1, isUnit_zero_iff] at hu
    have := subsingleton_of_zero_eq_one hu
    exact w007505 _
  obtain ⟨a, ha, het⟩ := w507625 hfin w592256 f h0
  exact w939717 ((IsUnit.mk0 a ha).map _) _ het

private theorem w342548 {R K : Type*} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] (hinj : Function.Injective (algebraMap R K)) {t : R} (ht : t ≠ 0)
    [IsIntegrallyClosed (Localization.Away t)] {p q : R}
    (hx : IsIntegral R (algebraMap R K p / algebraMap R K q)) :
    ∃ (k : ℕ) (c : R), algebraMap R K c = algebraMap R K p / algebraMap R K q * algebraMap R K t ^ k := by
  classical
  have : IsDomain (Localization.Away t) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors ht)
  have hunit : ∀ y : Submonoid.powers t, IsUnit (algebraMap R K y) := by
    rintro ⟨y, hy⟩
    obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hy
    exact IsUnit.mk0 _ (by rw [map_pow]; exact pow_ne_zero k ((map_ne_zero_iff _ hinj).mpr ht))
  let l : Localization.Away t →+* K := IsLocalization.lift hunit
  have hl : ∀ r, l (algebraMap R _ r) = algebraMap R K r := IsLocalization.lift_eq hunit
  have w955527 : Function.Injective l := by
    refine (injective_iff_map_eq_zero l).mpr fun z hz ↦ ?_
    obtain ⟨⟨c, s⟩, hcs⟩ := IsLocalization.mk'_surjective (Submonoid.powers t) z
    change IsLocalization.mk' _ c s = z at hcs
    subst hcs
    have h := (IsLocalization.lift_mk'_spec hunit c 0 s).mp hz
    rw [mul_zero] at h
    have hc : c = 0 := hinj (by rw [h, map_zero])
    rw [hc, IsLocalization.mk'_zero]
  let : Algebra (Localization.Away t) K := l.toAlgebra
  have : IsScalarTower R (Localization.Away t) K := IsScalarTower.of_algebraMap_eq fun r ↦ (hl r).symm
  let L := IsFractionRing.liftAlgHom (R := Localization.Away t) (K := FractionRing (Localization.Away t))
    (g := Algebra.ofId (Localization.Away t) K) w955527
  set x' : FractionRing (Localization.Away t) :=
    algebraMap _ _ (algebraMap R (Localization.Away t) p) / algebraMap _ _ (algebraMap R (Localization.Away t) q)
    with hx'
  have hL : ∀ z : Localization.Away t, L (algebraMap _ (FractionRing (Localization.Away t)) z) = l z :=
    fun z ↦ IsFractionRing.lift_algebraMap w955527 z
  have w328808 : L x' = algebraMap R K p / algebraMap R K q := by
    rw [hx', map_div₀, hL, hL]
    exact congrArg₂ (· / ·) (hl p) (hl q)
  have hxA : IsIntegral (Localization.Away t) (algebraMap R K p / algebraMap R K q) := hx.tower_top
  rw [← w328808] at hxA
  have w664245 : IsIntegral (Localization.Away t) x' := (isIntegral_algHom_iff L L.toRingHom.injective).mp hxA
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (K := FractionRing (Localization.Away t))).mp w664245
  obtain ⟨⟨c, s⟩, hcs⟩ := IsLocalization.mk'_surjective (Submonoid.powers t) y
  change IsLocalization.mk' _ c s = y at hcs
  subst hcs
  obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff _ _).mp s.2
  refine ⟨k, c, ?_⟩
  have w331628 : l (IsLocalization.mk' (Localization.Away t) c s) = algebraMap R K p / algebraMap R K q := by
    rw [← w328808, ← hy, hL]
  have h := (IsLocalization.lift_mk'_spec hunit c _ s).mp w331628
  rw [← hk, map_pow] at h
  rw [h, mul_comm]

private theorem w787007 (hfin : w399623 g M) (w592256 : w555918 g M)
    (f : Frame g M) (h0 : w725268 M f ≠ 0) : IsIntegrallyClosed (Localization.Away (w626806 M f)) := by
  have w846707 : w626806 M f ≠ 0 := fun h ↦ h0 (congrArg Subtype.val h)
  have : IsDomain (Localization.Away (w626806 M f)) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors w846707)
  let : Algebra (MvPolynomial (w594081 g) ℚ) (Localization.Away (w626806 M f)) :=
    (aeval (fun i ↦ algebraMap (w666587 g M) (Localization.Away (w626806 M f))
      (w361824 M (f i))) : MvPolynomial (w594081 g) ℚ →ₐ[ℚ] _).toRingHom.toAlgebra
  have : Algebra.Etale (MvPolynomial (w594081 g) ℚ) (Localization.Away (w626806 M f)) :=
    w139054 hfin w592256 f
  exact w439130.w056416.w443391 (P := MvPolynomial (w594081 g) ℚ)

private theorem w763949 {x : w951984 g} (hx : x ∈ w165526 g M) :
    ∃ p q : w666587 g M, x = v341367 g M p / v341367 g M q := by
  rw [w165526, Subfield.mem_closure_iff] at hx
  obtain ⟨p, hp, q, hq, rfl⟩ := hx
  rw [← Subalgebra.coe_toSubring, Subring.closure_eq] at hp hq
  obtain ⟨p', hp', rfl⟩ := hp
  obtain ⟨q', hq', rfl⟩ := hq
  exact ⟨⟨p', hp'⟩, ⟨q', hq'⟩, rfl⟩

private theorem w759876 {x : w951984 g} (hxi : IsIntegral (w407475 g M) x) :
    IsIntegral (w666587 g M) x := by
  let e : w666587 g M ≃ₐ[ℚ] w407475 g M := Subalgebra.equivMapOfInjective (w666587 g M)
    (IsScalarTower.toAlgHom ℚ (w034115 g) (w951984 g)) (IsFractionRing.injective (w034115 g) (w951984 g))
  have hcomp : (algebraMap (w666587 g M) (w951984 g)).comp e.symm.toRingHom =
      (RingHom.id (w951984 g)).comp (algebraMap (w407475 g M) (w951984 g)) := by
    ext s
    exact congrArg Subtype.val (e.apply_symm_apply s)
  exact IsIntegral.map_of_comp_eq _ _ hcomp hxi

private theorem w570551 (hfin : w399623 g M) (w592256 : w555918 g M)
    (f : Frame g M) {x : w951984 g} (hx : x ∈ w165526 g M) (hxi : IsIntegral (w407475 g M) x) :
    ∃ k : ℕ, x * v341367 g M (w626806 M f) ^ k ∈ w407475 g M := by
  by_cases h0 : w725268 M f = 0
  · refine ⟨1, ?_⟩
    have h1 : v341367 g M (w626806 M f) = 0 := by
      rw [w972257]
      exact (congrArg _ h0).trans (map_zero _)
    rw [h1, pow_one, mul_zero]
    exact zero_mem _
  have w846707 : w626806 M f ≠ 0 := fun h ↦ h0 (congrArg Subtype.val h)
  have := w787007 hfin w592256 f h0
  obtain ⟨p, q, rfl⟩ := w763949 hx
  obtain ⟨k, c, hc⟩ := w342548 (K := w951984 g) (w188425 g M) w846707
    (w759876 hxi)
  refine ⟨k, ?_⟩
  have hc' : v341367 g M c = v341367 g M p / v341367 g M q * v341367 g M (w626806 M f) ^ k := hc
  rw [← hc']
  exact w520596 c

theorem w805270 (hfin : w399623 g M) (w592256 : w555918 g M)
    (w062432 : w688208 g M) {n : (w935068 g 2 → w935068 g M) → ℤ}
    (hn : ∀ σ, n σ ≠ 0 → w908040 σ) {x : w951984 g} (hx : x ∈ w165526 g M)
    (hxi : IsIntegral (w407475 g M) x) :
    ∃ m : ℕ, x * algebraMap (w034115 g) (w951984 g) (w692956 M n) ^ m ∈ w407475 g M := by
  classical
  let J : Ideal (w666587 g M) :=
    { carrier := {r | x * v341367 g M r ∈ w407475 g M}
      add_mem' := fun {a b} ha hb ↦ by
        change x * v341367 g M (a + b) ∈ w407475 g M
        rw [w182363, mul_add]
        exact add_mem ha hb
      zero_mem' := by
        change x * v341367 g M 0 ∈ w407475 g M
        rw [w346721, mul_zero]
        exact zero_mem _
      smul_mem' := fun c r hr ↦ by
        change x * v341367 g M (c * r) ∈ w407475 g M
        rw [w395745, mul_left_comm]
        exact mul_mem (w520596 c) hr }
  have hW : ∀ f, w626806 M f ∈ J.radical := fun f ↦ by
    obtain ⟨k, hk⟩ := w570551 hfin w592256 f hx hxi
    refine ⟨k, ?_⟩
    change x * v341367 g M (w626806 M f ^ k) ∈ w407475 g M
    rwa [w972380]
  have w477261 : Ideal.span (Set.range fun f : Frame g M => w626806 M f) ≤ J.radical :=
    Ideal.span_le.mpr (by rintro _ ⟨f, rfl⟩; exact hW f)
  have hT : ∀ σ, w908040 σ → w890875 M σ ∈ J.radical := fun σ hσ ↦ by
    have h := Ideal.radical_mono w477261 (w062432.1 σ hσ).1
    rwa [Ideal.radical_idem] at h
  have hsum : (⟨w692956 M n, w296677 M n⟩ : w666587 g M) =
      ∑ σ, (n σ : w666587 g M) * w890875 M σ := by
    apply Subtype.ext
    simp [w692956]
  have hch : (⟨w692956 M n, w296677 M n⟩ : w666587 g M) ∈ J.radical := by
    rw [hsum]
    refine Ideal.sum_mem _ fun σ _ ↦ ?_
    by_cases h : n σ = 0
    · simp [h]
    · exact Ideal.mul_mem_left _ _ (hT σ (hn σ h))
  obtain ⟨m, hm⟩ := hch
  refine ⟨m, ?_⟩
  have h : x * v341367 g M (⟨w692956 M n, w296677 M n⟩ ^ m) ∈ w407475 g M := hm
  rwa [w972380] at h

end w439130.w611278
