import P.M65371

noncomputable section

namespace w439130.w285463

open w705092

namespace w183839

open AlgebraicGeometry CategoryTheory TopologicalSpace

variable {F : Type} [Field F] (C : w285463 F)


lemma w246531 {K : Type} [Field K] {V W : ValuationSubring K}
    (h : w685947 W (V : Set K)) : V = W := by
  refine le_antisymm (fun f hf => h.1 hf) (fun f hf => ?_)
  rcases V.mem_or_inv_mem f with hV | hV
  · exact hV
  · by_cases h0 : f = 0
    · rw [h0]; exact V.zero_mem
    have hW : f⁻¹ ∈ W := h.1 hV
    have hu : IsUnit (⟨f⁻¹, hW⟩ : W) :=
      ⟨⟨⟨f⁻¹, hW⟩, ⟨f, hf⟩, Subtype.ext (inv_mul_cancel₀ h0),
        Subtype.ext (mul_inv_cancel₀ h0)⟩, rfl⟩
    have h1 := (W.valuation_eq_one_iff _).1 hu
    simpa using h.2 f⁻¹ hV h1


lemma w694321 (U : C.X.Opens) : genericPoint C.X ∈ U ↔ (U : Set C.X).Nonempty := by
  rw [← SetLike.mem_coe, (genericPoint_spec C.X).mem_open_set_iff U.isOpen, Set.univ_inter]

lemma w262319 (hL : w093951) (f : C.field) :
    f ∈ w461946 (genericPoint C.X) := by
  obtain ⟨-, e, he⟩ := hL F C
  have htop : (e (genericPoint C.X)).1 = ⊤ := by
    by_contra h
    exact ((he _).2 h).2 rfl
  rw [← (he _).1, htop]
  exact ValuationSubring.mem_top f

lemma w952369 (hL : w093951) (W : ValuationSubring C.field) (hW : Over F W) :
    ∃ x, w461946 x = W.toSubring := by
  obtain ⟨-, e, he⟩ := hL F C
  refine ⟨e.symm ⟨W, hW⟩, ?_⟩
  rw [← (he _).1, Equiv.apply_symm_apply]

lemma w195243 (hL : w093951) :
    Function.Injective (w461946 : C.X → Subring C.field) := by
  intro x y h
  obtain ⟨-, e, he⟩ := hL F C
  apply e.injective
  apply Subtype.ext
  apply ValuationSubring.ext
  intro f
  have h1 := congrArg (f ∈ ·) ((he x).1.trans (h.trans (he y).1.symm))
  exact Iff.of_eq h1

lemma w077676 (hL : w093951) (hS : v768034) (U : C.X.Opens) (hU : IsAffineOpen U)
    (hg : genericPoint C.X ∈ U) (W : ValuationSubring C.field) (hW : v124024 U ⊆ W) :
    ∃ x ∈ U, w461946 x = W.toSubring := by
  obtain ⟨x, hx, hd⟩ := ((hS F C.X C.hom U hg).2.2 hU).2 W hW
  obtain ⟨-, e, he⟩ := hL F C
  refine ⟨x, hx, ?_⟩
  rw [← (he x).1] at hd ⊢
  rw [w246531 hd]

lemma w184438 (hL : w093951) (hS : v768034) (U : C.X.Opens) (hU : IsAffineOpen U)
    (hg : genericPoint C.X ∈ U) (f : C.field) :
    ∃ s ∈ v124024 U, s ≠ 0 ∧ s * f ∈ v124024 U := by
  obtain ⟨s, hs, hs0, -, w827350⟩ :=
    ((hS F C.X C.hom U hg).2.2 hU).1 _ hg f (w262319 C hL f)
  exact ⟨s, hs, hs0, w827350⟩

def ring (hS : v768034) (U : C.X.Opens) (hg : genericPoint C.X ∈ U) :
    Subalgebra F C.field where
  carrier := v124024 U
  mul_mem' {a b} ha hb := by
    have h := (hS F C.X C.hom U hg).2.1
    exact (h _).2 fun x hx => mul_mem ((h a).1 ha x hx) ((h b).1 hb x hx)
  add_mem' {a b} ha hb := by
    have h := (hS F C.X C.hom U hg).2.1
    exact (h _).2 fun x hx => add_mem ((h a).1 ha x hx) ((h b).1 hb x hx)
  algebraMap_mem' c := (hS F C.X C.hom U hg).1 c

lemma w696531 (hS : v768034) (U : C.X.Opens) (hg : genericPoint C.X ∈ U) (f : C.field) :
    f ∈ ring C hS U hg ↔ ∀ x ∈ U, f ∈ w461946 x :=
  (hS F C.X C.hom U hg).2.1 f

lemma w118170 (hS : v768034) (U : C.X.Opens) (hg : genericPoint C.X ∈ U) :
    C.w918602 U = (ring C hS U hg).toSubmodule :=
  Submodule.span_eq (ring C hS U hg).toSubmodule




lemma v230023 (hS : v768034) (U : C.X.Opens) (hU : IsAffineOpen U)
    (hg : genericPoint C.X ∈ U) : Algebra.FiniteType F (ring C hS U hg) := by
  have e : U ≤ C.hom ⁻¹ᵁ ⊤ := fun x _ => trivial
  have h1 := C.hom.finiteType_appLE (isAffineOpen_top (Spec (.of F))) hU e
  have hiso : Function.Surjective (Scheme.ΓSpecIso (.of F)).inv.hom :=
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of F)).inv).2
  have h2 := h1.comp (RingHom.FiniteType.of_surjective _ hiso)
  let ψ : Γ(C.X, U) →+* ring C hS U hg :=
    (C.X.presheaf.germ U _ hg).hom.codRestrict (ring C hS U hg) (fun a => ⟨hg, a, rfl⟩)
  have hψ : Function.Surjective ψ := by
    rintro ⟨f, -, a, rfl⟩
    exact ⟨a, rfl⟩
  have h3 := h2.comp_surjective hψ
  have heq : algebraMap F (ring C hS U hg) = ψ.comp ((C.hom.appLE ⊤ U e).hom.comp
      (Scheme.ΓSpecIso (.of F)).inv.hom) := by
    ext c
    change v996365 C.hom c = C.X.presheaf.germ U _ hg
      ((C.hom.app ⊤ ≫ C.X.presheaf.map (homOfLE e).op) ((Scheme.ΓSpecIso (.of F)).inv c))
    rw [CommRingCat.comp_apply, TopCat.Presheaf.germ_res_apply]
    rfl
  rw [← RingHom.finiteType_algebraMap, heq]
  exact h3

lemma v220271 (hL : w093951) (hS : v768034) (U : C.X.Opens) (hU : IsAffineOpen U)
    (hg : genericPoint C.X ∈ U) : IsFractionRing (ring C hS U hg) C.field := by
  refine IsFractionRing.of_field (R := ring C hS U hg) (K := C.field) fun z => ?_
  obtain ⟨s, hs, hs0, w240261⟩ := w184438 C hL hS U hU hg z
  refine ⟨⟨s * z, w240261⟩, ⟨s, hs⟩, ?_⟩
  change z = s * z / s
  field_simp




lemma v011826 [PerfectField F] (hP : w262670) (hL : w093951) (hS : v768034)
    (U : C.X.Opens) (hU : IsAffineOpen U) (hg : genericPoint C.X ∈ U) :
    IsDedekindDomain (ring C hS U hg) := by
  set A := ring C hS U hg with hA
  have := v230023 C hS U hU hg
  have hN : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing F A
  refine isDedekindDomain_iff_isDiscreteValuationRing_atPrime.2 ⟨hN, fun P hP0 hPp => ?_⟩
  let B : Subring C.field := A.toSubring
  let P' : Ideal B := P
  have : P'.IsPrime := hPp
  let L := LocalSubring.ofPrime B P'
  obtain ⟨W, w676101⟩ := L.exists_le_valuationSubring
  obtain ⟨hle, hloc⟩ := w676101
  have w456188 : ∀ a : A, (a : C.field) ∈ W := fun a => hle (LocalSubring.le_ofPrime _ _ a.2)
  have hunit : ∀ a : B, a ∉ P' → (a : C.field)⁻¹ ∈ W := by
    intro a ha
    obtain ⟨u, hu⟩ := IsLocalization.map_units (R := B) (M := P'.primeCompl) L.toSubring
      ⟨a, ha⟩
    have h2 : ((u⁻¹ : Units _) : L.toSubring).1 * (a : C.field) = 1 := by
      have := congrArg Subtype.val u.inv_mul
      rw [Subring.coe_mul, hu] at this
      exact this
    rw [inv_eq_of_mul_eq_one_left h2]
    exact hle ((u⁻¹ : Units _) : L.toSubring).2
  have hnon : ∀ a : B, a ∈ P' → W.valuation (a : C.field) < 1 := by
    intro a ha
    by_contra h
    have h1 : W.valuation (a : C.field) = 1 :=
      le_antisymm ((W.valuation_le_one_iff _).2 (w456188 a)) (not_lt.1 h)
    have ha0 : (a : C.field) ≠ 0 := by
      intro h0; rw [h0, map_zero] at h1; exact zero_ne_one h1
    have hinv : (a : C.field)⁻¹ ∈ W := (W.valuation_le_one_iff _).1 (by rw [map_inv₀, h1, inv_one])
    have hu : IsUnit (Subring.inclusion hle (algebraMap B L.toSubring a)) :=
      ⟨⟨_, ⟨_, hinv⟩, Subtype.ext (mul_inv_cancel₀ ha0), Subtype.ext (inv_mul_cancel₀ ha0)⟩, rfl⟩
    have hu' := (isUnit_map_iff (Subring.inclusion hle) _).1 hu
    exact (IsLocalization.AtPrime.isUnit_to_map_iff (R := B) L.toSubring P' a).1 hu' ha
  obtain ⟨w498694, -⟩ := hL F C
  have w960237 : Over F W := fun c => w456188 (algebraMap F A c)
  obtain ⟨p, hp, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP0
  have w713667 : W ≠ ⊤ := by
    rintro rfl
    have := (ValuationSubring.mem_nonunits_iff (A := ⊤)).2 (hnon p hp)
    rcases (ValuationSubring.mem_nonunits_iff_or _).1 this with h | h
    · exact hp0 (Subtype.ext h)
    · exact h (ValuationSubring.mem_top _)
  have w198468 := (((hP F C.field w498694).2.2.2 W w960237).1 w713667).1
  obtain ⟨x, hx, hxW⟩ := w077676 C hL hS U hU hg W (fun f hf => w456188 ⟨f, hf⟩)
  let φ : A →+* W := A.val.toRingHom.codRestrict W (fun a => w456188 a)
  let _ : Algebra A W := φ.toAlgebra
  have w897165 : IsLocalization P.primeCompl W := by
    refine (isLocalization_iff _ _).2 ⟨?_, ?_, ?_⟩
    · rintro ⟨s, hs⟩
      have hs0 : (s : C.field) ≠ 0 := by
        intro h0
        exact hs ((Subtype.ext h0 : s = 0) ▸ P.zero_mem)
      exact ⟨⟨_, ⟨_, hunit s hs⟩, Subtype.ext (mul_inv_cancel₀ hs0),
        Subtype.ext (inv_mul_cancel₀ hs0)⟩, rfl⟩
    · rintro ⟨z, hz⟩
      have hzx : z ∈ w461946 x := by rw [hxW]; exact hz
      obtain ⟨s, hs, hs0, hsi, w240261⟩ := ((hS F C.X C.hom U hg).2.2 hU).1 x hx z hzx
      have hsP : (⟨s, hs⟩ : A) ∉ P := by
        intro h
        have := hnon _ h
        rw [← ValuationSubring.mem_nonunits_iff] at this
        rcases (ValuationSubring.mem_nonunits_iff_or _).1 this with h' | h'
        · exact hs0 h'
        · rw [hxW] at hsi; exact h' hsi
      refine ⟨(⟨s * z, w240261⟩, ⟨⟨s, hs⟩, hsP⟩), ?_⟩
      apply Subtype.ext
      change z * s = s * z
      exact mul_comm z s
    · intro a b h
      have h' : ((algebraMap A W a : W) : C.field) = (algebraMap A W b : W) :=
        congrArg Subtype.val h
      have : a = b := Subtype.ext h'
      exact ⟨1, by rw [this]⟩
  have e := IsLocalization.algEquiv P.primeCompl W (Localization.AtPrime P)
  exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e




lemma w548287 [PerfectField F] (hP : w262670) (hL : w093951) (hS : v768034)
    (U V : C.X.Opens) (hV : IsAffineOpen V) (hUV : U ⊔ V = ⊤) : genericPoint C.X ∈ U := by
  by_contra hgU
  have hempty : ∀ x, x ∉ U := fun x hx => hgU ((w694321 C U).2 ⟨x, hx⟩)
  have w008648 : ∀ x, x ∈ V := fun x => by
    have : x ∈ U ⊔ V := by rw [hUV]; trivial
    exact (Opens.mem_sup.1 this).resolve_left (hempty x)
  obtain ⟨w498694, -⟩ := hL F C
  obtain ⟨t, ht, -⟩ := w498694
  have hgV := w008648 (genericPoint C.X)
  have halg : ∀ f ∈ v124024 V, IsAlgebraic F f := by
    intro f hf
    refine ((hP F C.field (hL F C).1).2.1 f).1 fun W hW => ?_
    obtain ⟨x, hx⟩ := w952369 C hL W hW
    have := (w696531 C hS V hgV f).1 hf x (w008648 x)
    rw [hx] at this
    exact this
  obtain ⟨s, hs, hs0, hst⟩ := w184438 C hL hS V hV hgV t
  apply ht
  have h1 := mem_algebraicClosure_iff.2 (halg _ hst)
  have h2 := mem_algebraicClosure_iff.2 (halg _ hs)
  have h3 := mul_mem h1 (inv_mem h2)
  rw [mul_comm s t, mul_assoc, mul_inv_cancel₀ hs0, mul_one] at h3
  exact mem_algebraicClosure_iff.1 h3

end w183839

theorem w183839 : w342084 := by
  intro hO hP hS hL F _ _ C U V hC
  obtain ⟨hU, hV, hUV⟩ := hC
  have hgU := w183839.w548287 C hP hL hS U V hV hUV
  have hgV := w183839.w548287 C hP hL hS V U hU (by rw [sup_comm]; exact hUV)
  have w976997 : genericPoint C.X ∈ U ⊓ V := ⟨hgU, hgV⟩
  have w776756 : ∀ (O : C.X.Opens) (hO : AlgebraicGeometry.IsAffineOpen O) (hg : genericPoint C.X ∈ O),
      w967832 (w183839.ring C hS O hg) := fun O hO hg =>
    ⟨w183839.v230023 C hS O hO hg,
      w183839.v011826 C hP hL hS O hO hg,
      w183839.v220271 C hL hS O hO hg⟩
  set A := w183839.ring C hS U hgU with hA
  set B := w183839.ring C hS V hgV with hB
  have hcov : ∀ W : ValuationSubring C.field, Over F W →
      (A : Set C.field) ⊆ W ∨ (B : Set C.field) ⊆ W := by
    intro W hW
    obtain ⟨x, hx⟩ := w183839.w952369 C hL W hW
    have : x ∈ U ⊔ V := by rw [hUV]; trivial
    rcases TopologicalSpace.Opens.mem_sup.1 this with h | h
    · left
      intro f hf
      have := (w183839.w696531 C hS U hgU f).1 hf x h
      rw [hx] at this
      exact this
    · right
      intro f hf
      have := (w183839.w696531 C hS V hgV f).1 hf x h
      rw [hx] at this
      exact this
  refine ⟨A, B, ⟨w776756 U hU hgU, w776756 V hV hgV, hcov⟩, w183839.w118170 C hS U hgU,
    w183839.w118170 C hS V hgV, ?_⟩
  rw [w183839.w118170 C hS (U ⊓ V) w976997]
  congr 1
  apply le_antisymm
  · intro f hf
    have hAD : IsDedekindDomain A.toSubring := (w776756 U hU hgU).w535623
    have hAF : IsFractionRing A.toSubring C.field := (w776756 U hU hgU).fraction
    refine (hO C.field A.toSubring hAD hAF).1 (A ⊔ B).toSubring
      (fun a ha => (le_sup_left : A ≤ A ⊔ B) ha) f fun W hW => ?_
    obtain ⟨x, hxU, hx⟩ := w183839.w077676 C hL hS U hU hgU W
      (fun g hg => hW ((le_sup_left : A ≤ A ⊔ B) hg))
    obtain ⟨y, hyV, hy⟩ := w183839.w077676 C hL hS V hV hgV W
      (fun g hg => hW ((le_sup_right : B ≤ A ⊔ B) hg))
    have hxy : x = y := w183839.w195243 C hL (hx.trans hy.symm)
    have := (w183839.w696531 C hS (U ⊓ V) w976997 f).1 hf x ⟨hxU, hxy ▸ hyV⟩
    rw [hx] at this
    exact this
  · refine sup_le (fun f hf => ?_) (fun f hf => ?_)
    · exact (w183839.w696531 C hS (U ⊓ V) w976997 f).2
        fun x hx => (w183839.w696531 C hS U hgU f).1 hf x hx.1
    · exact (w183839.w696531 C hS (U ⊓ V) w976997 f).2
        fun x hx => (w183839.w696531 C hS V hgV f).1 hf x hx.2

end w439130.w285463
