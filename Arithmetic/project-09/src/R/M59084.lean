import Mathlib
import R.M20593
import R.M92452
import R.M41228
import R.M92275
import R.M25636
import R.M27649

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

universe u

section w740844

variable {B A : Type u} [CommRing B] [CommRing A]

def w176039 (f g : B →+* A) (J : Ideal A) : Set B := {b | f b - g b ∈ J}

theorem w047305 (f g : B →+* A) (J : Ideal A) (b : B) :
    b ∈ w176039 f g J ↔ f b - g b ∈ J := Iff.rfl

private theorem w497534 (f g : B →+* A) (J : Ideal A) :
    (1 : B) ∈ w176039 f g J := by
  show f 1 - g 1 ∈ J
  rw [map_one, map_one, sub_self]
  exact J.zero_mem

private theorem w105739 (f g : B →+* A) (J : Ideal A) :
    (0 : B) ∈ w176039 f g J := by
  show f 0 - g 0 ∈ J
  rw [map_zero, map_zero, sub_self]
  exact J.zero_mem

private theorem w293628 (f g : B →+* A) (J : Ideal A) {x y : B}
    (hx : x ∈ w176039 f g J) (hy : y ∈ w176039 f g J) : x + y ∈ w176039 f g J := by
  show f (x + y) - g (x + y) ∈ J
  rw [map_add, map_add]
  have hrw : f x + f y - (g x + g y) = (f x - g x) + (f y - g y) := by ring
  rw [hrw]
  exact J.add_mem hx hy

private theorem w957190 (f g : B →+* A) (J : Ideal A) {x : B}
    (hx : x ∈ w176039 f g J) : -x ∈ w176039 f g J := by
  show f (-x) - g (-x) ∈ J
  rw [map_neg, map_neg]
  have hrw : -f x - -g x = -(f x - g x) := by ring
  rw [hrw]
  exact J.neg_mem hx

private theorem w264222 (f g : B →+* A) (J : Ideal A) {x y : B}
    (hx : x ∈ w176039 f g J) (hy : y ∈ w176039 f g J) : x * y ∈ w176039 f g J := by
  show f (x * y) - g (x * y) ∈ J
  rw [map_mul, map_mul]
  have hrw : f x * f y - g x * g y = f x * (f y - g y) + (f x - g x) * g y := by ring
  rw [hrw]
  exact J.add_mem (J.mul_mem_left _ hy) (J.mul_mem_right _ hx)

def w604495 (f g : B →+* A) (J : Ideal A) : Subring B where
  carrier := w176039 f g J
  one_mem' := w497534 f g J
  zero_mem' := w105739 f g J
  add_mem' := w293628 f g J
  neg_mem' := w957190 f g J
  mul_mem' := w264222 f g J

theorem w356750 (f g : B →+* A) (J : Ideal A) (S : Set B)
    (hS : Subring.closure S = ⊤) (hmem : ∀ b ∈ S, f b - g b ∈ J) (b : B) :
    f b - g b ∈ J := by
  have hsub : Subring.closure S ≤ w604495 f g J :=
    Subring.closure_le.mpr (fun x hx => hmem x hx)
  rw [hS] at hsub
  exact hsub (Subring.mem_top b)

end w740844

private theorem w993221 {M : Type u} [CommRing M] (x c : M) : x = x * c ^ 0 := by ring

private theorem w602813 {M : Type u} [CommRing M] (x y c : M) :
    x * c + y * c = (x + y) * c := by ring

private theorem w633731 {M : Type u} [CommRing M] (x : M) : x - x = 0 := by ring

private theorem w326341 {M : Type u} [CommMonoid M] {S : Submonoid M}
    (x y d : M) (hd : d ∈ S) (h : x = d * y) :
    Localization.mk x ⟨d, hd⟩ = Localization.mk y (1 : ↥S) := by
  rw [Localization.mk_eq_mk_iff]
  refine Localization.r_of_eq ?_
  simp [h]

section w457230

variable {R : Type u} [CommRing R]

private theorem w910793 (I : Ideal R) (a : I) (t : R) :
    HomogeneousLocalization.val (w501774 I a t)
      = Localization.mk (↑(w538680 I t) : ↥(reesAlgebra I))
          (1 : ↥(Submonoid.powers (w288251 I a))) := by
  rw [w746513]
  rfl

private theorem w030078 (I : Ideal R) (a : I)
    (z : HomogeneousLocalization.Away (w329218 I) (w288251 I a)) :
    ∃ (n : ℕ) (r : R), r ∈ I ^ n ∧
      z * w501774 I a (a : R) ^ n = w501774 I a r := by
  obtain ⟨m, hm⟩ := HomogeneousLocalization.den_mem z
  have hden : HomogeneousLocalization.den z = w288251 I a ^ m := hm.symm
  have w337600 : ((HomogeneousLocalization.den z : ↥(reesAlgebra I)) : Polynomial R)
      = Polynomial.monomial m ((a : R) ^ m) := by
    rw [hden, SubmonoidClass.coe_pow, w113668, Polynomial.monomial_pow, one_mul]
  have w462571 : (w501774 I a) ((a : R) ^ m) = (w501774 I a) (a : R) ^ m :=
    map_pow (w501774 I a) (a : R) m
  by_cases w795580 : HomogeneousLocalization.deg z = m
  · have hnum : HomogeneousLocalization.num z ∈ w329218 I m := by
      rw [← w795580]
      exact HomogeneousLocalization.num_mem_deg z
    obtain ⟨s, hs, hseq⟩ :=
      (w197931 I m (HomogeneousLocalization.num z)).mp hnum
    refine ⟨m, s, hs, ?_⟩
    have key : (HomogeneousLocalization.num z)
          * (↑(w538680 I ((a : R) ^ m)) : ↥(reesAlgebra I))
        = (HomogeneousLocalization.den z) * (↑(w538680 I s) : ↥(reesAlgebra I)) := by
      apply Subtype.ext
      simp only [MulMemClass.coe_mul, hseq, w337600, w346961]
      rw [mul_comm (Polynomial.monomial m s) (Polynomial.C ((a : R) ^ m)),
        Polynomial.C_mul_monomial,
        mul_comm (Polynomial.monomial m ((a : R) ^ m)) (Polynomial.C s),
        Polynomial.C_mul_monomial, mul_comm ((a : R) ^ m) s]
    rw [← w462571]
    apply HomogeneousLocalization.val_injective (Submonoid.powers (w288251 I a))
    rw [HomogeneousLocalization.val_mul, w910793, w910793,
      HomogeneousLocalization.eq_num_div_den z, Localization.mk_mul, mul_one]
    exact w326341 _ _ _ _ key
  · have w579418 : (a : R) ^ m = 0 := by
      have h1 := (w756753 I (HomogeneousLocalization.deg z)
        (HomogeneousLocalization.den z)).mp (HomogeneousLocalization.den_mem_deg z) m
        (fun h => w795580 h.symm)
      rw [w337600] at h1
      simpa using h1
    refine ⟨m, 0, Ideal.zero_mem _, ?_⟩
    rw [← w462571, w579418, map_zero]
    exact mul_zero z

private theorem w933674 (I : Ideal R) (a : I) (n : ℕ) :
    ∀ r ∈ I ^ n, ∃ w ∈ Subring.closure
        (Set.range ⇑(w501774 I a) ∪ Set.range (w224021 I a)),
      w501774 I a r = w * w501774 I a (a : R) ^ n := by
  induction n with
  | zero =>
    intro r _
    refine ⟨w501774 I a r, Subring.subset_closure (Or.inl ⟨r, rfl⟩), ?_⟩
    exact w993221 (M := HomogeneousLocalization.Away (w329218 I) (w288251 I a)) _ _
  | succ n ih =>
    intro r hr
    rw [pow_succ] at hr
    refine Submodule.mul_induction_on hr ?_ ?_
    · intro s hs b hb
      obtain ⟨w, hw, w933906⟩ := ih s hs
      have w917417 : w501774 I a b
          = w224021 I a ⟨b, hb⟩ * w501774 I a (a : R) :=
        w542226 I a ⟨b, hb⟩
      refine ⟨w * w224021 I a ⟨b, hb⟩,
        Subring.mul_mem _ hw (Subring.subset_closure (Or.inr ⟨⟨b, hb⟩, rfl⟩)), ?_⟩
      rw [map_mul, w933906, w917417]
      ring
    · rintro x y ⟨w355409, hwx, hx⟩ ⟨w961203, hwy, hy⟩
      refine ⟨w355409 + w961203, Subring.add_mem _ hwx hwy, ?_⟩
      rw [map_add, hx, hy]
      exact w602813 w355409 w961203 _

theorem w976460 (I : Ideal R) (a : I) :
    Subring.closure
        (Set.range ⇑(w501774 I a) ∪ Set.range (w224021 I a)) = ⊤ := by
  rw [Subring.eq_top_iff']
  intro z
  obtain ⟨n, r, hr, hz⟩ := w030078 I a z
  obtain ⟨w, hw, w933906⟩ := w933674 I a n r hr
  have e1 : (z - w) * w501774 I a (a : R) ^ n
      = z * w501774 I a (a : R) ^ n - w * w501774 I a (a : R) ^ n :=
    sub_mul z w _
  have h0 : (z - w) * w501774 I a (a : R) ^ n = 0 := by
    rw [e1, hz, ← w933906]
    exact w633731
      (M := HomogeneousLocalization.Away (w329218 I) (w288251 I a)) _
  have hnzd : w501774 I a (a : R) ^ n
      ∈ nonZeroDivisors (HomogeneousLocalization.Away (w329218 I) (w288251 I a)) :=
    pow_mem (w556572 I a) n
  have hzw : z - w = 0 := (mem_nonZeroDivisors_iff.mp hnzd).2 _ h0
  have hzeq : z = w := sub_eq_zero.mp hzw
  rw [hzeq]
  exact hw

theorem w505992 {A : Type u} [CommRing A] (I : Ideal R) (a : I)
    (φ φ' : HomogeneousLocalization.Away (w329218 I) (w288251 I a) →+* A)
    (σ σ' : R →+* A) (𝔟 : Ideal A)
    (hφ : ∀ r : R, φ (w501774 I a r) = σ r)
    (hφ' : ∀ r : R, φ' (w501774 I a r) = σ' r)
    (w963259 : ∀ r : R, σ r - σ' r ∈ Ideal.span {σ (a : R)} * 𝔟)
    (hnzd : σ (a : R) ∈ nonZeroDivisors A)
    (u : A) (hu : σ' (a : R) = u * σ (a : R)) (b : I) :
    φ (w224021 I a b) - φ' (w224021 I a b) ∈ 𝔟 := by
  obtain ⟨c, hc, w093501⟩ := Ideal.mem_span_singleton_mul.mp (w963259 (a : R))
  obtain ⟨d, hd, w322681⟩ := Ideal.mem_span_singleton_mul.mp (w963259 (b : R))
  have w313712 : (1 : A) - u ∈ 𝔟 := by
    have h1 : σ (a : R) - σ' (a : R) = σ (a : R) * c := w093501.symm
    rw [hu] at h1
    have h0 : ((1 : A) - u - c) * σ (a : R) = 0 := by linear_combination h1
    have h2 := (mem_nonZeroDivisors_iff.mp hnzd).2 _ h0
    have h3 : (1 : A) - u = c := by linear_combination h2
    rw [h3]
    exact hc
  have hb1 : σ (b : R) = φ (w224021 I a b) * σ (a : R) := by
    rw [← hφ (b : R), ← hφ (a : R), ← map_mul, w542226 I a b]
  have hb2 : σ' (b : R) = φ' (w224021 I a b) * σ' (a : R) := by
    rw [← hφ' (b : R), ← hφ' (a : R), ← map_mul, w542226 I a b]
  have h2 : σ (b : R) - σ' (b : R) = σ (a : R) * d := w322681.symm
  rw [hb1, hb2, hu] at h2
  have h0 : (φ (w224021 I a b) - u * φ' (w224021 I a b) - d) * σ (a : R) = 0 := by
    linear_combination h2
  have h3 := (mem_nonZeroDivisors_iff.mp hnzd).2 _ h0
  have hfin : φ (w224021 I a b) - φ' (w224021 I a b)
      = d - (1 - u) * φ' (w224021 I a b) := by linear_combination h3
  rw [hfin]
  exact 𝔟.sub_mem hd (𝔟.mul_mem_right _ w313712)

end w457230

section Geometry

variable {R : Type u} [CommRing R]

private theorem w748527 {A : Type u} [CommRing A] {Z W : Scheme.{u}} (p : Z ⟶ W)
    (ρ : W ⟶ Spec (CommRingCat.of A)) (V : W.Opens) (V' : Z.Opens)
    (hle : V' ≤ (Opens.map p.base).obj V) (r : A) :
    w248658 (p ≫ ρ) V' r
      = (CommRingCat.Hom.hom (Scheme.Hom.appLE p V V' hle)) (w248658 ρ V r) := by
  rw [w176310, w176310]
  conv_rhs => rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]

private theorem w042228 {W : Scheme.{u}} (𝔞 : W.IdealSheafData) (V : W.affineOpens)
    (x : ↥(W.presheaf.obj (Opposite.op (V : W.Opens))))
    (hx : (CommRingCat.Hom.hom (Scheme.Hom.app 𝔞.subschemeι (V : W.Opens))) x = 0) :
    x ∈ 𝔞.ideal V := by
  rw [Scheme.IdealSheafData.subschemeι_app 𝔞 V, CommRingCat.comp_apply] at hx
  have h2 := congrArg (CommRingCat.Hom.hom (𝔞.subschemeObjIso V).hom) hx
  rw [← CommRingCat.comp_apply, Iso.inv_hom_id] at h2
  simpa [Ideal.Quotient.eq_zero_iff_mem] using h2

private theorem w791957 {W : Scheme.{u}} (𝔞 : W.IdealSheafData)
    (V : W.affineOpens) {x : ↥(W.presheaf.obj (Opposite.op (V : W.Opens)))}
    (hx : x ∈ 𝔞.ideal V) :
    (CommRingCat.Hom.hom (Scheme.Hom.app 𝔞.subschemeι (V : W.Opens))) x = 0 := by
  rw [Scheme.IdealSheafData.subschemeι_app 𝔞 V, CommRingCat.comp_apply]
  simp [Ideal.Quotient.eq_zero_iff_mem.mpr hx]

private theorem w542110 {X Y : Scheme.{u}} (f : X ⟶ Y)
    (e : (⊤ : X.Opens) ≤ (Opens.map f.base).obj ⊤) :
    Scheme.Hom.appLE f ⊤ ⊤ e = Scheme.Hom.appTop f :=
  Scheme.Hom.appLE_eq_app (f := f)

private theorem w300961 {X Y : Scheme.{u}} {f g : X ⟶ Y} (hfg : f = g)
    (U : Y.Opens) (V : X.Opens) (e : V ≤ (Opens.map f.base).obj U)
    (e' : V ≤ (Opens.map g.base).obj U) :
    Scheme.Hom.appLE f U V e = Scheme.Hom.appLE g U V e' := by
  subst hfg
  rfl

theorem w955060 {A : Type u} [CommRing A] {W : Scheme.{u}}
    (ρ ρ' : W ⟶ Spec (CommRingCat.of A)) (𝔞 : W.IdealSheafData)
    (w763468 : 𝔞.subschemeι ≫ ρ = 𝔞.subschemeι ≫ ρ')
    (V : W.affineOpens) (r : A) :
    w248658 ρ (V : W.Opens) r - w248658 ρ' (V : W.Opens) r ∈ 𝔞.ideal V := by
  apply w042228
  have h1 : w248658 (𝔞.subschemeι ≫ ρ)
        ((Opens.map 𝔞.subschemeι.base).obj (V : W.Opens)) r
      = w248658 (𝔞.subschemeι ≫ ρ')
        ((Opens.map 𝔞.subschemeι.base).obj (V : W.Opens)) r := by
    rw [w763468]
  rw [w748527 𝔞.subschemeι ρ (V : W.Opens) _ le_rfl r,
    w748527 𝔞.subschemeι ρ' (V : W.Opens) _ le_rfl r] at h1
  rw [Scheme.Hom.app_eq_appLE, map_sub, h1]
  exact sub_self _

private theorem w950422 (I : Ideal R) {W : Scheme.{u}} (k : W ⟶ w446770 I) (a : I)
    {T : Scheme.{u}} (p : T ⟶ W) (V : W.Opens)
    (hk : V ≤ (Opens.map k.base).obj
      ((Scheme.Hom.opensFunctor (w091311 I a)).obj ⊤))
    (hψ : (⊤ : T.Opens) ≤ (Opens.map p.base).obj V)
    (hrange : Set.range ⇑(p ≫ k).base ⊆ Set.range ⇑(w091311 I a).base)
    (z : HomogeneousLocalization.Away (w329218 I) (w288251 I a)) :
    (CommRingCat.Hom.hom (Scheme.Hom.appTop
        (IsOpenImmersion.lift (w091311 I a) (p ≫ k) hrange)))
      ((CommRingCat.Hom.hom (Scheme.ΓSpecIso
        (CommRingCat.of (HomogeneousLocalization.Away (w329218 I) (w288251 I a)))).inv) z)
      = (CommRingCat.Hom.hom (Scheme.Hom.appLE p V ⊤ hψ))
          (w688837 I k a V hk z) := by
  have w385474 : (⊤ : (Spec (CommRingCat.of
        (HomogeneousLocalization.Away (w329218 I) (w288251 I a)))).Opens)
      ≤ (Opens.map (w091311 I a).base).obj
        ((Scheme.Hom.opensFunctor (w091311 I a)).obj ⊤) :=
    fun x _ => ⟨x, trivial, rfl⟩
  have w114966 : (CommRingCat.Hom.hom (Scheme.Hom.appLE (w091311 I a)
        ((Scheme.Hom.opensFunctor (w091311 I a)).obj ⊤) ⊤ w385474))
        ((CommRingCat.Hom.hom (w973495 I a).hom) z)
      = (CommRingCat.Hom.hom (Scheme.ΓSpecIso (CommRingCat.of
          (HomogeneousLocalization.Away (w329218 I) (w288251 I a)))).inv) z := by
    rw [w021898, ← CommRingCat.comp_apply,
      show Scheme.Hom.appLE (w091311 I a)
          ((Scheme.Hom.opensFunctor (w091311 I a)).obj ⊤) ⊤ w385474
        = (Scheme.Hom.appIso (w091311 I a) ⊤).hom from
          (Scheme.Hom.appIso_hom' (w091311 I a) ⊤).symm,
      Iso.inv_hom_id, CommRingCat.id_apply]
  have hlift := IsOpenImmersion.lift_fac (w091311 I a) (p ≫ k) hrange
  have w819506 : (⊤ : T.Opens)
      ≤ (Opens.map (IsOpenImmersion.lift (w091311 I a) (p ≫ k) hrange).base).obj ⊤ := by
    simp
  have w137697 : Scheme.Hom.appLE (w091311 I a)
        ((Scheme.Hom.opensFunctor (w091311 I a)).obj ⊤) ⊤ w385474
        ≫ Scheme.Hom.appLE (IsOpenImmersion.lift (w091311 I a) (p ≫ k) hrange) ⊤ ⊤ w819506
      = Scheme.Hom.appLE k ((Scheme.Hom.opensFunctor (w091311 I a)).obj ⊤) V hk
        ≫ Scheme.Hom.appLE p V ⊤ hψ := by
    rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
    exact w300961 hlift _ _ _ _
  rw [w542110 _ w819506] at w137697
  have happ := congrArg (fun m : _ ⟶ _ =>
      (CommRingCat.Hom.hom m) ((CommRingCat.Hom.hom (w973495 I a).hom) z)) w137697
  simp only [CommRingCat.comp_apply] at happ
  rw [w114966, ← w357395] at happ
  exact happ

theorem w862290 (I : Ideal R) {W : Scheme.{u}}
    (h h' : W ⟶ w446770 I) (a : I) (𝔟 : W.IdealSheafData) (V : W.affineOpens)
    (hV : (V : W.Opens) ≤ (Opens.map h.base).obj
      ((Scheme.Hom.opensFunctor (w091311 I a)).obj ⊤))
    (hV' : (V : W.Opens) ≤ (Opens.map h'.base).obj
      ((Scheme.Hom.opensFunctor (w091311 I a)).obj ⊤))
    (w963259 : ∀ z : HomogeneousLocalization.Away (w329218 I) (w288251 I a),
      w688837 I h a (V : W.Opens) hV z - w688837 I h' a (V : W.Opens) hV' z
        ∈ 𝔟.ideal V) :
    Scheme.Opens.ι ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens)) ≫ 𝔟.subschemeι ≫ h
      = Scheme.Opens.ι ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens)) ≫ 𝔟.subschemeι ≫ h' := by
  rw [← Category.assoc, ← Category.assoc]
  have hψ : (⊤ : (Scheme.Opens.toScheme
        ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens))).Opens)
      ≤ (Opens.map (Scheme.Opens.ι ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens))
            ≫ 𝔟.subschemeι).base).obj (V : W.Opens) := by
    intro x _
    simp
  have hι : (⊤ : (Scheme.Opens.toScheme
        ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens))).Opens)
      ≤ (Opens.map (Scheme.Opens.ι
          ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens))).base).obj
        ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens)) := by
    intro x _
    simp
  have hrange : ∀ (k : W ⟶ w446770 I),
      (V : W.Opens) ≤ (Opens.map k.base).obj
        ((Scheme.Hom.opensFunctor (w091311 I a)).obj ⊤) →
      Set.range ⇑((Scheme.Opens.ι ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens))
          ≫ 𝔟.subschemeι) ≫ k).base ⊆ Set.range ⇑(w091311 I a).base := by
    intro k hk
    rintro y ⟨x, rfl⟩
    have h3 : k.base (𝔟.subschemeι.base x.1)
        ∈ Scheme.Hom.opensRange (w091311 I a) := by
      rw [← Scheme.Hom.image_top_eq_opensRange]
      exact hk x.2
    obtain ⟨q, hq⟩ := h3
    exact ⟨q, hq⟩
  have w225853 : ∀ x ∈ 𝔟.ideal V,
      (CommRingCat.Hom.hom (Scheme.Hom.appLE
        (Scheme.Opens.ι ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens)) ≫ 𝔟.subschemeι)
        (V : W.Opens) ⊤ hψ)) x = 0 := by
    intro x hx
    have hcomp : Scheme.Hom.appLE 𝔟.subschemeι (V : W.Opens)
          ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens)) le_rfl
        ≫ Scheme.Hom.appLE (Scheme.Opens.ι
            ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens)))
            ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens)) ⊤ hι
        = Scheme.Hom.appLE (Scheme.Opens.ι
            ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens)) ≫ 𝔟.subschemeι)
            (V : W.Opens) ⊤ hψ := by
      rw [Scheme.Hom.appLE_comp_appLE]
    have h2 := congrArg (fun m : _ ⟶ _ => (CommRingCat.Hom.hom m) x) hcomp
    simp only [CommRingCat.comp_apply] at h2
    rw [Scheme.Hom.appLE_eq_app, w791957 𝔟 V hx, map_zero] at h2
    exact h2.symm
  have happ : Scheme.Hom.appTop (IsOpenImmersion.lift (w091311 I a) _ (hrange h hV))
      = Scheme.Hom.appTop (IsOpenImmersion.lift (w091311 I a) _ (hrange h' hV')) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro y
    have hy : (CommRingCat.Hom.hom (Scheme.ΓSpecIso (CommRingCat.of
          (HomogeneousLocalization.Away (w329218 I) (w288251 I a)))).inv)
        ((CommRingCat.Hom.hom (Scheme.ΓSpecIso (CommRingCat.of
          (HomogeneousLocalization.Away (w329218 I) (w288251 I a)))).hom) y) = y := by
      rw [← CommRingCat.comp_apply, Iso.hom_inv_id, CommRingCat.id_apply]
    obtain ⟨z, rfl⟩ : ∃ z, (CommRingCat.Hom.hom (Scheme.ΓSpecIso (CommRingCat.of
        (HomogeneousLocalization.Away (w329218 I) (w288251 I a)))).inv) z = y :=
      ⟨_, hy⟩
    rw [w950422 I h a (Scheme.Opens.ι ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens))
        ≫ 𝔟.subschemeι) (V : W.Opens) hV hψ (hrange h hV) z,
      w950422 I h' a (Scheme.Opens.ι ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens))
        ≫ 𝔟.subschemeι) (V : W.Opens) hV' hψ (hrange h' hV') z]
    have hz := w225853 _ (w963259 z)
    rw [map_sub] at hz
    exact sub_eq_zero.mp hz
  have hfin : IsOpenImmersion.lift (w091311 I a) _ (hrange h hV)
      = IsOpenImmersion.lift (w091311 I a) _ (hrange h' hV') := by
    have hcomp : IsOpenImmersion.lift (w091311 I a) _ (hrange h hV)
          ≫ (Spec (CommRingCat.of
              (HomogeneousLocalization.Away (w329218 I) (w288251 I a)))).toSpecΓ
        = IsOpenImmersion.lift (w091311 I a) _ (hrange h' hV')
          ≫ (Spec (CommRingCat.of
              (HomogeneousLocalization.Away (w329218 I) (w288251 I a)))).toSpecΓ := by
      rw [Scheme.toSpecΓ_naturality, Scheme.toSpecΓ_naturality, happ]
    exact (cancel_mono _).mp hcomp
  rw [← IsOpenImmersion.lift_fac (w091311 I a) _ (hrange h hV),
    ← IsOpenImmersion.lift_fac (w091311 I a) _ (hrange h' hV'), hfin]

private theorem w970689 (I : Ideal R) {W : Scheme.{u}}
    (ρ ρ' : W ⟶ Spec (CommRingCat.of R)) (𝔞 w179003 : W.IdealSheafData) (V : W.affineOpens)
    (w763468 : 𝔞.subschemeι ≫ ρ = 𝔞.subschemeι ≫ ρ')
    (hfac : (w907316 I).comap ρ * w179003 = 𝔞)
    (s : ↥(W.presheaf.obj (Opposite.op (V : W.Opens))))
    (w477261 : ((w907316 I).comap ρ).ideal V = Ideal.span {s})
    (r : R) :
    w248658 ρ (V : W.Opens) r - w248658 ρ' (V : W.Opens) r
      ∈ Ideal.span {s} * w179003.ideal V := by
  have h1 := w955060 ρ ρ' 𝔞 w763468 V r
  rw [← hfac] at h1
  rw [← w477261]
  exact h1

private theorem w724524 (I : Ideal R) {W : Scheme.{u}}
    (h h' : W ⟶ w446770 I) (w179003 : W.IdealSheafData) (a : I) (V : W.affineOpens)
    (hV : (V : W.Opens) ≤ (Opens.map h.base).obj
      ((Scheme.Hom.opensFunctor (w091311 I a)).obj ⊤))
    (hV' : (V : W.Opens) ≤ (Opens.map h'.base).obj
      ((Scheme.Hom.opensFunctor (w091311 I a)).obj ⊤))
    (hnzd : w248658 (h ≫ w269420.w198080 I) (V : W.Opens) (a : R)
      ∈ nonZeroDivisors ↥(W.presheaf.obj (Opposite.op (V : W.Opens))))
    (u : ↥(W.presheaf.obj (Opposite.op (V : W.Opens))))
    (hu : w248658 (h' ≫ w269420.w198080 I) (V : W.Opens) (a : R)
      = u * w248658 (h ≫ w269420.w198080 I) (V : W.Opens) (a : R))
    (w963259 : ∀ r : R, w248658 (h ≫ w269420.w198080 I) (V : W.Opens) r
        - w248658 (h' ≫ w269420.w198080 I) (V : W.Opens) r
      ∈ Ideal.span {w248658 (h ≫ w269420.w198080 I) (V : W.Opens) (a : R)}
          * w179003.ideal V)
    (z : HomogeneousLocalization.Away (w329218 I) (w288251 I a)) :
    w688837 I h a (V : W.Opens) hV z - w688837 I h' a (V : W.Opens) hV' z
      ∈ w179003.ideal V := by
  refine w356750 (w688837 I h a (V : W.Opens) hV)
    (w688837 I h' a (V : W.Opens) hV') (w179003.ideal V)
    (Set.range ⇑(w501774 I a) ∪ Set.range (w224021 I a))
    (w976460 I a) ?_ z
  rintro b (⟨r, rfl⟩ | ⟨w277002, rfl⟩)
  · rw [w320156, w320156]
    exact (Ideal.mem_inf.mp (Ideal.mul_le_inf (w963259 r))).2
  · exact w505992 I a (w688837 I h a (V : W.Opens) hV)
      (w688837 I h' a (V : W.Opens) hV')
      (w248658 (h ≫ w269420.w198080 I) (V : W.Opens))
      (w248658 (h' ≫ w269420.w198080 I) (V : W.Opens)) (w179003.ideal V)
      (w320156 I h a (V : W.Opens) hV)
      (w320156 I h' a (V : W.Opens) hV')
      w963259 hnzd u hu w277002

theorem w465688 (I : Ideal R) {W : Scheme.{u}}
    (h h' : W ⟶ w446770 I) (𝔞 w179003 : W.IdealSheafData) (a : I) (V : W.affineOpens)
    (w763468 : 𝔞.subschemeι ≫ (h ≫ w269420.w198080 I)
      = 𝔞.subschemeι ≫ (h' ≫ w269420.w198080 I))
    (w275348 : (w907316 I).comap (h ≫ w269420.w198080 I)
      = (w907316 I).comap (h' ≫ w269420.w198080 I))
    (hfac : (w907316 I).comap (h ≫ w269420.w198080 I) * w179003 = 𝔞)
    (hV : (V : W.Opens) ≤ (Opens.map h.base).obj
      ((Scheme.Hom.opensFunctor (w091311 I a)).obj ⊤))
    (hV' : (V : W.Opens) ≤ (Opens.map h'.base).obj
      ((Scheme.Hom.opensFunctor (w091311 I a)).obj ⊤))
    (hnzd : w248658 (h ≫ w269420.w198080 I) (V : W.Opens) (a : R)
      ∈ nonZeroDivisors ↥(W.presheaf.obj (Opposite.op (V : W.Opens))))
    (w477261 : ((w907316 I).comap (h ≫ w269420.w198080 I)).ideal V
      = Ideal.span {w248658 (h ≫ w269420.w198080 I) (V : W.Opens) (a : R)}) :
    Scheme.Opens.ι ((Opens.map w179003.subschemeι.base).obj (V : W.Opens)) ≫ w179003.subschemeι ≫ h
      = Scheme.Opens.ι ((Opens.map w179003.subschemeι.base).obj (V : W.Opens)) ≫ w179003.subschemeι ≫ h' := by
  have hmem : w248658 (h' ≫ w269420.w198080 I) (V : W.Opens) (a : R)
      ∈ Ideal.span {w248658 (h ≫ w269420.w198080 I) (V : W.Opens) (a : R)} := by
    rw [← w477261, w275348, w433513 I h' a V hV']
    exact Ideal.mem_span_singleton_self _
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp hmem
  refine w862290 I h h' a w179003 V hV hV' (fun z => ?_)
  refine w724524 I h h' w179003 a V hV hV' hnzd u hu.symm (fun r => ?_) z
  exact w970689 I (h ≫ w269420.w198080 I) (h' ≫ w269420.w198080 I) 𝔞 w179003 V
    w763468 hfac (w248658 (h ≫ w269420.w198080 I) (V : W.Opens) (a : R)) w477261 r

theorem w639305 (I : Ideal R) {W : Scheme.{u}}
    (h h' : W ⟶ w446770 I) (𝔞 w179003 : W.IdealSheafData)
    (w763468 : 𝔞.subschemeι ≫ (h ≫ w269420.w198080 I)
      = 𝔞.subschemeι ≫ (h' ≫ w269420.w198080 I))
    (w275348 : (w907316 I).comap (h ≫ w269420.w198080 I)
      = (w907316 I).comap (h' ≫ w269420.w198080 I))
    (w846563 : w700544 ((w907316 I).comap (h ≫ w269420.w198080 I)))
    (hfac : (w907316 I).comap (h ≫ w269420.w198080 I) * w179003 = 𝔞)
    (w : ↥W) :
    ∃ (a : I) (V V' : W.affineOpens),
      w ∈ (V : W.Opens) ∧
      (Opens.map w179003.subschemeι.base).obj (V' : W.Opens)
        = (Opens.map w179003.subschemeι.base).obj (V : W.Opens) ∧
      (V' : W.Opens) ≤ (Opens.map h.base).obj
        ((Scheme.Hom.opensFunctor (w091311 I a)).obj ⊤) ∧
      (V' : W.Opens) ≤ (Opens.map h'.base).obj
        ((Scheme.Hom.opensFunctor (w091311 I a)).obj ⊤) ∧
      w248658 (h ≫ w269420.w198080 I) (V' : W.Opens) (a : R)
        ∈ nonZeroDivisors ↥(W.presheaf.obj (Opposite.op (V' : W.Opens))) ∧
      ((w907316 I).comap (h ≫ w269420.w198080 I)).ideal V'
        = Ideal.span {w248658 (h ≫ w269420.w198080 I) (V' : W.Opens) (a : R)} := by
  obtain ⟨a, V, hwV, w710458, w964799⟩ := w413814 I h w846563 w
  have w628565 : ((w907316 I).comap (h ≫ w269420.w198080 I)).ideal V
      = Ideal.span {w248658 (h ≫ w269420.w198080 I) (V : W.Opens) (a : R)} :=
    w433513 I h a V w710458
  have hsub := w955060 (h ≫ w269420.w198080 I)
    (h' ≫ w269420.w198080 I) 𝔞 w763468 V (a : R)
  have hmul : ((w907316 I).comap (h ≫ w269420.w198080 I) * w179003).ideal V
      = ((w907316 I).comap (h ≫ w269420.w198080 I)).ideal V * w179003.ideal V := rfl
  rw [← hfac, hmul, w628565] at hsub
  obtain ⟨c, hc, w215363⟩ := Ideal.mem_span_singleton_mul.mp hsub
  set f : ↥(W.presheaf.obj (Opposite.op (V : W.Opens))) := 1 - c with w388461
  have hf'' : w248658 (h' ≫ w269420.w198080 I) (V : W.Opens) (a : R)
      = w248658 (h ≫ w269420.w198080 I) (V : W.Opens) (a : R) * f := by
    rw [w388461]
    linear_combination w215363
  have hle : W.basicOpen f ≤ (V : W.Opens) := W.basicOpen_le f
  have w718637 : IsAffineOpen (W.basicOpen f) := V.2.basicOpen f
  have w614044 : W.basicOpen f ≤ (Opens.map h.base).obj
      ((Scheme.Hom.opensFunctor (w091311 I a)).obj ⊤) := le_trans hle w710458
  have w217862 : ((w907316 I).comap (h ≫ w269420.w198080 I)).ideal
        ⟨W.basicOpen f, w718637⟩
      = Ideal.span {w248658 (h ≫ w269420.w198080 I) (W.basicOpen f) (a : R)} :=
    w433513 I h a ⟨W.basicOpen f, w718637⟩ w614044
  have w235298 : w248658 (h ≫ w269420.w198080 I) (W.basicOpen f) (a : R)
      = (CommRingCat.Hom.hom (W.presheaf.map (homOfLE hle).op))
          (w248658 (h ≫ w269420.w198080 I) (V : W.Opens) (a : R)) :=
    w981581 (h ≫ w269420.w198080 I) hle (a : R)
  have w393772 : w248658 (h' ≫ w269420.w198080 I) (W.basicOpen f) (a : R)
      = (CommRingCat.Hom.hom (W.presheaf.map (homOfLE hle).op))
          (w248658 (h' ≫ w269420.w198080 I) (V : W.Opens) (a : R)) :=
    w981581 (h' ≫ w269420.w198080 I) hle (a : R)
  have hloc : IsLocalization.Away f ↥(W.presheaf.obj (Opposite.op (W.basicOpen f))) :=
    V.2.isLocalization_basicOpen f
  have hunit : IsUnit ((CommRingCat.Hom.hom (W.presheaf.map (homOfLE hle).op)) f) :=
    IsLocalization.map_units
      (S := ↥(W.presheaf.obj (Opposite.op (W.basicOpen f))))
      (M := Submonoid.powers f) ⟨f, Submonoid.mem_powers f⟩
  have w251531 : algebraMap ↥(W.presheaf.obj (Opposite.op (V : W.Opens)))
        ↥(W.presheaf.obj (Opposite.op (W.basicOpen f)))
        (w248658 (h ≫ w269420.w198080 I) (V : W.Opens) (a : R))
      ∈ nonZeroDivisors ↥(W.presheaf.obj (Opposite.op (W.basicOpen f))) := by
    have hcomap := IsLocalization.nonZeroDivisors_le_comap (M := Submonoid.powers f)
      (S := ↥(W.presheaf.obj (Opposite.op (W.basicOpen f))))
    exact hcomap w964799
  have w625906 : w248658 (h ≫ w269420.w198080 I) (W.basicOpen f) (a : R)
      ∈ nonZeroDivisors ↥(W.presheaf.obj (Opposite.op (W.basicOpen f))) := by
    rw [w235298]
    exact w251531
  have w883697 : w700544
      ((w907316 I).comap (h' ≫ w269420.w198080 I)) := by
    rw [← w275348]
    exact w846563
  have w078969 : ((w907316 I).comap (h' ≫ w269420.w198080 I)).ideal
        ⟨W.basicOpen f, w718637⟩
      = Ideal.span {w248658 (h' ≫ w269420.w198080 I) (W.basicOpen f) (a : R)} := by
    rw [← w275348, w217862, w235298, w393772, hf'', map_mul]
    exact (Ideal.span_singleton_mul_right_unit hunit _).symm
  have hpre : (Opens.map w179003.subschemeι.base).obj (W.basicOpen f)
      = (Opens.map w179003.subschemeι.base).obj (V : W.Opens) := by
    rw [Scheme.preimage_basicOpen]
    have happ : (CategoryTheory.ConcreteCategory.hom
        (Scheme.Hom.app w179003.subschemeι (V : W.Opens))) f = 1 := by
      show (CommRingCat.Hom.hom (Scheme.Hom.app w179003.subschemeι (V : W.Opens))) f = 1
      rw [w388461, map_sub, map_one, w791957 w179003 V hc, sub_zero]
    rw [happ, Scheme.basicOpen_one]
  refine ⟨a, V, ⟨W.basicOpen f, w718637⟩, hwV, hpre, w614044, ?_, w625906, w217862⟩
  intro x hx
  have w359046 := w407057 I h' w883697 x a
    ⟨⟨W.basicOpen f, w718637⟩, hx, w078969⟩
  rw [← Scheme.Hom.image_top_eq_opensRange] at w359046
  exact w359046

theorem w281773 (I : Ideal R) {W : Scheme.{u}}
    (ρ ρ' : W ⟶ Spec (CommRingCat.of R)) (𝔞 w179003 : W.IdealSheafData)
    (h h' : W ⟶ w446770 I)
    (w763468 : 𝔞.subschemeι ≫ ρ = 𝔞.subschemeι ≫ ρ')
    (w275348 : (w907316 I).comap ρ = (w907316 I).comap ρ')
    (w846563 : w700544 ((w907316 I).comap ρ))
    (hfac : (w907316 I).comap ρ * w179003 = 𝔞)
    (hh : h ≫ w269420.w198080 I = ρ)
    (hh' : h' ≫ w269420.w198080 I = ρ') :
    w179003.subschemeι ≫ h = w179003.subschemeι ≫ h' := by
  subst hh
  subst hh'
  choose a V V' hw hpre w412011 w111050 hn hs using
    w639305 I h h' 𝔞 w179003 w763468 w275348 w846563 hfac
  have hcov : ∀ z : ↥(w179003.subscheme), ∃ (w : ↥W)
      (y : ↥((Opens.map w179003.subschemeι.base).obj ((V w : W.Opens)))),
      (Scheme.Opens.ι ((Opens.map w179003.subschemeι.base).obj ((V w : W.Opens)))).base y = z := by
    intro z
    exact ⟨w179003.subschemeι.base z, ⟨z, hw (w179003.subschemeι.base z)⟩, rfl⟩
  refine Scheme.Cover.hom_ext
    (Scheme.Cover.mkOfCovers (↥W)
      (fun w => Scheme.Opens.toScheme
        ((Opens.map w179003.subschemeι.base).obj ((V w : W.Opens))))
      (fun w => Scheme.Opens.ι
        ((Opens.map w179003.subschemeι.base).obj ((V w : W.Opens)))) hcov) _ _ ?_
  intro w
  show Scheme.Opens.ι ((Opens.map w179003.subschemeι.base).obj ((V w : W.Opens)))
        ≫ (w179003.subschemeι ≫ h)
      = Scheme.Opens.ι ((Opens.map w179003.subschemeι.base).obj ((V w : W.Opens)))
        ≫ (w179003.subschemeι ≫ h')
  rw [← hpre w]
  exact w465688 I h h' 𝔞 w179003 (a w) (V' w) w763468 w275348 hfac
    (w412011 w) (w111050 w) (hn w) (hs w)

end Geometry

end w947660
