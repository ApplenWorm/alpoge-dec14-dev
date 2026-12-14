import Mathlib
import R.M20593
import R.M41228
import R.M25636
import R.M17658
import R.M27649

open CategoryTheory AlgebraicGeometry Opposite

noncomputable section

namespace w947660

universe u

def w248658 {A : Type u} [CommRing A] {W : Scheme.{u}}
    (g : W ⟶ Spec (CommRingCat.of A)) (V : W.Opens) : A →+* ↥Γ(W, V) :=
  ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
    g.appLE ⊤ V (le_top.trans (Scheme.Hom.preimage_top g).ge)).hom

theorem w176310 {A : Type u} [CommRing A] {W : Scheme.{u}}
    (g : W ⟶ Spec (CommRingCat.of A)) (V : W.Opens) (r : A) :
    w248658 g V r =
      (g.appLE ⊤ V (le_top.trans (Scheme.Hom.preimage_top g).ge)).hom
        ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom r) := rfl

theorem w981581 {A : Type u} [CommRing A] {W : Scheme.{u}}
    (g : W ⟶ Spec (CommRingCat.of A)) {V V' : W.Opens} (hV : V' ≤ V) (r : A) :
    w248658 g V' r =
      (W.presheaf.map (homOfLE hV).op).hom (w248658 g V r) := by
  have w428092 : W.presheaf.map
        (homOfLE (le_top.trans (Scheme.Hom.preimage_top g).ge : V' ≤ g ⁻¹ᵁ ⊤)).op
      = W.presheaf.map
          (homOfLE (le_top.trans (Scheme.Hom.preimage_top g).ge : V ≤ g ⁻¹ᵁ ⊤)).op ≫
        W.presheaf.map (homOfLE hV).op :=
    W.presheaf.map_comp
      (homOfLE (le_top.trans (Scheme.Hom.preimage_top g).ge : V ≤ g ⁻¹ᵁ ⊤)).op
      (homOfLE hV).op
  have key : g.appLE ⊤ V' (le_top.trans (Scheme.Hom.preimage_top g).ge) =
      g.appLE ⊤ V (le_top.trans (Scheme.Hom.preimage_top g).ge) ≫
        W.presheaf.map (homOfLE hV).op := by
    show g.app ⊤ ≫ W.presheaf.map
          (homOfLE (le_top.trans (Scheme.Hom.preimage_top g).ge : V' ≤ g ⁻¹ᵁ ⊤)).op
        = (g.app ⊤ ≫ W.presheaf.map
            (homOfLE (le_top.trans (Scheme.Hom.preimage_top g).ge : V ≤ g ⁻¹ᵁ ⊤)).op) ≫
          W.presheaf.map (homOfLE hV).op
    rw [Category.assoc, ← w428092]
  exact congrArg
    (fun φ : Γ(Spec (CommRingCat.of A), (⊤ : (Spec (CommRingCat.of A)).Opens)) ⟶ Γ(W, V') =>
      φ.hom ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom r)) key

theorem w208721 {R : Type u} [CommRing R] (I : Ideal R) {W : Scheme.{u}}
    (g : W ⟶ Spec (CommRingCat.of R)) (V : W.affineOpens) :
    ((w907316 I).comap g).ideal V = Ideal.map (w248658 g (V : W.Opens)) I := by
  have h1 := Scheme.IdealSheafData.w513275 (w907316 I) g
      ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of R))⟩ V
      (le_top.trans (Scheme.Hom.preimage_top g).ge)
  rw [w700563, Ideal.map_map] at h1
  exact h1

private theorem w128210 {A : Type u} [CommRing A] (S : Submonoid A) (x : A)
    (n : ℕ) :
    Localization.mk x (1 : S) ^ n = Localization.mk (x ^ n) (1 : S) := by
  rw [Localization.mk_one_eq_algebraMap, Localization.mk_one_eq_algebraMap, map_pow]

private theorem w910793 {R : Type u} [CommRing R] (I : Ideal R) (a : ↥I) (r : R) :
    (w501774 I a r).val =
      Localization.mk ((w538680 I r : ↥(w329218 I 0)) : ↥(reesAlgebra I))
        (1 : ↥(Submonoid.powers (w288251 I a))) := by
  rw [w746513]
  rfl

theorem w413743 {R : Type u} [CommRing R] (I : Ideal R) (a : ↥I)
    (z : HomogeneousLocalization.Away (w329218 I) (w288251 I a)) :
    ∃ (n : ℕ) (r : R), z * w501774 I a (a : R) ^ n = w501774 I a r := by
  obtain ⟨k, hk⟩ := z.den_mem
  obtain ⟨s, hs, hnum⟩ := (w197931 I z.deg z.num).mp z.num_mem_deg
  have w337600 : ((z.den : ↥(reesAlgebra I)) : Polynomial R)
      = Polynomial.monomial k ((a : R) ^ k) := by
    rw [← hk]
    simp [w113668, Polynomial.monomial_pow]
  by_cases hik : z.deg = k
  · refine ⟨k, s, ?_⟩
    apply HomogeneousLocalization.val_injective
    have key : z.num * ((w538680 I (a : R) : ↥(w329218 I 0)) : ↥(reesAlgebra I)) ^ k
        = z.den * ((w538680 I s : ↥(w329218 I 0)) : ↥(reesAlgebra I)) := by
      apply Subtype.ext
      push_cast
      rw [hnum, w337600, hik, w346961, w346961,
        ← Polynomial.C_pow, ← Polynomial.monomial_zero_left, ← Polynomial.monomial_zero_left,
        Polynomial.monomial_mul_monomial, Polynomial.monomial_mul_monomial, mul_comm]
    simp only [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow,
      z.eq_num_div_den, w910793, w128210, Localization.mk_mul, mul_one]
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simpa using key⟩
  · refine ⟨0, 0, ?_⟩
    apply HomogeneousLocalization.val_injective
    have hak : (a : R) ^ k = 0 := by
      have h0 := (w756753 I z.deg z.den).mp z.den_mem_deg k (Ne.symm hik)
      rw [w337600] at h0
      simpa using h0
    have w567160 : (z.den : ↥(reesAlgebra I)) = 0 := by
      apply Subtype.ext
      rw [w337600, hak]
      simp
    have w753407 : (0 : ↥(reesAlgebra I)) ∈ Submonoid.powers (w288251 I a) := ⟨k, hk.trans w567160⟩
    simp only [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow,
      z.eq_num_div_den, w910793, w128210, Localization.mk_mul, mul_one]
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨⟨0, w753407⟩, by simp [w567160]⟩

def w688837 {R : Type u} [CommRing R] (I : Ideal R) {W : Scheme.{u}}
    (h : W ⟶ w446770 I) (b : ↥I) (V : W.Opens)
    (hV : V ≤ h ⁻¹ᵁ (w091311 I b ''ᵁ ⊤)) :
    HomogeneousLocalization.Away (w329218 I) (w288251 I b) →+* ↥Γ(W, V) :=
  ((w973495 I b).hom ≫ h.appLE (w091311 I b ''ᵁ ⊤) V hV).hom

theorem w357395 {R : Type u} [CommRing R] (I : Ideal R) {W : Scheme.{u}}
    (h : W ⟶ w446770 I) (b : ↥I) (V : W.Opens)
    (hV : V ≤ h ⁻¹ᵁ (w091311 I b ''ᵁ ⊤))
    (z : HomogeneousLocalization.Away (w329218 I) (w288251 I b)) :
    w688837 I h b V hV z =
      (h.appLE (w091311 I b ''ᵁ ⊤) V hV).hom ((w973495 I b).hom.hom z) :=
  rfl

theorem w320156 {R : Type u} [CommRing R] (I : Ideal R) {W : Scheme.{u}}
    (h : W ⟶ w446770 I) (b : ↥I) (V : W.Opens)
    (hV : V ≤ h ⁻¹ᵁ (w091311 I b ''ᵁ ⊤)) (r : R) :
    w688837 I h b V hV (w501774 I b r) =
      w248658 (h ≫ w269420.w198080 I) V r := by
  have key : CommRingCat.ofHom (w501774 I b) ≫ ((w973495 I b).hom ≫
        h.appLE (w091311 I b ''ᵁ ⊤) V hV)
      = (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
        (h ≫ w269420.w198080 I).appLE ⊤ V
          (le_top.trans (Scheme.Hom.preimage_top (h ≫ w269420.w198080 I)).ge) := by
    rw [← Category.assoc, w632643, Category.assoc,
      Scheme.Hom.appLE_comp_appLE]
  exact congrArg (fun φ : CommRingCat.of R ⟶ Γ(W, V) => φ.hom r) key

theorem w433513 {R : Type u} [CommRing R] (I : Ideal R)
    {W : Scheme.{u}} (h : W ⟶ w446770 I) (a : ↥I) (V : W.affineOpens)
    (hV : (V : W.Opens) ≤ h ⁻¹ᵁ (w091311 I a ''ᵁ ⊤)) :
    ((w907316 I).comap (h ≫ w269420.w198080 I)).ideal V =
      Ideal.span
        {w248658 (h ≫ w269420.w198080 I) (V : W.Opens) (a : R)} := by
  have hfac : w248658 (h ≫ w269420.w198080 I) (V : W.Opens)
      = RingHom.comp (w688837 I h a (V : W.Opens) hV) (w501774 I a) := by
    ext r
    exact (w320156 I h a (V : W.Opens) hV r).symm
  have h2 : Ideal.map (w248658 (h ≫ w269420.w198080 I) (V : W.Opens)) I
      = Ideal.span
          {w688837 I h a (V : W.Opens) hV (w501774 I a (a : R))} := by
    rw [hfac, ← Ideal.map_map, w225519 I a, Ideal.map_span, Set.image_singleton]
  rw [w208721 I (h ≫ w269420.w198080 I) V, h2,
    w320156 I h a (V : W.Opens) hV (a : R)]

private theorem w376267 {B : Type u} [CommRing B] {s t : B}
    (hs : s ∈ nonZeroDivisors B)
    (hst : Ideal.span ({s} : Set B) = Ideal.span ({t} : Set B)) :
    t ∈ nonZeroDivisors B := by
  obtain ⟨hs1, w344415⟩ := mem_nonZeroDivisors_iff.mp hs
  have h1 : t ∈ Ideal.span ({s} : Set B) := by
    rw [hst]; exact Ideal.mem_span_singleton_self t
  have h2 : s ∈ Ideal.span ({t} : Set B) := by
    rw [← hst]; exact Ideal.mem_span_singleton_self s
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp h1
  obtain ⟨v, w573381⟩ := Ideal.mem_span_singleton'.mp h2
  have h3 : v * (u * s) = s := by rw [hu, w573381]
  have hss : s * (1 - v * u) = 0 := by linear_combination -h3
  have h4 : (1 : B) - v * u = 0 := hs1 _ hss
  have hvu : v * u = 1 := by linear_combination -h4
  have key : ∀ y : B, t * y = 0 → y = 0 := by
    intro y hy
    have h5 : s * (u * y) = 0 := by linear_combination hy + y * hu
    have w911673 : u * y = 0 := hs1 _ h5
    linear_combination v * w911673 - y * hvu
  rw [mem_nonZeroDivisors_iff]
  exact ⟨key, fun y hy => key y (by rw [mul_comm]; exact hy)⟩

private theorem w110805 {R : Type u} [CommRing R] (I : Ideal R)
    {W : Scheme.{u}} (g : W ⟶ Spec (CommRingCat.of R)) {V V' : W.Opens} (hV : V' ≤ V) :
    Ideal.map (w248658 g V') I
      = Ideal.map (W.presheaf.map (homOfLE hV).op).hom (Ideal.map (w248658 g V) I) := by
  have e : (W.presheaf.map (homOfLE hV).op).hom.comp (w248658 g V) = w248658 g V' :=
    RingHom.ext fun x => (w981581 g hV x).symm
  rw [Ideal.map_map, e]

private theorem w060484 {R : Type u} [CommRing R] (I : Ideal R)
    (p : ↥(w446770 I)) :
    ∃ c : ↥I, p ∈ (w091311 I c).opensRange := by
  have hcov : (⨆ c : ↥I, (w091311 I c).opensRange) = ⊤ := by
    simp only [w686611]
    exact w231310 I
  have hp : p ∈ (⨆ c : ↥I, (w091311 I c).opensRange) := by
    rw [hcov]; trivial
  simpa using hp

private theorem w818789 {W : Scheme.{u}} {U : W.Opens}
    (hU : IsAffineOpen U) (r : ↥Γ(W, U)) {s : ↥Γ(W, U)} (hs : s ∈ nonZeroDivisors ↥Γ(W, U))
    (hle : W.basicOpen r ≤ U) :
    (W.presheaf.map (homOfLE hle).op).hom s ∈ nonZeroDivisors ↥Γ(W, W.basicOpen r) := by
  have := hU.isLocalization_basicOpen r
  exact IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers r)
    ↥Γ(W, W.basicOpen r) hs

private theorem w155072 {R : Type u} [CommRing R] (I : Ideal R)
    (c a : ↥I) :
    HomogeneousLocalization.Away.isLocalizationElem
        (w096646 I c) (w096646 I a)
      = w224021 I c a := by
  apply HomogeneousLocalization.val_injective
  rw [w304241]
  simp [HomogeneousLocalization.Away.isLocalizationElem, HomogeneousLocalization.val_mk, pow_one]

private theorem w810095 {R : Type u} [CommRing R] (I : Ideal R)
    (c : ↥I) (z : HomogeneousLocalization.Away (w329218 I) (w288251 I c)) :
    w091311 I c ⁻¹ᵁ
        ((w446770 I).basicOpen ((w973495 I c).hom.hom z))
      = PrimeSpectrum.basicOpen z := by
  have e : (⊤ : (Spec (CommRingCat.of
        (HomogeneousLocalization.Away (w329218 I) (w288251 I c)))).Opens)
      ≤ w091311 I c ⁻¹ᵁ (w091311 I c ''ᵁ ⊤) := by
    intro x _
    exact ⟨x, trivial, rfl⟩
  have happ : (w091311 I c).appLE (w091311 I c ''ᵁ ⊤) ⊤ e
      = ((w091311 I c).appIso ⊤).hom := by
    rw [Scheme.Hom.appIso_hom]
    rfl
  have hiso : (((w091311 I c).appIso ⊤).hom).hom ((w973495 I c).hom.hom z)
      = (Scheme.ΓSpecIso (CommRingCat.of
          (HomogeneousLocalization.Away (w329218 I) (w288251 I c)))).inv.hom z := by
    rw [w021898]
    exact congrArg
      (fun φ : Γ(Spec (CommRingCat.of
            (HomogeneousLocalization.Away (w329218 I) (w288251 I c))), ⊤) ⟶
          Γ(Spec (CommRingCat.of
            (HomogeneousLocalization.Away (w329218 I) (w288251 I c))), ⊤) =>
        φ.hom ((Scheme.ΓSpecIso (CommRingCat.of
          (HomogeneousLocalization.Away (w329218 I) (w288251 I c)))).inv.hom z))
      ((w091311 I c).appIso ⊤).inv_hom_id
  have h2 : (Spec (CommRingCat.of
        (HomogeneousLocalization.Away (w329218 I) (w288251 I c)))).basicOpen
        ((Scheme.ΓSpecIso (CommRingCat.of
          (HomogeneousLocalization.Away (w329218 I) (w288251 I c)))).inv.hom z)
      = PrimeSpectrum.basicOpen z :=
    basicOpen_eq_of_affine
      (R := CommRingCat.of (HomogeneousLocalization.Away (w329218 I) (w288251 I c))) z
  have h1 : (Spec (CommRingCat.of
        (HomogeneousLocalization.Away (w329218 I) (w288251 I c)))).basicOpen
        (((w091311 I c).appLE (w091311 I c ''ᵁ ⊤) ⊤ e).hom
          ((w973495 I c).hom.hom z))
      = ⊤ ⊓ w091311 I c ⁻¹ᵁ
          ((w446770 I).basicOpen ((w973495 I c).hom.hom z)) :=
    Scheme.basicOpen_appLE (w091311 I c) ⊤ (w091311 I c ''ᵁ ⊤) e
      ((w973495 I c).hom.hom z)
  rw [happ, hiso, h2, top_inf_eq] at h1
  exact h1.symm

private theorem w149243 {R : Type u} [CommRing R] (I : Ideal R)
    (c a : ↥I) :
    (w446770 I).basicOpen ((w973495 I c).hom.hom (w224021 I c a))
      ≤ (w091311 I a).opensRange := by
  have hpre : w091311 I c ⁻¹ᵁ (w091311 I a).opensRange
      = PrimeSpectrum.basicOpen (w224021 I c a) := by
    rw [w686611, w585150, ← w155072 I c a]
    exact Proj.awayι_preimage_basicOpen (w329218 I) (w096646 I c) Nat.one_pos
      (w096646 I a) Nat.one_pos
  intro p hp
  have hsub : (w446770 I).basicOpen ((w973495 I c).hom.hom (w224021 I c a))
      ≤ w091311 I c ''ᵁ ⊤ := Scheme.basicOpen_le _ _
  obtain ⟨q, -, hq⟩ := hsub hp
  rw [← hq] at hp
  have w423175 : q ∈ w091311 I c ⁻¹ᵁ
      ((w446770 I).basicOpen ((w973495 I c).hom.hom (w224021 I c a))) := hp
  rw [w810095, ← hpre] at w423175
  rw [← hq]
  exact w423175

private theorem w172428 {R : Type u} [CommRing R] (I : Ideal R) {W : Scheme.{u}}
    (h : W ⟶ w446770 I) (c : ↥I) (V : W.Opens)
    (hV : V ≤ h ⁻¹ᵁ (w091311 I c ''ᵁ ⊤))
    (z : HomogeneousLocalization.Away (w329218 I) (w288251 I c)) :
    W.basicOpen (w688837 I h c V hV z)
      = V ⊓ h ⁻¹ᵁ ((w446770 I).basicOpen ((w973495 I c).hom.hom z)) := by
  rw [w357395]
  exact Scheme.basicOpen_appLE h V (w091311 I c ''ᵁ ⊤) hV
    ((w973495 I c).hom.hom z)

private theorem w208444 {R : Type u} [CommRing R]
    (I : Ideal R) {W : Scheme.{u}} (h : W ⟶ w446770 I) (c a : ↥I) (V : W.Opens)
    (hV : V ≤ h ⁻¹ᵁ (w091311 I c ''ᵁ ⊤)) {w : ↥W}
    (hw : w ∈ W.basicOpen (w688837 I h c V hV (w224021 I c a))) :
    h.base w ∈ (w091311 I a).opensRange := by
  rw [w172428 I h c V hV (w224021 I c a)] at hw
  have w503105 : h.base w ∈
      (w446770 I).basicOpen ((w973495 I c).hom.hom (w224021 I c a)) := hw.2
  exact w149243 I c a w503105

theorem w407057 {R : Type u} [CommRing R]
    (I : Ideal R) {W : Scheme.{u}} (h : W ⟶ w446770 I)
    (w846563 : w700544 ((w907316 I).comap (h ≫ w269420.w198080 I)))
    (w : ↥W) (a : ↥I)
    (hex : ∃ V : W.affineOpens, w ∈ (V : W.Opens) ∧
      ((w907316 I).comap (h ≫ w269420.w198080 I)).ideal V =
        Ideal.span
          {w248658 (h ≫ w269420.w198080 I) (V : W.Opens) (a : R)}) :
    h.base w ∈ (w091311 I a).opensRange := by
  obtain ⟨V, hwV, w937810⟩ := hex
  obtain ⟨c, hc⟩ := w060484 I (h.base w)
  obtain ⟨w410706, g, w616946, w781073, w481861⟩ := w846563 w
  have w822086 : w ∈ ((V : W.Opens) ⊓ h ⁻¹ᵁ (w091311 I c ''ᵁ ⊤) : W.Opens) := by
    refine ⟨hwV, ?_⟩
    rw [Scheme.Hom.image_top_eq_opensRange]
    exact hc
  obtain ⟨r, w858070, hwr⟩ := w410706.2.exists_basicOpen_le
    (⟨w, w822086⟩ : ↥((V : W.Opens) ⊓ h ⁻¹ᵁ (w091311 I c ''ᵁ ⊤) : W.Opens)) w616946
  have w621507 : IsAffineOpen (W.basicOpen r) := w410706.2.basicOpen r
  have w528567 : W.basicOpen r ≤ (V : W.Opens) := le_trans w858070 inf_le_left
  have hVc : W.basicOpen r ≤ h ⁻¹ᵁ (w091311 I c ''ᵁ ⊤) := le_trans w858070 inf_le_right
  have hVU : W.basicOpen r ≤ (w410706 : W.Opens) := W.basicOpen_le r
  have w896231 : Ideal.map (w248658 (h ≫ w269420.w198080 I) (W.basicOpen r)) I
      = Ideal.span {w248658 (h ≫ w269420.w198080 I) (W.basicOpen r) (c : R)} := by
    have e1 := w208721 I (h ≫ w269420.w198080 I)
      (⟨W.basicOpen r, w621507⟩ : W.affineOpens)
    have e2 := w433513 I h c
      (⟨W.basicOpen r, w621507⟩ : W.affineOpens) hVc
    exact e1.symm.trans e2
  have w503267 : Ideal.map (w248658 (h ≫ w269420.w198080 I) (W.basicOpen r)) I
      = Ideal.span {w248658 (h ≫ w269420.w198080 I) (W.basicOpen r) (a : R)} := by
    have e1 : Ideal.map (w248658 (h ≫ w269420.w198080 I) (V : W.Opens)) I
        = Ideal.span {w248658 (h ≫ w269420.w198080 I) (V : W.Opens) (a : R)} :=
      (w208721 I (h ≫ w269420.w198080 I) V).symm.trans w937810
    rw [w110805 I (h ≫ w269420.w198080 I) w528567, e1, Ideal.map_span,
      Set.image_singleton, ← w981581 (h ≫ w269420.w198080 I) w528567 (a : R)]
  have w588374 : Ideal.map (w248658 (h ≫ w269420.w198080 I) (W.basicOpen r)) I
      = Ideal.span {(W.presheaf.map (homOfLE hVU).op).hom g} := by
    have e1 : Ideal.map (w248658 (h ≫ w269420.w198080 I) (w410706 : W.Opens)) I
        = Ideal.span {g} :=
      (w208721 I (h ≫ w269420.w198080 I) w410706).symm.trans w481861
    rw [w110805 I (h ≫ w269420.w198080 I) hVU, e1, Ideal.map_span,
      Set.image_singleton]
  have w919581 : w248658 (h ≫ w269420.w198080 I) (W.basicOpen r) (c : R)
      ∈ nonZeroDivisors ↥Γ(W, W.basicOpen r) :=
    w376267 (w818789 w410706.2 r w781073 hVU)
      (w588374.symm.trans w896231)
  have w036682 : w248658 (h ≫ w269420.w198080 I) (W.basicOpen r) (a : R)
      = w688837 I h c (W.basicOpen r) hVc (w224021 I c a) *
        w248658 (h ≫ w269420.w198080 I) (W.basicOpen r) (c : R) := by
    rw [← w320156 I h c (W.basicOpen r) hVc (a : R),
      ← w320156 I h c (W.basicOpen r) hVc (c : R), ← map_mul,
      w542226 I c a]
  have w395796 : w248658 (h ≫ w269420.w198080 I) (W.basicOpen r) (c : R)
      ∈ Ideal.span {w248658 (h ≫ w269420.w198080 I) (W.basicOpen r) (a : R)} := by
    rw [← w503267]
    exact Ideal.mem_map_of_mem _ c.2
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp w395796
  have hnz := mem_nonZeroDivisors_iff.mp w919581
  have h1 : w248658 (h ≫ w269420.w198080 I) (W.basicOpen r) (c : R) *
      (1 - d * w688837 I h c (W.basicOpen r) hVc (w224021 I c a)) = 0 := by
    linear_combination -hd + d * w036682
  have h2 : (1 : ↥Γ(W, W.basicOpen r)) -
      d * w688837 I h c (W.basicOpen r) hVc (w224021 I c a) = 0 := hnz.1 _ h1
  have hunit : IsUnit (w688837 I h c (W.basicOpen r) hVc (w224021 I c a)) :=
    ⟨⟨w688837 I h c (W.basicOpen r) hVc (w224021 I c a), d,
      by linear_combination -h2, by linear_combination -h2⟩, rfl⟩
  have hmem : w ∈ W.basicOpen (w688837 I h c (W.basicOpen r) hVc (w224021 I c a)) := by
    rw [W.basicOpen_of_isUnit hunit]
    exact hwr
  exact w208444 I h c a (W.basicOpen r) hVc hmem

private theorem w336584 {R : Type u} [CommRing R] (I : Ideal R)
    {W : Scheme.{u}} (h : W ⟶ w446770 I)
    (w846563 : w700544 ((w907316 I).comap (h ≫ w269420.w198080 I)))
    (a : ↥I) (w : ↥W) :
    w ∈ h ⁻¹ᵁ (w091311 I a ''ᵁ ⊤) ↔
      ∃ V : W.affineOpens, w ∈ (V : W.Opens) ∧
        ((w907316 I).comap (h ≫ w269420.w198080 I)).ideal V =
          Ideal.span {w248658 (h ≫ w269420.w198080 I) (V : W.Opens) (a : R)} := by
  constructor
  · intro hw
    have hw' : w ∈ ((h ⁻¹ᵁ (w091311 I a ''ᵁ ⊤) : W.Opens) : Set ↥W) := hw
    obtain ⟨v, w573381, hwV, w525143⟩ :=
      (W.isBasis_affineOpens).exists_subset_of_mem_open hw'
        (TopologicalSpace.Opens.isOpen (h ⁻¹ᵁ (w091311 I a ''ᵁ ⊤)))
    obtain ⟨V, w552039, rfl⟩ := w573381
    have hle : ((⟨V, w552039⟩ : W.affineOpens) : W.Opens)
        ≤ h ⁻¹ᵁ (w091311 I a ''ᵁ ⊤) := SetLike.coe_subset_coe.mp w525143
    exact ⟨⟨V, w552039⟩, hwV, w433513 I h a ⟨V, w552039⟩ hle⟩
  · intro hex
    have hmem := w407057 I h w846563 w a hex
    rw [Scheme.Hom.image_top_eq_opensRange]
    exact hmem

theorem w792526 {R : Type u} [CommRing R] {I : Ideal R} {W : Scheme.{u}}
    (h₁ h₂ : W ⟶ w446770 I)
    (he : h₁ ≫ w269420.w198080 I = h₂ ≫ w269420.w198080 I)
    (w846563 : w700544 ((w907316 I).comap (h₁ ≫ w269420.w198080 I)))
    (a : ↥I) :
    h₁ ⁻¹ᵁ (w091311 I a ''ᵁ ⊤) = h₂ ⁻¹ᵁ (w091311 I a ''ᵁ ⊤) := by
  have w687461 : w700544 ((w907316 I).comap (h₂ ≫ w269420.w198080 I)) := by
    rw [← he]
    exact w846563
  apply TopologicalSpace.Opens.ext
  apply Set.ext
  intro w
  have e1 := w336584 I h₁ w846563 a w
  have e2 := w336584 I h₂ w687461 a w
  rw [he] at e1
  exact e1.trans e2.symm

theorem w413814 {R : Type u} [CommRing R] (I : Ideal R)
    {W : Scheme.{u}} (h : W ⟶ w446770 I)
    (w846563 : w700544 ((w907316 I).comap (h ≫ w269420.w198080 I)))
    (w : ↥W) :
    ∃ (a : ↥I) (V : W.affineOpens), w ∈ (V : W.Opens) ∧
      (V : W.Opens) ≤ h ⁻¹ᵁ (w091311 I a ''ᵁ ⊤) ∧
      w248658 (h ≫ w269420.w198080 I) (V : W.Opens) (a : R) ∈
        nonZeroDivisors ↥Γ(W, (V : W.Opens)) := by
  obtain ⟨a, ha⟩ := w060484 I (h.base w)
  have w369790 : w ∈ h ⁻¹ᵁ (w091311 I a ''ᵁ ⊤) := by
    have h1 := ha
    rw [← Scheme.Hom.image_top_eq_opensRange (w091311 I a)] at h1
    exact h1
  obtain ⟨U, c, w616946, w919581, w547959⟩ := w846563 w
  have w581553 : IsAffineOpen (U : W.Opens) := U.2
  obtain ⟨t, w669565, hwt⟩ :=
    w581553.exists_basicOpen_le (V := h ⁻¹ᵁ (w091311 I a ''ᵁ ⊤)) ⟨w, w369790⟩ w616946
  have w122475 : w ∈ W.basicOpen t := hwt
  have : IsLocalization.Away t ↥Γ(W, W.basicOpen t) := w581553.isLocalization_basicOpen t
  have hres : w248658 (h ≫ w269420.w198080 I) (W.basicOpen t)
      = RingHom.comp (algebraMap (↥Γ(W, (U : W.Opens))) (↥Γ(W, W.basicOpen t)))
          (w248658 (h ≫ w269420.w198080 I) (U : W.Opens)) := by
    ext r
    exact w981581 (h ≫ w269420.w198080 I) (W.basicOpen_le t) r
  have w618471 : Ideal.map (w248658 (h ≫ w269420.w198080 I) (U : W.Opens)) I
      = Ideal.span {c} := by
    rw [← w208721 I (h ≫ w269420.w198080 I) U]
    exact w547959
  have w890727 : Ideal.map (w248658 (h ≫ w269420.w198080 I) (W.basicOpen t)) I
      = Ideal.span {algebraMap (↥Γ(W, (U : W.Opens))) (↥Γ(W, W.basicOpen t)) c} := by
    rw [hres, ← Ideal.map_map, w618471, Ideal.map_span, Set.image_singleton]
  have e1 : ((w907316 I).comap (h ≫ w269420.w198080 I)).ideal
        ⟨W.basicOpen t, w581553.basicOpen t⟩
      = Ideal.map (w248658 (h ≫ w269420.w198080 I) (W.basicOpen t)) I :=
    w208721 I (h ≫ w269420.w198080 I) ⟨W.basicOpen t, w581553.basicOpen t⟩
  have e2 : ((w907316 I).comap (h ≫ w269420.w198080 I)).ideal
        ⟨W.basicOpen t, w581553.basicOpen t⟩
      = Ideal.span {w248658 (h ≫ w269420.w198080 I) (W.basicOpen t) (a : R)} :=
    w433513 I h a ⟨W.basicOpen t, w581553.basicOpen t⟩ w669565
  have w477261 : Ideal.span {algebraMap (↥Γ(W, (U : W.Opens))) (↥Γ(W, W.basicOpen t)) c}
      = Ideal.span {w248658 (h ≫ w269420.w198080 I) (W.basicOpen t) (a : R)} :=
    w890727.symm.trans (e1.symm.trans e2)
  have w145499 : algebraMap (↥Γ(W, (U : W.Opens))) (↥Γ(W, W.basicOpen t)) c
      ∈ Ideal.span {w248658 (h ≫ w269420.w198080 I) (W.basicOpen t) (a : R)} := by
    rw [← w477261]
    exact Ideal.mem_span_singleton_self _
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp w145499
  have w502721 : algebraMap (↥Γ(W, (U : W.Opens))) (↥Γ(W, W.basicOpen t)) c
      ∈ nonZeroDivisors ↥Γ(W, W.basicOpen t) :=
    IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers t)
      ↥Γ(W, W.basicOpen t) w919581
  have w491527 : d * w248658 (h ≫ w269420.w198080 I) (W.basicOpen t) (a : R)
      ∈ nonZeroDivisors ↥Γ(W, W.basicOpen t) := by
    rw [hd]
    exact w502721
  exact ⟨a, ⟨W.basicOpen t, w581553.basicOpen t⟩, w122475, w669565,
    (mul_mem_nonZeroDivisors.mp w491527).2⟩

private theorem w134166 {R : Type u} [CommRing R] (I : Ideal R) {W : Scheme.{u}}
    (h : W ⟶ w446770 I) (a : ↥I) (V : W.Opens)
    (hV : V ≤ h ⁻¹ᵁ (w091311 I a ''ᵁ ⊤))
    (z : HomogeneousLocalization.Away (w329218 I) (w288251 I a)) (n : ℕ) (r : R)
    (hnr : z * w501774 I a (a : R) ^ n = w501774 I a r) :
    w688837 I h a V hV z * w248658 (h ≫ w269420.w198080 I) V (a : R) ^ n
      = w248658 (h ≫ w269420.w198080 I) V r := by
  have w462571 : w688837 I h a V hV (w501774 I a (a : R) ^ n)
      = w688837 I h a V hV (w501774 I a (a : R)) ^ n :=
    map_pow (w688837 I h a V hV) (w501774 I a (a : R)) n
  have h0 : w688837 I h a V hV (z * w501774 I a (a : R) ^ n)
      = w688837 I h a V hV (w501774 I a r) := by rw [hnr]
  rw [map_mul, w462571, w320156, w320156] at h0
  exact h0

private def w439639 {W : Scheme.{u}} (w093824 : ↥W → W.Opens)
    (w440107 : ∀ w : ↥W, IsAffineOpen (w093824 w)) (hmem : ∀ w : ↥W, w ∈ w093824 w) : W.OpenCover :=
  Scheme.Cover.mkOfCovers ↥W (fun w => Spec Γ(W, w093824 w)) (fun w => (w440107 w).fromSpec)
    (fun x => by
      have hx : x ∈ Set.range ((w440107 x).fromSpec).base := by
        rw [(w440107 x).range_fromSpec]
        exact hmem x
      obtain ⟨y, hy⟩ := hx
      exact ⟨x, y, hy⟩)
    (fun w => inferInstance)

private theorem w949487 {R : Type u} [CommRing R] {I : Ideal R}
    {W : Scheme.{u}} (h₁ h₂ : W ⟶ w446770 I)
    (he : h₁ ≫ w269420.w198080 I = h₂ ≫ w269420.w198080 I)
    (w846563 : w700544 ((w907316 I).comap (h₁ ≫ w269420.w198080 I)))
    (a : ↥I) (V : W.Opens) (w440107 : IsAffineOpen V)
    (hle : V ≤ h₁ ⁻¹ᵁ (w091311 I a ''ᵁ ⊤))
    (hnzd : w248658 (h₁ ≫ w269420.w198080 I) V (a : R) ∈
      nonZeroDivisors ↥Γ(W, V)) :
    w440107.fromSpec ≫ h₁ = w440107.fromSpec ≫ h₂ := by
  have hle₂ : V ≤ h₂ ⁻¹ᵁ (w091311 I a ''ᵁ ⊤) := by
    rw [← w792526 h₁ h₂ he w846563 a]
    exact hle
  have w109946 : IsAffineOpen (w091311 I a ''ᵁ ⊤) :=
    (isAffineOpen_top _).image_of_isOpenImmersion (w091311 I a)
  have hcp : w688837 I h₁ a V hle = w688837 I h₂ a V hle₂ := by
    refine RingHom.ext fun z => ?_
    obtain ⟨n, r, hnr⟩ := w413743 I a z
    have w456038 := w134166 I h₁ a V hle z n r hnr
    have w475049 := w134166 I h₂ a V hle₂ z n r hnr
    rw [← he] at w475049
    exact (mul_cancel_right_mem_nonZeroDivisors (pow_mem hnzd n)).mp (w456038.trans w475049.symm)
  have w536100 : (w973495 I a).hom ≫ h₁.appLE (w091311 I a ''ᵁ ⊤) V hle
      = (w973495 I a).hom ≫ h₂.appLE (w091311 I a ''ᵁ ⊤) V hle₂ :=
    CommRingCat.hom_ext hcp
  have happ : h₁.appLE (w091311 I a ''ᵁ ⊤) V hle
      = h₂.appLE (w091311 I a ''ᵁ ⊤) V hle₂ := by
    calc h₁.appLE (w091311 I a ''ᵁ ⊤) V hle
        = (w973495 I a).inv ≫ (w973495 I a).hom ≫
            h₁.appLE (w091311 I a ''ᵁ ⊤) V hle := by
          rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      _ = (w973495 I a).inv ≫ (w973495 I a).hom ≫
            h₂.appLE (w091311 I a ''ᵁ ⊤) V hle₂ := by rw [w536100]
      _ = h₂.appLE (w091311 I a ''ᵁ ⊤) V hle₂ := by
          rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have E₁ := IsAffineOpen.SpecMap_appLE_fromSpec h₁ w109946 w440107 hle
  have E₂ := IsAffineOpen.SpecMap_appLE_fromSpec h₂ w109946 w440107 hle₂
  rw [← E₁, ← E₂, happ]

theorem w016629 {R : Type u} [CommRing R] {I : Ideal R} {W : Scheme.{u}}
    (h₁ h₂ : W ⟶ w446770 I)
    (he : h₁ ≫ w269420.w198080 I = h₂ ≫ w269420.w198080 I)
    (w846563 : w700544 ((w907316 I).comap (h₁ ≫ w269420.w198080 I))) :
    h₁ = h₂ := by
  classical
  choose w141433 w093824 hmem hle hnzd using w413814 I h₁ w846563
  refine (w439639 (fun w => (w093824 w : W.Opens)) (fun w => (w093824 w).2) hmem).hom_ext
    h₁ h₂ fun w => ?_
  exact w949487 h₁ h₂ he w846563 (w141433 w) ((w093824 w : W.Opens)) (w093824 w).2
    (hle w) (hnzd w)

end w947660
