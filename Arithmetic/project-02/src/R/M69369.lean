import Mathlib
import R.M92452
import R.M25534
import R.M43716
import R.M66304
import R.M53536
import R.M28711
import R.M58397
import R.M00076
import R.M68617
import R.M86160
import R.M67315
import R.M88175
import R.M73645
import R.M97060
import R.M17658
import R.M19847
import R.M27649

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

def w498641 (m : ℕ) (S : Finset (Fin m)) (a : Fin m) :
    Finset (Fin (m - ({a} : Finset (Fin m)).card)) :=
  Finset.filter (fun i => w677404 m {a} i ∈ S) Finset.univ

theorem w891421 (m : ℕ) (S : Finset (Fin m)) (a : Fin m)
    (i : Fin (m - ({a} : Finset (Fin m)).card)) :
    i ∈ w498641 m S a ↔ w677404 m {a} i ∈ S := by
  simp [w498641]

theorem w772701 (m : ℕ) (S : Finset (Fin m)) (a : Fin m)
    {s : Fin m} (hs : s ∈ S) {i : Fin (m - ({a} : Finset (Fin m)).card)}
    (hi : w677404 m {a} i = s) : i ∈ w498641 m S a := by
  rw [w891421, hi]
  exact hs

variable {X X₁ : Scheme.{u}} {k : Type u} [Field k]
  {p : X ⟶ Spec (CommRingCat.of k)} {π : X₁ ⟶ X} {U : X.Opens} {m : ℕ}
  {c : w624375 p U m} {S : Finset (Fin m)} {s : Fin m}

private theorem w600125 (B : w248731 π c S s) (V : X₁.Opens)
    (hV : V ≤ B.domain) :
    (B.w667821.v243971 hV).map ≫ w679471 k m S s =
      π.resLE U V (hV.trans B.w806573) ≫ c.map := by
  have key : X₁.homOfLE hV ≫ π.resLE U B.domain B.w806573
      = π.resLE U V (hV.trans B.w806573) := by
    apply (cancel_mono (Scheme.Opens.ι U)).mp
    rw [Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc, Scheme.homOfLE_ι,
      Scheme.Hom.resLE_comp_ι]
  rw [w624375.v720014, Category.assoc, B.comm, ← Category.assoc, key]

def w248731.v092244 (B : w248731 π c S s) (V : X₁.Opens) (hV : V ≤ B.domain) :
    w248731 π c S s where
  domain := V
  w806573 := hV.trans B.w806573
  w667821 := B.w667821.v243971 hV
  comm := w600125 B V hV

@[simp] theorem w248731.w896809 (B : w248731 π c S s) (V : X₁.Opens)
    (hV : V ≤ B.domain) : (B.v092244 V hV).domain = V := rfl

theorem w248731.w122455 (B : w248731 π c S s) (V : X₁.Opens)
    (hV : V ≤ B.domain) : (B.v092244 V hV).w667821 = B.w667821.v243971 hV := rfl

theorem w248731.w128985 (B : w248731 π c S s) (x : X₁)
    (hx : x ∈ B.domain) :
    ∃ V : X₁.Opens, V ≤ B.domain ∧ IsAffineOpen V ∧ x ∈ V := by
  obtain ⟨V, hV, hxV, hVU⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp X₁.isBasis_affineOpens hx
  exact ⟨V, hVU, hV, hxV⟩

private theorem w660953 {Y : Scheme.{u}} (V : Y.Opens) :
    V.ι.appLE V ⊤ (Scheme.Opens.ι_preimage_self V).ge = V.topIso.inv := by
  simp
  rfl

private theorem w368997 {Y : Scheme.{u}} {K : Type u} [Field K]
    {p' : Y ⟶ Spec (CommRingCat.of K)} {V : Y.Opens} {n : ℕ} [IsAffine V.toScheme]
    (d : w624375 p' V n) (T : Finset (Fin n)) :
    (d.w230504 T).ideal ⟨⊤, isAffineOpen_top V.toScheme⟩ =
      Ideal.map V.topIso.inv.hom (Ideal.span (d.v724479 '' (T : Set (Fin n)))) := by
  rw [w624375.w165618, Scheme.IdealSheafData.w784848,
    w583822, Scheme.IdealSheafData.w396587, Ideal.map_span,
    Ideal.map_span, ← Set.image_comp, ← Set.image_comp]
  refine congrArg Ideal.span (Set.image_congr fun j _ => ?_)
  exact (CommRingCat.inv_hom_apply V.topIso _).symm

private theorem w967529 {Y : Scheme.{u}} (J : Y.IdealSheafData)
    {V : Y.Opens} (hV : IsAffineOpen V) [IsAffine V.toScheme] :
    (J.comap V.ι).ideal ⟨⊤, isAffineOpen_top V.toScheme⟩
      = Ideal.map V.topIso.inv.hom (J.ideal ⟨V, hV⟩) := by
  rw [← w660953 V]
  exact Scheme.IdealSheafData.w513275 J V.ι ⟨V, hV⟩
    ⟨⊤, isAffineOpen_top V.toScheme⟩ (Scheme.Opens.ι_preimage_self V).ge

private theorem w029896 {Y : Scheme.{u}} {K : Type u} [Field K]
    {p' : Y ⟶ Spec (CommRingCat.of K)} {V : Y.Opens} {n : ℕ} (d : w624375 p' V n)
    (j : Fin n) :
    (Scheme.Hom.appTop d.map).hom (AffineSpace.coord (Spec (CommRingCat.of K)) (ULift.up j))
      = V.topIso.inv.hom (d.v724479 j) := by
  rw [w624375.w581783]
  exact (CommRingCat.inv_hom_apply V.topIso _).symm

private theorem w542110 {A B : Scheme.{u}} (f : A ⟶ B)
    (e : (⊤ : A.Opens) ≤ f ⁻¹ᵁ (⊤ : B.Opens)) :
    f.appLE (⊤ : B.Opens) (⊤ : A.Opens) e = Scheme.Hom.appTop f := by
  have h1 : A.presheaf.map (homOfLE e).op = 𝟙 Γ(A, ⊤) := A.presheaf.map_id (op (⊤ : A.Opens))
  calc f.appLE (⊤ : B.Opens) (⊤ : A.Opens) e
      = f.app (⊤ : B.Opens) ≫ A.presheaf.map (homOfLE e).op := rfl
    _ = f.app (⊤ : B.Opens) ≫ 𝟙 Γ(A, ⊤) := by rw [h1]
    _ = Scheme.Hom.appTop f := Category.comp_id _

theorem w589519 (c : w624375 p U m)
    (hU : IsAffineOpen U) (Z H : X.IdealSheafData) (S : Finset (Fin m)) (a : Fin m)
    (w512847 : w360251 Z U = c.w230504 S)
    (hH : w360251 H U = c.w230504 {a}) :
    w360251 (Z.comap H.subschemeι) (H.subschemeι ⁻¹ᵁ U) =
      (c.w417310 hU H {a} hH).w230504 (w498641 m S a) := by
  classical
  have hW : IsAffineOpen (H.subschemeι ⁻¹ᵁ U) := w044898 H hU
  have : IsAffine (H.subschemeι ⁻¹ᵁ U).toScheme := hW
  have hmem : c.v724479 a ∈ H.ideal ⟨U, hU⟩ := by
    rw [c.w301477 hU H {a} hH]
    exact Ideal.subset_span ⟨a, by simp, rfl⟩
  have hφa : (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom (c.v724479 a) = 0 := by
    have happ := Scheme.IdealSheafData.subschemeι_app H ⟨U, hU⟩
    have w107972 := congrArg (fun f => (CommRingCat.Hom.hom f) (c.v724479 a)) happ
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at w107972
    rw [Scheme.Hom.appLE_eq_app, w107972,
      Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
  have w477261 : Ideal.span
        ((H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom ''
          (c.v724479 '' (S : Set (Fin m))))
      = Ideal.span ((c.w417310 hU H {a} hH).v724479 ''
          ((w498641 m S a : Finset (Fin (m - ({a} : Finset (Fin m)).card))) :
            Set (Fin (m - ({a} : Finset (Fin m)).card)))) := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro x ⟨y, ⟨j, hj, rfl⟩, rfl⟩
      by_cases w110581 : j = a
      · subst w110581
        rw [hφa]
        exact Ideal.zero_mem _
      · have w754409 : j ∉ ({a} : Finset (Fin m)) := by simpa using w110581
        obtain ⟨i, hi⟩ := w695951 m ({a} : Finset        (Fin m)) w754409
        have w941877 : i ∈ w498641 m S a :=
          w772701 m S a (Finset.mem_coe.mp               hj) hi
        refine Ideal.subset_span ⟨i, Finset.mem_coe.mpr  w941877, ?_⟩
        rw [c.w275204 hU H {a} hH i,                     hi]
    · rw [Ideal.span_le]
      rintro x ⟨i, hi, rfl⟩
      rw [c.w275204 hU H {a} hH i]
      exact Ideal.subset_span ⟨c.v724479 (w677404 m {a} i),
        ⟨w677404 m {a} i, Finset.mem_coe.mpr ((w891421 m S a i).mp
          (Finset.mem_coe.mp hi)), rfl⟩, rfl⟩
  have w547959 : (w360251 (Z.comap H.subschemeι) (H.subschemeι ⁻¹ᵁ U)).ideal
        ⟨⊤, isAffineOpen_top (H.subschemeι ⁻¹ᵁ U).toScheme⟩
      = ((c.w417310 hU H {a} hH).w230504 (w498641 m S a)).ideal
        ⟨⊤, isAffineOpen_top (H.subschemeι ⁻¹ᵁ U).toScheme⟩ := by
    rw [w830706, w967529 (Z.comap H.subschemeι) hW,
      w368997,
      Scheme.IdealSheafData.w513275 Z H.subschemeι ⟨U, hU⟩
        ⟨H.subschemeι ⁻¹ᵁ U, hW⟩ le_rfl,
      c.w301477 hU Z S w512847, Ideal.map_span, w477261]
  exact (Scheme.IdealSheafData.equivOfIsAffine
    (X := (H.subschemeι ⁻¹ᵁ U).toScheme)).injective w547959

private theorem w796385 (B : w248731 π c S s)
    (Z H : X.IdealSheafData)
    (q : (w138317 π Z H).subscheme ⟶ H.subscheme)
    (hq : q ≫ H.subschemeι = (w138317 π Z H).subschemeι ≫ π) :
    (w138317 π Z H).subschemeι ⁻¹ᵁ B.domain ≤ q ⁻¹ᵁ (H.subschemeι ⁻¹ᵁ U) := by
  intro y hy
  have h2 : ((w138317 π Z H).subschemeι ≫ π).base y ∈ U := B.w806573 hy
  rw [← hq] at h2
  exact h2

private theorem w601309 (B : w248731 π c S s)
    (hB : IsAffineOpen B.domain) (Z H : X.IdealSheafData)
    [QuasiCompact (w547425 π Z H)]
    (hs : s ∈ S) (w512847 : w360251 Z U = c.w230504 S)
    (a : Fin m) (ha : a ∈ S) (w994966 : a ≠ s) (hH : w360251 H U = c.w230504 {a})
    (q : (w138317 π Z H).subscheme ⟶ H.subscheme)
    (hq : q ≫ H.subschemeι = (w138317 π Z H).subschemeι ≫ π) :
    (B.w667821.w417310 hB (w138317 π Z H) {a}
        (B.w188167 Z H hs w512847 a ha w994966 hH)).map ≫
          w382548 k (m - ({a} : Finset (Fin m)).card) =
      ((w138317 π Z H).subschemeι ⁻¹ᵁ B.domain).ι ≫ (q ≫ (H.subschemeι ≫ p)) := by
  have h := (B.w667821.w417310 hB (w138317 π Z H) {a}
    (B.w188167 Z H hs w512847 a ha w994966 hH)).w876678
  rw [h, ← Category.assoc (w138317 π Z H).subschemeι π p, ← hq, Category.assoc]

private theorem w277617 (B : w248731 π c S s)
    (hU : IsAffineOpen U) (hB : IsAffineOpen B.domain) (Z H : X.IdealSheafData)
    [QuasiCompact (w547425 π Z H)]
    (hs : s ∈ S) (w512847 : w360251 Z U = c.w230504 S)
    (a : Fin m) (ha : a ∈ S) (w994966 : a ≠ s) (hH : w360251 H U = c.w230504 {a})
    (s' : Fin (m - ({a} : Finset (Fin m)).card)) (hs' : w677404 m {a} s' = s)
    (q : (w138317 π Z H).subscheme ⟶ H.subscheme)
    (hq : q ≫ H.subschemeι = (w138317 π Z H).subschemeι ≫ π) :
    (B.w667821.w417310 hB (w138317 π Z H) {a}
        (B.w188167 Z H hs w512847 a ha w994966 hH)).map ≫
          w679471 k (m - ({a} : Finset (Fin m)).card) (w498641 m S a) s' =
      q.resLE (H.subschemeι ⁻¹ᵁ U) ((w138317 π Z H).subschemeι ⁻¹ᵁ B.domain)
          (w796385 B Z H q hq) ≫
        (c.w417310 hU H {a} hH).map := by
  classical
  have hle := w796385 B Z H q hq
  have hr : q.resLE (H.subschemeι ⁻¹ᵁ U)
        ((w138317 π Z H).subschemeι ⁻¹ᵁ B.domain) hle ≫ (H.subschemeι ⁻¹ᵁ U).ι
      = ((w138317 π Z H).subschemeι ⁻¹ᵁ B.domain).ι ≫ q := by
    rw [Scheme.Hom.resLE_comp_ι]
  refine AffineSpace.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, w679703,
      w601309 B hB Z H hs w512847 a ha w994966 hH q hq,
      (c.w417310 hU H {a} hH).w876678]
    simp only [← Category.assoc]
    rw [hr]
  · rintro ⟨i₀⟩
    have hL : ∀ j : Fin (m - ({a} : Finset (Fin m)).card),
        (Scheme.Hom.appTop (B.w667821.w417310 hB (w138317 π Z H) {a}
            (B.w188167 Z H hs w512847 a ha w994966 hH)).map).hom
            (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j))
          = ((w138317 π Z H).subschemeι ⁻¹ᵁ B.domain).topIso.inv.hom
              (((w138317 π Z H).subschemeι.appLE B.domain
                ((w138317 π Z H).subschemeι ⁻¹ᵁ B.domain) le_rfl).hom
                (B.w667821.v724479 (w677404 m {a} j))) := by
      intro j
      rw [w029896, w624375.w275204]
    have hM : ∀ j : Fin (m - ({a} : Finset (Fin m)).card),
        (Scheme.Hom.appTop (c.w417310 hU H {a} hH).map).hom
            (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j))
          = (H.subschemeι ⁻¹ᵁ U).topIso.inv.hom
              ((H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom
                (c.v724479 (w677404 m {a} j))) := by
      intro j
      rw [w029896, w624375.w275204]
    have w036682 : H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl
          ≫ q.appLE (H.subschemeι ⁻¹ᵁ U)
              ((w138317 π Z H).subschemeι ⁻¹ᵁ B.domain) hle
        = π.appLE U B.domain B.w806573
          ≫ (w138317 π Z H).subschemeι.appLE B.domain
              ((w138317 π Z H).subschemeι ⁻¹ᵁ B.domain) le_rfl := by
      rw [Scheme.Hom.appLE_comp_appLE q H.subschemeι U (H.subschemeι ⁻¹ᵁ U)
          ((w138317 π Z H).subschemeι ⁻¹ᵁ B.domain) le_rfl hle,
        Scheme.Hom.appLE_comp_appLE (w138317 π Z H).subschemeι π U B.domain
          ((w138317 π Z H).subschemeι ⁻¹ᵁ B.domain) B.w806573 le_rfl]
      exact Scheme.Hom.w300961 hq _ _ _ _
    have w790968 : ∀ x : Γ(X, U),
        (q.appLE (H.subschemeι ⁻¹ᵁ U)
            ((w138317 π Z H).subschemeι ⁻¹ᵁ B.domain) hle).hom
          ((H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom x)
        = ((w138317 π Z H).subschemeι.appLE B.domain
            ((w138317 π Z H).subschemeι ⁻¹ᵁ B.domain) le_rfl).hom
          ((π.appLE U B.domain B.w806573).hom x) := by
      intro x
      have h := congrArg (fun f => (CommRingCat.Hom.hom f) x) w036682
      simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h
      exact h
    have e2 : (⊤ : ((w138317 π Z H).subschemeι ⁻¹ᵁ B.domain).toScheme.Opens)
        ≤ (q.resLE (H.subschemeι ⁻¹ᵁ U)
            ((w138317 π Z H).subschemeι ⁻¹ᵁ B.domain) hle)
            ⁻¹ᵁ (⊤ : (H.subschemeι ⁻¹ᵁ U).toScheme.Opens) := by simp
    have hres : (H.subschemeι ⁻¹ᵁ U).topIso.inv ≫
          Scheme.Hom.appTop (q.resLE (H.subschemeι ⁻¹ᵁ U)
            ((w138317 π Z H).subschemeι ⁻¹ᵁ B.domain) hle)
        = q.appLE (H.subschemeι ⁻¹ᵁ U)
            ((w138317 π Z H).subschemeι ⁻¹ᵁ B.domain) hle
          ≫ ((w138317 π Z H).subschemeι ⁻¹ᵁ B.domain).topIso.inv := by
      rw [← w660953 (H.subschemeι ⁻¹ᵁ U),
        ← w542110 (q.resLE (H.subschemeι ⁻¹ᵁ U)
          ((w138317 π Z H).subschemeι ⁻¹ᵁ B.domain) hle) e2,
        Scheme.Hom.appLE_comp_appLE (q.resLE (H.subschemeι ⁻¹ᵁ U)
            ((w138317 π Z H).subschemeι ⁻¹ᵁ B.domain) hle)
          (H.subschemeι ⁻¹ᵁ U).ι (H.subschemeι ⁻¹ᵁ U) ⊤ ⊤ (Scheme.Opens.ι_preimage_self _).ge e2,
        ← w660953
          ((w138317 π Z H).subschemeι ⁻¹ᵁ B.domain),
        Scheme.Hom.appLE_comp_appLE
          ((w138317 π Z H).subschemeι ⁻¹ᵁ B.domain).ι q (H.subschemeι ⁻¹ᵁ U)
          ((w138317 π Z H).subschemeι ⁻¹ᵁ B.domain) ⊤ hle
          (Scheme.Opens.ι_preimage_self _).ge]
      exact Scheme.Hom.w300961 hr _ _ _ _
    have w254445 : ∀ y : Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U),
        (Scheme.Hom.appTop (q.resLE (H.subschemeι ⁻¹ᵁ U)
            ((w138317 π Z H).subschemeι ⁻¹ᵁ B.domain) hle)).hom
          ((H.subschemeι ⁻¹ᵁ U).topIso.inv.hom y)
        = ((w138317 π Z H).subschemeι ⁻¹ᵁ B.domain).topIso.inv.hom
            ((q.appLE (H.subschemeι ⁻¹ᵁ U)
              ((w138317 π Z H).subschemeι ⁻¹ᵁ B.domain) hle).hom y) := by
      intro y
      have h := congrArg (fun f => (CommRingCat.Hom.hom f) y) hres
      simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h
      exact h
    have w500537 : (w677404 m {a} i₀ ∈ S ∧ w677404 m {a} i₀ ≠ s)
        ↔ (i₀ ∈ w498641 m S a ∧ i₀ ≠ s') := by
      rw [w891421]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun hh => h2 (by rw [hh, hs'])⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun hh => h2 ((w677404 m {a}).injective (by rw [hh, hs']))⟩
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
    simp only [CommRingCat.hom_comp, RingHom.comp_apply]
    rw [w228499, hM i₀, w254445, w790968,
      w248731.w835089 B (w677404 m {a} i₀)]
    by_cases hP : w677404 m {a} i₀ ∈ S ∧ w677404 m {a} i₀ ≠ s
    · rw [if_pos hP, if_pos (w500537.mp hP)]
      simp only [map_mul]
      rw [hL i₀, hL s', hs']
    · rw [if_neg hP, if_neg (fun hh => hP (w500537.mpr hh))]
      exact hL i₀

def w248731.w378699 (B : w248731 π c S s)
    (hU : IsAffineOpen U) (hB : IsAffineOpen B.domain) (Z H : X.IdealSheafData)
    [QuasiCompact (w547425 π Z H)]
    (hs : s ∈ S) (w512847 : w360251 Z U = c.w230504 S)
    (a : Fin m) (ha : a ∈ S) (w994966 : a ≠ s) (hH : w360251 H U = c.w230504 {a})
    (s' : Fin (m - ({a} : Finset (Fin m)).card)) (hs' : w677404 m {a} s' = s)
    (q : (w138317 π Z H).subscheme ⟶ H.subscheme)
    (hq : q ≫ H.subschemeι = (w138317 π Z H).subschemeι ≫ π) :
    w248731 q (c.w417310 hU H {a} hH) (w498641 m S a) s' where
  domain := (w138317 π Z H).subschemeι ⁻¹ᵁ B.domain
  w806573 := w796385 B Z H q hq
  w667821 :=
    { map := (B.w667821.w417310 hB (w138317 π Z H) {a}
        (B.w188167 Z H hs w512847 a ha w994966 hH)).map
      w876678 :=
        w601309 B hB Z H hs w512847 a ha w994966 hH q hq
      w790410 := (B.w667821.w417310 hB (w138317 π Z H) {a}
        (B.w188167 Z H hs w512847 a ha w994966 hH)).w790410 }
  comm :=
    w277617 B hU hB Z H hs w512847 a ha w994966 hH s' hs' q hq

@[simp] theorem w248731.w032949 (B : w248731 π c S s)
    (hU : IsAffineOpen U) (hB : IsAffineOpen B.domain) (Z H : X.IdealSheafData)
    [QuasiCompact (w547425 π Z H)]
    (hs : s ∈ S) (w512847 : w360251 Z U = c.w230504 S)
    (a : Fin m) (ha : a ∈ S) (w994966 : a ≠ s) (hH : w360251 H U = c.w230504 {a})
    (s' : Fin (m - ({a} : Finset (Fin m)).card)) (hs' : w677404 m {a} s' = s)
    (q : (w138317 π Z H).subscheme ⟶ H.subscheme)
    (hq : q ≫ H.subschemeι = (w138317 π Z H).subschemeι ≫ π) :
    (B.w378699 hU hB Z H hs w512847 a ha w994966 hH s' hs' q hq).domain =
      (w138317 π Z H).subschemeι ⁻¹ᵁ B.domain := rfl

theorem w248731.w609061 (B : w248731 π c S s)
    (hU : IsAffineOpen U) (hB : IsAffineOpen B.domain) (Z H : X.IdealSheafData)
    [QuasiCompact (w547425 π Z H)]
    (hs : s ∈ S) (w512847 : w360251 Z U = c.w230504 S)
    (a : Fin m) (ha : a ∈ S) (w994966 : a ≠ s) (hH : w360251 H U = c.w230504 {a})
    (s' : Fin (m - ({a} : Finset (Fin m)).card)) (hs' : w677404 m {a} s' = s)
    (q : (w138317 π Z H).subscheme ⟶ H.subscheme)
    (hq : q ≫ H.subschemeι = (w138317 π Z H).subschemeι ≫ π) :
    (B.w378699 hU hB Z H hs w512847 a ha w994966 hH s' hs' q hq).w667821.map =
      (B.w667821.w417310 hB (w138317 π Z H) {a}
        (B.w188167 Z H hs w512847 a ha w994966 hH)).map := rfl

theorem w248731.w156900 (B : w248731 π c S s)
    (Z H : X.IdealSheafData) [QuasiCompact (w547425 π Z H)]
    (hs : s ∈ S) (w512847 : w360251 Z U = c.w230504 S)
    (hH : w360251 H U = c.w230504 {s}) :
    (w138317 π Z H).subschemeι ⁻¹ᵁ B.domain = ⊥ := by
  have htop : w360251 (w138317 π Z H) B.domain = ⊤ :=
    B.w411354 Z H hs w512847 hH
  rw [eq_bot_iff]
  intro y hy
  have hxB : (w138317 π Z H).subschemeι.base y ∈ B.domain := hy
  have w431031 : (w138317 π Z H).subschemeι.base y ∈ (w138317 π Z H).support := by
    have hr : (w138317 π Z H).subschemeι.base y ∈
        Set.range (w138317 π Z H).subschemeι.base := Set.mem_range_self y
    rwa [Scheme.IdealSheafData.range_subschemeι] at hr
  have h1 : (⟨_, hxB⟩ : ↥B.domain) ∈ ((w138317 π Z H).comap B.domain.ι).support := by
    rw [Scheme.IdealSheafData.support_comap]
    exact w431031
  rw [← w830706, htop, Scheme.IdealSheafData.support_top] at h1
  have h2 : (⟨_, hxB⟩ : ↥B.domain) ∈ ((⊥ : TopologicalSpace.Closeds ↥B.domain) : Set ↥B.domain) :=
    h1
  simp at h2

end w947660

end
