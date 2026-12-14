import Mathlib
import R.M61719
import R.M97060
import R.M09307
import R.M29553
import R.M55916
import R.M04576
import R.M28136
import R.M84508
import R.M64734
import R.M78985
import R.M40628
import R.M99909
import R.M10459
import R.M23363
import R.M91027
import R.M85715
import R.M92362
import R.M37858
import R.M17238
import R.M23214
import R.M97270
import R.M29989
import R.M96559
import R.M58775
import R.M15555
import R.M35643
import R.M47130
import R.M62695
import R.M88987
import R.M04054
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

theorem w775370 {X' X : Scheme.{u}} (φ : X' ⟶ X)
    (t : w129261 X') (s : w129261 X) (ht : t.length = 0) (hs : s.length = 0) :
    w543961 φ t s := by
  refine w285850 φ t s ht ?_
  intro i hi _ _
  exact absurd hi (by omega)

namespace w266125

def w576231 {X : Scheme.{u}} (L : List X.IdealSheafData) : List X.IdealSheafData :=
  L.filter (fun D => @decide (D ≠ ⊤) (Classical.propDecidable _))

private theorem w993169 {X : Scheme.{u}}
    (L : List X.IdealSheafData) :
    w576231 ((⊤ : X.IdealSheafData) :: L) = w576231 L := by
  simp [w576231]

private theorem w767502 {X : Scheme.{u}} {D : X.IdealSheafData}
    (hD : D ≠ ⊤) (L : List X.IdealSheafData) :
    w576231 (D :: L) = D :: w576231 L := by
  simp [w576231, hD]

theorem w911856 {X Y : Scheme.{u}} (f : Y ⟶ X) (L : List X.IdealSheafData) :
    w576231 (List.map (fun D => D.comap f) (w576231 L)) =
      w576231 (List.map (fun D => D.comap f) L) := by
  induction L with
  | nil => rfl
  | cons D L ih =>
    by_cases hD : D = ⊤
    · subst hD
      rw [w993169, ih]
      simp only [List.map_cons, Scheme.IdealSheafData.comap_top]
      rw [w993169]
    · rw [w767502 hD]
      simp only [List.map_cons]
      by_cases hD' : D.comap f = ⊤
      · rw [hD', w993169, w993169, ih]
      · rw [w767502 hD', w767502 hD', ih]

noncomputable abbrev w707686 (S : w933046.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme) :
    w933046.{u} :=
  (S.w140027 X' (q ≫ S.w011900) q).w430183
    (w576231 (S.w140027 X' (q ≫ S.w011900) q).boundary)

def w031304 (hinv : w863653.{u}) (P : ℕ → Prop)
    (A : ℕ → w015599.{u}) : Prop :=
  ∀ (w361756 : _root_.w947660.w309387.{u}) (w080853 : w938805.w223084.{u})
    (w033259 : w337546.w234254.{u})
    (w896177 : w337546.w859371.{u}),
    (∀ a b : ℕ, a ≤ b → P b → P a) →
    ∀ B : w015599.{u}, (∀ j : ℕ, w883508 P j (A j) B) →
      w516871 P A →
      ∀ T T' : w933046.{u}, P T.dim → P T'.dim →
        ∀ S : w933046.{u}, S.v225906 →
          (∀ x : ↥S.scheme, w900427 S.ideal x ≤ (S.mult : ℕ∞)) →
          S.dim ≤ T.dim →
          ∀ H : S.scheme.IdealSheafData,
            (∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType S.w011900],
                w636910 S.base S.w011900 S.ideal S.mult H) →
            w059955 S.w011900 [H] →
            (∀ D ∈ S.boundary, D ≠ ⊤) →
            ∀ {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q],
              (w707686 S q).v225906 →
              (w707686 S q).dim ≤ T'.dim →
              (∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType (w707686 S q).w011900],
                  w636910 (w707686 S q).base
                    (w707686 S q).w011900 (w707686 S q).ideal
                    (w707686 S q).mult (H.comap q)) →
              w059955 (w707686 S q).w011900 [H.comap q] →
              w543961 q
                (w302673.w172145 hinv T' (w026138 A T') (w707686 S q)
                  (H.comap q)).w134221.tow129261
                (w302673.w172145 hinv T (w026138 A T) S H).w134221.tow129261

def w469334 (hinv : w863653.{u}) (P : ℕ → Prop)
    (A : ℕ → w015599.{u}) : Prop :=
  ∀ T : w933046.{u}, v724991 P T →
    ∀ {Y : Scheme.{u}} (g : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth g] (t : w129261 Y),
      t.length = 0 →
      w185976 (T.ideal.comap g) T.mult = (∅ : Set ↥Y) →
      w543961 g t (w871997 hinv A T).tow129261

noncomputable abbrev w558309 (T : w933046.{u}) {Y : Scheme.{u}}
    (w073512 : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    (E' : List Y.IdealSheafData) : w933046.{u} :=
  ((w302673.v064459 T).w140027 Y w073512 h).w430183 (w576231 E')

theorem w070286
    (hinv : w863653.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → w015599.{u}) (B : w015599.{u})
    (hspec : ∀ j : ℕ, w883508 P j (A j) B)
    (w387026 : w516871 P A)
    (w418858 : _root_.w947660.w309387.{u}) (w660186 : w938805.w223084.{u})
    (w006444 : w337546.w234254.{u})
    (w223311 : w337546.w859371.{u})
    (T : w933046.{u}) (hP : P T.dim)
    (S : w933046.{u}) (w573381 : S.v225906)
    (w472461 : ∀ x : ↥S.scheme, w900427 S.ideal x ≤ (S.mult : ℕ∞))
    (hdim : S.dim ≤ T.dim)
    (H H' : S.scheme.IdealSheafData)
    (hH : ∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType S.w011900],
      w636910 S.base S.w011900 S.ideal S.mult H)
    (w643418 : w059955 S.w011900 [H])
    (w837062 : ∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType S.w011900],
      w636910 S.base S.w011900 S.ideal S.mult H')
    (w966413 : w059955 S.w011900 [H']) :
    (w302673.w172145 hinv T (w026138 A T) S H).w134221.tow129261.v472058
      (w302673.w172145 hinv T (w026138 A T) S H').w134221.tow129261 := by
  have w970555 : AlgebraicGeometry.Smooth (𝟙 S.scheme) := inferInstance
  have w030653 : AlgebraicGeometry.Flat (𝟙 S.scheme) := inferInstance
  have w926481 : AlgebraicGeometry.Surjective (𝟙 S.scheme) := inferInstance
  have w567387 : AlgebraicGeometry.LocallyOfFiniteType S.w011900 := w573381.w921582
  have hpb : w134973.w616462 S (𝟙 S.scheme) = S := by
    simp [w134973.w616462, w933046.w140027]
  have w554621 : (w134973.w616462 S (𝟙 S.scheme)).v225906 := by rw [hpb]; exact w573381
  have w949627 : (w134973.w616462 S (𝟙 S.scheme)).dim ≤ T.dim := by rw [hpb]; exact hdim
  have w464295 : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
      (w134973.w616462 S (𝟙 S.scheme)).w011900],
      w636910 (w134973.w616462 S (𝟙 S.scheme)).base
        (w134973.w616462 S (𝟙 S.scheme)).w011900
        (w134973.w616462 S (𝟙 S.scheme)).ideal
        (w134973.w616462 S (𝟙 S.scheme)).mult H := by
    intro inst
    exact w006062 hpb inst w567387 H H HEq.rfl (@hH w567387)
  have w792978 : w059955 (w134973.w616462 S (𝟙 S.scheme)).w011900 [H] :=
    w525880 hpb [H] [H] HEq.rfl w643418
  have hA := w337546.w754330 w418858 w660186 w006444 w223311 hinv P hmono A B hspec
    T hP S w573381 w472461 hdim H hH w643418 (𝟙 S.scheme) w554621 w949627 H w464295 w792978
  have hB := w337546.w754330 w418858 w660186 w006444 w223311 hinv P hmono A B hspec
    T hP S w573381 w472461 hdim H' w837062 w966413 (𝟙 S.scheme) w554621 w949627 H w464295 w792978
  exact hA.v478784 hB (w129261.w151141 _)

private theorem w637833 {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (L : List Z.IdealSheafData) :
    List.map (fun D => D.comap f) (List.map (fun D => D.comap g) L)
      = List.map (fun D => D.comap (f ≫ g)) L := by
  rw [List.map_map]
  exact List.map_congr_left (fun D _ => (Scheme.IdealSheafData.comap_comp D f g).symm)

private theorem w210131 (T : w933046.{u}) :
    (w302673.v064459 T).boundary = w576231 T.boundary := by
  rw [w302673.w157466]
  exact List.filter_congr (fun D _ => congrArg _ (Subsingleton.elim _ _))

private theorem w474938 {X : Scheme.{u}} {L L' : List X.IdealSheafData}
    (hL : w933046.w189128 L L') : w576231 L = w576231 L' := by
  have hdn : ∀ D : X.IdealSheafData,
      (@decide (D ≠ ⊤) (Classical.propDecidable _))
        = !(@decide (D = ⊤) (Classical.propDecidable _)) :=
    fun D => @decide_not (D = ⊤) (Classical.propDecidable _) (Classical.propDecidable _)
  have hL' : List.filter (fun D : X.IdealSheafData =>
        !(@decide (D = ⊤) (Classical.propDecidable _))) L
      = List.filter (fun D : X.IdealSheafData =>
        !(@decide (D = ⊤) (Classical.propDecidable _))) L' := hL
  have h1 : w576231 L = List.filter (fun D : X.IdealSheafData =>
      !(@decide (D = ⊤) (Classical.propDecidable _))) L :=
    List.filter_congr (fun D _ => hdn D)
  have h2 : List.filter (fun D : X.IdealSheafData =>
      !(@decide (D = ⊤) (Classical.propDecidable _))) L' = w576231 L' :=
    List.filter_congr (fun D _ => (hdn D).symm)
  exact h1.trans (hL'.trans h2)

private theorem w378313 {X Y : Scheme.{u}} (g : X ⟶ Y)
    {L L' : List Y.IdealSheafData}
    (hL : w576231 L = w576231 L') :
    w576231 (List.map (fun D => D.comap g) L)
      = w576231 (List.map (fun D => D.comap g) L') := by
  rw [← w911856 g L, ← w911856 g L', hL]

private theorem w114516 {k : Type u} [w331580 : Field k] {Z : Scheme.{u}}
    {p₁ p₂ : Z ⟶ Spec (CommRingCat.of k)} {I₁ I₂ : Z.IdealSheafData} {m₁ m₂ : ℕ}
    {b₁ b₂ : List Z.IdealSheafData}
    (hp : p₁ = p₂) (hI : I₁ = I₂) (hm : m₁ = m₂) (hb : b₁ = b₂) :
    ({ base := k, instField := w331580, scheme := Z, w011900 := p₁, ideal := I₁, mult := m₁,
        boundary := b₁ } : w933046.{u}) =
      { base := k, instField := w331580, scheme := Z, w011900 := p₂, ideal := I₂, mult := m₂,
        boundary := b₂ } := by
  subst hp; subst hI; subst hm; subst hb; rfl

theorem w635054 (T : w933046.{u}) {Y : Scheme.{u}}
    (w073512 : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h]
    (hq : h ≫ T.w011900 = w073512)
    (E' : List Y.IdealSheafData)
    (hE : w933046.w189128 (T.w140027 Y w073512 h).boundary E')
    (w913845 : (w302673.v064459 T).v225906)
    (w803744 : (w558309 T w073512 h E').v225906)
    [AlgebraicGeometry.Surjective (w461099.w830995 (w558309 T w073512 h E') w803744)]
    [AlgebraicGeometry.Surjective
      (Limits.pullback.fst (w461099.w830995 (w558309 T w073512 h E') w803744 ≫ h)
        (w461099.w830995 (w302673.v064459 T) w913845))] :
    w707686 (w461099.w679634 (w558309 T w073512 h E') w803744)
        (Limits.pullback.fst
          (w461099.w830995 (w558309 T w073512 h E') w803744 ≫ h)
          (w461099.w830995 (w302673.v064459 T) w913845)) =
      w707686 (w461099.w679634 (w302673.v064459 T) w913845)
        (Limits.pullback.snd
          (w461099.w830995 (w558309 T w073512 h E') w803744 ≫ h)
          (w461099.w830995 (w302673.v064459 T) w913845)) := by
  subst hq
  have w500537 :
      Limits.pullback.fst
          (w461099.w830995 (w558309 T (h ≫ T.w011900) h E') w803744 ≫ h)
          (w461099.w830995 (w302673.v064459 T) w913845) ≫
        (w461099.w830995 (w558309 T (h ≫ T.w011900) h E') w803744 ≫ h)
      = Limits.pullback.snd
          (w461099.w830995 (w558309 T (h ≫ T.w011900) h E') w803744 ≫ h)
          (w461099.w830995 (w302673.v064459 T) w913845) ≫
        w461099.w830995 (w302673.v064459 T) w913845 := Limits.pullback.condition
  have w215883 :
      (Limits.pullback.fst
          (w461099.w830995 (w558309 T (h ≫ T.w011900) h E') w803744 ≫ h)
          (w461099.w830995 (w302673.v064459 T) w913845) ≫
        w461099.w830995 (w558309 T (h ≫ T.w011900) h E') w803744) ≫ h
      = Limits.pullback.snd
          (w461099.w830995 (w558309 T (h ≫ T.w011900) h E') w803744 ≫ h)
          (w461099.w830995 (w302673.v064459 T) w913845) ≫
        w461099.w830995 (w302673.v064459 T) w913845 :=
    (Category.assoc _ _ _).trans w500537
  have hti : w461099.w029786 (w558309 T (h ≫ T.w011900) h E') w803744
      = (w461099.w029786 (w302673.v064459 T) w913845).comap h := by
    have : AlgebraicGeometry.Smooth T.w011900 := w913845.smooth
    have : AlgebraicGeometry.LocallyOfFiniteType T.w011900 := w913845.w921582
    have : AlgebraicGeometry.LocallyOfFiniteType (h ≫ T.w011900) := w803744.w921582
    exact w823034 T.base T.w011900 h T.ideal T.mult
  have w413063 := congrArg (fun φ => φ ≫ T.w011900) w215883
  have w387345 :
      Limits.pullback.fst
          (w461099.w830995 (w558309 T (h ≫ T.w011900) h E') w803744 ≫ h)
          (w461099.w830995 (w302673.v064459 T) w913845) ≫
        (w461099.w830995 (w558309 T (h ≫ T.w011900) h E') w803744 ≫
          (h ≫ T.w011900))
      = Limits.pullback.snd
          (w461099.w830995 (w558309 T (h ≫ T.w011900) h E') w803744 ≫ h)
          (w461099.w830995 (w302673.v064459 T) w913845) ≫
        (w461099.w830995 (w302673.v064459 T) w913845 ≫ T.w011900) :=
    (Category.assoc _ _ _).symm.trans
      ((Category.assoc _ _ _).symm.trans (w413063.trans (Category.assoc _ _ _)))
  have w674330 := congrArg (fun J => (J.comap
      (w461099.w830995 (w558309 T (h ≫ T.w011900) h E') w803744)).comap
      (Limits.pullback.fst
        (w461099.w830995 (w558309 T (h ≫ T.w011900) h E') w803744 ≫ h)
        (w461099.w830995 (w302673.v064459 T) w913845))) hti
  have w399631 :
      (((w461099.w029786 (w302673.v064459 T) w913845).comap h).comap
          (w461099.w830995 (w558309 T (h ≫ T.w011900) h E') w803744)).comap
        (Limits.pullback.fst
          (w461099.w830995 (w558309 T (h ≫ T.w011900) h E') w803744 ≫ h)
          (w461099.w830995 (w302673.v064459 T) w913845))
      = (w461099.w029786 (w302673.v064459 T) w913845).comap
        (Limits.pullback.fst
            (w461099.w830995 (w558309 T (h ≫ T.w011900) h E') w803744 ≫ h)
            (w461099.w830995 (w302673.v064459 T) w913845) ≫
          (w461099.w830995 (w558309 T (h ≫ T.w011900) h E') w803744 ≫ h)) :=
    (congrArg (fun J => J.comap
        (Limits.pullback.fst
          (w461099.w830995 (w558309 T (h ≫ T.w011900) h E') w803744 ≫ h)
          (w461099.w830995 (w302673.v064459 T) w913845)))
      (Scheme.IdealSheafData.comap_comp
        (w461099.w029786 (w302673.v064459 T) w913845)
        (w461099.w830995 (w558309 T (h ≫ T.w011900) h E') w803744)
        h).symm).trans
      (Scheme.IdealSheafData.comap_comp
        (w461099.w029786 (w302673.v064459 T) w913845) _ _).symm
  have w514551 := congrArg
      (fun φ => (w461099.w029786 (w302673.v064459 T) w913845).comap φ) w500537
  have w532452 :
      (w461099.w029786 (w302673.v064459 T) w913845).comap
          (Limits.pullback.snd
              (w461099.w830995 (w558309 T (h ≫ T.w011900) h E') w803744 ≫ h)
              (w461099.w830995 (w302673.v064459 T) w913845) ≫
            w461099.w830995 (w302673.v064459 T) w913845)
      = ((w461099.w029786 (w302673.v064459 T) w913845).comap
          (w461099.w830995 (w302673.v064459 T) w913845)).comap
        (Limits.pullback.snd
          (w461099.w830995 (w558309 T (h ≫ T.w011900) h E') w803744 ≫ h)
          (w461099.w830995 (w302673.v064459 T) w913845)) :=
    Scheme.IdealSheafData.comap_comp
      (w461099.w029786 (w302673.v064459 T) w913845) _ _
  have w547959 :
      ((w461099.w029786 (w558309 T (h ≫ T.w011900) h E') w803744).comap
          (w461099.w830995 (w558309 T (h ≫ T.w011900) h E') w803744)).comap
        (Limits.pullback.fst
          (w461099.w830995 (w558309 T (h ≫ T.w011900) h E') w803744 ≫ h)
          (w461099.w830995 (w302673.v064459 T) w913845))
      = ((w461099.w029786 (w302673.v064459 T) w913845).comap
          (w461099.w830995 (w302673.v064459 T) w913845)).comap
        (Limits.pullback.snd
          (w461099.w830995 (w558309 T (h ≫ T.w011900) h E') w803744 ≫ h)
          (w461099.w830995 (w302673.v064459 T) w913845)) :=
    w674330.trans (w399631.trans (w514551.trans w532452))
  have w005286 : w576231 E' = w576231 (List.map (fun D => D.comap h) T.boundary) :=
    (w474938 hE).symm
  have w747348 :
      List.map (fun D => D.comap
          (Limits.pullback.fst
            (w461099.w830995 (w558309 T (h ≫ T.w011900) h E') w803744 ≫ h)
            (w461099.w830995 (w302673.v064459 T) w913845)))
        (List.map (fun D => D.comap
          (w461099.w830995 (w558309 T (h ≫ T.w011900) h E') w803744))
          (w576231 E'))
      = List.map (fun D => D.comap
          (Limits.pullback.fst
              (w461099.w830995 (w558309 T (h ≫ T.w011900) h E') w803744 ≫ h)
              (w461099.w830995 (w302673.v064459 T) w913845) ≫
            w461099.w830995 (w558309 T (h ≫ T.w011900) h E') w803744))
          (w576231 E') := w637833 _ _ _
  have hb :
      w576231 (List.map (fun D => D.comap
          (Limits.pullback.fst
            (w461099.w830995 (w558309 T (h ≫ T.w011900) h E') w803744 ≫ h)
            (w461099.w830995 (w302673.v064459 T) w913845)))
        (List.map (fun D => D.comap
          (w461099.w830995 (w558309 T (h ≫ T.w011900) h E') w803744))
          (w576231 E')))
      = w576231 (List.map (fun D => D.comap
          (Limits.pullback.snd
            (w461099.w830995 (w558309 T (h ≫ T.w011900) h E') w803744 ≫ h)
            (w461099.w830995 (w302673.v064459 T) w913845)))
        (List.map (fun D => D.comap
          (w461099.w830995 (w302673.v064459 T) w913845))
          (w302673.v064459 T).boundary)) :=
    calc w576231 (List.map (fun D => D.comap
          (Limits.pullback.fst
            (w461099.w830995 (w558309 T (h ≫ T.w011900) h E') w803744 ≫ h)
            (w461099.w830995 (w302673.v064459 T) w913845)))
        (List.map (fun D => D.comap
          (w461099.w830995 (w558309 T (h ≫ T.w011900) h E') w803744))
          (w576231 E')))
        = w576231 (List.map (fun D => D.comap
            (Limits.pullback.fst
                (w461099.w830995 (w558309 T (h ≫ T.w011900) h E') w803744 ≫ h)
                (w461099.w830995 (w302673.v064459 T) w913845) ≫
              w461099.w830995 (w558309 T (h ≫ T.w011900) h E') w803744))
            (w576231 E')) := congrArg w576231 w747348
      _ = w576231 (List.map (fun D => D.comap
            (Limits.pullback.fst
                (w461099.w830995 (w558309 T (h ≫ T.w011900) h E') w803744 ≫ h)
                (w461099.w830995 (w302673.v064459 T) w913845) ≫
              w461099.w830995 (w558309 T (h ≫ T.w011900) h E') w803744))
            E') := w911856 _ _
      _ = w576231 (List.map (fun D => D.comap
            (Limits.pullback.fst
                (w461099.w830995 (w558309 T (h ≫ T.w011900) h E') w803744 ≫ h)
                (w461099.w830995 (w302673.v064459 T) w913845) ≫
              w461099.w830995 (w558309 T (h ≫ T.w011900) h E') w803744))
            (List.map (fun D => D.comap h) T.boundary)) := w378313 _ w005286
      _ = w576231 (List.map (fun D => D.comap
            ((Limits.pullback.fst
                (w461099.w830995 (w558309 T (h ≫ T.w011900) h E') w803744 ≫ h)
                (w461099.w830995 (w302673.v064459 T) w913845) ≫
              w461099.w830995 (w558309 T (h ≫ T.w011900) h E') w803744) ≫ h))
            T.boundary) := congrArg w576231 (w637833 _ h _)
      _ = w576231 (List.map (fun D => D.comap
            (Limits.pullback.snd
                (w461099.w830995 (w558309 T (h ≫ T.w011900) h E') w803744 ≫ h)
                (w461099.w830995 (w302673.v064459 T) w913845) ≫
              w461099.w830995 (w302673.v064459 T) w913845))
            T.boundary) :=
          congrArg (fun φ => w576231 (List.map (fun D => D.comap φ) T.boundary)) w215883
      _ = w576231 (List.map (fun D => D.comap
            (Limits.pullback.snd
                (w461099.w830995 (w558309 T (h ≫ T.w011900) h E') w803744 ≫ h)
                (w461099.w830995 (w302673.v064459 T) w913845) ≫
              w461099.w830995 (w302673.v064459 T) w913845))
            (w576231 T.boundary)) := (w911856 _ _).symm
      _ = w576231 (List.map (fun D => D.comap
            (Limits.pullback.snd
                (w461099.w830995 (w558309 T (h ≫ T.w011900) h E') w803744 ≫ h)
                (w461099.w830995 (w302673.v064459 T) w913845) ≫
              w461099.w830995 (w302673.v064459 T) w913845))
            (w302673.v064459 T).boundary) :=
          congrArg (fun L => w576231 (List.map (fun D => D.comap
            (Limits.pullback.snd
                (w461099.w830995 (w558309 T (h ≫ T.w011900) h E') w803744 ≫ h)
                (w461099.w830995 (w302673.v064459 T) w913845) ≫
              w461099.w830995 (w302673.v064459 T) w913845)) L))
            (w210131 T).symm
      _ = w576231 (List.map (fun D => D.comap
            (Limits.pullback.snd
              (w461099.w830995 (w558309 T (h ≫ T.w011900) h E') w803744 ≫ h)
              (w461099.w830995 (w302673.v064459 T) w913845)))
          (List.map (fun D => D.comap
            (w461099.w830995 (w302673.v064459 T) w913845))
            (w302673.v064459 T).boundary)) :=
          congrArg w576231 (w637833 _ _ _).symm
  exact w114516 w387345 w547959 rfl hb

private theorem w926881 {X : Scheme.{u}}
    (p : X.IdealSheafData → Bool) (hp : ∀ D : X.IdealSheafData, p D = true ↔ D ≠ ⊤)
    (L : List X.IdealSheafData) : L.filter p = w576231 L := by
  induction L with
  | nil => rfl
  | cons D L ih =>
    by_cases hD : D = ⊤
    · subst hD
      have hpf : p (⊤ : X.IdealSheafData) = false := by
        cases hb : p (⊤ : X.IdealSheafData) with
        | false => rfl
        | true => exact absurd ((hp ⊤).1 hb) (fun w713276 => w713276 rfl)
      rw [w993169]
      simp [hpf, ih]
    · have w167635 : p D = true := (hp D).2 hD
      rw [w767502 hD]
      simp [w167635, ih]

private theorem w344351 (S : w933046.{u}) :
    w302673.v064459 S = S.w430183 (w576231 S.boundary) := by
  rw [w302673.w089072]
  exact congrArg S.w430183
    (w926881 _ (fun D => by simp) S.boundary)

private theorem w301145 {X : Scheme.{u}} (L : List X.IdealSheafData) :
    ∀ D ∈ w576231 L, D ≠ ⊤ := by
  induction L with
  | nil =>
    intro D hD
    simp [w576231] at hD
  | cons C L ih =>
    intro D hD
    by_cases hC : C = ⊤
    · subst hC
      rw [w993169] at hD
      exact ih D hD
    · rw [w767502 hC] at hD
      rcases List.mem_cons.1 hD with h1 | h1
      · subst h1; exact hC
      · exact ih D h1

private theorem w112446 (hinv : w863653.{u})
    (A : ℕ → w015599.{u}) {S₁ S₂ : w933046.{u}} (hS : S₁ = S₂)
    (hv₁ : S₁.v225906) (hv₂ : S₂.v225906) (e₁ : w389887 S₁.scheme) (e₂ : w389887 S₂.scheme)
    (hee : HEq e₁ e₂)
    (hd : w095652 (w461099.w830995 S₁ hv₁)
        (w461099.w381094 S₁ hv₁ hinv (w026138 A S₁)).v751272 e₁.v751272) :
    w095652 (w461099.w830995 S₂ hv₂)
        (w461099.w381094 S₂ hv₂ hinv (w026138 A S₂)).v751272 e₂.v751272 := by
  subst hS
  cases hee
  exact hd

private theorem w763082 {P : ℕ → Prop} {S₁ S₂ : w933046.{u}}
    (hS : S₁ = S₂) (hy : v724991 P S₁) : v724991 P S₂ := by
  subst hS
  exact hy

private theorem w941620 {X Y : Scheme.{u}} (h : Y ⟶ X)
    [AlgebraicGeometry.Flat h] {C₁ C₂ : Scheme.{u}} (c₁ : C₁ ⟶ X) (c₂ : C₂ ⟶ Y)
    (hf₁ : AlgebraicGeometry.Flat c₁) (hs₁ : AlgebraicGeometry.Surjective c₁)
    (hf₂ : AlgebraicGeometry.Flat c₂) (hs₂ : AlgebraicGeometry.Surjective c₂)
    (t₁ : w129261 C₁) (t₂ : w129261 C₂) (s₁ : w129261 X) (s₂ : w129261 Y)
    (hd₁ : w095652 c₁ t₁ s₁) (hd₂ : w095652 c₂ t₂ s₂)
    (w914654 : ∀ i, i < t₂.length → t₂.center i ≠ ⊤)
    (hcomp : ∀ v v' : w129261 (Limits.pullback (c₂ ≫ h) c₁),
      w095652 (Limits.pullback.fst (c₂ ≫ h) c₁) v t₂ →
      w095652 (Limits.pullback.snd (c₂ ≫ h) c₁) v' t₁ →
      v.w284677.v472058 v'.w284677) :
    w543961 h s₂ s₁ := by
  have := hf₁
  have := hs₁
  have := hf₂
  have := hs₂
  have hfc : AlgebraicGeometry.Flat (c₂ ≫ h) :=
    CategoryTheory.MorphismProperty.comp_mem _ c₂ h inferInstance inferInstance
  have w845845 : AlgebraicGeometry.Flat (Limits.pullback.fst (c₂ ≫ h) c₁) := inferInstance
  have w304681 : AlgebraicGeometry.Surjective (Limits.pullback.fst (c₂ ≫ h) c₁) := inferInstance
  have hw : w095652 h (s₁.w254409 h) s₁ :=
    w804897 s₁ h
  refine (w095652.w460277 hw).v230986 ?_
  have hu : w095652 (c₂ ≫ h) (s₁.w254409 (c₂ ≫ h)) s₁ :=
    w804897 s₁ (c₂ ≫ h)
  have hu' : w095652 c₂ (s₁.w254409 (c₂ ≫ h)) (s₁.w254409 h) :=
    hu.v340969
  have w573381 : w095652 (Limits.pullback.fst (c₂ ≫ h) c₁)
      ((s₁.w254409 (c₂ ≫ h)).w254409 (Limits.pullback.fst (c₂ ≫ h) c₁))
      (s₁.w254409 (c₂ ≫ h)) := w804897 _ _
  have w291978 : w095652 (Limits.pullback.fst (c₂ ≫ h) c₁)
      (t₂.w254409 (Limits.pullback.fst (c₂ ≫ h) c₁)) t₂ :=
    w804897 _ _
  have hv1 : w095652 (Limits.pullback.snd (c₂ ≫ h) c₁)
      (t₁.w254409 (Limits.pullback.snd (c₂ ≫ h) c₁)) t₁ :=
    w804897 _ _
  have e1 : w095652 (Limits.pullback.snd (c₂ ≫ h) c₁ ≫ c₁)
      ((s₁.w254409 (c₂ ≫ h)).w254409 (Limits.pullback.fst (c₂ ≫ h) c₁)) s₁ :=
    (w573381.comp hu).v200337 Limits.pullback.condition
  have e2 : w095652 (Limits.pullback.snd (c₂ ≫ h) c₁ ≫ c₁)
      (t₁.w254409 (Limits.pullback.snd (c₂ ≫ h) c₁)) s₁ := hv1.comp hd₁
  have w694113 : ((s₁.w254409 (c₂ ≫ h)).w254409
      (Limits.pullback.fst (c₂ ≫ h) c₁)).v472058
      (t₁.w254409 (Limits.pullback.snd (c₂ ≫ h) c₁)) := e1.v633342 e2
  have hmid : (s₁.w254409 (c₂ ≫ h)).w284677.v472058 t₂.w284677 :=
    w095652.v478784 w573381.w284677 w291978.w284677
      ((w694113.w284677).trans (hcomp _ _ w291978 hv1).symm)
  have hfin : (s₁.w254409 h).w284677.v472058 s₂.w284677 :=
    w095652.v478784 hu'.w284677 hd₂.w284677 hmid
  exact hfin.trans (w129261.w006192 s₂
    (fun i hi => hd₂.w602709 w914654 i hi))

private theorem w048413 {X Y : Scheme.{u}} (h : Y ⟶ X)
    [AlgebraicGeometry.Smooth h]
    {C₁ C₂ : Scheme.{u}} (c₁ : C₁ ⟶ X) (c₂ : C₂ ⟶ Y)
    [AlgebraicGeometry.Smooth c₁] [AlgebraicGeometry.Smooth c₂]
    [AlgebraicGeometry.Surjective c₁] :
    AlgebraicGeometry.Smooth (Limits.pullback.fst (c₂ ≫ h) c₁) ∧
      AlgebraicGeometry.Smooth (Limits.pullback.snd (c₂ ≫ h) c₁) ∧
        AlgebraicGeometry.Surjective (Limits.pullback.fst (c₂ ≫ h) c₁) := by
  have hcc : AlgebraicGeometry.Smooth (c₂ ≫ h) := inferInstance
  exact ⟨inferInstance, inferInstance, inferInstance⟩

private theorem w356156 (S : w933046.{u}) {X' : Scheme.{u}}
    (q : X' ⟶ S.scheme) :
    w707686 S q = w302673.v064459 (S.w140027 X' (q ≫ S.w011900) q) :=
  (w344351 (S.w140027 X' (q ≫ S.w011900) q)).symm

private theorem w572479 {S₁ S₂ : w933046.{u}} (hS : S₁ = S₂)
    (hb : ∀ D ∈ S₁.boundary, D ≠ ⊤) : ∀ D ∈ S₂.boundary, D ≠ ⊤ := by
  subst hS
  exact hb

private theorem w593958 (S : w933046.{u}) (w573381 : S.v225906)
    [AlgebraicGeometry.Surjective (w461099.w830995 S w573381)]
    (hb : ∀ D ∈ S.boundary, D ≠ ⊤) :
    ∀ D ∈ (w461099.w679634 S w573381).boundary, D ≠ ⊤ := by
  refine w572479 (w682550.w676351 S w573381).symm ?_
  intro D hD
  have w750152 : D ∈ List.map (fun D₀ : S.scheme.IdealSheafData =>
      D₀.comap (w461099.w830995 S w573381)) S.boundary := hD
  obtain ⟨D₀, w341762, rfl⟩ := List.mem_map.1 w750152
  exact (w718677 (w461099.w830995 S w573381) D₀).2 (hb D₀ w341762)

private theorem w843141 (w418858 : _root_.w947660.w309387.{u})
    (horder : w171594.{u}) (S : w933046.{u}) (w573381 : S.v225906)
    (w472461 : ∀ x : ↥S.scheme, w900427 S.ideal x ≤ (S.mult : ℕ∞))
    (hmax : w196291 S.ideal S.mult) :
    ∀ x : ↥(w461099.w679634 S w573381).scheme,
      w900427 (w461099.w679634 S w573381).ideal x
        ≤ ((w461099.w679634 S w573381).mult : ℕ∞) := by
  have w926297 := w461099.w764050 S w573381 (w418858.w943460 S w573381 w472461)
  have w144612 : (w461099.w679634 S w573381).v225906 :=
    w418858.w747064 S w573381 w472461 w926297
  have w387345 : AlgebraicGeometry.Smooth S.w011900 := w573381.smooth
  have hft : AlgebraicGeometry.LocallyOfFiniteType S.w011900 := w573381.w921582
  have hcz : CharZero S.base := w573381.charZero
  have w482465 : IsNoetherianRing S.base := inferInstance
  have w595798 : AlgebraicGeometry.Smooth (w461099.w830995 S w573381) :=
    w461099.w340016 S w573381
  have hs : 1 ≤ w461099.w821039 S := w144612.one_le_mult
  have w764786 : w768882 (w461099.w029786 S w573381) (w461099.w821039 S) :=
    horder.w916535 S.base S.scheme S.w011900 S.ideal S.mult w573381.one_le_mult hmax
      (w461099.w821039 S) hs
  have w229279 : ∀ y : ↥S.scheme, w900427 (w461099.w029786 S w573381) y
      ≤ ((w461099.w821039 S : ℕ) : ℕ∞) := w764786
  intro x
  show w900427 ((w461099.w029786 S w573381).comap (w461099.w830995 S w573381)) x
      ≤ ((w461099.w821039 S : ℕ) : ℕ∞)
  rw [w682443 S.base S.w011900 (w461099.w830995 S w573381)
    (w461099.w029786 S w573381) x]
  exact w229279 _

private theorem w036279
    (hinv : w863653.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → w015599.{u}) (B : w015599.{u})
    (hspec : ∀ j : ℕ, w883508 P j (A j) B)
    (hshift : w516871 P A)
    (w418858 : _root_.w947660.w309387.{u}) (w660186 : w938805.w223084.{u})
    (w006444 : w337546.w234254.{u})
    (w223311 : w337546.w859371.{u})
    (w450383 : w031304 hinv P A) (htv : w661394.{u})
    (S₁ S₂ : w933046.{u}) (hv₁ : S₁.v225906) (hv₂ : S₂.v225906)
    (hP₁ : P S₁.dim) (hP₂ : P S₂.dim)
    (w045211 : ∀ x : ↥S₁.scheme, w900427 S₁.ideal x ≤ (S₁.mult : ℕ∞))
    (w136417 : ∀ x : ↥S₂.scheme, w900427 S₂.ideal x ≤ (S₂.mult : ℕ∞))
    (w555807 : (w185976 S₁.ideal S₁.mult).Nonempty)
    (w532079 : (w185976 S₂.ideal S₂.mult).Nonempty)
    (w966116 : ∀ D ∈ S₁.boundary, D ≠ ⊤) (w039865 : ∀ D ∈ S₂.boundary, D ≠ ⊤)
    (w119066 : AlgebraicGeometry.Surjective (w461099.w830995 S₁ hv₁))
    (w487181 : AlgebraicGeometry.Surjective (w461099.w830995 S₂ hv₂))
    (w936913 : ∀ x : ↥(w461099.w679634 S₁ hv₁).scheme,
      w900427 (w461099.w679634 S₁ hv₁).ideal x
        ≤ ((w461099.w679634 S₁ hv₁).mult : ℕ∞))
    (w591610 : ∀ x : ↥(w461099.w679634 S₂ hv₂).scheme,
      w900427 (w461099.w679634 S₂ hv₂).ideal x
        ≤ ((w461099.w679634 S₂ hv₂).mult : ℕ∞))
    {Q : Scheme.{u}}
    (π₁ : Q ⟶ (w461099.w679634 S₁ hv₁).scheme)
    (π₂ : Q ⟶ (w461099.w679634 S₂ hv₂).scheme)
    (w651360 : AlgebraicGeometry.Smooth π₁) (w955786 : AlgebraicGeometry.Smooth π₂)
    (w532301 : w707686 (w461099.w679634 S₂ hv₂) π₂
      = w707686 (w461099.w679634 S₁ hv₁) π₁)
    (hqc : AlgebraicGeometry.QuasiCompact
      (π₁ ≫ (w461099.w679634 S₁ hv₁).w011900))
    (hdim : (w707686 (w461099.w679634 S₁ hv₁) π₁).dim ≤ S₂.dim)
    (v v' : w129261 Q)
    (w920957 : w095652 π₂ v
      (w461099.w381094 S₂ hv₂ hinv (w026138 A S₂)).v751272)
    (hvv' : w095652 π₁ v'
      (w461099.w381094 S₁ hv₁ hinv (w026138 A S₁)).v751272) :
    v.w284677.v472058 v'.w284677 := by
  have := hqc
  have := w119066
  have := w487181
  have := w651360
  have := w955786
  have w053083 := w461099.w764050 S₁ hv₁ (w418858.w943460 S₁ hv₁ w045211)
  have w275291 := w461099.w764050 S₂ hv₂ (w418858.w943460 S₂ hv₂ w136417)
  have w817107 : (w461099.w679634 S₁ hv₁).v225906 :=
    w418858.w747064 S₁ hv₁ w045211 w053083
  have w061461 : (w461099.w679634 S₂ hv₂).v225906 :=
    w418858.w747064 S₂ hv₂ w136417 w275291
  have : AlgebraicGeometry.Smooth (w461099.w679634 S₁ hv₁).w011900 := w817107.smooth
  have : AlgebraicGeometry.Smooth (w461099.w679634 S₂ hv₂).w011900 := w061461.smooth
  have : AlgebraicGeometry.LocallyOfFiniteType
      (w461099.w679634 S₁ hv₁).w011900 := w817107.w921582
  have : AlgebraicGeometry.LocallyOfFiniteType
      (w461099.w679634 S₂ hv₂).w011900 := w061461.w921582
  have : CharZero (w461099.w679634 S₁ hv₁).base := w817107.charZero
  have : CharZero (w461099.w679634 S₂ hv₂).base := w061461.charZero
  have hm₁ : 1 ≤ (w461099.w679634 S₁ hv₁).mult := w817107.one_le_mult
  have hm₂ : 1 ≤ (w461099.w679634 S₂ hv₂).mult := w061461.one_le_mult
  have w828140 : (w461099.w679634 S₁ hv₁).dim ≤ S₁.dim :=
    w418858.w604523 S₁ hv₁
  have w389288 : (w461099.w679634 S₂ hv₂).dim ≤ S₂.dim :=
    w418858.w604523 S₂ hv₂
  have w571972 : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
      (w461099.w679634 S₁ hv₁).w011900],
      w636910 (w461099.w679634 S₁ hv₁).base
        (w461099.w679634 S₁ hv₁).w011900
        (w461099.w679634 S₁ hv₁).ideal
        (w461099.w679634 S₁ hv₁).mult
        (w461099.w347473 S₁ hv₁) := by
    intro _inst
    exact w418858.w506921 S₁ hv₁ w053083
  have w667451 : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
      (w461099.w679634 S₂ hv₂).w011900],
      w636910 (w461099.w679634 S₂ hv₂).base
        (w461099.w679634 S₂ hv₂).w011900
        (w461099.w679634 S₂ hv₂).ideal
        (w461099.w679634 S₂ hv₂).mult
        (w461099.w347473 S₂ hv₂) := by
    intro _inst
    exact w418858.w506921 S₂ hv₂ w275291
  have w468695 : w059955 (w461099.w679634 S₁ hv₁).w011900
      [w461099.w347473 S₁ hv₁] := w418858.w668150 S₁ hv₁ w053083
  have w458013 : w059955 (w461099.w679634 S₂ hv₂).w011900
      [w461099.w347473 S₂ hv₂] := w418858.w668150 S₂ hv₂ w275291
  have w016350 : ∀ D ∈ (w461099.w679634 S₁ hv₁).boundary, D ≠ ⊤ :=
    w593958 S₁ hv₁ w966116
  have w560896 : ∀ D ∈ (w461099.w679634 S₂ hv₂).boundary, D ≠ ⊤ :=
    w593958 S₂ hv₂ w039865
  have w069903 : ((w461099.w679634 S₁ hv₁).w140027 Q
      (π₁ ≫ (w461099.w679634 S₁ hv₁).w011900) π₁).v225906 :=
    w660186.w358637 (w461099.w679634 S₁ hv₁) w817107 Q
      (π₁ ≫ (w461099.w679634 S₁ hv₁).w011900) π₁ rfl
  have w472085 : (w707686 (w461099.w679634 S₁ hv₁) π₁).v225906 := by
    rw [w356156]
    exact htv _ w069903
  have w351747 : (w707686 (w461099.w679634 S₂ hv₂) π₂).v225906 := by
    rw [w532301]
    exact w472085
  have w966462 : (w707686 (w461099.w679634 S₂ hv₂) π₂).dim ≤ S₂.dim := by
    rw [w532301]
    exact hdim
  have w352848 : ∀ x : ↥(w707686 (w461099.w679634 S₁ hv₁) π₁).scheme,
      w900427 (w707686 (w461099.w679634 S₁ hv₁) π₁).ideal x
        ≤ ((w707686 (w461099.w679634 S₁ hv₁) π₁).mult : ℕ∞) :=
    fun x => w337546.w387773 (w461099.w679634 S₁ hv₁) π₁ w817107 w936913 x
  have w156652 : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
      (w707686 (w461099.w679634 S₁ hv₁) π₁).w011900],
      w636910 (w707686 (w461099.w679634 S₁ hv₁) π₁).base
        (w707686 (w461099.w679634 S₁ hv₁) π₁).w011900
        (w707686 (w461099.w679634 S₁ hv₁) π₁).ideal
        (w707686 (w461099.w679634 S₁ hv₁) π₁).mult
        ((w461099.w347473 S₁ hv₁).comap π₁) := by
    intro inst
    have : AlgebraicGeometry.LocallyOfFiniteType
        (π₁ ≫ (w461099.w679634 S₁ hv₁).w011900) := inst
    exact w223311 (w461099.w679634 S₁ hv₁).base
      (w461099.w679634 S₁ hv₁).scheme (w461099.w679634 S₁ hv₁).w011900
      Q π₁ (w461099.w679634 S₁ hv₁).ideal (w461099.w679634 S₁ hv₁).mult
      hm₁ (w461099.w347473 S₁ hv₁) w571972
  have w818261 : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
      (w707686 (w461099.w679634 S₂ hv₂) π₂).w011900],
      w636910 (w707686 (w461099.w679634 S₂ hv₂) π₂).base
        (w707686 (w461099.w679634 S₂ hv₂) π₂).w011900
        (w707686 (w461099.w679634 S₂ hv₂) π₂).ideal
        (w707686 (w461099.w679634 S₂ hv₂) π₂).mult
        ((w461099.w347473 S₂ hv₂).comap π₂) := by
    intro inst
    have : AlgebraicGeometry.LocallyOfFiniteType
        (π₂ ≫ (w461099.w679634 S₂ hv₂).w011900) := inst
    exact w223311 (w461099.w679634 S₂ hv₂).base
      (w461099.w679634 S₂ hv₂).scheme (w461099.w679634 S₂ hv₂).w011900
      Q π₂ (w461099.w679634 S₂ hv₂).ideal (w461099.w679634 S₂ hv₂).mult
      hm₂ (w461099.w347473 S₂ hv₂) w667451
  have w038251 : w059955 (w707686 (w461099.w679634 S₁ hv₁) π₁).w011900
      [(w461099.w347473 S₁ hv₁).comap π₁] :=
    w045017 (w461099.w679634 S₁ hv₁).w011900 π₁
      (w461099.w347473 S₁ hv₁) w468695
  have w066760 : w059955 (w707686 (w461099.w679634 S₂ hv₂) π₂).w011900
      [(w461099.w347473 S₂ hv₂).comap π₂] :=
    w045017 (w461099.w679634 S₂ hv₂).w011900 π₂
      (w461099.w347473 S₂ hv₂) w458013
  have hA : w543961 π₁
      (w302673.w172145 hinv S₂ (w026138 A S₂)
        (w707686 (w461099.w679634 S₁ hv₁) π₁)
        ((w461099.w347473 S₁ hv₁).comap π₁)).w134221.tow129261
      (w461099.w381094 S₁ hv₁ hinv (w026138 A S₁)).v751272 :=
    w450383 w418858 w660186 w006444 w223311 hmono B hspec hshift S₁ S₂ hP₁ hP₂
      (w461099.w679634 S₁ hv₁) w817107 w936913 w828140
      (w461099.w347473 S₁ hv₁) w571972 w468695 w016350 π₁ w472085 hdim w156652 w038251
  have hB : w543961 π₂
      (w302673.w172145 hinv S₂ (w026138 A S₂)
        (w707686 (w461099.w679634 S₂ hv₂) π₂)
        ((w461099.w347473 S₂ hv₂).comap π₂)).w134221.tow129261
      (w461099.w381094 S₂ hv₂ hinv (w026138 A S₂)).v751272 :=
    w450383 w418858 w660186 w006444 w223311 hmono B hspec hshift S₂ S₂ hP₂ hP₂
      (w461099.w679634 S₂ hv₂) w061461 w591610 w389288
      (w461099.w347473 S₂ hv₂) w667451 w458013 w560896 π₂ w351747 w966462 w818261 w066760
  have hu : (w302673.w172145 hinv S₂ (w026138 A S₂)
        (w707686 (w461099.w679634 S₂ hv₂) π₂)
        ((w461099.w347473 S₂ hv₂).comap π₂)).w134221.tow129261
      = (w302673.w172145 hinv S₂ (w026138 A S₂)
        (w707686 (w461099.w679634 S₁ hv₁) π₁)
        ((w461099.w347473 S₂ hv₂).comap π₂)).w134221.tow129261 :=
    eq_of_heq (w859951 hinv S₂ (w026138 A S₂) w532301
      ((w461099.w347473 S₂ hv₂).comap π₂)
      ((w461099.w347473 S₂ hv₂).comap π₂) HEq.rfl)
  have w100008 : w059955 (w707686 (w461099.w679634 S₁ hv₁) π₁).w011900
      [(w461099.w347473 S₂ hv₂).comap π₂] :=
    w525880 w532301.symm
      [(w461099.w347473 S₂ hv₂).comap π₂]
      [(w461099.w347473 S₂ hv₂).comap π₂] HEq.rfl w066760
  have w709723 : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
      (w707686 (w461099.w679634 S₁ hv₁) π₁).w011900],
      w636910 (w707686 (w461099.w679634 S₁ hv₁) π₁).base
        (w707686 (w461099.w679634 S₁ hv₁) π₁).w011900
        (w707686 (w461099.w679634 S₁ hv₁) π₁).ideal
        (w707686 (w461099.w679634 S₁ hv₁) π₁).mult
        ((w461099.w347473 S₂ hv₂).comap π₂) := by
    intro inst
    have w567387 : AlgebraicGeometry.LocallyOfFiniteType
        (w707686 (w461099.w679634 S₂ hv₂) π₂).w011900 := by
      rw [w532301]
      exact inst
    exact w006062 w532301.symm inst w567387
      ((w461099.w347473 S₂ hv₂).comap π₂)
      ((w461099.w347473 S₂ hv₂).comap π₂) HEq.rfl (@w818261 w567387)
  have hmid : (w302673.w172145 hinv S₂ (w026138 A S₂)
        (w707686 (w461099.w679634 S₁ hv₁) π₁)
        ((w461099.w347473 S₂ hv₂).comap π₂)).w134221.tow129261.v472058
      (w302673.w172145 hinv S₂ (w026138 A S₂)
        (w707686 (w461099.w679634 S₁ hv₁) π₁)
        ((w461099.w347473 S₁ hv₁).comap π₁)).w134221.tow129261 :=
    w070286 hinv P hmono A B hspec hshift w418858
      w660186 w006444 w223311
      S₂ hP₂ (w707686 (w461099.w679634 S₁ hv₁) π₁) w472085 w352848 hdim
      ((w461099.w347473 S₂ hv₂).comap π₂)
      ((w461099.w347473 S₁ hv₁).comap π₁)
      w709723 w100008 w156652 w038251
  have e₂ := w543961.v831783 w920957.w460277 hB
  have e₁ := w543961.v831783 hvv'.w460277 hA
  rw [hu] at e₂
  exact e₂.trans (hmid.trans e₁.symm)

theorem w206063
    (hinv : w863653.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → w015599.{u}) (B : w015599.{u})
    (hspec : ∀ j : ℕ, w883508 P j (A j) B)
    (hshift : w516871 P A)
    (w418858 : _root_.w947660.w309387.{u}) (w660186 : w938805.w223084.{u})
    (w006444 : w337546.w234254.{u})
    (w223311 : w337546.w859371.{u})
    (w450383 : w031304 hinv P A) (w307406 : w469334 hinv P A)
    (w827350 : w309387 hinv P A) (w424745 : w189318 hinv P A)
    (hff : w217870.{u} P) (htv : w661394.{u}) (htm : w713490.{u})
    (T : w933046.{u}) (w573381 : T.v225906) (hP : P T.dim)
    (w472461 : ∀ x : ↥T.scheme, w900427 T.ideal x ≤ (T.mult : ℕ∞))
    {Y : Scheme.{u}} (w073512 : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Flat h]
    (hq : h ≫ T.w011900 = w073512)
    (E' : List Y.IdealSheafData)
    (hE : w933046.w189128 (T.w140027 Y w073512 h).boundary E')
    (hv' : ((T.w140027 Y w073512 h).w430183 E').v225906)
    (hP' : P ((T.w140027 Y w073512 h).w430183 E').dim)
    (w913845 : (w302673.v064459 T).v225906)
    (w803744 : (w558309 T w073512 h E').v225906)
    (hqc : AlgebraicGeometry.QuasiCompact
      (Limits.pullback.snd (w461099.w830995 (w558309 T w073512 h E') w803744 ≫ h)
          (w461099.w830995 (w302673.v064459 T) w913845) ≫
        (w461099.w679634 (w302673.v064459 T) w913845).w011900))
    (w348045 : w217395
        (Limits.pullback (w461099.w830995 (w558309 T w073512 h E') w803744 ≫ h)
          (w461099.w830995 (w302673.v064459 T) w913845)) ≤
      (T.w140027 Y w073512 h).dim) :
    w543961 h
      (w871997 hinv A ((T.w140027 Y w073512 h).w430183 E')).tow129261
      (w871997 hinv A T).tow129261 := by
  have horder : w171594.{u} :=
    w418858.w953772.w290880
  have w136417 : ∀ x : ↥((T.w140027 Y w073512 h).w430183 E').scheme,
      w900427 ((T.w140027 Y w073512 h).w430183 E').ideal x
        ≤ ((((T.w140027 Y w073512 h).w430183 E').mult : ℕ) : ℕ∞) :=
    fun x => w337546.w387773 T h w573381 w472461 x
  by_cases w413860 : w185976 (T.ideal.comap h) T.mult = (∅ : Set ↥Y)
  · have w266540 :
        (w871997 hinv A ((T.w140027 Y w073512 h).w430183 E')).tow129261.length = 0 :=
      w816527 hinv P A _ hv' hP' w136417 w413860
    by_cases w014033 : w185976 T.ideal T.mult = (∅ : Set ↥T.scheme)
    · exact w775370 h _ _ w266540
        (w816527 hinv P A T w573381 hP w472461 w014033)
    · exact w307406 T ⟨hP, w472461, Set.nonempty_iff_ne_empty.mpr w014033, w573381⟩ h _ w266540 w413860
  · have w932684 : (w185976 (T.ideal.comap h) T.mult).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr w413860
    have w776538 : (w185976 T.ideal T.mult).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro w579418
      exact w413860 (w444160 T w573381 h w579418)
    have w850370 : v724991 P T := ⟨hP, w472461, w776538, w573381⟩
    have w120658 : v724991 P ((T.w140027 Y w073512 h).w430183 E') := ⟨hP', w136417, w932684, hv'⟩
    obtain ⟨d₁, hd₁, he₁⟩ := w541448 w827350 w424745 htv htm T w850370
    obtain ⟨d₂, hd₂, he₂⟩ := w541448 w827350 w424745 htv htm
      ((T.w140027 Y w073512 h).w430183 E') w120658
    have w451679 : w302673.v064459 ((T.w140027 Y w073512 h).w430183 E')
        = w558309 T w073512 h E' :=
      (w344351 ((T.w140027 Y w073512 h).w430183 E')).trans rfl
    have w413081 : v724991 P (w302673.v064459 T) := w850370.w270318 htv
    have w196523 : v724991 P (w558309 T w073512 h E') :=
      w763082 w451679 (w120658.w270318 htv)
    have w089973 : w095652 (w461099.w830995 (w302673.v064459 T) w913845)
        (w461099.w381094 (w302673.v064459 T) w913845 hinv
          (w026138 A (w302673.v064459 T))).v751272 d₁.v751272 := hd₁
    have w968093 : w095652 (w461099.w830995 (w558309 T w073512 h E') w803744)
        (w461099.w381094 (w558309 T w073512 h E') w803744 hinv
          (w026138 A (w558309 T w073512 h E'))).v751272 d₂.v751272 :=
      w112446 hinv A w451679 ((w120658.w270318 htv).valid) w803744 d₂ d₂
        HEq.rfl hd₂
    have w137537 : AlgebraicGeometry.Flat
        (w461099.w830995 (w302673.v064459 T) w913845) :=
      (hff (w302673.v064459 T) w413081).2
    have w540280 : AlgebraicGeometry.Surjective
        (w461099.w830995 (w302673.v064459 T) w913845) :=
      (hff (w302673.v064459 T) w413081).1
    have w001975 : AlgebraicGeometry.Flat
        (w461099.w830995 (w558309 T w073512 h E') w803744) :=
      (hff (w558309 T w073512 h E') w196523).2
    have w026242 : AlgebraicGeometry.Surjective
        (w461099.w830995 (w558309 T w073512 h E') w803744) :=
      (hff (w558309 T w073512 h E') w196523).1
    have w914654 : ∀ i, i < (w461099.w381094 (w558309 T w073512 h E') w803744 hinv
          (w026138 A (w558309 T w073512 h E'))).v751272.length →
        (w461099.w381094 (w558309 T w073512 h E') w803744 hinv
          (w026138 A (w558309 T w073512 h E'))).v751272.center i ≠ ⊤ :=
      fun i hi => w827350.w263337 (w558309 T w073512 h E') w196523 i hi
    have w619258 : AlgebraicGeometry.Smooth
        (w461099.w830995 (w302673.v064459 T) w913845) :=
      w461099.w340016 _ w913845
    have w546908 : AlgebraicGeometry.Smooth
        (w461099.w830995 (w558309 T w073512 h E') w803744) :=
      w461099.w340016 _ w803744
    have w215484 := @w048413 T.scheme Y h ‹AlgebraicGeometry.Smooth h› _ _
      (w461099.w830995 (w302673.v064459 T) w913845)
      (w461099.w830995 (w558309 T w073512 h E') w803744)
      w619258 w546908 w540280
    have w728985 : ∀ D ∈ (w302673.v064459 T).boundary, D ≠ ⊤ :=
      w572479 (w344351 T).symm
        (fun D hD => w301145 T.boundary D hD)
    have w666066 : ∀ D ∈ (w558309 T w073512 h E').boundary, D ≠ ⊤ :=
      fun D hD => w301145 E' D hD
    have w320769 : w196291 (w302673.v064459 T).ideal (w302673.v064459 T).mult :=
      ⟨w413081.w916535, w413081.w518603⟩
    have w995832 : w196291 (w558309 T w073512 h E').ideal
        (w558309 T w073512 h E').mult :=
      ⟨w196523.w916535, w196523.w518603⟩
    have w936913 := w843141 w418858 horder (w302673.v064459 T) w913845 w472461 w320769
    have w591610 := w843141 w418858 horder (w558309 T w073512 h E') w803744
      w136417 w995832
    have w532301 := @w635054 T Y w073512 h ‹AlgebraicGeometry.Smooth h› hq E' hE
      w913845 w803744 w026242 w215484.2.2
    rw [he₁, he₂]
    refine w941620 h
      (w461099.w830995 (w302673.v064459 T) w913845)
      (w461099.w830995 (w558309 T w073512 h E') w803744)
      w137537 w540280 w001975 w026242
      (w461099.w381094 (w302673.v064459 T) w913845 hinv
        (w026138 A (w302673.v064459 T))).v751272
      (w461099.w381094 (w558309 T w073512 h E') w803744 hinv
        (w026138 A (w558309 T w073512 h E'))).v751272
      d₁.v751272 d₂.v751272 w089973 w968093 w914654 ?_
    intro v v' w920957 hvv'
    exact w036279 hinv P hmono A B hspec hshift w418858 w660186 w006444 w223311 w450383 htv
      (w302673.v064459 T) (w558309 T w073512 h E') w913845 w803744 hP hP'
      w472461 w136417 w413081.w518603 w196523.w518603 w728985 w666066
      w540280 w026242 w936913 w591610
      (Limits.pullback.snd (w461099.w830995 (w558309 T w073512 h E') w803744 ≫ h)
        (w461099.w830995 (w302673.v064459 T) w913845))
      (Limits.pullback.fst (w461099.w830995 (w558309 T w073512 h E') w803744 ≫ h)
        (w461099.w830995 (w302673.v064459 T) w913845))
      w215484.2.1 w215484.1 w532301 hqc w348045 v v' w920957 hvv'

end w266125

end w947660

end
