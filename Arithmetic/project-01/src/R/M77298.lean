import Mathlib
import R.M92452
import R.M94334
import R.M98547
import R.M16430
import R.M88987
import R.M04054
import R.M19847
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

namespace w947660

namespace w648944

private theorem w735613 {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (x : ↥A) :
    (f ≫ g).base x = g.base (f.base x) := by
  simp

private theorem w722210 {A B C : Scheme.{u}} (h : A = B) (h' : B = C)
    (x : ↥A) : (eqToHom h').base ((eqToHom h).base x) = (eqToHom (h.trans h')).base x := by
  subst h
  subst h'
  simp

private theorem w900576 {A : Scheme.{u}} (h : A = A) (x : ↥A) :
    (eqToHom h).base x = x := by
  simp

private theorem w907870 {A B : Scheme.{u}} (e : A ≅ B) (x : ↥A) :
    e.inv.base (e.hom.base x) = x := by
  simp

private theorem w192674 {X : Scheme.{u}} (d : w389887 X) {a b : ℕ}
    (hab : a = b) (h : d.obj a = d.obj b) (z : ↥(d.obj a))
    (hz : z ∈ (d.center a).support) : (eqToHom h).base z ∈ (d.center b).support := by
  subst hab
  simpa using hz

private theorem w391914 {X : Scheme.{u}} (d : w389887 X) {a b : ℕ}
    (hab : a = b) (h : d.obj a = d.obj b) (z : ↥(d.obj a)) :
    (d.proj b).base ((eqToHom h).base z) = (d.proj a).base z := by
  subst hab
  simp

section w189600

private def w901461 {X Y : Scheme.{u}} (g : Y ⟶ X) (t : w389887 X) (t' : w389887 Y)
    (ht' : t'.length = 1) (q : t'.obj 1 ⟶ t.obj 1) :
    (j : ℕ) → j ≤ t'.v751272.length → (t'.v751272.v482225 j ⟶ t.v751272.v482225 j)
  | 0, _ =>
      eqToHom (t'.w482395 0) ≫ (t'.isoZero.hom ≫ g ≫ t.isoZero.inv) ≫
        eqToHom (t.w482395 0).symm
  | 1, _ => eqToHom (t'.w482395 1) ≫ q ≫ eqToHom (t.w482395 1).symm
  | (_ + 2), h => absurd h (by rw [w389887.w390034, ht']; omega)

private theorem w166106 {X Y : Scheme.{u}} (t : w389887 X) (t' : w389887 Y)
    (ht : t.length = 1) (ht' : t'.length = 1) : t'.v751272.length = t.v751272.length := by
  rw [w389887.w390034, w389887.w390034, ht', ht]

private theorem w744682 {X Y : Scheme.{u}} (t : w389887 X) (t' : w389887 Y)
    (ht : t.length = 1) (ht' : t'.length = 1) :
    ∀ j : ℕ, j < t'.v751272.length → j < t.v751272.length := by
  intro j hj
  rw [w166106 t t' ht ht'] at hj
  exact hj

private theorem w992885 {Y : Scheme.{u}} (t' : w389887 Y)
    (w729099 : t'.length = 1) : ∀ j : ℕ, j < t'.v751272.length → j < j + 1 :=
  fun j _ => Nat.lt_succ_self j

private theorem w006626 {X Y : Scheme.{u}} (g : Y ⟶ X) (t : w389887 X)
    (t' : w389887 Y) (_ht : t.length = 1) (ht' : t'.length = 1) (q : t'.obj 1 ⟶ t.obj 1)
    (hq : IsPullback q (t'.map 0) (t.map 0) (t'.isoZero.hom ≫ g ≫ t.isoZero.inv)) :
    ∀ (j : ℕ) (hj : j ≤ t'.v751272.length),
      IsPullback (w901461 g t t' ht' q j hj) (t'.v751272.w011900 j) (t.v751272.w011900 j) g := by
  have hlen : t'.v751272.length = 1 := by rw [w389887.w390034, ht']
  have w579418 : IsPullback (t'.isoZero.hom ≫ g ≫ t.isoZero.inv) t'.isoZero.hom
      t.isoZero.hom g := by
    have hsq : CommSq t'.isoZero.hom (t'.isoZero.hom ≫ g ≫ t.isoZero.inv) g t.isoZero.hom := by
      constructor
      simp
    exact (IsPullback.of_horiz_isIso hsq).flip
  have w936455 : t'.v751272.w011900 0 = t'.isoZero.hom := by
    rw [w389887.w553969, w389887.v161519]
  have hs0 : t.v751272.w011900 0 = t.isoZero.hom := by
    rw [w389887.w553969, w389887.v161519]
  have w497691 : t'.v751272.w011900 1 = t'.map 0 ≫ t'.isoZero.hom := by
    rw [w389887.w553969]
    show t'.proj (0 + 1) = t'.map 0 ≫ t'.isoZero.hom
    rw [w389887.w375097, w389887.v161519]
  have hs1 : t.v751272.w011900 1 = t.map 0 ≫ t.isoZero.hom := by
    rw [w389887.w553969]
    show t.proj (0 + 1) = t.map 0 ≫ t.isoZero.hom
    rw [w389887.w375097, w389887.v161519]
  intro j hj
  have hj1 : j = 0 ∨ j = 1 := by omega
  rcases hj1 with rfl | rfl
  · have w428092 : w901461 g t t' ht' q 0 hj = t'.isoZero.hom ≫ g ≫ t.isoZero.inv :=
      (Category.id_comp ((t'.isoZero.hom ≫ g ≫ t.isoZero.inv) ≫
          eqToHom (t.w482395 0).symm)).trans
        (Category.comp_id (t'.isoZero.hom ≫ g ≫ t.isoZero.inv))
    rw [w428092, hs0, w936455]
    exact w579418
  · have w428092 : w901461 g t t' ht' q 1 hj = q :=
      (Category.id_comp (q ≫ eqToHom (t.w482395 1).symm)).trans (Category.comp_id q)
    rw [w428092, hs1, w497691]
    exact hq.paste_vert w579418

private theorem w887619 {X Y : Scheme.{u}} (g : Y ⟶ X) (t : w389887 X)
    (t' : w389887 Y) (_ht : t.length = 1) (ht' : t'.length = 1) (q : t'.obj 1 ⟶ t.obj 1)
    (hq : IsPullback q (t'.map 0) (t.map 0) (t'.isoZero.hom ≫ g ≫ t.isoZero.inv)) :
    ∀ (j : ℕ) (hj : j < t'.v751272.length),
      t'.v751272.w058096 j ≫ w901461 g t t' ht' q j (le_of_lt hj) =
        w901461 g t t' ht' q (j + 1) hj ≫
          t.v751272.v105279 (le_of_lt (w992885 t' ht' j hj)) := by
  intro j hj
  have hlen : t'.v751272.length = t'.length := t'.w390034
  have hj0 : j = 0 := by omega
  subst hj0
  have h1 : t'.v751272.w058096 0 = t'.map 0 := t'.w901122 0
  have h2 : t.v751272.v105279 (le_of_lt (w992885 t' ht' 0 hj)) = t.map 0 :=
    (t.v751272.w576399 0).symm.trans (t.w901122 0)
  rw [h1, h2]
  show t'.map 0 ≫ (𝟙 (t'.obj 0) ≫ (t'.isoZero.hom ≫ g ≫ t.isoZero.inv) ≫ 𝟙 (t.obj 0)) =
    (𝟙 (t'.obj 1) ≫ q ≫ 𝟙 (t.obj 1)) ≫ t.map 0
  simp only [Category.id_comp, Category.comp_id]
  exact hq.w.symm

private theorem w539698 {X Y : Scheme.{u}} (g : Y ⟶ X) (t : w389887 X)
    (t' : w389887 Y) (_ht : t.length = 1) (ht' : t'.length = 1) (q : t'.obj 1 ⟶ t.obj 1)
    (w362383 : t'.center 0 = (t.center 0).comap (t'.isoZero.hom ≫ g ≫ t.isoZero.inv)) :
    ∀ (j : ℕ) (hj : j < t'.v751272.length),
      t'.v751272.center j = (t.v751272.center j).comap (w901461 g t t' ht' q j (le_of_lt hj)) := by
  have hlen : t'.v751272.length = 1 := by rw [w389887.w390034, ht']
  intro j hj
  have hj0 : j = 0 := by omega
  subst hj0
  have w428092 : w901461 g t t' ht' q 0 (le_of_lt hj) =
      t'.isoZero.hom ≫ g ≫ t.isoZero.inv :=
    (Category.id_comp ((t'.isoZero.hom ≫ g ≫ t.isoZero.inv) ≫
        eqToHom (t.w482395 0).symm)).trans
      (Category.comp_id (t'.isoZero.hom ≫ g ≫ t.isoZero.inv))
  rw [w428092, w389887.w459070, w389887.w459070]
  exact w362383

private theorem w877850 {Y : Scheme.{u}} (t' : w389887 Y)
    (ht' : t'.length = 1) (w713276 : t'.center 0 ≠ ⊤) :
    ∀ j : ℕ, j < t'.v751272.length → t'.v751272.center j ≠ ⊤ := by
  have hlen : t'.v751272.length = 1 := by rw [w389887.w390034, ht']
  intro j hj
  rw [hlen] at hj
  have hj0 : j = 0 := by omega
  subst hj0
  rw [w389887.w459070]
  exact w713276

private theorem w016823 {X Y : Scheme.{u}} (g : Y ⟶ X) (t : w389887 X)
    (t' : w389887 Y) (ht : t.length = 1) (ht' : t'.length = 1) :
    ∀ i : ℕ, i < t.v751272.length → (∀ j : ℕ, j < t'.v751272.length → j ≠ i) →
      ∀ z : ↥(t.v751272.v482225 i), z ∈ (t.v751272.center i).support →
        ∀ x' : ↥Y, g.base x' ≠ (t.v751272.w011900 i).base z := by
  have hlen : t.v751272.length = 1 := t.w390034.trans ht
  have hlen' : t'.v751272.length = 1 := t'.w390034.trans ht'
  intro i hi w779270
  have w802658 : i = 0 := by omega
  have h0 : (0 : ℕ) < t'.v751272.length := by omega
  exact absurd w802658.symm (w779270 0 h0)

def w533551 {X Y : Scheme.{u}} (g : Y ⟶ X) (t : w389887 X) (t' : w389887 Y)
    (ht : t.length = 1) (ht' : t'.length = 1) (q : t'.obj 1 ⟶ t.obj 1)
    (hq : IsPullback q (t'.map 0) (t.map 0) (t'.isoZero.hom ≫ g ≫ t.isoZero.inv))
    (w362383 : t'.center 0 = (t.center 0).comap (t'.isoZero.hom ≫ g ≫ t.isoZero.inv))
    (w713276 : t'.center 0 ≠ ⊤) :
    w648944 g t'.v751272 t.v751272 where
  idx := fun j => j
  map := w901461 g t t' ht' q
  w042116 := w166106 t t' ht ht'
  w385908 := w744682 t t' ht ht'
  w521986 := w992885 t' ht'
  isPullback := w006626 g t t' ht ht' q hq
  step := w887619 g t t' ht ht' q hq
  w056331 := w539698 g t t' ht ht' q w362383
  w263337 := w877850 t' ht' w713276
  omitted := w016823 g t t' ht ht'

end w189600

theorem w392383 {X Y T : Scheme.{u}} (g : Y ⟶ X) (π : T ⟶ X)
    (I : T.IdealSheafData)
    (w986228 : ∀ z : ↥T, z ∈ I.support → ∀ y : ↥Y, g.base y ≠ π.base z)
    (u : Y ⟶ T) (hu : IsPullback u (𝟙 Y) π g) : I.comap u = ⊤ := by
  have hcomm : u ≫ π = g := by
    have h := hu.w
    rwa [Category.id_comp] at h
  have hb : ∀ y : ↥Y, π.base (u.base y) = g.base y := by
    intro y
    have h1 : (u ≫ π).base y = g.base y := by rw [hcomm]
    simpa using h1
  have hsupp : (I.comap u).support = ⊥ := by
    rw [Scheme.IdealSheafData.support_comap]
    refine le_antisymm ?_ bot_le
    intro y hy
    have hz : u.base y ∈ I.support := hy
    exact absurd (hb y).symm (w986228 (u.base y) hz y)
  exact (Scheme.IdealSheafData.support_eq_bot_iff _).mp hsupp

section w754132

private def w754132 {X Y : Scheme.{u}} (g : Y ⟶ X) (t : w389887 X) : Prop :=
  ∀ i : ℕ, i < t.length → ∀ z : ↥(t.obj i), z ∈ (t.center i).support →
    ∀ y : ↥Y, g.base y ≠ (t.proj i).base z

private theorem w810969 {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : w389887 X) (w986228 : w754132 g t) (i : ℕ) (hi : i < t.length) (u : Y ⟶ t.obj i)
    (hu : IsPullback u (𝟙 Y) (t.proj i) g) : IsIso (pullback.snd (t.map i) u) := by
  have hB : w718279 (t.map i) (t.center i) := t.w422292 i hi
  have htop : (t.center i).comap u = ⊤ :=
    w392383 g (t.proj i) (t.center i) (w986228 i hi) u hu
  have w355375 : w700544 ((t.center i).comap u) := by
    rw [htop]
    exact w262084 Y
  obtain ⟨k, hk, -⟩ := hB.v347657 Y u w355375
  have hw : k ≫ t.map i = 𝟙 Y ≫ u := by rw [hk, Category.id_comp]
  have w737855 : w700544 ((t.center i).comap (pullback.snd (t.map i) u ≫ u)) := by
    have hc : (t.center i).comap (pullback.snd (t.map i) u ≫ u) =
        ((t.center i).comap u).comap (pullback.snd (t.map i) u) := by
      simp [Scheme.IdealSheafData.comap_comp]
    rw [hc, htop]
    exact w638898 _
  refine ⟨⟨pullback.lift k (𝟙 Y) hw, ?_, ?_⟩⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      refine hB.v849161 w737855 ?_ pullback.condition
      rw [Category.assoc, hk]
    · rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.id_comp]
  · rw [pullback.lift_snd]

private noncomputable def w601854 {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : w389887 X) (w986228 : w754132 g t) (i : ℕ) (hi : i < t.length) (u : Y ⟶ t.obj i)
    (hu : IsPullback u (𝟙 Y) (t.proj i) g) : Y ⟶ t.obj (i + 1) :=
  letI := w810969 g t w986228 i hi u hu
  inv (pullback.snd (t.map i) u) ≫ pullback.fst (t.map i) u

private theorem w866666 {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : w389887 X) (w986228 : w754132 g t) (i : ℕ) (hi : i < t.length) (u : Y ⟶ t.obj i)
    (hu : IsPullback u (𝟙 Y) (t.proj i) g) :
    IsPullback (w601854 g t w986228 i hi u hu) (𝟙 Y) (t.proj (i + 1)) g := by
  have hiso : IsIso (pullback.snd (t.map i) u) := w810969 g t w986228 i hi u hu
  have hsq : IsPullback (inv (pullback.snd (t.map i) u) ≫ pullback.fst (t.map i) u) (𝟙 Y)
      (t.map i) u := by
    refine IsPullback.of_iso_pullback ⟨?_⟩ (asIso (pullback.snd (t.map i) u)).symm ?_ ?_
    · rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc, Category.id_comp]
    · simp
    · simp
  have w763935 := hsq.paste_vert hu
  simp only [Category.comp_id] at w763935
  rw [w389887.w375097]
  exact w763935

private theorem w156417 {X Y : Scheme.{u}} (g : Y ⟶ X) (t : w389887 X) :
    IsPullback (g ≫ t.isoZero.inv) (𝟙 Y) (t.proj 0) g := by
  have hiso : IsIso (t.proj 0) := by
    rw [t.v161519]
    infer_instance
  have hsq : CommSq (𝟙 Y) (g ≫ t.isoZero.inv) g (t.proj 0) := by
    constructor
    simp [t.v161519]
  exact (IsPullback.of_horiz_isIso hsq).flip

private noncomputable def w108846 {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : w389887 X) (w986228 : w754132 g t) :
    (i : ℕ) → i ≤ t.length → {u : Y ⟶ t.obj i // IsPullback u (𝟙 Y) (t.proj i) g}
  | 0, _ => ⟨g ≫ t.isoZero.inv, w156417 g t⟩
  | (i + 1), h =>
      let hi : i < t.length := by omega
      let w742702 := w108846 g t w986228 i hi.le
      ⟨w601854 g t w986228 i hi w742702.1 w742702.2, w866666 g t w986228 i hi w742702.1 w742702.2⟩

private noncomputable def w601145 {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : w389887 X) (w986228 : w754132 g t) : Y ⟶ t.obj t.length :=
  (w108846 g t w986228 t.length le_rfl).1

private theorem w321929 {Y : Scheme.{u}} (e : w389887 Y) (he : e.length = 0) (j : ℕ)
    (hj : j ≤ e.v751272.length) : e.v751272.v482225 j = e.obj 0 := by
  have hlen : e.v751272.length = 0 := e.w390034.trans he
  have hj0 : j = 0 := by omega
  subst hj0
  exact e.w482395 0

private noncomputable def w168535 {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : w389887 X) (w986228 : w754132 g t) (e : w389887 Y) (he : e.length = 0)
    (j : ℕ) (hj : j ≤ e.v751272.length) : e.v751272.v482225 j ⟶ t.v751272.v482225 t.length :=
  eqToHom (w321929 e he j hj) ≫ e.isoZero.hom ≫ w601145 g t w986228 ≫
    eqToHom (t.w482395 t.length).symm

private theorem w374505 {X : Scheme.{u}} (t : w389887 X) :
    t.length = t.v751272.length := (t.w390034).symm

private theorem w906886 {X Y : Scheme.{u}} (t : w389887 X) (e : w389887 Y)
    (he : e.length = 0) : ∀ j : ℕ, j < e.v751272.length → t.length < t.v751272.length := by
  intro j hj
  rw [w389887.w390034, he] at hj
  exact absurd hj (Nat.not_lt_zero j)

private theorem w211414 {X Y : Scheme.{u}} (t : w389887 X) (e : w389887 Y)
    (he : e.length = 0) : ∀ j : ℕ, j < e.v751272.length → t.length < t.length := by
  intro j hj
  rw [w389887.w390034, he] at hj
  exact absurd hj (Nat.not_lt_zero j)

private theorem w057147 {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : w389887 X) (w986228 : w754132 g t) (e : w389887 Y) (he : e.length = 0) :
    ∀ (j : ℕ) (hj : j ≤ e.v751272.length),
      IsPullback (w168535 g t w986228 e he j hj) (e.v751272.w011900 j)
        (t.v751272.w011900 t.length) g := by
  have hlen : e.v751272.length = 0 := e.w390034.trans he
  intro j hj
  have hj0 : j = 0 := by omega
  subst hj0
  have hpb : IsPullback (w601145 g t w986228) (𝟙 Y) (t.proj t.length) g :=
    (w108846 g t w986228 t.length le_rfl).2
  have hiso : IsPullback e.isoZero.hom e.isoZero.hom (𝟙 Y) (𝟙 Y) :=
    IsPullback.of_horiz_isIso ⟨rfl⟩
  have hcomp := hiso.paste_horiz hpb
  simp only [Category.id_comp] at hcomp
  have w428092 : w168535 g t w986228 e he 0 hj = e.isoZero.hom ≫ w601145 g t w986228 := by
    show 𝟙 (e.obj 0) ≫ e.isoZero.hom ≫ w601145 g t w986228 ≫ 𝟙 (t.obj t.length) =
      e.isoZero.hom ≫ w601145 g t w986228
    simp
  have hs : e.v751272.w011900 0 = e.isoZero.hom :=
    (e.w553969 0).trans e.v161519
  have hf : t.v751272.w011900 t.length = t.proj t.length := t.w553969 t.length
  rw [w428092, hs, hf]
  exact hcomp

private theorem w182426 {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : w389887 X) (w986228 : w754132 g t) (e : w389887 Y) (he : e.length = 0) :
    ∀ (j : ℕ) (hj : j < e.v751272.length),
      e.v751272.w058096 j ≫ w168535 g t w986228 e he j (le_of_lt hj) =
        w168535 g t w986228 e he (j + 1) hj ≫
          t.v751272.v105279 (le_of_lt (w211414 t e he j hj)) := by
  intro j hj
  have hlen : e.v751272.length = 0 := e.w390034.trans he
  exact absurd hj (by rw [hlen]; exact Nat.not_lt_zero j)

private theorem w849404 {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : w389887 X) (w986228 : w754132 g t) (e : w389887 Y) (he : e.length = 0) :
    ∀ (j : ℕ) (hj : j < e.v751272.length),
      e.v751272.center j =
        (t.v751272.center t.length).comap (w168535 g t w986228 e he j (le_of_lt hj)) := by
  have hlen : e.v751272.length = 0 := e.w390034.trans he
  intro j hj
  exact absurd hj (by omega)

private theorem w866569 {Y : Scheme.{u}} (e : w389887 Y) (he : e.length = 0) :
    ∀ j : ℕ, j < e.v751272.length → e.v751272.center j ≠ ⊤ := by
  intro j hj
  rw [w389887.w390034, he] at hj
  exact absurd hj (Nat.not_lt_zero j)

private theorem w902249 {X Y : Scheme.{u}} (g : Y ⟶ X) (t : w389887 X)
    (w986228 : w754132 g t) (e : w389887 Y) (w413410 : e.length = 0) :
    ∀ i : ℕ, i < t.v751272.length → (∀ j : ℕ, j < e.v751272.length → t.length ≠ i) →
      ∀ z : ↥(t.v751272.v482225 i), z ∈ (t.v751272.center i).support →
        ∀ x' : ↥Y, g.base x' ≠ (t.v751272.w011900 i).base z := by
  intro i hi w806516 z hz x'
  have hi' : i < t.length := by
    rwa [w389887.w390034] at hi
  have hz' : z ∈ (t.center i).support := by
    rwa [w389887.w459070] at hz
  have w713276 := w986228 i hi' z hz' x'
  rwa [w389887.w553969]

noncomputable def w921632 {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : w389887 X)
    (w986228 : ∀ i : ℕ, i < t.length → ∀ z : ↥(t.obj i), z ∈ (t.center i).support →
      ∀ y : ↥Y, g.base y ≠ (t.proj i).base z)
    (e : w389887 Y) (he : e.length = 0) :
    w648944 g e.v751272 t.v751272 where
  idx := fun _ => t.length
  map := w168535 g t w986228 e he
  w042116 := w374505 t
  w385908 := w906886 t e he
  w521986 := w211414 t e he
  isPullback := w057147 g t w986228 e he
  step := w182426 g t w986228 e he
  w056331 := w849404 g t w986228 e he
  w263337 := w866569 e he
  omitted := w902249 g t w986228 e he

end w754132

section Tail

private theorem w172851 {X' : Scheme.{u}} (s' : w389887 X')
    (n : w389887 (s'.obj s'.length)) (j : ℕ) (hj : j ≤ s'.v751272.length) :
    s'.v751272.v482225 j = (s'.v986445 n).v751272.v482225 j := by
  rw [w389887.w390034] at hj
  rw [w389887.w482395 s' j, w389887.w482395 (s'.v986445 n) j,
    w389887.w010241 s' n hj]

private theorem w788938 {X' : Scheme.{u}} (s' : w389887 X')
    (n : w389887 (s'.obj s'.length)) (hn : n.length = 0) (j : ℕ) (hj : j ≤ s'.v751272.length) :
    j ≤ (s'.v986445 n).v751272.length := by
  rw [w389887.w390034] at hj
  rw [w389887.w390034, w389887.w811290, hn]
  omega

private noncomputable def w714724 {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : w389887 X')
    (s : w129261 X) (n : w389887 (s'.obj s'.length)) (hn : n.length = 0)
    (c : w648944 φ (s'.v986445 n).v751272 s) (j : ℕ) (hj : j ≤ s'.v751272.length) :
    s'.v751272.v482225 j ⟶ s.v482225 (c.idx j) :=
  eqToHom (w172851 s' n j hj) ≫ c.map j (w788938 s' n hn j hj)

private theorem w079180 {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : w389887 X')
    (s : w129261 X) (n : w389887 (s'.obj s'.length)) (hn : n.length = 0)
    (c : w648944 φ (s'.v986445 n).v751272 s) : c.idx s'.v751272.length = s.length := by
  have h1 : (s'.v986445 n).v751272.length = s'.v751272.length := by
    rw [w389887.w390034, w389887.w390034, w389887.w811290, hn]
    omega
  rw [← h1]
  exact c.w042116

private theorem w859541 {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : w389887 X')
    (s : w129261 X) (n : w389887 (s'.obj s'.length)) (hn : n.length = 0)
    (c : w648944 φ (s'.v986445 n).v751272 s) :
    ∀ j : ℕ, j < s'.v751272.length → c.idx j < s.length := by
  intro j hj
  rw [w389887.w390034] at hj
  have h : j < (s'.v986445 n).v751272.length := by
    rw [w389887.w390034, w389887.w811290, hn]
    omega
  exact c.w385908 j h

private theorem w410894 {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : w389887 X')
    (s : w129261 X) (n : w389887 (s'.obj s'.length)) (hn : n.length = 0)
    (c : w648944 φ (s'.v986445 n).v751272 s) :
    ∀ j : ℕ, j < s'.v751272.length → c.idx j < c.idx (j + 1) := by
  intro j hj
  rw [w389887.w390034] at hj
  refine c.w521986 j ?_
  rw [w389887.w390034, w389887.w811290, hn]
  omega

private theorem w282517 {A B C : Scheme.{u}} (h : A = B) (h' : B = A)
    (g : A ⟶ C) : eqToHom h ≫ eqToHom h' ≫ g = g := by
  subst h
  simp

private theorem w063455 {X' : Scheme.{u}} (s' : w389887 X')
    (n : w389887 (s'.obj s'.length)) (j : ℕ) (hj : j ≤ s'.v751272.length) :
    eqToHom (w172851 s' n j hj) ≫ (s'.v986445 n).v751272.w011900 j = s'.v751272.w011900 j := by
  have hjl : j ≤ s'.length := by rwa [w389887.w390034] at hj
  have h1 : (s'.v986445 n).v751272.w011900 j = (s'.v986445 n).proj j :=
    w389887.w553969 (s'.v986445 n) j
  have h2 : s'.v751272.w011900 j = s'.proj j := w389887.w553969 s' j
  rw [h1, h2, w389887.w047425 s' n hjl]
  exact w282517 _ _ _

private theorem w946794 {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : w389887 X')
    (s : w129261 X) (n : w389887 (s'.obj s'.length)) (hn : n.length = 0)
    (c : w648944 φ (s'.v986445 n).v751272 s) :
    ∀ (j : ℕ) (hj : j ≤ s'.v751272.length),
      IsPullback (w714724 φ s' s n hn c j hj) (s'.v751272.w011900 j) (s.w011900 (c.idx j)) φ := by
  intro j hj
  have hc := c.isPullback j (w788938 s' n hn j hj)
  have hsq : CommSq (eqToHom (w172851 s' n j hj)) (s'.v751272.w011900 j)
      ((s'.v986445 n).v751272.w011900 j) (𝟙 X') := by
    constructor
    rw [Category.comp_id]
    exact w063455 s' n j hj
  have hiso : IsPullback (eqToHom (w172851 s' n j hj)) (s'.v751272.w011900 j)
      ((s'.v986445 n).v751272.w011900 j) (𝟙 X') := IsPullback.of_horiz_isIso hsq
  have w763935 := hiso.paste_horiz hc
  rw [Category.id_comp] at w763935
  exact w763935

private theorem w374640 {A B A' B' : Scheme.{u}} (f : A ⟶ B) (f' : A' ⟶ B')
    (hA : A = A') (hB : B = B') (h : f' = eqToHom hA.symm ≫ f ≫ eqToHom hB) :
    f ≫ eqToHom hB = eqToHom hA ≫ f' := by
  subst hA
  subst hB
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h ⊢
  exact h.symm

private theorem w372680 {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : w389887 X')
    (s : w129261 X) (n : w389887 (s'.obj s'.length)) (hn : n.length = 0)
    (c : w648944 φ (s'.v986445 n).v751272 s) :
    ∀ (j : ℕ) (hj : j < s'.v751272.length),
      s'.v751272.w058096 j ≫ w714724 φ s' s n hn c j (le_of_lt hj) =
        w714724 φ s' s n hn c (j + 1) hj ≫
          s.v105279 (le_of_lt (w410894 φ s' s n hn c j hj)) := by
  intro j hj
  have hjl : j < s'.length := by rwa [w389887.w390034] at hj
  have hjc : j < (s'.v986445 n).v751272.length := by
    rw [w389887.w390034, w389887.w811290, hn]
    omega
  have w036682 : s'.v751272.w058096 j ≫ eqToHom (w172851 s' n j (le_of_lt hj)) =
      eqToHom (w172851 s' n (j + 1) hj) ≫ (s'.v986445 n).v751272.w058096 j := by
    refine w374640 (s'.v751272.w058096 j) ((s'.v986445 n).v751272.w058096 j)
      (w172851 s' n (j + 1) hj) (w172851 s' n j (le_of_lt hj)) ?_
    rw [w389887.w901122, w389887.w901122]
    exact w389887.w048433 s' n hjl
  have w424931 : (s'.v986445 n).v751272.w058096 j ≫ c.map j (w788938 s' n hn j (le_of_lt hj)) =
      c.map (j + 1) (w788938 s' n hn (j + 1) hj) ≫
        s.v105279 (le_of_lt (w410894 φ s' s n hn c j hj)) := c.step j hjc
  show s'.v751272.w058096 j ≫
      eqToHom (w172851 s' n j (le_of_lt hj)) ≫ c.map j (w788938 s' n hn j (le_of_lt hj)) =
    (eqToHom (w172851 s' n (j + 1) hj) ≫ c.map (j + 1) (w788938 s' n hn (j + 1) hj)) ≫
      s.v105279 (le_of_lt (w410894 φ s' s n hn c j hj))
  rw [← Category.assoc, w036682, Category.assoc, w424931, Category.assoc]

private theorem w443322 {A B : Scheme.{u}} (h : A = B) (h' : B = A)
    (I : A.IdealSheafData) : (I.comap (eqToHom h')).comap (eqToHom h) = I := by
  subst h
  simp

private theorem w436581 {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : w389887 X')
    (s : w129261 X) (n : w389887 (s'.obj s'.length)) (hn : n.length = 0)
    (c : w648944 φ (s'.v986445 n).v751272 s) :
    ∀ (j : ℕ) (hj : j < s'.v751272.length),
      s'.v751272.center j = (s.center (c.idx j)).comap (w714724 φ s' s n hn c j (le_of_lt hj)) := by
  intro j hj
  have hjl : j < s'.length := by rwa [w389887.w390034] at hj
  have hj' : j < (s'.v986445 n).v751272.length := by
    rw [w389887.w390034, w389887.w811290, hn]
    omega
  have hc : (s'.v986445 n).v751272.center j =
      (s.center (c.idx j)).comap (c.map j (w788938 s' n hn j (le_of_lt hj))) :=
    c.w056331 j hj'
  show s'.v751272.center j =
      (s.center (c.idx j)).comap
        (eqToHom (w172851 s' n j (le_of_lt hj)) ≫ c.map j (w788938 s' n hn j (le_of_lt hj)))
  rw [Scheme.IdealSheafData.comap_comp, ← hc, w389887.w459070 s' j,
    w389887.w459070 (s'.v986445 n) j, w389887.w568014 s' n hjl]
  exact (w443322 _ _ _).symm

private theorem w077209 {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : w389887 X')
    (s : w129261 X) (n : w389887 (s'.obj s'.length)) (hn : n.length = 0)
    (c : w648944 φ (s'.v986445 n).v751272 s) :
    ∀ j : ℕ, j < s'.v751272.length → s'.v751272.center j ≠ ⊤ := by
  intro j hj
  have hjl : j < s'.length := by rwa [w389887.w390034] at hj
  have hjc : j < (s'.v986445 n).v751272.length := by
    rw [w389887.w390034, w389887.w811290, hn]
    omega
  have w713276 := c.w263337 j hjc
  rw [w389887.w459070, w389887.w568014 s' n hjl] at w713276
  rw [w389887.w459070]
  intro htop
  rw [htop] at w713276
  exact w713276 (Scheme.IdealSheafData.comap_top _)

private theorem w627140 {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : w389887 X')
    (s : w129261 X) (n : w389887 (s'.obj s'.length)) (hn : n.length = 0)
    (c : w648944 φ (s'.v986445 n).v751272 s) :
    ∀ i : ℕ, i < s.length → (∀ j : ℕ, j < s'.v751272.length → c.idx j ≠ i) →
      ∀ z : ↥(s.v482225 i), z ∈ (s.center i).support →
        ∀ x' : ↥X', φ.base x' ≠ (s.w011900 i).base z := by
  intro i hi w779270
  refine c.omitted i hi ?_
  intro j hj
  refine w779270 j ?_
  rw [w389887.w390034, w389887.w811290, hn] at hj
  rw [w389887.w390034]
  omega

noncomputable def w910629 {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : w389887 X')
    (s : w129261 X) (n : w389887 (s'.obj s'.length)) (hn : n.length = 0)
    (c : w648944 φ (s'.v986445 n).v751272 s) :
    w648944 φ s'.v751272 s where
  idx := c.idx
  map := w714724 φ s' s n hn c
  w042116 := w079180 φ s' s n hn c
  w385908 := w859541 φ s' s n hn c
  w521986 := w410894 φ s' s n hn c
  isPullback := w946794 φ s' s n hn c
  step := w372680 φ s' s n hn c
  w056331 := w436581 φ s' s n hn c
  w263337 := w077209 φ s' s n hn c
  omitted := w627140 φ s' s n hn c

end Tail

section Lifts

theorem w361982 {Y T T' : Scheme.{u}} {π : T' ⟶ T}
    {I : T.IdealSheafData} (hB : w718279 π I) (u : Y ⟶ T) (htop : I.comap u = ⊤) :
    IsIso (pullback.snd π u) := by
  have w355375 : w700544 (I.comap u) := by
    rw [htop]
    exact w262084 Y
  obtain ⟨k, hk, -⟩ := hB.v347657 Y u w355375
  have hw : k ≫ π = 𝟙 Y ≫ u := by rw [hk, Category.id_comp]
  have w737855 : w700544 (I.comap (pullback.snd π u ≫ u)) := by
    have hc : I.comap (pullback.snd π u ≫ u) = (I.comap u).comap (pullback.snd π u) := by
      simp [Scheme.IdealSheafData.comap_comp]
    rw [hc, htop]
    exact w638898 _
  refine ⟨⟨pullback.lift k (𝟙 Y) hw, ?_, ?_⟩⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      refine hB.v849161 w737855 ?_ pullback.condition
      rw [Category.assoc, hk]
    · rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.id_comp]
  · rw [pullback.lift_snd]

theorem w790172 {Y T T' : Scheme.{u}} {π : T' ⟶ T}
    {I : T.IdealSheafData} (hB : w718279 π I) (u : Y ⟶ T) (htop : I.comap u = ⊤) :
    ∃ v : Y ⟶ T', IsPullback v (𝟙 Y) π u ∧ v ≫ π = u := by
  have hiso : IsIso (pullback.snd π u) := w361982 hB u htop
  refine ⟨inv (pullback.snd π u) ≫ pullback.fst π u, ?_, ?_⟩
  · refine IsPullback.of_iso_pullback ⟨?_⟩ (asIso (pullback.snd π u)).symm ?_ ?_
    · rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc, Category.id_comp]
    · simp
    · simp
  · rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]

theorem w007699 {X Y : Scheme.{u}} (g : Y ⟶ X)
    (t : w389887 X) (i : ℕ) (hi : i < t.length) (u : Y ⟶ t.obj i)
    (hu : IsPullback u (𝟙 Y) (t.proj i) g) (htop : (t.center i).comap u = ⊤) :
    ∃ v : Y ⟶ t.obj (i + 1), IsPullback v (𝟙 Y) (t.proj (i + 1)) g ∧ v ≫ t.map i = u := by
  obtain ⟨v, w573381, hvc⟩ := w790172 (t.w422292 i hi) u htop
  refine ⟨v, ?_, hvc⟩
  have w763935 := w573381.paste_vert hu
  simp only [Category.comp_id] at w763935
  rw [w389887.w375097]
  exact w763935

theorem w276678 {X Y : Scheme.{u}} (g : Y ⟶ X) (t : w389887 X)
    (h : ∀ i : ℕ, i < t.length → ∀ u : Y ⟶ t.obj i, IsPullback u (𝟙 Y) (t.proj i) g →
      (t.center i).comap u = ⊤) :
    ∀ i : ℕ, i ≤ t.length → ∃ u : Y ⟶ t.obj i, IsPullback u (𝟙 Y) (t.proj i) g := by
  intro i
  induction i with
  | zero =>
      intro _
      exact ⟨g ≫ t.isoZero.inv, w156417 g t⟩
  | succ i ih =>
      intro hi
      have hi' : i < t.length := by omega
      obtain ⟨u, hu⟩ := ih (le_of_lt hi')
      obtain ⟨v, w573381, -⟩ :=
        w007699 g t i hi' u hu (h i hi' u hu)
      exact ⟨v, w573381⟩

theorem w060170 {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : w389887 X)
    (w986228 : ∀ i : ℕ, i < t.length → ∀ z : ↥(t.obj i), z ∈ (t.center i).support →
      ∀ y : ↥Y, g.base y ≠ (t.proj i).base z) :
    ∀ i : ℕ, i ≤ t.length → ∃ u : Y ⟶ t.obj i, IsPullback u (𝟙 Y) (t.proj i) g := by
  intro i hi
  exact ⟨(w108846 g t w986228 i hi).1, (w108846 g t w986228 i hi).2⟩

theorem w640823 {X Y T : Scheme.{u}} (g : Y ⟶ X) (π : T ⟶ X)
    (I : T.IdealSheafData) (u : Y ⟶ T) (hu : IsPullback u (𝟙 Y) π g)
    (htop : I.comap u = ⊤) :
    ∀ z : ↥T, z ∈ I.support → ∀ y : ↥Y, g.base y ≠ π.base z := by
  intro z hz y hy
  obtain ⟨w, hw1, -⟩ := Scheme.Pullback.exists_preimage_pullback z y hy.symm
  have h5 : (hu.isoPullback.inv ≫ u).base w = (pullback.fst π g).base w :=
    congrArg (fun f : pullback π g ⟶ T => f.base w) hu.isoPullback_inv_fst
  have h4 : u.base (hu.isoPullback.inv.base w) = z :=
    ((w735613 hu.isoPullback.inv u w).symm.trans h5).trans hw1
  have hmem : hu.isoPullback.inv.base w ∈ (I.comap u).support :=
    Scheme.IdealSheafData.w987728.mpr (by rw [h4]; exact hz)
  have hsupp : (I.comap u).support = ⊥ :=
    (Scheme.IdealSheafData.support_eq_bot_iff _).mpr htop
  rw [hsupp] at hmem
  have w455385 : hu.isoPullback.inv.base w ∈ ((⊥ : TopologicalSpace.Closeds ↥Y) : Set ↥Y) := hmem
  rw [TopologicalSpace.Closeds.coe_bot] at w455385
  simp at w455385

theorem w310012 {X Y : Scheme.{u}} (g : Y ⟶ X) (t : w389887 X)
    (h : ∀ i : ℕ, i < t.length → ∃ u : Y ⟶ t.obj i, IsPullback u (𝟙 Y) (t.proj i) g ∧
      (t.center i).comap u = ⊤) :
    ∀ i : ℕ, i < t.length → ∀ z : ↥(t.obj i), z ∈ (t.center i).support →
      ∀ y : ↥Y, g.base y ≠ (t.proj i).base z := by
  intro i hi
  obtain ⟨u, hu, htop⟩ := h i hi
  exact w640823 g (t.proj i) (t.center i) u hu htop

theorem w167328 {X Y : Scheme.{u}} (g : Y ⟶ X) (t : w389887 X)
    (h : ∀ i : ℕ, i < t.length → ∀ u : Y ⟶ t.obj i, IsPullback u (𝟙 Y) (t.proj i) g →
      (t.center i).comap u = ⊤) :
    ∀ i : ℕ, i < t.length → ∀ z : ↥(t.obj i), z ∈ (t.center i).support →
      ∀ y : ↥Y, g.base y ≠ (t.proj i).base z := by
  refine w310012 g t ?_
  intro i hi
  obtain ⟨u, hu⟩ := w276678 g t h i (le_of_lt hi)
  exact ⟨u, hu, h i hi u hu⟩

end Lifts

section w413283

private theorem w535941 {X : Scheme.{u}} (s : w389887 X)
    (n : w389887 (s.obj s.length)) :
    ∀ (i : ℕ) (z : ↥(n.obj i)), z ∈ (n.center i).support →
      ∃ z' : ↥((s.v986445 n).obj (s.length + i)),
        z' ∈ ((s.v986445 n).center (s.length + i)).support ∧
          ((s.v986445 n).proj (s.length + i)).base z' =
            (s.proj s.length).base ((n.proj i).base z) := by
  intro i
  rcases Nat.eq_zero_or_pos i with rfl | w582015
  · intro z hz
    simp only [Nat.add_zero]
    have hh : (s.v986445 n).obj s.length = s.obj s.length :=
      w389887.w010241 s n (le_refl s.length)
    refine ⟨(eqToHom hh.symm).base (n.isoZero.hom.base z), ?_, ?_⟩
    · rw [w389887.w552463]
      refine Scheme.IdealSheafData.w987728.mpr ?_
      rw [w722210, w900576]
      refine Scheme.IdealSheafData.w987728.mpr ?_
      rw [w907870]
      exact hz
    · rw [w389887.w047425 s n (le_refl s.length), w735613,
        w722210, w900576, w389887.v161519]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = k + 1 := ⟨i - 1, by omega⟩
    intro z hz
    have hgt : s.length < s.length + (k + 1) := by omega
    have h1 : (s.v986445 n).obj (s.length + (k + 1)) =
        n.obj (s.length + (k + 1) - s.length) := w389887.w137267 s n hgt
    have hsub : s.length + (k + 1) - s.length = k + 1 := by omega
    have hobj : n.obj (k + 1) = (s.v986445 n).obj (s.length + (k + 1)) := by
      rw [h1, hsub]
    refine ⟨(eqToHom hobj).base z, ?_, ?_⟩
    · rw [w389887.w483132 s n hgt]
      refine Scheme.IdealSheafData.w987728.mpr ?_
      rw [w722210]
      exact w192674 n hsub.symm _ z hz
    · rw [w389887.w191700 s n hgt, w735613, w735613,
        w722210, w391914 n hsub.symm]

private theorem w472747 {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : w389887 X')
    (s : w389887 X) (n : w389887 (s.obj s.length))
    (c : w648944 φ s'.v751272 s.v751272)
    (w779270 : ∀ i : ℕ, s.length ≤ i → i < s.length + n.length →
      ∀ z : ↥((s.v986445 n).obj i), z ∈ ((s.v986445 n).center i).support →
        ∀ x' : ↥X', φ.base x' ≠ ((s.v986445 n).proj i).base z) :
    w754132 c.v387898 n := by
  intro i hi z hz y w754174
  obtain ⟨z', hz', hp⟩ := w535941 s n i z hz
  have hst : s.v751272.w011900 s.v751272.length = s.proj s.length :=
    w389887.w553969 s s.length
  have hw : c.v387898 ≫ s.v751272.w011900 s.v751272.length
      = s'.v751272.w011900 s'.v751272.length ≫ φ := c.w387715.w
  have h0 := congrArg (fun f : s'.v751272.v482225 s'.v751272.length ⟶ X => f.base y) hw
  have hA := w735613 c.v387898 (s.v751272.w011900 s.v751272.length) y
  have hB := w735613 (s'.v751272.w011900 s'.v751272.length) φ y
  have h1 : (s.v751272.w011900 s.v751272.length).base (c.v387898.base y)
      = φ.base ((s'.v751272.w011900 s'.v751272.length).base y) :=
    hA.symm.trans (h0.trans hB)
  have h3 : (s.v751272.w011900 s.v751272.length).base (c.v387898.base y)
      = (s.proj s.length).base (c.v387898.base y) :=
    congrArg (fun f : s.obj s.length ⟶ X => f.base (c.v387898.base y)) hst
  refine w779270 (s.length + i) (Nat.le_add_right _ _) (by omega) z' hz'
      ((s'.v751272.w011900 s'.v751272.length).base y) ?_
  exact (h1.symm.trans h3).trans
    ((congrArg (fun w : ↥(s.obj s.length) => (s.proj s.length).base w) w754174).trans hp.symm)

private theorem w029149 {X Y : Scheme.{u}} (g : Y ⟶ X) (t : w389887 X)
    (w986228 : w754132 g t) :
    ∃ u : Y ⟶ t.obj t.length, IsPullback u (𝟙 Y) (t.proj t.length) g :=
  w276678 g t
    (fun i hi u hu => w392383 g (t.proj i) (t.center i) (w986228 i hi) u hu)
    t.length le_rfl

private noncomputable def w703253 {X Y : Scheme.{u}} (g : Y ⟶ X) (t : w389887 X)
    (w986228 : w754132 g t) : Y ⟶ t.obj t.length :=
  (w029149 g t w986228).choose

private theorem w391604 {X Y : Scheme.{u}} (g : Y ⟶ X) (t : w389887 X)
    (w986228 : w754132 g t) :
    IsPullback (w703253 g t w986228) (𝟙 Y) (t.proj t.length) g :=
  (w029149 g t w986228).choose_spec

private noncomputable def w143635 {X Y : Scheme.{u}} (g : Y ⟶ X) (t : w389887 X)
    (w986228 : w754132 g t) (e : w389887 Y) (he : e.length = 0)
    (j : ℕ) (hj : j ≤ e.v751272.length) : e.v751272.v482225 j ⟶ t.v751272.v482225 t.length :=
  eqToHom (w321929 e he j hj) ≫ e.isoZero.hom ≫ w703253 g t w986228 ≫
    eqToHom (t.w482395 t.length).symm

private theorem w075478 {X Y : Scheme.{u}} (g : Y ⟶ X) (t : w389887 X)
    (w986228 : w754132 g t) (e : w389887 Y) (he : e.length = 0) :
    ∀ (j : ℕ) (hj : j ≤ e.v751272.length),
      IsPullback (w143635 g t w986228 e he j hj) (e.v751272.w011900 j)
        (t.v751272.w011900 t.length) g := by
  have hlen : e.v751272.length = 0 := e.w390034.trans he
  intro j hj
  have hj0 : j = 0 := by omega
  subst hj0
  have hpb : IsPullback (w703253 g t w986228) (𝟙 Y) (t.proj t.length) g :=
    w391604 g t w986228
  have hiso : IsPullback e.isoZero.hom e.isoZero.hom (𝟙 Y) (𝟙 Y) :=
    IsPullback.of_horiz_isIso ⟨rfl⟩
  have hcomp := hiso.paste_horiz hpb
  simp only [Category.id_comp] at hcomp
  have w428092 : w143635 g t w986228 e he 0 hj =
      e.isoZero.hom ≫ w703253 g t w986228 := by
    show 𝟙 (e.obj 0) ≫ e.isoZero.hom ≫ w703253 g t w986228 ≫ 𝟙 (t.obj t.length) =
      e.isoZero.hom ≫ w703253 g t w986228
    simp
  have hs : e.v751272.w011900 0 = e.isoZero.hom :=
    (e.w553969 0).trans e.v161519
  have hf : t.v751272.w011900 t.length = t.proj t.length := t.w553969 t.length
  rw [w428092, hs, hf]
  exact hcomp

private theorem w707130 {X Y : Scheme.{u}} (g : Y ⟶ X) (t : w389887 X)
    (w986228 : w754132 g t) (e : w389887 Y) (he : e.length = 0) :
    ∀ (j : ℕ) (hj : j < e.v751272.length),
      e.v751272.w058096 j ≫ w143635 g t w986228 e he j (le_of_lt hj) =
        w143635 g t w986228 e he (j + 1) hj ≫
          t.v751272.v105279 (le_of_lt (w211414 t e he j hj)) := by
  intro j hj
  have hlen : e.v751272.length = 0 := e.w390034.trans he
  exact absurd hj (by rw [hlen]; exact Nat.not_lt_zero j)

private theorem w115025 {X Y : Scheme.{u}} (g : Y ⟶ X) (t : w389887 X)
    (w986228 : w754132 g t) (e : w389887 Y) (he : e.length = 0) :
    ∀ (j : ℕ) (hj : j < e.v751272.length),
      e.v751272.center j =
        (t.v751272.center t.length).comap (w143635 g t w986228 e he j (le_of_lt hj)) := by
  have hlen : e.v751272.length = 0 := e.w390034.trans he
  intro j hj
  exact absurd hj (by omega)

private noncomputable def w711616 {X Y : Scheme.{u}} (g : Y ⟶ X) (t : w389887 X)
    (w986228 : w754132 g t) (e : w389887 Y) (he : e.length = 0) :
    w648944 g e.v751272 t.v751272 where
  idx := fun _ => t.length
  map := w143635 g t w986228 e he
  w042116 := w374505 t
  w385908 := w906886 t e he
  w521986 := w211414 t e he
  isPullback := w075478 g t w986228 e he
  step := w707130 g t w986228 e he
  w056331 := w115025 g t w986228 e he
  w263337 := w866569 e he
  omitted := w902249 g t w986228 e he

theorem w527971 {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : w389887 X')
    (s : w389887 X) (n : w389887 (s.obj s.length))
    (c : w648944 φ s'.v751272 s.v751272)
    (w779270 : ∀ i : ℕ, s.length ≤ i → i < s.length + n.length →
      ∀ z : ↥((s.v986445 n).obj i), z ∈ ((s.v986445 n).center i).support →
        ∀ x' : ↥X', φ.base x' ≠ ((s.v986445 n).proj i).base z) :
    Nonempty (w648944 φ s'.v751272 (s.v986445 n).v751272) := by
  have w986228 : w754132 c.v387898 n := w472747 φ s' s n c w779270
  have hE : (w097827 (s'.obj s'.length)).length = 0 :=
    w479147 (s'.obj s'.length)
  have e₀ : w648944 c.v387898 (w097827 (s'.obj s'.length)).v751272 n.v751272 :=
    w711616 c.v387898 n w986228 (w097827 (s'.obj s'.length)) hE
  exact ⟨w910629 φ s' (s.v986445 n).v751272 (w097827 (s'.obj s'.length)) hE
    (w648944.v986445 s n s' (w097827 (s'.obj s'.length)) c e₀)⟩

noncomputable def w251912 {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : w389887 X')
    (s : w389887 X) (n : w389887 (s.obj s.length))
    (c : w648944 φ s'.v751272 s.v751272)
    (w779270 : ∀ i : ℕ, s.length ≤ i → i < s.length + n.length →
      ∀ z : ↥((s.v986445 n).obj i), z ∈ ((s.v986445 n).center i).support →
        ∀ x' : ↥X', φ.base x' ≠ ((s.v986445 n).proj i).base z) :
    w648944 φ s'.v751272 (s.v986445 n).v751272 :=
  (w527971 φ s' s n c w779270).some

end w413283

end w648944

end w947660

end
