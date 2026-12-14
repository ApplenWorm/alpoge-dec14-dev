import Mathlib
import R.M61719
import R.M66304
import R.M97060
import R.M29553
import R.M80962
import R.M09352
import R.M44920
import R.M01475
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace w947660

def w270152 {X Y : Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.IsClosedImmersion f] : (Scheme.Hom.ker f).subscheme ≅ X :=
  (asIso (Scheme.Hom.toImage f)).symm

theorem w889211 {X Y : Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.IsClosedImmersion f] :
    (w270152 f).hom ≫ f = (Scheme.Hom.ker f).subschemeι := by
  have key := IsIso.inv_hom_id_assoc (Scheme.Hom.toImage f) (Scheme.Hom.imageι f)
  rw [Scheme.Hom.toImage_imageι] at key
  exact key

theorem w572132 {X Y : Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.IsClosedImmersion f] :
    (w270152 f).inv ≫ (Scheme.Hom.ker f).subschemeι = f := by
  rw [← w889211 f, Iso.inv_hom_id_assoc]

namespace w933046

def w140027 (T : w933046.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) : w933046.{u} where
  base := T.base
  instField := T.instField
  scheme := Y
  w011900 := q
  ideal := T.ideal.comap h
  mult := T.mult
  boundary := T.boundary.map (fun D => D.comap h)

@[simp] theorem w212440 (T : w933046.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) :
    (T.w140027 Y q h).base = T.base := rfl

@[simp] theorem w335749 (T : w933046.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) :
    (T.w140027 Y q h).scheme = Y := rfl

@[simp] theorem w805875 (T : w933046.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) :
    (T.w140027 Y q h).mult = T.mult := rfl

theorem w757224 (T : w933046.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) :
    (T.w140027 Y q h).w011900 = q := rfl

theorem w798212 (T : w933046.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) :
    (T.w140027 Y q h).ideal = T.ideal.comap h := rfl

theorem w970315 (T : w933046.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) :
    (T.w140027 Y q h).boundary = T.boundary.map (fun D => D.comap h) := rfl

def v288993 (T : w933046.{u}) (L : Type u) [Field L] (f : T.base →+* L) :
    w933046.{u} where
  base := L
  scheme := pullback T.w011900 (w719513 T.base L f)
  w011900 := pullback.snd T.w011900 (w719513 T.base L f)
  ideal := T.ideal.comap (pullback.fst T.w011900 (w719513 T.base L f))
  mult := T.mult
  boundary :=
    T.boundary.map (fun D => D.comap (pullback.fst T.w011900 (w719513 T.base L f)))

@[simp] theorem w779702 (T : w933046.{u}) (L : Type u) [Field L]
    (f : T.base →+* L) : (T.v288993 L f).base = L := rfl

@[simp] theorem w445371 (T : w933046.{u}) (L : Type u) [Field L]
    (f : T.base →+* L) : (T.v288993 L f).mult = T.mult := rfl

theorem w406625 (T : w933046.{u}) (L : Type u) [Field L] (f : T.base →+* L) :
    (T.v288993 L f).scheme = pullback T.w011900 (w719513 T.base L f) := rfl

theorem w697028 (T : w933046.{u}) (L : Type u) [Field L] (f : T.base →+* L) :
    (T.v288993 L f).w011900 = pullback.snd T.w011900 (w719513 T.base L f) := rfl

theorem w013492 (T : w933046.{u}) (L : Type u) [Field L] (f : T.base →+* L) :
    (T.v288993 L f).ideal =
      T.ideal.comap (pullback.fst T.w011900 (w719513 T.base L f)) := rfl

theorem w255844 (T : w933046.{u}) (L : Type u) [Field L] (f : T.base →+* L) :
    (T.v288993 L f).boundary =
      T.boundary.map
        (fun D => D.comap (pullback.fst T.w011900 (w719513 T.base L f))) := rfl

def subst (T : w933046.{u}) (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base))
    (J : Y.IdealSheafData) (E : List Y.IdealSheafData) : w933046.{u} where
  base := T.base
  instField := T.instField
  scheme := Y
  w011900 := q
  ideal := J
  mult := T.mult
  boundary := E

@[simp] theorem w308861 (T : w933046.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (J : Y.IdealSheafData)
    (E : List Y.IdealSheafData) : (T.subst Y q J E).base = T.base := rfl

@[simp] theorem w845664 (T : w933046.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (J : Y.IdealSheafData)
    (E : List Y.IdealSheafData) : (T.subst Y q J E).scheme = Y := rfl

@[simp] theorem w767969 (T : w933046.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (J : Y.IdealSheafData)
    (E : List Y.IdealSheafData) : (T.subst Y q J E).mult = T.mult := rfl

theorem w675270 (T : w933046.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (J : Y.IdealSheafData)
    (E : List Y.IdealSheafData) : (T.subst Y q J E).w011900 = q := rfl

theorem w024339 (T : w933046.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (J : Y.IdealSheafData)
    (E : List Y.IdealSheafData) : (T.subst Y q J E).ideal = J := rfl

theorem w506908 (T : w933046.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (J : Y.IdealSheafData)
    (E : List Y.IdealSheafData) : (T.subst Y q J E).boundary = E := rfl

def w430183 (T : w933046.{u}) (E : List T.scheme.IdealSheafData) :
    w933046.{u} where
  base := T.base
  instField := T.instField
  scheme := T.scheme
  w011900 := T.w011900
  ideal := T.ideal
  mult := T.mult
  boundary := E

@[simp] theorem w803143 (T : w933046.{u}) (E : List T.scheme.IdealSheafData) :
    (T.w430183 E).base = T.base := rfl

@[simp] theorem w978732 (T : w933046.{u}) (E : List T.scheme.IdealSheafData) :
    (T.w430183 E).scheme = T.scheme := rfl

@[simp] theorem w815977 (T : w933046.{u})
    (E : List T.scheme.IdealSheafData) : (T.w430183 E).w011900 = T.w011900 := rfl

@[simp] theorem w312385 (T : w933046.{u}) (E : List T.scheme.IdealSheafData) :
    (T.w430183 E).ideal = T.ideal := rfl

@[simp] theorem w754767 (T : w933046.{u}) (E : List T.scheme.IdealSheafData) :
    (T.w430183 E).mult = T.mult := rfl

@[simp] theorem w893200 (T : w933046.{u})
    (E : List T.scheme.IdealSheafData) : (T.w430183 E).boundary = E := rfl

@[simp] theorem w137929 (T : w933046.{u}) (E : List T.scheme.IdealSheafData) :
    (T.w430183 E).dim = T.dim := rfl

@[simp] theorem w964544 (T : w933046.{u}) :
    T.w430183 T.boundary = T := rfl

def w063304 {X : Scheme.{u}} (E : List X.IdealSheafData) : List X.IdealSheafData :=
  E.filter (fun D => !(@decide (D = ⊤) (Classical.propDecidable _)))

def w189128 {X : Scheme.{u}} (E E' : List X.IdealSheafData) : Prop :=
  w063304 E = w063304 E'

theorem w384787 {X : Scheme.{u}} (E E' : List X.IdealSheafData) :
    w189128 E E' ↔ w063304 E = w063304 E' := Iff.rfl

theorem w189128.v419109 {X : Scheme.{u}} (E : List X.IdealSheafData) :
    w189128 E E := rfl

theorem w189128.symm {X : Scheme.{u}} {E E' : List X.IdealSheafData}
    (h : w189128 E E') : w189128 E' E := Eq.symm h

theorem w189128.trans {X : Scheme.{u}} {E E' E'' : List X.IdealSheafData}
    (h : w189128 E E') (h' : w189128 E' E'') : w189128 E E'' := Eq.trans h h'

theorem w790297 {X : Scheme.{u}} (A B : List X.IdealSheafData) :
    w063304 (A ++ B) = w063304 A ++ w063304 B := by
  simp [w063304, List.filter_append]

theorem w189128.v508423 {X : Scheme.{u}} {L₁ L₁' L₂ L₂' : List X.IdealSheafData}
    (h₁ : w189128 L₁ L₁') (h₂ : w189128 L₂ L₂') :
    w189128 (L₁ ++ L₂) (L₁' ++ L₂') := by
  have e₁ : w063304 L₁ = w063304 L₁' := h₁
  have e₂ : w063304 L₂ = w063304 L₂' := h₂
  show w063304 (L₁ ++ L₂) = w063304 (L₁' ++ L₂')
  rw [w790297, w790297, e₁, e₂]

private theorem w845248 {X Y : Scheme.{u}}
    (f : X.IdealSheafData → Y.IdealSheafData) (hf : f ⊤ = ⊤) (L : List X.IdealSheafData) :
    w063304 ((w063304 L).map f) = w063304 (L.map f) := by
  have w929550 : ∀ {Z : Scheme.{u}} {a : Z.IdealSheafData}, a = ⊤ →
      ∀ M : List Z.IdealSheafData, w063304 (a :: M) = w063304 M := by
    intro Z a ha M
    have hb : (@decide (a = ⊤) (Classical.propDecidable (a = ⊤))) = true := by simp [ha]
    simp [w063304, hb]
  have w755405 : ∀ {Z : Scheme.{u}} {a : Z.IdealSheafData}, ¬ a = ⊤ →
      ∀ M : List Z.IdealSheafData, w063304 (a :: M) = a :: w063304 M := by
    intro Z a ha M
    have hb : (@decide (a = ⊤) (Classical.propDecidable (a = ⊤))) = false := by simp [ha]
    simp [w063304, hb]
  induction L with
  | nil => simp [w063304]
  | cons a L ih =>
    by_cases ha : a = ⊤
    · have w741467 : f a = ⊤ := by rw [ha]; exact hf
      rw [w929550 ha L, List.map_cons, w929550 w741467 (L.map f), ih]
    · by_cases w741467 : f a = ⊤
      · rw [w755405 ha L, List.map_cons, List.map_cons,
          w929550 w741467 ((w063304 L).map f), w929550 w741467 (L.map f), ih]
      · rw [w755405 ha L, List.map_cons, List.map_cons,
          w755405 w741467 ((w063304 L).map f), w755405 w741467 (L.map f), ih]

theorem w189128.map {X Y : Scheme.{u}} (f : X.IdealSheafData → Y.IdealSheafData)
    (hf : f ⊤ = ⊤) {L L' : List X.IdealSheafData} (h : w189128 L L') :
    w189128 (L.map f) (L'.map f) := by
  have e : w063304 L = w063304 L' := h
  show w063304 (L.map f) = w063304 (L'.map f)
  rw [← w845248 f hf L, ← w845248 f hf L', e]

def w488972 : Prop :=
  ∀ (T : w933046.{u}) (E' : List T.scheme.IdealSheafData), T.v225906 →
    w189128 T.boundary E' → (T.w430183 E').v225906

def w498137 (T : w933046.{u}) : Prop :=
  ∀ x : ↥T.scheme, w900427 T.ideal x ≤ (T.mult : ℕ∞)

theorem w078772 (T : w933046.{u}) :
    T.w498137 ↔ ∀ x : ↥T.scheme, w900427 T.ideal x ≤ (T.mult : ℕ∞) := Iff.rfl

def w634298 (T : w933046.{u})
    (hft : AlgebraicGeometry.LocallyOfFiniteType T.w011900) : Prop :=
  haveI : AlgebraicGeometry.LocallyOfFiniteType T.w011900 := hft
  haveI : IsNoetherianRing T.base := inferInstance
  w308203 T.base T.w011900 T.ideal T.mult

end w933046

namespace w570236

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

def w157866 (s : w570236 p I m E) (t : ℕ) : Set ↥(s.tow129261.v482225 t) :=
  ⋃ D ∈ s.boundary t, ((D.support : Set ↥(s.tow129261.v482225 t)))

theorem w776708 (s : w570236 p I m E) (t : ℕ)
    (x : ↥(s.tow129261.v482225 t)) :
    x ∈ s.w157866 t ↔
      ∃ D ∈ s.boundary t, x ∈ ((D.support : Set ↥(s.tow129261.v482225 t))) := by
  constructor
  · intro hx
    have hx' : x ∈ ⋃ D ∈ s.boundary t, ((D.support : Set ↥(s.tow129261.v482225 t))) := hx
    obtain ⟨D, hD, hxD⟩ := Set.mem_iUnion₂.mp hx'
    exact ⟨D, hD, hxD⟩
  · rintro ⟨D, hD, hxD⟩
    have hx' : x ∈ ⋃ D ∈ s.boundary t, ((D.support : Set ↥(s.tow129261.v482225 t))) :=
      Set.mem_iUnion₂.mpr ⟨D, hD, hxD⟩
    exact hx'

theorem w402090 (s : w570236 p I m E) (t : ℕ)
    (x : ↥(s.tow129261.v482225 t)) :
    x ∈ s.w157866 t ↔
      ∃ i : Fin (s.boundary t).length,
        x ∈ (((s.boundary t).get i).support : Set ↥(s.tow129261.v482225 t)) := by
  rw [w776708]
  constructor
  · rintro ⟨D, hD, hx⟩
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hD
    refine ⟨i, ?_⟩
    rw [hi]
    exact hx
  · rintro ⟨i, hx⟩
    refine ⟨(s.boundary t).get i, ?_, hx⟩
    rw [List.get_eq_getElem]
    exact List.getElem_mem i.2

def w354560 (s : w570236 p I m E) (j t : ℕ) :
    Set ↥(s.tow129261.v482225 t) :=
  ⋃ (i : Fin (s.boundary t).length) (_ : (i : ℕ) ≠ j),
    (((s.boundary t).get i).support : Set ↥(s.tow129261.v482225 t))

theorem w808853 (s : w570236 p I m E) (j t : ℕ)
    (x : ↥(s.tow129261.v482225 t)) :
    x ∈ s.w354560 j t ↔
      ∃ i : Fin (s.boundary t).length, (i : ℕ) ≠ j ∧
        x ∈ (((s.boundary t).get i).support : Set ↥(s.tow129261.v482225 t)) := by
  constructor
  · intro hx
    have hx' : x ∈ ⋃ (i : Fin (s.boundary t).length) (_ : (i : ℕ) ≠ j),
        (((s.boundary t).get i).support : Set ↥(s.tow129261.v482225 t)) := hx
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hx'
    exact ⟨i, hi, hxi⟩
  · rintro ⟨i, hi, hxi⟩
    have hx' : x ∈ ⋃ (i : Fin (s.boundary t).length) (_ : (i : ℕ) ≠ j),
        (((s.boundary t).get i).support : Set ↥(s.tow129261.v482225 t)) :=
      Set.mem_iUnion₂.mpr ⟨i, hi, hxi⟩
    exact hx'

theorem w217701 (s : w570236 p I m E) (j t : ℕ) :
    s.w354560 j t ⊆ s.w157866 t := by
  intro x hx
  obtain ⟨i, _, hxi⟩ := (w808853 s j t x).mp hx
  exact (w402090 s t x).mpr ⟨i, hxi⟩

end w570236

structure w715467 (P : ℕ → Prop) (A B : w015599.{u}) : Prop where
  cert : ∀ T : w933046.{u}, T.v225906 → P T.dim →
    ∀ i, i < (A T).tow129261.length →
      w515323 ((A T).tow129261.v482225 i) ((A T).w468724 i) ((A T).ideal i) T.mult
        ((A T).w157866 i) ((A T).tow129261.center i)
  w013738 : ∀ T : w933046.{u}, T.v225906 → P T.dim →
    T.boundary = [] → T.w498137 →
    (A T).tow129261.v472058 (B T).tow129261
  base_change : ∀ T : w933046.{u}, T.v225906 → P T.dim →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (E' : List (T.v288993 L f).scheme.IdealSheafData),
      w933046.w189128 (T.v288993 L f).boundary E' →
      ((T.v288993 L f).w430183 E').v225906 →
      P ((T.v288993 L f).w430183 E').dim →
      w543961 (pullback.fst T.w011900 (w719513 T.base L f))
        (A ((T.v288993 L f).w430183 E')).tow129261 (A T).tow129261
  w921036 : ∀ T : w933046.{u}, T.v225906 → P T.dim →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (E' : List (T.v288993 L f).scheme.IdealSheafData),
      w933046.w189128 (T.v288993 L f).boundary E' →
      ((T.v288993 L f).w430183 E').v225906 →
      P ((T.v288993 L f).w430183 E').dim →
      w095652 (pullback.fst T.w011900 (w719513 T.base L f))
        (A ((T.v288993 L f).w430183 E')).tow129261 (A T).tow129261
  center_nonempty : ∀ T : w933046.{u}, T.v225906 → P T.dim →
    ∀ i, i < (A T).tow129261.length →
      (((A T).tow129261.center i).support : Set ↥((A T).tow129261.v482225 i)).Nonempty
  w127779 : ∀ T : w933046.{u}, T.v225906 → P T.dim → (A T).w814892
  w903435 : ∀ T : w933046.{u}, T.v225906 → P T.dim →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.w011900 = q →
    ∀ E' : List Y.IdealSheafData,
      w933046.w189128 (T.w140027 Y q h).boundary E' →
      ((T.w140027 Y q h).w430183 E').v225906 →
      P ((T.w140027 Y q h).w430183 E').dim →
      w543961 h (A ((T.w140027 Y q h).w430183 E')).tow129261
        (A T).tow129261
  w534293 : ∀ T : w933046.{u}, T.v225906 → P T.dim →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h], h ≫ T.w011900 = q →
    ∀ E' : List Y.IdealSheafData,
      w933046.w189128 (T.w140027 Y q h).boundary E' →
      ((T.w140027 Y q h).w430183 E').v225906 →
      P ((T.w140027 Y q h).w430183 E').dim →
      w095652 h (A ((T.w140027 Y q h).w430183 E')).tow129261
        (A T).tow129261
  w695761 : ∀ T : w933046.{u}, T.v225906 → P T.dim →
    w185976 T.ideal T.mult = ∅ → (A T).tow129261.length = 0

theorem w237361 (P : ℕ → Prop) (hP : ∀ n, ¬ P n)
    (A B : w015599.{u}) : w715467 P A B := by
  constructor <;> exact fun T _ hd => absurd hd (hP T.dim)

theorem w715467.mono {P : ℕ → Prop} {A B : w015599.{u}}
    (hs : w715467 P A B) (Q : ℕ → Prop) (hQP : ∀ n, Q n → P n) :
    w715467 Q A B := by
  constructor
  · intro T hV hQ
    exact hs.cert T hV (hQP _ hQ)
  · intro T hV hQ
    exact hs.w013738 T hV (hQP _ hQ)
  · intro T hV hQ L _ _ f E' w550553 hV' hQ'
    exact hs.base_change T hV (hQP _ hQ) L f E' w550553 hV' (hQP _ hQ')
  · intro T hV hQ L _ _ f E' w550553 hV' hQ'
    exact hs.w921036 T hV (hQP _ hQ) L f E' w550553 hV' (hQP _ hQ')
  · intro T hV hQ
    exact hs.center_nonempty T hV (hQP _ hQ)
  · intro T hV hQ
    exact hs.w127779 T hV (hQP _ hQ)
  · intro T hV hQ Y q h _ hq E' w550553 hV' hQ'
    exact hs.w903435 T hV (hQP _ hQ) Y q h hq E' w550553 hV' (hQP _ hQ')
  · intro T hV hQ Y q h _ _ hq E' w550553 hV' hQ'
    exact hs.w534293 T hV (hQP _ hQ) Y q h hq E' w550553 hV' (hQP _ hQ')
  · intro T hV hQ
    exact hs.w695761 T hV (hQP _ hQ)

theorem w715467.w377132 {P : ℕ → Prop} {A B : w015599.{u}}
    (hs : w715467 P A B) (T : w933046.{u}) (hV : T.v225906) (hP : P T.dim)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] (hq : h ≫ T.w011900 = q)
    (hV' : (T.w140027 Y q h).v225906) (hP' : P (T.w140027 Y q h).dim) :
    w543961 h (A (T.w140027 Y q h)).tow129261 (A T).tow129261 :=
  hs.w903435 T hV hP Y q h hq (T.w140027 Y q h).boundary
    (w933046.w189128.v419109 _) hV' hP'

theorem w715467.w025229 {P : ℕ → Prop} {A B : w015599.{u}}
    (hs : w715467 P A B) (T : w933046.{u}) (hV : T.v225906) (hP : P T.dim)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h] (hq : h ≫ T.w011900 = q)
    (hV' : (T.w140027 Y q h).v225906) (hP' : P (T.w140027 Y q h).dim) :
    w095652 h (A (T.w140027 Y q h)).tow129261 (A T).tow129261 := by
  exact hs.w534293 T hV hP Y q h hq (T.w140027 Y q h).boundary
    (w933046.w189128.v419109 _) hV' hP'

theorem w715467.w215749 {P : ℕ → Prop} {A B : w015599.{u}}
    (hs : w715467 P A B) (T : w933046.{u}) (hV : T.v225906) (hP : P T.dim)
    (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    (hV' : (T.v288993 L f).v225906) (hP' : P (T.v288993 L f).dim) :
    w543961 (pullback.fst T.w011900 (w719513 T.base L f))
      (A (T.v288993 L f)).tow129261 (A T).tow129261 := by
  exact hs.base_change T hV hP L f (T.v288993 L f).boundary
    (w933046.w189128.v419109 _) hV' hP'

theorem w715467.w503202 {P : ℕ → Prop}
    {A B : w015599.{u}} (hs : w715467 P A B) (T : w933046.{u})
    (hV : T.v225906) (hP : P T.dim) (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    (hV' : (T.v288993 L f).v225906) (hP' : P (T.v288993 L f).dim) :
    w095652 (pullback.fst T.w011900 (w719513 T.base L f))
      (A (T.v288993 L f)).tow129261 (A T).tow129261 := by
  exact hs.w921036 T hV hP L f (T.v288993 L f).boundary
    (w933046.w189128.v419109 _) hV' hP'

structure w701498 (P : ℕ → Prop) (A B : w015599.{u}) : Prop
    extends w715467 P A B where
  w919631 : ∀ T : w933046.{u}, T.v225906 → P T.dim →
    w185976 ((A T).ideal (A T).tow129261.length) T.mult = ∅
  w830878 : ∀ T : w933046.{u}, T.v225906 → P T.dim →
    ∀ t, t < (A T).tow129261.length →
      ∃ J : ((A T).tow129261.v482225 t).IdealSheafData,
        w378854 J ∧
        (∀ x : ↥((A T).tow129261.v482225 t), x ∉ (A T).w157866 t →
          ∃ V : ((A T).tow129261.v482225 t).Opens, x ∈ V ∧
            J.comap V.ι = ((A T).ideal t).comap V.ι) ∧
        w515323 ((A T).tow129261.v482225 t) ((A T).w468724 t) J T.mult
          ((A T).w157866 t) ((A T).tow129261.center t)

theorem w712725 (P : ℕ → Prop) (hP : ∀ n, ¬ P n)
    (A B : w015599.{u}) : w701498 P A B :=
  ⟨w237361 P hP A B,
    fun T _ hd => absurd hd (hP T.dim),
    fun T _ hd => absurd hd (hP T.dim)⟩

theorem w701498.mono {P : ℕ → Prop} {A B : w015599.{u}}
    (hs : w701498 P A B) (Q : ℕ → Prop) (hQP : ∀ n, Q n → P n) :
    w701498 Q A B :=
  ⟨hs.tow715467.mono Q hQP,
    fun T hV hQ => hs.w919631 T hV (hQP _ hQ),
    fun T hV hQ => hs.w830878 T hV (hQP _ hQ)⟩

structure w398405 (P : ℕ → Prop) (A B : w015599.{u}) : Prop where
  cert : ∀ T : w933046.{u}, T.v225906 → P T.dim → T.w498137 →
    ∀ i, i < (A T).tow129261.length →
      w082766 ((A T).tow129261.v482225 i) ((A T).w468724 i) ((A T).ideal i) T.mult
        ((A T).w157866 i) ((A T).tow129261.center i)
  base_change : ∀ T : w933046.{u}, T.v225906 → P T.dim → T.w498137 →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (E' : List (T.v288993 L f).scheme.IdealSheafData),
      w933046.w189128 (T.v288993 L f).boundary E' →
      ((T.v288993 L f).w430183 E').v225906 →
      P ((T.v288993 L f).w430183 E').dim →
      ((T.v288993 L f).w430183 E').w498137 →
      w543961 (pullback.fst T.w011900 (w719513 T.base L f))
        (A ((T.v288993 L f).w430183 E')).tow129261 (A T).tow129261
  w921036 : ∀ T : w933046.{u}, T.v225906 → P T.dim → T.w498137 →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (E' : List (T.v288993 L f).scheme.IdealSheafData),
      w933046.w189128 (T.v288993 L f).boundary E' →
      ((T.v288993 L f).w430183 E').v225906 →
      P ((T.v288993 L f).w430183 E').dim →
      ((T.v288993 L f).w430183 E').w498137 →
      w095652 (pullback.fst T.w011900 (w719513 T.base L f))
        (A ((T.v288993 L f).w430183 E')).tow129261 (A T).tow129261
  pushforward : ∀ T : w933046.{u}, T.v225906 → P T.dim → T.w498137 →
    T.boundary = [] → T.mult = 1 →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (e : Y ⟶ T.scheme)
      [AlgebraicGeometry.IsClosedImmersion e], e ≫ T.w011900 = q →
      w208929 T.w011900 (Scheme.Hom.ker e) →
    ∀ J : Y.IdealSheafData,
      (T.subst Y q J ([] : List Y.IdealSheafData)).v225906 →
      (T.subst Y q J ([] : List Y.IdealSheafData)).dim < T.dim →
      T.ideal = w896909 e J →
      w974216 e (B (T.subst Y q J ([] : List Y.IdealSheafData))).tow129261
        (A T).tow129261
  order_le : ∀ T : w933046.{u}, T.v225906 → P T.dim → T.w498137 →
    ∀ i, i ≤ (A T).tow129261.length →
      ∀ x : ↥((A T).tow129261.v482225 i), w900427 ((A T).ideal i) x ≤ (T.mult : ℕ∞)
  center_nonempty : ∀ T : w933046.{u}, T.v225906 → P T.dim → T.w498137 →
    ∀ i, i < (A T).tow129261.length →
      (((A T).tow129261.center i).support : Set ↥((A T).tow129261.v482225 i)).Nonempty
  w127779 : ∀ T : w933046.{u}, T.v225906 → P T.dim → T.w498137 → (A T).w814892
  w903435 : ∀ T : w933046.{u}, T.v225906 → P T.dim → T.w498137 →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.w011900 = q →
    ∀ E' : List Y.IdealSheafData,
      w933046.w189128 (T.w140027 Y q h).boundary E' →
      ((T.w140027 Y q h).w430183 E').v225906 →
      P ((T.w140027 Y q h).w430183 E').dim →
      ((T.w140027 Y q h).w430183 E').w498137 →
      w543961 h (A ((T.w140027 Y q h).w430183 E')).tow129261
        (A T).tow129261
  w534293 : ∀ T : w933046.{u}, T.v225906 → P T.dim → T.w498137 →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h], h ≫ T.w011900 = q →
    ∀ E' : List Y.IdealSheafData,
      w933046.w189128 (T.w140027 Y q h).boundary E' →
      ((T.w140027 Y q h).w430183 E').v225906 →
      P ((T.w140027 Y q h).w430183 E').dim →
      ((T.w140027 Y q h).w430183 E').w498137 →
      w095652 h (A ((T.w140027 Y q h).w430183 E')).tow129261
        (A T).tow129261
  w695761 : ∀ T : w933046.{u}, T.v225906 → P T.dim → T.w498137 →
    w185976 T.ideal T.mult = ∅ → (A T).tow129261.length = 0

theorem w272096 (P : ℕ → Prop) (hP : ∀ n, ¬ P n)
    (A B : w015599.{u}) : w398405 P A B := by
  constructor <;> exact fun T _ hd => absurd hd (hP T.dim)

theorem w398405.mono {P : ℕ → Prop} {A B : w015599.{u}}
    (hs : w398405 P A B) (Q : ℕ → Prop) (hQP : ∀ n, Q n → P n) :
    w398405 Q A B := by
  constructor
  · intro T hV hQ hO
    exact hs.cert T hV (hQP _ hQ) hO
  · intro T hV hQ hO L _ _ f E' w550553 hV' hQ' w494166
    exact hs.base_change T hV (hQP _ hQ) hO L f E' w550553 hV' (hQP _ hQ') w494166
  · intro T hV hQ hO L _ _ f E' w550553 hV' hQ' w494166
    exact hs.w921036 T hV (hQP _ hQ) hO L f E' w550553 hV' (hQP _ hQ') w494166
  · intro T hV hQ hO hb hm Y q e _ hq w361782 J hV' hdim w759487
    exact hs.pushforward T hV (hQP _ hQ) hO hb hm Y q e hq w361782 J hV' hdim w759487
  · intro T hV hQ hO
    exact hs.order_le T hV (hQP _ hQ) hO
  · intro T hV hQ hO
    exact hs.center_nonempty T hV (hQP _ hQ) hO
  · intro T hV hQ hO
    exact hs.w127779 T hV (hQP _ hQ) hO
  · intro T hV hQ hO Y q h _ hq E' w550553 hV' hQ' w494166
    exact hs.w903435 T hV (hQP _ hQ) hO Y q h hq E' w550553 hV' (hQP _ hQ') w494166
  · intro T hV hQ hO Y q h _ _ hq E' w550553 hV' hQ' w494166
    exact hs.w534293 T hV (hQP _ hQ) hO Y q h hq E' w550553 hV' (hQP _ hQ') w494166
  · intro T hV hQ hO
    exact hs.w695761 T hV (hQP _ hQ) hO

theorem w398405.w377132 {P : ℕ → Prop} {A B : w015599.{u}}
    (hs : w398405 P A B) (T : w933046.{u}) (hV : T.v225906) (hP : P T.dim)
    (hO : T.w498137) (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base))
    (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h] (hq : h ≫ T.w011900 = q)
    (hV' : (T.w140027 Y q h).v225906) (hP' : P (T.w140027 Y q h).dim)
    (w494166 : (T.w140027 Y q h).w498137) :
    w543961 h (A (T.w140027 Y q h)).tow129261 (A T).tow129261 := by
  exact hs.w903435 T hV hP hO Y q h hq (T.w140027 Y q h).boundary
    (w933046.w189128.v419109 _) hV' hP' w494166

theorem w398405.w025229 {P : ℕ → Prop} {A B : w015599.{u}}
    (hs : w398405 P A B) (T : w933046.{u}) (hV : T.v225906) (hP : P T.dim)
    (hO : T.w498137) (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base))
    (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h]
    (hq : h ≫ T.w011900 = q)
    (hV' : (T.w140027 Y q h).v225906) (hP' : P (T.w140027 Y q h).dim)
    (w494166 : (T.w140027 Y q h).w498137) :
    w095652 h (A (T.w140027 Y q h)).tow129261 (A T).tow129261 := by
  exact hs.w534293 T hV hP hO Y q h hq (T.w140027 Y q h).boundary
    (w933046.w189128.v419109 _) hV' hP' w494166

theorem w398405.w215749 {P : ℕ → Prop} {A B : w015599.{u}}
    (hs : w398405 P A B) (T : w933046.{u}) (hV : T.v225906) (hP : P T.dim)
    (hO : T.w498137) (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    (hV' : (T.v288993 L f).v225906) (hP' : P (T.v288993 L f).dim)
    (w494166 : (T.v288993 L f).w498137) :
    w543961 (pullback.fst T.w011900 (w719513 T.base L f))
      (A (T.v288993 L f)).tow129261 (A T).tow129261 := by
  exact hs.base_change T hV hP hO L f (T.v288993 L f).boundary
    (w933046.w189128.v419109 _) hV' hP' w494166

theorem w398405.w503202 {P : ℕ → Prop} {A B : w015599.{u}}
    (hs : w398405 P A B) (T : w933046.{u}) (hV : T.v225906) (hP : P T.dim)
    (hO : T.w498137) (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    (hV' : (T.v288993 L f).v225906) (hP' : P (T.v288993 L f).dim)
    (w494166 : (T.v288993 L f).w498137) :
    w095652 (pullback.fst T.w011900 (w719513 T.base L f))
      (A (T.v288993 L f)).tow129261 (A T).tow129261 := by
  exact hs.w921036 T hV hP hO L f (T.v288993 L f).boundary
    (w933046.w189128.v419109 _) hV' hP' w494166

structure w883508 (P : ℕ → Prop) (j : ℕ) (A B : w015599.{u}) : Prop where
  base_change : ∀ (T : w933046.{u}) (hV : T.v225906), P T.dim → T.w498137 →
    T.w634298 hV.w921582 → j < T.boundary.length →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (E' : List (T.v288993 L f).scheme.IdealSheafData),
      w933046.w189128 (T.v288993 L f).boundary E' →
      E'.take (j + 1) = (T.v288993 L f).boundary.take (j + 1) →
    ∀ hV' : ((T.v288993 L f).w430183 E').v225906,
      P ((T.v288993 L f).w430183 E').dim →
      ((T.v288993 L f).w430183 E').w498137 →
      ((T.v288993 L f).w430183 E').w634298 hV'.w921582 →
      j < ((T.v288993 L f).w430183 E').boundary.length →
      w543961 (pullback.fst T.w011900 (w719513 T.base L f))
        (A ((T.v288993 L f).w430183 E')).tow129261 (A T).tow129261
  w921036 : ∀ (T : w933046.{u}) (hV : T.v225906), P T.dim → T.w498137 →
    T.w634298 hV.w921582 → j < T.boundary.length →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (E' : List (T.v288993 L f).scheme.IdealSheafData),
      w933046.w189128 (T.v288993 L f).boundary E' →
      E'.take (j + 1) = (T.v288993 L f).boundary.take (j + 1) →
    ∀ hV' : ((T.v288993 L f).w430183 E').v225906,
      P ((T.v288993 L f).w430183 E').dim →
      ((T.v288993 L f).w430183 E').w498137 →
      ((T.v288993 L f).w430183 E').w634298 hV'.w921582 →
      j < ((T.v288993 L f).w430183 E').boundary.length →
      w095652 (pullback.fst T.w011900 (w719513 T.base L f))
        (A ((T.v288993 L f).w430183 E')).tow129261 (A T).tow129261
  order_le : ∀ (T : w933046.{u}) (hV : T.v225906), P T.dim → T.w498137 →
    T.w634298 hV.w921582 → j < T.boundary.length →
    ∀ i, i ≤ (A T).tow129261.length →
      ∀ x : ↥((A T).tow129261.v482225 i), w900427 ((A T).ideal i) x ≤ (T.mult : ℕ∞)
  center_nonempty : ∀ (T : w933046.{u}) (hV : T.v225906), P T.dim → T.w498137 →
    T.w634298 hV.w921582 → j < T.boundary.length →
    ∀ i, i < (A T).tow129261.length →
      (((A T).tow129261.center i).support : Set ↥((A T).tow129261.v482225 i)).Nonempty
  pushforward : ∀ (T : w933046.{u}) (hV : T.v225906), P T.dim → T.w498137 →
    T.w634298 hV.w921582 → ∀ hj : j < T.boundary.length, T.mult = 1 →
    ∀ J : (T.boundary.get ⟨j, hj⟩).subscheme.IdealSheafData,
      (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
          ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.w011900) J
          ((T.boundary.eraseIdx j).map
            (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι))).v225906 →
      (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
          ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.w011900) J
          ((T.boundary.eraseIdx j).map
            (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι))).dim < T.dim →
      T.ideal = w896909 (T.boundary.get ⟨j, hj⟩).subschemeι J →
      w974216 (T.boundary.get ⟨j, hj⟩).subschemeι
        (B (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
            ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.w011900) J
            ((T.boundary.eraseIdx j).map
              (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)))).tow129261
        (A T).tow129261
  shape : ∀ (T : w933046.{u}) (hV : T.v225906), P T.dim → T.w498137 →
    T.w634298 hV.w921582 → ∀ hj : j < T.boundary.length,
    ∃ (D : ∀ t : ℕ, ((A T).tow129261.v482225 t).IdealSheafData) (b : Bool),
      (∀ t ≤ (A T).tow129261.length, w208929 ((A T).w468724 t) (D t)) ∧
      D 0 = (T.boundary.get ⟨j, hj⟩).comap (A T).tow129261.isoZero.hom ∧
      (∀ t < (A T).tow129261.length,
        (((A T).tow129261.center t).support : Set ↥((A T).tow129261.v482225 t)) ⊆
          (((D t).support : Set ↥((A T).tow129261.v482225 t)))) ∧
      (b = true →
        0 < (A T).tow129261.length ∧
        IsOpen ((D 0).subschemeι.base ⁻¹'
          ((((A T).tow129261.center 0).support : Set ↥((A T).tow129261.v482225 0)))) ∧
        D 1 = (D 0).comap ((A T).tow129261.w058096 0)) ∧
      (∀ t < (A T).tow129261.length, ¬ (b = true ∧ t = 0) →
        D (t + 1) = w138317 ((A T).tow129261.w058096 t)
          ((A T).tow129261.center t) (D t)) ∧
      (w185976 (A T).w160347 T.mult ∩
        (((D (A T).tow129261.length).support :
          Set ↥((A T).tow129261.v482225 (A T).tow129261.length)))) = ∅ ∧
      (∀ t < (A T).tow129261.length, ¬ (b = true ∧ t = 0) →
        ∃ J : (D t).subscheme.IdealSheafData,
          w378854 J ∧
          (∀ x : ↥(D t).subscheme,
            (D t).subschemeι.base x ∉ (A T).w354560 j t →
            ∃ V : (D t).subscheme.Opens, x ∈ V ∧
              J.comap V.ι = (((A T).ideal t).comap (D t).subschemeι).comap V.ι) ∧
          w515323 (D t).subscheme ((D t).subschemeι ≫ (A T).w468724 t) J T.mult
            ((D t).subschemeι.base ⁻¹' (A T).w354560 j t)
            (((A T).tow129261.center t).comap (D t).subschemeι))
  w903435 : ∀ (T : w933046.{u}) (hV : T.v225906), P T.dim → T.w498137 →
    T.w634298 hV.w921582 → j < T.boundary.length →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.w011900 = q →
    ∀ E' : List Y.IdealSheafData,
      w933046.w189128 (T.w140027 Y q h).boundary E' →
      E'.take (j + 1) = (T.w140027 Y q h).boundary.take (j + 1) →
    ∀ hV' : ((T.w140027 Y q h).w430183 E').v225906,
      P ((T.w140027 Y q h).w430183 E').dim →
      ((T.w140027 Y q h).w430183 E').w498137 →
      ((T.w140027 Y q h).w430183 E').w634298 hV'.w921582 →
      j < ((T.w140027 Y q h).w430183 E').boundary.length →
      w543961 h (A ((T.w140027 Y q h).w430183 E')).tow129261
        (A T).tow129261
  w534293 : ∀ (T : w933046.{u}) (hV : T.v225906), P T.dim → T.w498137 →
    T.w634298 hV.w921582 → j < T.boundary.length →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h], h ≫ T.w011900 = q →
    ∀ E' : List Y.IdealSheafData,
      w933046.w189128 (T.w140027 Y q h).boundary E' →
      E'.take (j + 1) = (T.w140027 Y q h).boundary.take (j + 1) →
    ∀ hV' : ((T.w140027 Y q h).w430183 E').v225906,
      P ((T.w140027 Y q h).w430183 E').dim →
      ((T.w140027 Y q h).w430183 E').w498137 →
      ((T.w140027 Y q h).w430183 E').w634298 hV'.w921582 →
      j < ((T.w140027 Y q h).w430183 E').boundary.length →
      w095652 h (A ((T.w140027 Y q h).w430183 E')).tow129261
        (A T).tow129261
  w695761 : ∀ (T : w933046.{u}) (hV : T.v225906), P T.dim →
    T.w498137 → T.w634298 hV.w921582 → j < T.boundary.length →
    w185976 T.ideal T.mult = ∅ → (A T).tow129261.length = 0

theorem w306154 (P : ℕ → Prop) (hP : ∀ n, ¬ P n) (j : ℕ)
    (A B : w015599.{u}) : w883508 P j A B := by
  constructor <;> exact fun T _ hd => absurd hd (hP T.dim)

theorem w883508.mono {P : ℕ → Prop} {j : ℕ} {A B : w015599.{u}}
    (hs : w883508 P j A B) (Q : ℕ → Prop) (hQP : ∀ n, Q n → P n) :
    w883508 Q j A B := by
  constructor
  · intro T hV hQ hO hD hj L _ _ f E' w550553 w110499 hV' hQ' w494166 hD' hj'
    exact hs.base_change T hV (hQP _ hQ) hO hD hj L f E' w550553 w110499 hV' (hQP _ hQ') w494166 hD' hj'
  · intro T hV hQ hO hD hj L _ _ f E' w550553 w110499 hV' hQ' w494166 hD' hj'
    exact hs.w921036 T hV (hQP _ hQ) hO hD hj L f E' w550553 w110499 hV' (hQP _ hQ') w494166
      hD' hj'
  · intro T hV hQ hO hD hj
    exact hs.order_le T hV (hQP _ hQ) hO hD hj
  · intro T hV hQ hO hD hj
    exact hs.center_nonempty T hV (hQP _ hQ) hO hD hj
  · intro T hV hQ hO hD hj hm J hV' hdim w759487
    exact hs.pushforward T hV (hQP _ hQ) hO hD hj hm J hV' hdim w759487
  · intro T hV hQ hO hD hj
    exact hs.shape T hV (hQP _ hQ) hO hD hj
  · intro T hV hQ hO hD hj Y q h _ hq E' w550553 w110499 hV' hQ' w494166 hD' hj'
    exact hs.w903435 T hV (hQP _ hQ) hO hD hj Y q h hq E' w550553 w110499 hV' (hQP _ hQ')
      w494166 hD' hj'
  · intro T hV hQ hO hD hj Y q h _ _ hq E' w550553 w110499 hV' hQ' w494166 hD' hj'
    exact hs.w534293 T hV (hQP _ hQ) hO hD hj Y q h hq E' w550553 w110499 hV'
      (hQP _ hQ') w494166 hD' hj'
  · intro T hV hQ hO hD hj hcs
    exact hs.w695761 T hV (hQP _ hQ) hO hD hj hcs

theorem w883508.w377132 {P : ℕ → Prop} {j : ℕ}
    {A B : w015599.{u}} (hs : w883508 P j A B) (T : w933046.{u})
    (hV : T.v225906) (hP : P T.dim) (hO : T.w498137)
    (hD : T.w634298 hV.w921582) (hj : j < T.boundary.length)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] (hq : h ≫ T.w011900 = q)
    (hV' : (T.w140027 Y q h).v225906) (hP' : P (T.w140027 Y q h).dim)
    (w494166 : (T.w140027 Y q h).w498137)
    (hD' : (T.w140027 Y q h).w634298 hV'.w921582)
    (hj' : j < (T.w140027 Y q h).boundary.length) :
    w543961 h (A (T.w140027 Y q h)).tow129261 (A T).tow129261 := by
  exact hs.w903435 T hV hP hO hD hj Y q h hq (T.w140027 Y q h).boundary
    (w933046.w189128.v419109 _) rfl hV' hP' w494166 hD' hj'

theorem w883508.w025229 {P : ℕ → Prop} {j : ℕ}
    {A B : w015599.{u}} (hs : w883508 P j A B) (T : w933046.{u})
    (hV : T.v225906) (hP : P T.dim) (hO : T.w498137)
    (hD : T.w634298 hV.w921582) (hj : j < T.boundary.length)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h] (hq : h ≫ T.w011900 = q)
    (hV' : (T.w140027 Y q h).v225906) (hP' : P (T.w140027 Y q h).dim)
    (w494166 : (T.w140027 Y q h).w498137)
    (hD' : (T.w140027 Y q h).w634298 hV'.w921582)
    (hj' : j < (T.w140027 Y q h).boundary.length) :
    w095652 h (A (T.w140027 Y q h)).tow129261 (A T).tow129261 := by
  exact hs.w534293 T hV hP hO hD hj Y q h hq (T.w140027 Y q h).boundary
    (w933046.w189128.v419109 _) rfl hV' hP' w494166 hD' hj'

theorem w883508.w215749 {P : ℕ → Prop} {j : ℕ}
    {A B : w015599.{u}} (hs : w883508 P j A B) (T : w933046.{u})
    (hV : T.v225906) (hP : P T.dim) (hO : T.w498137)
    (hD : T.w634298 hV.w921582) (hj : j < T.boundary.length)
    (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    (hV' : (T.v288993 L f).v225906) (hP' : P (T.v288993 L f).dim)
    (w494166 : (T.v288993 L f).w498137)
    (hD' : (T.v288993 L f).w634298 hV'.w921582)
    (hj' : j < (T.v288993 L f).boundary.length) :
    w543961 (pullback.fst T.w011900 (w719513 T.base L f))
      (A (T.v288993 L f)).tow129261 (A T).tow129261 := by
  exact hs.base_change T hV hP hO hD hj L f (T.v288993 L f).boundary
    (w933046.w189128.v419109 _) rfl hV' hP' w494166 hD' hj'

theorem w883508.w503202 {P : ℕ → Prop} {j : ℕ}
    {A B : w015599.{u}} (hs : w883508 P j A B) (T : w933046.{u})
    (hV : T.v225906) (hP : P T.dim) (hO : T.w498137)
    (hD : T.w634298 hV.w921582) (hj : j < T.boundary.length)
    (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    (hV' : (T.v288993 L f).v225906) (hP' : P (T.v288993 L f).dim)
    (w494166 : (T.v288993 L f).w498137)
    (hD' : (T.v288993 L f).w634298 hV'.w921582)
    (hj' : j < (T.v288993 L f).boundary.length) :
    w095652 (pullback.fst T.w011900 (w719513 T.base L f))
      (A (T.v288993 L f)).tow129261 (A T).tow129261 := by
  exact hs.w921036 T hV hP hO hD hj L f (T.v288993 L f).boundary
    (w933046.w189128.v419109 _) rfl hV' hP' w494166 hD' hj'

structure w516871 (P : ℕ → Prop) (A : ℕ → w015599.{u}) : Prop where
  shift : ∀ (T : w933046.{u}), P T.dim → T.w498137 →
    ∀ hft : AlgebraicGeometry.LocallyOfFiniteType T.w011900, T.w634298 hft →
    ∀ (E₁ E₂ E₁' E₂' : List T.scheme.IdealSheafData) (D : T.scheme.IdealSheafData),
      w933046.w189128 E₁ E₁' → w933046.w189128 E₂ E₂' →
      (T.w430183 (E₁ ++ D :: E₂)).v225906 →
      (T.w430183 (E₁' ++ D :: E₂')).v225906 →
      ((A E₁.length) (T.w430183 (E₁ ++ D :: E₂))).tow129261.v472058
        ((A E₁'.length) (T.w430183 (E₁' ++ D :: E₂'))).tow129261

theorem w898695 (P : ℕ → Prop) (hP : ∀ n, ¬ P n)
    (A : ℕ → w015599.{u}) : w516871 P A := by
  constructor
  exact fun T hd => absurd hd (hP T.dim)

theorem w516871.mono {P : ℕ → Prop} {A : ℕ → w015599.{u}}
    (hs : w516871 P A) (Q : ℕ → Prop) (hQP : ∀ n, Q n → P n) :
    w516871 Q A := by
  refine ⟨?_⟩
  intro T w308868 hO hft hD E₁ E₂ E₁' E₂' D w237455 w729050 hV hV'
  exact hs.shift T (hQP _ w308868) hO hft hD E₁ E₂ E₁' E₂' D w237455 w729050 hV hV'

def w641720 (k : Type u) [Field k] (W : Scheme.{u}) (I : W.IdealSheafData) (m : ℕ)
    (Mem : Set ↥W) (Z : W.IdealSheafData) : Prop :=
  ∃ q : W ⟶ Spec (CommRingCat.of k), w515323 W q I m Mem Z

theorem w449939 (k : Type u) [Field k] (W : Scheme.{u}) (I : W.IdealSheafData)
    (m : ℕ) (Mem : Set ↥W) (Z : W.IdealSheafData) :
    w641720 k W I m Mem Z ↔
      ∃ q : W ⟶ Spec (CommRingCat.of k), w515323 W q I m Mem Z := Iff.rfl

theorem w782154 {k : Type u} [Field k] {W : Scheme.{u}}
    (q : W ⟶ Spec (CommRingCat.of k)) {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W}
    {Z : W.IdealSheafData} (h : w515323 W q I m Mem Z) : w641720 k W I m Mem Z :=
  ⟨q, h⟩

theorem w872501 {k : Type u} [Field k] {W : Scheme.{u}}
    (q : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (h : (Z.support : Set ↥W) ⊆ Mem) :
    w641720 k W I m Mem Z :=
  ⟨q, w515323.w386966 h⟩

theorem w245547 {k : Type u} [Field k] {W : Scheme.{u}}
    (q : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (hm : 2 ≤ m) : w641720 k W I m Mem Z :=
  ⟨q, w515323.w865349 hm⟩

theorem w572401 {k : Type u} [Field k] {W : Scheme.{u}}
    {I : W.IdealSheafData} {m : ℕ} {Mem w149007 : Set ↥W} {Z : W.IdealSheafData}
    (h : w641720 k W I m Mem Z) (hsub : Mem ⊆ w149007) : w641720 k W I m w149007 Z := by
  obtain ⟨q, hq⟩ := h
  exact ⟨q, w483552 hsub hq⟩

theorem w715467.w771754 {P : ℕ → Prop} {A B : w015599.{u}}
    (hs : w715467 P A B) (T : w933046.{u}) (hV : T.v225906) (hP : P T.dim)
    (t : ℕ) (ht : t < (A T).tow129261.length) :
    w641720 T.base ((A T).tow129261.v482225 t) ((A T).ideal t) T.mult
      ((A T).w157866 t) ((A T).tow129261.center t) :=
  ⟨(A T).w468724 t, hs.cert T hV hP t ht⟩

end w947660
