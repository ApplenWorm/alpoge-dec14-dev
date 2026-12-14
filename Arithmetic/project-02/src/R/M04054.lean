import Mathlib
import R.M94334
import R.M66304
import R.M97060
import R.M29553
import R.M88987
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

theorem w718279.v712382 {A A' B B' : Scheme.{u}} {π : A ⟶ B} {J : B.IdealSheafData}
    (h : w718279 π J) (hA : A = A') (hB : B = B') :
    w718279 (eqToHom hA.symm ≫ π ≫ eqToHom hB) (J.comap (eqToHom hB.symm)) := by
  subst hA
  subst hB
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id,
    AlgebraicGeometry.Scheme.IdealSheafData.comap_id] using h

namespace w389887

variable {X : Scheme.{u}}

theorem w394038 (d : w389887 X) {n n' : ℕ} (h : n = n') :
    proj d n = eqToHom (congrArg d.obj h) ≫ proj d n' := by
  subst h
  rw [eqToHom_refl, Category.id_comp]

variable (s : w389887 X) (t : w389887 (s.obj s.length))

def w934708 (i : ℕ) : Scheme.{u} :=
  if i ≤ s.length then s.obj i else t.obj (i - s.length)

theorem w910299 {i : ℕ} (h : i ≤ s.length) : w934708 s t i = s.obj i := if_pos h

theorem w134148 {i : ℕ} (h : s.length < i) :
    w934708 s t i = t.obj (i - s.length) := if_neg (not_le.2 h)

theorem w494807 : w934708 s t 0 = s.obj 0 := w910299 s t (Nat.zero_le _)

theorem w436328 {i : ℕ} (h : i < s.length) :
    w934708 s t (i + 1) = s.obj (i + 1) :=
  w910299 s t (by omega)

theorem w136940 {i : ℕ} (h : i = s.length) : w934708 s t i = s.obj s.length := by
  subst h
  exact w910299 s t le_rfl

theorem w708054 {i : ℕ} (h : i = s.length) :
    w934708 s t (i + 1) = t.obj 1 := by
  subst h
  have h2 : s.length + 1 - s.length = 1 := by omega
  rw [w134148 s t (by omega), h2]

theorem w307441 {i : ℕ} (h : s.length < i) :
    w934708 s t (i + 1) = t.obj (i - s.length + 1) := by
  have h2 : i + 1 - s.length = i - s.length + 1 := by omega
  rw [w134148 s t (by omega), h2]

def w600874 (i : ℕ) : w934708 s t (i + 1) ⟶ w934708 s t i :=
  if h : i < s.length then
    eqToHom (w436328 s t h) ≫ s.map i ≫ eqToHom (w910299 s t (le_of_lt h)).symm
  else if h2 : s.length < i then
    eqToHom (w307441 s t h2) ≫ t.map (i - s.length) ≫
      eqToHom (w134148 s t h2).symm
  else
    eqToHom (w708054 s t (by omega)) ≫ t.map 0 ≫ t.isoZero.hom ≫
      eqToHom (w136940 s t (by omega)).symm

def w204491 (i : ℕ) : (w934708 s t i).IdealSheafData :=
  if h : i < s.length then (s.center i).comap (eqToHom (w910299 s t (le_of_lt h)))
  else if h2 : s.length < i then (t.center (i - s.length)).comap (eqToHom (w134148 s t h2))
  else ((t.center 0).comap t.isoZero.inv).comap (eqToHom (w136940 s t (by omega)))

theorem w479568 (i : ℕ) (hi : i < s.length + t.length) :
    w718279 (w600874 s t i) (w204491 s t i) := by
  rcases lt_trichotomy i s.length with h | h | h
  · have w428092 : w600874 s t i =
        eqToHom (w436328 s t h) ≫ s.map i ≫
          eqToHom (w910299 s t (le_of_lt h)).symm := dif_pos h
    have w362383 : w204491 s t i =
        (s.center i).comap (eqToHom (w910299 s t (le_of_lt h))) := dif_pos h
    rw [w428092, w362383]
    exact w718279.v712382 (s.w422292 i h) (w436328 s t h).symm
      (w910299 s t (le_of_lt h)).symm
  · subst h
    have ht : 0 < t.length := by omega
    have w428092 : w600874 s t s.length =
        eqToHom (w708054 s t (rfl : s.length = s.length)) ≫ t.map 0 ≫
          t.isoZero.hom ≫
            eqToHom (w136940 s t (rfl : s.length = s.length)).symm :=
      (dif_neg (lt_irrefl s.length)).trans (dif_neg (lt_irrefl s.length))
    have w362383 : w204491 s t s.length =
        ((t.center 0).comap t.isoZero.inv).comap
          (eqToHom (w136940 s t (rfl : s.length = s.length))) :=
      (dif_neg (lt_irrefl s.length)).trans (dif_neg (lt_irrefl s.length))
    rw [w428092, w362383, ← Category.assoc (t.map 0) t.isoZero.hom]
    exact w718279.v712382 (w718279.w422895 (t.w422292 0 ht) t.isoZero)
      (w708054 s t (rfl : s.length = s.length)).symm
      (w136940 s t (rfl : s.length = s.length)).symm
  · have hlt : i - s.length < t.length := by omega
    have w428092 : w600874 s t i =
        eqToHom (w307441 s t h) ≫             t.map (i - s.length) ≫
          eqToHom (w134148 s t h).symm :=
      (dif_neg (not_lt.2 (le_of_lt h))).trans (dif_pos h)
    have w362383 : w204491 s t i =
        (t.center (i - s.length)).comap (eqToHom (w134148 s t h)) :=
      (dif_neg (not_lt.2 (le_of_lt h))).trans (dif_pos h)
    rw [w428092, w362383]
    exact w718279.v712382 (t.w422292 (i - s.length) hlt)
      (w307441 s t h).symm (w134148           s t h).symm

def v986445 : w389887 X where
  length := s.length + t.length
  obj := w934708 s t
  map := w600874 s t
  isoZero := eqToIso (w494807 s t) ≪≫ s.isoZero
  center := w204491 s t
  w422292 := fun i hi => w479568 s t i hi

@[simp]
theorem w811290 : (s.v986445 t).length = s.length + t.length := rfl

theorem w010241 {i : ℕ} (h : i ≤ s.length) : (s.v986445 t).obj i = s.obj i :=
  w910299 s t h

theorem w137267 {i : ℕ} (h : s.length < i) :
    (s.v986445 t).obj i = t.obj (i - s.length) :=
  w134148 s t h

theorem w787480 : (s.v986445 t).obj 0 = s.obj 0 := w494807 s t

theorem w549618 {i : ℕ} (h : i < s.length) :
    (s.v986445 t).obj (i + 1) = s.obj (i + 1) :=
  w436328 s t h

theorem w783164 {i : ℕ} (h : s.length < i) :
    (s.v986445 t).obj (i + 1) = t.obj (i - s.length + 1) :=
  w307441 s t h

theorem w850692 : (s.v986445 t).obj (s.length + 1) = t.obj 1 :=
  w708054 s t rfl

theorem w653327 (h : 0 < t.length) :
    (s.v986445 t).obj (s.length + t.length) = t.obj t.length := by
  have h2 : s.length + t.length - s.length = t.length := by omega
  show w934708 s t (s.length + t.length) = t.obj t.length
  rw [w134148 s t (by omega), h2]

theorem w282334 :
    (s.v986445 t).isoZero.hom = eqToHom (w787480 s t) ≫ s.isoZero.hom := rfl

theorem w048433 {i : ℕ} (h : i < s.length) :
    (s.v986445 t).map i =
      eqToHom (w549618 s t h) ≫ s.map i ≫
        eqToHom (w010241 s t (le_of_lt h)).symm := by
  exact dif_pos h

theorem w971771 {i : ℕ} (h : s.length < i) :
    (s.v986445 t).map i =
      eqToHom (w783164 s t h) ≫ t.map (i - s.length) ≫
        eqToHom (w137267 s t h).symm := by
  exact (dif_neg (not_lt.2 (le_of_lt h))).trans (dif_pos h)

theorem w078445 :
    (s.v986445 t).map s.length =
      eqToHom (w850692 s t) ≫ t.map 0 ≫ t.isoZero.hom ≫
        eqToHom (w010241 s t (le_refl s.length)).symm := by
  exact (dif_neg (lt_irrefl s.length)).trans (dif_neg (lt_irrefl s.length))

theorem w568014 {i : ℕ} (h : i < s.length) :
    (s.v986445 t).center i = (s.center i).comap (eqToHom (w010241 s t (le_of_lt h))) := by
  exact dif_pos h

theorem w483132 {i : ℕ} (h : s.length < i) :
    (s.v986445 t).center i =
      (t.center (i - s.length)).comap (eqToHom (w137267 s t h)) := by
  exact (dif_neg (not_lt.2 (le_of_lt h))).trans (dif_pos h)

theorem w552463 :
    (s.v986445 t).center s.length =
      ((t.center 0).comap t.isoZero.inv).comap
        (eqToHom (w010241 s t (le_refl s.length))) := by
  exact (dif_neg (lt_irrefl s.length)).trans (dif_neg (lt_irrefl s.length))

theorem w047425 {i : ℕ} (h : i ≤ s.length) :
    proj (s.v986445 t) i = eqToHom (w010241 s t h) ≫ proj s i := by
  revert h
  induction i with
  | zero =>
    intro _
    rfl
  | succ n ih =>
    intro h
    have hn : n < s.length := h
    rw [w375097, ih (le_of_lt hn), w048433 s t hn, w375097]
    simp

private theorem w893118 {Y : Scheme.{u}} (d : w389887 Y) {n n' : ℕ} (h : n = n')
    (e1 : d.obj (n + 1) = d.obj (n' + 1)) (e2 : d.obj n' = d.obj n) :
    d.map n = eqToHom e1 ≫ d.map n' ≫ eqToHom e2 := by
  subst h
  simp

private theorem w496715 {Y : Scheme.{u}} (a : w389887 Y)
    (b : w389887 (a.obj a.length)) (i j : ℕ) (h : i = a.length + j + 1) :
    (a.v986445 b).obj i = b.obj (j + 1) := by
  subst h
  have hgt : a.length < a.length + j + 1 := by omega
  have hsub : a.length + j + 1 - a.length = j + 1 := by omega
  rw [w137267 a b hgt, hsub]

private theorem w685043 {Y : Scheme.{u}} (a : w389887 Y)
    (b : w389887 (a.obj a.length)) (i j : ℕ) (h : i = a.length + j + 1)
    (e1 : (a.v986445 b).obj (i + 1) = b.obj (j + 1 + 1))
    (e2 : b.obj (j + 1) = (a.v986445 b).obj i) :
    (a.v986445 b).map i = eqToHom e1 ≫ b.map (j + 1) ≫ eqToHom e2 := by
  subst h
  have hgt : a.length < a.length + j + 1 := by omega
  have hsub : a.length + j + 1 - a.length = j + 1 := by omega
  rw [w971771 a b hgt, w893118 b hsub (by rw [hsub]) (by rw [hsub])]
  simp

private theorem w738156 {Y : Scheme.{u}} (a : w389887 Y)
    (b : w389887 (a.obj a.length)) :
    ∀ (j i : ℕ), i = a.length + j + 1 → ∀ (e : (a.v986445 b).obj i = b.obj (j + 1)),
      proj (a.v986445 b) i = eqToHom e ≫ proj b (j + 1) ≫ proj a a.length := by
  intro j
  induction j with
  | zero =>
      intro i hi e
      have hi' : i = a.length + 1 := by omega
      subst hi'
      rw [w375097 (a.v986445 b) a.length, w078445 a b,
        w047425 a b le_rfl, w375097 b 0, v161519 b]
      simp
  | succ n ih =>
      intro i hi e
      have hi' : i = a.length + n + 1 + 1 := by omega
      subst hi'
      rw [w375097 (a.v986445 b) (a.length + n + 1),
        w685043 a b (a.length + n + 1) n rfl
          (w496715 a b (a.length + n + 1 + 1) (n + 1) (by omega))
          (w496715 a b (a.length + n + 1) n rfl).symm,
        ih (a.length + n + 1) rfl (w496715 a b (a.length + n + 1) n rfl),
        w375097 b (n + 1)]
      simp

theorem w191700 {i : ℕ} (h : s.length < i) :
    proj (s.v986445 t) i =
      eqToHom (w137267 s t h) ≫ proj t (i - s.length) ≫ proj s s.length := by
  obtain ⟨j, rfl⟩ : ∃ j, i = s.length + j + 1 := ⟨i - s.length - 1, by omega⟩
  have hsub : s.length + j + 1 - s.length = j + 1 := by omega
  rw [w394038 t hsub,
    w738156 s t j (s.length + j + 1) rfl
      (w496715 s t (s.length + j + 1) j rfl)]
  simp

end w389887

structure w863653 : Prop where
  w193103 : ∀ {X Y : Scheme.{u}} (e : X ≅ Y) (J : Y.IdealSheafData) (n : ℕ),
    w185976 (J.comap e.hom) n = ⇑e.hom.base ⁻¹' w185976 J n
  w462677 : ∀ {k : Type u} [Field k] {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) (e : X ≅ Y) (Z : Y.IdealSheafData)
    (F : List Y.IdealSheafData), w537593 q Z F →
      w537593 (e.hom ≫ q) (Z.comap e.hom) (F.map (fun D => D.comap e.hom))
  w056002 : ∀ {k : Type u} [Field k] {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) (e : X ≅ Y) (Z : Y.IdealSheafData),
    AlgebraicGeometry.Smooth (Z.subschemeι ≫ q) →
      AlgebraicGeometry.Smooth ((Z.comap e.hom).subschemeι ≫ e.hom ≫ q)
  w503017 : ∀ {X X₁ Y : Scheme.{u}} (π : X₁ ⟶ X) (e : X ≅ Y)
    (Z D : Y.IdealSheafData),
    w138317 (π ≫ e.hom) Z D = w138317 π (Z.comap e.hom) (D.comap e.hom)

namespace w519411

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

variable (s : w519411 p I m E)
  (t : w519411 (s.proj s.tow389887.length ≫ p) (s.ideal s.tow389887.length) m
    (s.boundary s.tow389887.length))

def w978381 : w389887 X := s.tow389887.v986445 t.tow389887

@[simp]
theorem w302177 :
    (s.w978381 t).length = s.tow389887.length + t.tow389887.length := rfl

theorem w570400 {i : ℕ} (h : i ≤ s.tow389887.length) :
    (s.w978381 t).obj i = s.tow389887.obj i :=
  w389887.w010241 s.tow389887 t.tow389887 h

theorem w545773 {i : ℕ} (h : s.tow389887.length < i) :
    (s.w978381 t).obj i = t.tow389887.obj (i - s.tow389887.length) :=
  w389887.w137267 s.tow389887 t.tow389887 h

theorem w172946 : (s.w978381 t).obj 0 = s.tow389887.obj 0 :=
  w389887.w787480 s.tow389887 t.tow389887

theorem w335680 {i : ℕ} (h : i < s.tow389887.length) :
    (s.w978381 t).obj (i + 1) = s.tow389887.obj (i + 1) :=
  w389887.w549618 s.tow389887 t.tow389887 h

theorem w775519 {i : ℕ} (h : s.tow389887.length < i) :
    (s.w978381 t).obj (i + 1) =
      t.tow389887.obj (i - s.tow389887.length + 1) :=
  w389887.w783164 s.tow389887 t.tow389887 h

theorem w673772 :
    (s.w978381 t).obj (s.tow389887.length + 1) = t.tow389887.obj 1 :=
  w389887.w850692 s.tow389887 t.tow389887

theorem w359341 (h : 0 < t.tow389887.length) :
    (s.w978381 t).obj (s.tow389887.length + t.tow389887.length) =
      t.tow389887.obj t.tow389887.length :=
  w389887.w653327 s.tow389887 t.tow389887 h

theorem w488200 :
    (s.w978381 t).isoZero.hom =
      eqToHom (w172946 s t) ≫ s.tow389887.isoZero.hom := rfl

theorem w010871 {i : ℕ} (h : i < s.tow389887.length) :
    (s.w978381 t).map i =
      eqToHom (w335680 s t h) ≫ s.tow389887.map i ≫
        eqToHom (w570400 s t (le_of_lt h)).symm :=
  w389887.w048433 s.tow389887 t.tow389887 h

theorem w020483 {i : ℕ} (h : s.tow389887.length < i) :
    (s.w978381 t).map i =
      eqToHom (w775519 s t h) ≫
        t.tow389887.map (i - s.tow389887.length) ≫
        eqToHom (w545773 s t h).symm :=
  w389887.w971771 s.tow389887 t.tow389887 h

theorem w207260 :
    (s.w978381 t).map s.tow389887.length =
      eqToHom (w673772 s t) ≫ t.tow389887.map 0 ≫
        t.tow389887.isoZero.hom ≫
        eqToHom (w570400 s t (le_refl s.tow389887.length)).symm :=
  w389887.w078445 s.tow389887 t.tow389887

theorem w290759 {i : ℕ} (h : i < s.tow389887.length) :
    (s.w978381 t).center i =
      (s.tow389887.center i).comap (eqToHom (w570400 s t (le_of_lt h))) :=
  w389887.w568014 s.tow389887 t.tow389887 h

theorem w375188 {i : ℕ} (h : s.tow389887.length < i) :
    (s.w978381 t).center i =
      (t.tow389887.center (i - s.tow389887.length)).comap
        (eqToHom (w545773 s t h)) :=
  w389887.w483132 s.tow389887 t.tow389887 h

theorem w800260 :
    (s.w978381 t).center s.tow389887.length =
      ((t.tow389887.center 0).comap t.tow389887.isoZero.inv).comap
        (eqToHom (w570400 s t (le_refl s.tow389887.length))) :=
  w389887.w552463 s.tow389887 t.tow389887

def w742456 (i : ℕ) : (s.w978381 t).obj i ⟶ X :=
  if h : i ≤ s.tow389887.length then
    eqToHom (w570400 s t h) ≫ s.proj i
  else
    eqToHom (w545773 s t (not_le.1 h)) ≫ t.proj (i - s.tow389887.length) ≫
      s.proj s.tow389887.length

theorem w058621 {i : ℕ} (h : i ≤ s.tow389887.length) :
    s.w742456 t i = eqToHom (w570400 s t h) ≫ s.proj i :=
  dif_pos h

theorem w078420 {i : ℕ} (h : s.tow389887.length < i) :
    s.w742456 t i =
      eqToHom (w545773 s t h) ≫ t.proj (i - s.tow389887.length) ≫
        s.proj s.tow389887.length :=
  dif_neg (not_le.2 h)

def w569500 (i : ℕ) : ((s.w978381 t).obj i).IdealSheafData :=
  if h : i ≤ s.tow389887.length then
    (s.ideal i).comap (eqToHom (w570400 s t h))
  else
    (t.ideal (i - s.tow389887.length)).comap (eqToHom (w545773 s t (not_le.1 h)))

theorem w473342 {i : ℕ} (h : i ≤ s.tow389887.length) :
    s.w569500 t i = (s.ideal i).comap (eqToHom (w570400 s t h)) :=
  dif_pos h

theorem w730339 {i : ℕ} (h : s.tow389887.length < i) :
    s.w569500 t i =
      (t.ideal (i - s.tow389887.length)).comap (eqToHom (w545773 s t h)) :=
  dif_neg (not_le.2 h)

private theorem w854803 {A : Scheme.{u}} (F : ℕ → Scheme.{u})
    (G : ∀ n : ℕ, (F n).IdealSheafData) {i j : ℕ} (hij : i = j)
    (hi : A = F i) (hj : A = F j) :
    (G i).comap (eqToHom hi) = (G j).comap (eqToHom hj) := by
  subst hij
  rfl

theorem w522289 :
    s.w569500 t (s.tow389887.length + 1) =
      (t.ideal 1).comap (eqToHom (w673772 s t)) := by
  have hlt : s.tow389887.length < s.tow389887.length + 1 := Nat.lt_succ_self _
  refine (w730339 s t hlt).trans ?_
  exact w854803 (fun n => t.tow389887.obj n)
    (fun n => t.ideal n) (by omega) (w545773 s t hlt)
    (w673772 s t)

def w331494 (i : ℕ) : List ((s.w978381 t).obj i).IdealSheafData :=
  if h : i ≤ s.tow389887.length then
    (s.boundary i).map (fun D => D.comap (eqToHom (w570400 s t h)))
  else
    (t.boundary (i - s.tow389887.length)).map
      (fun D => D.comap (eqToHom (w545773 s t (not_le.1 h))))

theorem w383546 {i : ℕ} (h : i ≤ s.tow389887.length) :
    s.w331494 t i =
      (s.boundary i).map (fun D => D.comap (eqToHom (w570400 s t h))) :=
  dif_pos h

theorem w244785 {i : ℕ} (h : s.tow389887.length < i) :
    s.w331494 t i =
      (t.boundary (i - s.tow389887.length)).map
        (fun D => D.comap (eqToHom (w545773 s t h))) :=
  dif_neg (not_le.2 h)

private theorem w206827 {A : Scheme.{u}}
    {F : ℕ → Scheme.{u}} (B : ∀ n : ℕ, List (F n).IdealSheafData) (i j : ℕ) (hij : i = j)
    (e : A = F i) (e' : A = F j) :
    (B i).map (fun D => D.comap (eqToHom e)) = (B j).map (fun D => D.comap (eqToHom e')) := by
  subst hij
  rfl

theorem w217828 :
    s.w331494 t (s.tow389887.length + 1) =
      (t.boundary 1).map (fun D => D.comap (eqToHom (w673772 s t))) := by
  have hlt : s.tow389887.length < s.tow389887.length + 1 := Nat.lt_succ_self _
  refine (w244785 s t hlt).trans ?_
  exact w206827
    (A := (s.w978381 t).obj (s.tow389887.length + 1))
    (F := fun n => t.tow389887.obj n) (fun n => t.boundary n)
    (s.tow389887.length + 1 - s.tow389887.length) 1 (by omega)
    (w545773 s t hlt) (w673772 s t)

theorem w551666 : s.w742456 t 0 = (s.w978381 t).isoZero.hom := by
  rw [w058621 s t (Nat.zero_le _), w488200, s.proj_zero]

private theorem w102825 (d : w519411 p I m E) {i j : ℕ} (h : i = j) :
    d.proj i = eqToHom (congrArg d.tow389887.obj h) ≫ d.proj j := by
  subst h
  simp

theorem w009426 (i : ℕ) :
    s.w742456 t (i + 1) = (s.w978381 t).map i ≫ s.w742456 t i := by
  rcases lt_trichotomy i s.tow389887.length with h | h | h
  · have h1 : i + 1 ≤ s.tow389887.length := by omega
    rw [w058621 s t h1, w010871 s t             h, w058621 s t (le_of_lt h),
      s.w375097 i]
    simp
  · subst h
    have hlt : s.tow389887.length < s.tow389887.length + 1 := by omega
    have hsub : s.tow389887.length + 1 - s.tow389887.length = 1 := by omega
    have hp1 : t.proj 1 = t.tow389887.map 0 ≫ t.proj 0 := t.w375097 0
    rw [w078420 s t hlt, w207260 s t,
      w058621 s t (le_refl s.tow389887.length),
      w102825 t hsub, hp1, t.proj_zero]
    simp
  · have h1 : s.tow389887.length < i + 1 := by omega
    have hsub : i + 1 - s.tow389887.length = (i - s.tow389887.length) + 1 := by omega
    have hp1 : t.proj (i - s.tow389887.length + 1) =
        t.tow389887.map (i - s.tow389887.length) ≫ t.proj (i - s.tow389887.length) :=
      t.w375097 _
    rw [w078420 s t h1, w020483 s t             h, w078420 s t h,
      w102825 t hsub, hp1]
    simp

theorem w235630 : s.w569500 t 0 = I.comap (s.w978381 t).isoZero.hom := by
  rw [w473342 s t (Nat.zero_le _), s.w263128, w488200]
  exact (AlgebraicGeometry.Scheme.IdealSheafData.comap_comp ..).symm

private theorem w836627 {A B C : Scheme.{u}} (h : A = B) (g : B ⟶ C)
    (L : List C.IdealSheafData) :
    (L.map (fun D => D.comap g)).map (fun D => D.comap (eqToHom h)) =
      L.map (fun D => D.comap (eqToHom h ≫ g)) := by
  subst h
  simp [AlgebraicGeometry.Scheme.IdealSheafData.comap_id]

theorem w009055 :
    s.w331494 t 0 = E.map (fun D => D.comap (s.w978381 t).isoZero.hom) := by
  rw [w383546 s t (Nat.zero_le _), w488200, s.boundary_zero]
  exact w836627 (w570400 s t (Nat.zero_le _))
    s.tow389887.isoZero.hom E

theorem w251776 (hinv : w863653.{u}) (i : ℕ)
    (hi : i < (s.w978381 t).length) :
    (((s.w978381 t).center i).support : Set ↥((s.w978381 t).obj i)) ⊆
      w185976 (s.w569500 t i) m := by
  have hi' : i < s.tow389887.length + t.tow389887.length := hi
  have hcomp : ∀ (V W T : Scheme.{u}) (f : V ⟶ W) (g : W ⟶ T) (J : T.IdealSheafData),
      J.comap (f ≫ g) = (J.comap g).comap f := by
    intro V W T f g J
    simp only [AlgebraicGeometry.Scheme.IdealSheafData.comap_comp]
  have key : ∀ (A B : Scheme.{u}) (hAB : A = B) (C K : B.IdealSheafData),
      ((C.support : Set ↥B) ⊆ w185976 K m) →
      (((C.comap (eqToHom hAB)).support : Set ↥A) ⊆ w185976 (K.comap (eqToHom hAB)) m) := by
    intro A B hAB C K h
    subst hAB
    simpa only [eqToHom_refl, AlgebraicGeometry.Scheme.IdealSheafData.comap_id] using h
  have w332028 : ∀ (A B : Scheme.{u}) (e : A ≅ B) (C : A.IdealSheafData) (K : B.IdealSheafData),
      ((C.support : Set ↥A) ⊆ w185976 (K.comap e.hom) m) →
      (((C.comap e.inv).support : Set ↥B) ⊆ w185976 K m) := by
    intro A B e C K h
    have hK : (K.comap e.hom).comap e.inv = K := by
      rw [← hcomp, e.inv_hom_id, AlgebraicGeometry.Scheme.IdealSheafData.comap_id]
    have h2 : w185976 ((K.comap e.hom).comap e.inv) m
        = ⇑e.inv.base ⁻¹' w185976 (K.comap e.hom) m :=
      hinv.w193103 e.symm (K.comap e.hom) m
    rw [hK] at h2
    have hsupp : ((C.comap e.inv).support : Set ↥B) = ⇑e.inv.base ⁻¹' (C.support : Set ↥A) := by
      simp [AlgebraicGeometry.Scheme.IdealSheafData.support_comap]
    rw [hsupp, h2]
    exact Set.preimage_mono h
  rcases lt_trichotomy i s.tow389887.length with h | h | h
  · rw [w290759 s t h, w473342 s t (le_of_lt h)]
    exact key _ _ (w570400 s t (le_of_lt h)) (s.tow389887.center i) (s.ideal i)
      (s.w425098 i h)
  · subst h
    have w846707 : 0 < t.tow389887.length := by omega
    have hb := t.w425098 0 w846707
    rw [t.w263128] at hb
    have hbase := w332028 _ _ t.tow389887.isoZero (t.tow389887.center 0)
      (s.ideal s.tow389887.length) hb
    rw [w800260 s t,
      w473342 s t (le_refl s.tow389887.length)]
    exact key _ _ (w570400 s t (le_refl s.tow389887.length))
      ((t.tow389887.center 0).comap t.tow389887.isoZero.inv)
      (s.ideal s.tow389887.length) hbase
  · have hsub : i - s.tow389887.length < t.tow389887.length := by omega
    rw [w375188 s t h, w730339 s t h]
    exact key _ _ (w545773 s t h)
      (t.tow389887.center (i - s.tow389887.length))
      (t.ideal (i - s.tow389887.length))
      (t.w425098 (i - s.tow389887.length) hsub)

private theorem w957113 (hinv : w863653.{u}) (i : ℕ)
    (hi : i < (s.w978381 t).length) :
    AlgebraicGeometry.Smooth
      (((s.w978381 t).center i).subschemeι ≫ s.w742456 t i ≫ p) := by
  have hi' : i < s.tow389887.length + t.tow389887.length := hi
  rcases lt_trichotomy i s.tow389887.length with h | h | h
  · rw [w058621 s t (le_of_lt h), w290759 s t h]
    have hA := hinv.w056002 (s.proj i ≫ p)
      (eqToIso (w570400 s t (le_of_lt h))) (s.tow389887.center i)
      (s.w402044 i h)
    simpa only [eqToIso.hom, Category.assoc] using hA
  · subst h
    have w846707 : 0 < t.tow389887.length := by omega
    have w387345 := t.w402044 0 w846707
    rw [t.proj_zero] at w387345
    have hT := hinv.w056002
      (t.tow389887.isoZero.hom ≫ s.proj s.tow389887.length ≫ p)
      t.tow389887.isoZero.symm (t.tow389887.center 0) w387345
    simp only [Iso.symm_hom, Iso.inv_hom_id_assoc] at hT
    rw [w058621 s t (le_refl s.tow389887.length), w800260 s t]
    have hB := hinv.w056002 (s.proj s.tow389887.length ≫ p)
      (eqToIso (w570400 s t (le_refl s.tow389887.length)))
      ((t.tow389887.center 0).comap t.tow389887.isoZero.inv) hT
    simpa only [eqToIso.hom, Category.assoc] using hB
  · rw [w078420 s t h, w375188 s t h]
    have hC := hinv.w056002
      (t.proj (i - s.tow389887.length) ≫ s.proj s.tow389887.length ≫ p)
      (eqToIso (w545773 s t h))
      (t.tow389887.center (i - s.tow389887.length))
      (t.w402044 (i - s.tow389887.length) (by omega))
    simpa only [eqToIso.hom, Category.assoc] using hC

private theorem w863690 {A B : Scheme.{u}} (e : A ≅ B)
    (D : B.IdealSheafData) : (D.comap e.hom).comap e.inv = D := by
  rw [← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, e.inv_hom_id,
    AlgebraicGeometry.Scheme.IdealSheafData.comap_id]

private theorem w414241 {A B : Scheme.{u}} (e : A ≅ B)
    (F : List B.IdealSheafData) :
    ((F.map fun D => D.comap e.hom).map fun D => D.comap e.inv) = F := by
  induction F with
  | nil => rfl
  | cons D L ih => simp only [List.map_cons, ih, w863690]

private theorem w998498 {K : Type u} [Field K] {A B : Scheme.{u}}
    (h : A = B) (q : B ⟶ Spec (CommRingCat.of K)) (Z : B.IdealSheafData)
    (F : List B.IdealSheafData) (w512847 : w537593 q Z F) :
    w537593 (eqToHom h ≫ q) (Z.comap (eqToHom h))
      (F.map fun D => D.comap (eqToHom h)) := by
  subst h
  simpa [AlgebraicGeometry.Scheme.IdealSheafData.comap_id] using w512847

private theorem w520886 {K : Type u} [Field K] {A B : Scheme.{u}}
    (hinv : w863653.{u}) (e : A ≅ B) (q : B ⟶ Spec (CommRingCat.of K))
    (Z : A.IdealSheafData) (F : List B.IdealSheafData)
    (w512847 : w537593 (e.hom ≫ q) Z (F.map fun D => D.comap e.hom)) :
    w537593 q (Z.comap e.inv) F := by
  have h2 := hinv.w462677 (e.hom ≫ q) e.symm Z (F.map fun D => D.comap e.hom) w512847
  rw [Iso.symm_hom, Iso.inv_hom_id_assoc, w414241 e F] at h2
  exact h2

private theorem w224394 (hinv : w863653.{u}) (i : ℕ)
    (hi : i < (s.w978381 t).length) :
    w537593 (s.w742456 t i ≫ p) ((s.w978381 t).center i)
      (s.w331494 t i) := by
  have hlen : i < s.tow389887.length + t.tow389887.length := hi
  rcases lt_trichotomy i s.tow389887.length with h | h | h
  · rw [w058621 s t (le_of_lt h), w290759 s t h,
      w383546 s t (le_of_lt h)]
    simp only [Category.assoc]
    exact w998498 (w570400 s t (le_of_lt h)) (s.proj i ≫ p)
      (s.tow389887.center i) (s.boundary i) (s.w164846 i h)
  · subst h
    have ht : 0 < t.tow389887.length := by omega
    have H0 := t.w164846 0 ht
    rw [t.proj_zero, t.boundary_zero] at H0
    have H1 := w520886 hinv t.tow389887.isoZero
      (s.proj s.tow389887.length ≫ p) (t.tow389887.center 0)
      (s.boundary s.tow389887.length) H0
    rw [w058621 s t (le_refl s.tow389887.length), w800260 s t,
      w383546 s t (le_refl s.tow389887.length)]
    simp only [Category.assoc]
    exact w998498
      (w570400 s t (le_refl s.tow389887.length))
      (s.proj s.tow389887.length ≫ p)
      ((t.tow389887.center 0).comap t.tow389887.isoZero.inv)
      (s.boundary s.tow389887.length) H1
  · have hsub : i - s.tow389887.length < t.tow389887.length := by omega
    rw [w078420 s t h, w375188 s t h, w244785                      s t h]
    simp only [Category.assoc]
    exact w998498 (w545773 s t h)
      (t.proj (i - s.tow389887.length) ≫ s.proj s.tow389887.length ≫ p)
      (t.tow389887.center (i - s.tow389887.length))
      (t.boundary (i - s.tow389887.length))
      (t.w164846 (i - s.tow389887.length) hsub)

private theorem w603404 {A B : Scheme.{u}} (e : A ≅ B) (D : A.IdealSheafData) :
    (D.comap e.inv).comap e.hom = D := by
  rw [← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, e.hom_inv_id,
    AlgebraicGeometry.Scheme.IdealSheafData.comap_id]

private theorem w653850 {A A' B B' : Scheme.{u}} (eA : A = A')
    (eB : B = B') (g : A' ⟶ B') (Z J : B'.IdealSheafData) (J' : A'.IdealSheafData) (n : ℕ)
    (h : w642662 g Z ^ n * J' = J.comap g) :
    w642662 (eqToHom eA ≫ g ≫ eqToHom eB.symm) (Z.comap (eqToHom eB)) ^ n *
        J'.comap (eqToHom eA) =
      (J.comap (eqToHom eB)).comap (eqToHom eA ≫ g ≫ eqToHom eB.symm) := by
  subst eA
  subst eB
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id,
    AlgebraicGeometry.Scheme.IdealSheafData.comap_id]
  exact h

theorem w693427 (w446951 : w863653.{u}) (i : ℕ)
    (hi : i < (s.w978381 t).length) :
    w642662 ((s.w978381 t).map i) ((s.w978381 t).center i) ^ m *
        s.w569500 t (i + 1) =
      (s.w569500 t i).comap ((s.w978381 t).map i) := by
  have hi' : i < s.tow389887.length + t.tow389887.length := hi
  rcases lt_trichotomy i s.tow389887.length with h | h | h
  · have h1 : i + 1 ≤ s.tow389887.length := h
    rw [w010871 s t h, w290759 s t h, w473342 s t h1,
      w473342 s t (le_of_lt h)]
    exact w653850 (w335680 s t h)
      (w570400 s t (le_of_lt h)) (s.tow389887.map i) (s.tow389887.center i)
      (s.ideal i) (s.ideal (i + 1)) m (s.w723795 i h)
  · subst h
    have w846707 : 0 < t.tow389887.length := by omega
    have w359813 : w642662 (t.tow389887.map 0 ≫ t.tow389887.isoZero.hom)
        ((t.tow389887.center 0).comap t.tow389887.isoZero.inv) ^ m * t.ideal 1 =
        (s.ideal s.tow389887.length).comap
          (t.tow389887.map 0 ≫ t.tow389887.isoZero.hom) := by
      rw [w319826,
        AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
        AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
        w603404 t.tow389887.isoZero (t.tow389887.center 0),
        ← t.w263128]
      simpa only [w319826, zero_add] using t.w723795 0 w846707
    rw [w207260 s t, w800260 s t,
      w522289 s t, w473342 s t (le_refl s.tow389887.length),
      ← Category.assoc (t.tow389887.map 0) t.tow389887.isoZero.hom]
    exact w653850 (w673772 s t)
      (w570400 s t (le_refl s.tow389887.length))
      (t.tow389887.map 0 ≫ t.tow389887.isoZero.hom)
      ((t.tow389887.center 0).comap t.tow389887.isoZero.inv)
      (s.ideal s.tow389887.length) (t.ideal 1) m w359813
  · have h1 : s.tow389887.length < i + 1 := by omega
    have hsub : i - s.tow389887.length < t.tow389887.length := by omega
    have hidx : s.w569500 t (i + 1) =
        (t.ideal (i - s.tow389887.length + 1)).comap
          (eqToHom (w775519 s t h))             := by
      rw [w730339 s t h1]
      exact w854803 (fun n => t.tow389887.obj   n)
        (fun n => t.ideal n) (by omega) (w545773 s t h1)
        (w775519 s t h)
    rw [w020483 s t h, w375188                  s t h, hidx, w730339 s t h]
    exact w653850 (w775519                      s t h)
      (w545773 s t h)
      (t.tow389887.map (i - s.tow389887.length))
      (t.tow389887.center (i - s.tow389887.length))
      (t.ideal (i - s.tow389887.length))
      (t.ideal (i - s.tow389887.length + 1)) m
      (t.w723795 (i - s.tow389887.length) hsub)

private theorem w436687 {A A' B B' : Scheme.{u}}
    (hA : A = A') (hB : B = B') (f : A' ⟶ B') (Z : B'.IdealSheafData)
    (w014574 : List B'.IdealSheafData) (w664716 : List A'.IdealSheafData)
    (hL : w664716 = w014574.map (w138317 f Z) ++ [w642662 f Z]) :
    w664716.map (fun D => D.comap (eqToHom hA)) =
      (w014574.map (fun D => D.comap (eqToHom hB))).map
          (w138317 (eqToHom hA ≫ f ≫ eqToHom hB.symm) (Z.comap (eqToHom hB))) ++
        [w642662 (eqToHom hA ≫ f ≫ eqToHom hB.symm) (Z.comap (eqToHom hB))] := by
  subst hA
  subst hB
  subst hL
  simp [AlgebraicGeometry.Scheme.IdealSheafData.comap_id]

private theorem w094177 (hinv : w863653.{u}) {A B C : Scheme.{u}}
    (f : A ⟶ B) (e : B ≅ C) (Z : B.IdealSheafData) (w014574 : List C.IdealSheafData)
    (w664716 : List A.IdealSheafData)
    (w831488 : w664716 = (w014574.map (fun D => D.comap e.hom)).map (w138317 f Z) ++
      [w642662 f Z]) :
    w664716 = w014574.map (w138317 (f ≫ e.hom) (Z.comap e.inv)) ++
      [w642662 (f ≫ e.hom) (Z.comap e.inv)] := by
  have w512847 : (Z.comap e.inv).comap e.hom = Z := by
    rw [← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, e.hom_inv_id,
      AlgebraicGeometry.Scheme.IdealSheafData.comap_id]
  have w990265 : (w138317 f Z) ∘ (fun D : C.IdealSheafData => D.comap e.hom) =
      w138317 (f ≫ e.hom) (Z.comap e.inv) := by
    funext D
    show w138317 f Z (D.comap e.hom) =
      w138317 (f ≫ e.hom) (Z.comap e.inv) D
    rw [hinv.w503017 f e (Z.comap e.inv) D, w512847]
  have w647923 : w642662 (f ≫ e.hom) (Z.comap e.inv) = w642662 f Z := by
    rw [w319826, w319826,
      AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, w512847]
  rw [w831488, List.map_map, w990265, w647923]

private theorem w755534 (hinv : w863653.{u}) (i : ℕ)
    (hi : i < (s.w978381 t).length) :
    s.w331494 t (i + 1) =
      (s.w331494 t i).map
          (w138317 ((s.w978381 t).map i) ((s.w978381 t).center i)) ++
        [w642662 ((s.w978381 t).map i) ((s.w978381 t).center i)] := by
  have hi' : i < s.tow389887.length + t.tow389887.length := hi
  rcases lt_trichotomy i s.tow389887.length with h | h | h
  · have h1 : i + 1 ≤ s.tow389887.length := by omega
    rw [w383546 s t h1, w383546                 s t (le_of_lt h),
      w010871 s t h, w290759                    s t h]
    exact w436687 (w335680                      s t h)
      (w570400 s t (le_of_lt h)) (s.tow389887.map i) (s.tow389887.center i)
      (s.boundary i) (s.boundary (i + 1)) (s.w014886 i h)
  · subst h
    have w846707 : 0 < t.tow389887.length := by omega
    have hbs : t.boundary 1 =
        (t.boundary 0).map
            (w138317 (t.tow389887.map 0) (t.tow389887.center 0)) ++
          [w642662 (t.tow389887.map 0) (t.tow389887.center 0)] :=
      t.w014886 0 w846707
    have w831488 : t.boundary 1 =
        ((s.boundary s.tow389887.length).map
            (fun D => D.comap t.tow389887.isoZero.hom)).map
            (w138317 (t.tow389887.map 0) (t.tow389887.center 0)) ++
          [w642662 (t.tow389887.map 0) (t.tow389887.center 0)] := by
      rw [hbs, t.boundary_zero]
    have hb1 := w094177 hinv (t.tow389887.map 0) t.tow389887.isoZero
      (t.tow389887.center 0) (s.boundary s.tow389887.length) (t.boundary 1) w831488
    rw [w217828 s t,
      w383546 s t (le_refl s.tow389887.length),
      w207260 s t, w800260 s t,
      ← Category.assoc (t.tow389887.map 0) t.tow389887.isoZero.hom]
    exact w436687 (w673772 s t)
      (w570400 s t (le_refl s.tow389887.length))
      (t.tow389887.map 0 ≫ t.tow389887.isoZero.hom)
      ((t.tow389887.center 0).comap t.tow389887.isoZero.inv)
      (s.boundary s.tow389887.length) (t.boundary 1) hb1
  · have hlt : i - s.tow389887.length < t.tow389887.length := by omega
    have hsucc : s.tow389887.length < i + 1 := by omega
    have hidx : i + 1 - s.tow389887.length = i - s.tow389887.length + 1 := by omega
    rw [w244785 s t hsucc, w244785 s t h,
      w020483 s t h, w375188 s t h,
      w206827 (A := (s.w978381 t).obj (i + 1))
        (F := t.tow389887.obj) t.boundary
        (i + 1 - s.tow389887.length) (i - s.tow389887.length + 1) hidx
        (w545773 s t hsucc) (w775519 s t h)]
    exact w436687 (w775519 s                                      t h)
      (w545773 s t h) (t.tow389887.map (i - s.tow389887.length))
      (t.tow389887.center (i - s.tow389887.length))
      (t.boundary (i - s.tow389887.length))
      (t.boundary (i - s.tow389887.length + 1))
      (t.w014886 (i - s.tow389887.length) hlt)

def v986445 (hinv : w863653.{u}) : w519411 p I m E where
  tow389887 := s.w978381 t
  proj := s.w742456 t
  proj_zero := w551666 s t
  w375097 := w009426 s t
  ideal := s.w569500 t
  boundary := s.w331494 t
  w263128 := w235630 s t
  boundary_zero := w009055 s t
  w425098 := fun i hi => w251776 s t hinv i hi
  w402044 := fun i hi => w957113 s t hinv i hi
  w164846 := fun i hi => w224394 s t hinv i hi
  w723795 := fun i hi => w693427 s t hinv i hi
  w014886 := fun i hi => w755534 s t hinv i hi

@[simp]
theorem w186791 (hinv : w863653.{u}) :
    (s.v986445 t hinv).tow389887 = s.w978381 t := rfl

@[simp]
theorem w811290 (hinv : w863653.{u}) :
    (s.v986445 t hinv).tow389887.length =
      s.tow389887.length + t.tow389887.length := rfl

@[simp]
theorem w968825 (hinv : w863653.{u}) :
    (s.v986445 t hinv).w134221.tow129261.length =
      s.tow389887.length + t.tow389887.length := rfl

theorem w361930 (hinv : w863653.{u}) (i : ℕ) :
    (s.v986445 t hinv).proj i = s.w742456 t i := rfl

theorem w956625 (hinv : w863653.{u}) (i : ℕ) :
    (s.v986445 t hinv).ideal i = s.w569500 t i := rfl

theorem w012705 (hinv : w863653.{u}) (i : ℕ) :
    (s.v986445 t hinv).boundary i = s.w331494 t i := rfl

theorem w010241 (hinv : w863653.{u}) {i : ℕ} (h : i ≤ s.tow389887.length) :
    (s.v986445 t hinv).tow389887.obj i = s.tow389887.obj i :=
  w570400 s t h

theorem w137267 (hinv : w863653.{u}) {i : ℕ} (h : s.tow389887.length < i) :
    (s.v986445 t hinv).tow389887.obj i =
      t.tow389887.obj (i - s.tow389887.length) :=
  w545773 s t h

theorem w653327 (hinv : w863653.{u}) (h : 0 < t.tow389887.length) :
    (s.v986445 t hinv).tow389887.obj
        (s.tow389887.length + t.tow389887.length) =
      t.tow389887.obj t.tow389887.length :=
  w359341 s t h

theorem w939334 (hinv : w863653.{u}) (h : 0 < t.tow389887.length) :
    (s.v986445 t hinv).ideal (s.tow389887.length + t.tow389887.length) =
      (t.ideal t.tow389887.length).comap (eqToHom (w359341 s t h)) := by
  have hgt : s.tow389887.length < s.tow389887.length + t.tow389887.length := by omega
  have key : s.w569500 t (s.tow389887.length + t.tow389887.length) =
      (t.ideal t.tow389887.length).comap (eqToHom (w359341 s t h)) := by
    rw [w730339 s t hgt]
    exact w854803 (fun n => t.tow389887.obj n)
      (fun n => t.ideal n) (by omega) (w545773 s t hgt)
      (w359341 s t h)
  exact key

theorem w226688 (hinv : w863653.{u}) (h : 0 < t.tow389887.length) :
    (s.v986445 t hinv).boundary (s.tow389887.length + t.tow389887.length) =
      (t.boundary t.tow389887.length).map
        (fun D => D.comap (eqToHom (w359341 s t h))) := by
  have hgt : s.tow389887.length < s.tow389887.length + t.tow389887.length := by omega
  show s.w331494 t (s.tow389887.length + t.tow389887.length) =
      (t.boundary t.tow389887.length).map
        (fun D => D.comap (eqToHom (w359341 s t h)))
  refine (w244785 s t hgt).trans ?_
  exact w206827
    (A := (s.w978381 t).obj (s.tow389887.length + t.tow389887.length))
    (F := fun n => t.tow389887.obj n) (fun n => t.boundary n)
    (s.tow389887.length + t.tow389887.length - s.tow389887.length)
    t.tow389887.length (by omega)
    (w545773 s t hgt) (w359341 s t h)

end w519411

end w947660

end
