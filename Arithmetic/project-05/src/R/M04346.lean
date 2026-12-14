import Mathlib
import R.M25534
import R.M98547
import R.M29553
import R.M20108
import R.M55916
import R.M04576
import R.M17658
import R.M91027
import R.M49707
import R.M10244
import R.M06201
import R.M37205
import R.M41112
import R.M72912
import R.M28420
import R.M99844
import R.M81764
import R.M03391
import R.M77298
import R.M16430
import R.M93968
import R.M37445
import R.M42939
import R.M20838
import R.M63390
import R.M81686
import R.M85715
import R.M88987
import R.M07460
import R.M04054
import R.M49967
import R.M19847
import R.M99152
import R.M25883
import R.M94005
import R.M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace w947660

theorem w850997 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : w519411 p I m E) (i : ℕ) :
    s.w134221.tow129261.w011900 i = s.proj i :=
  (s.w850957 i).symm

theorem w249665 (F : w015599.{u})
    {k₁ k₂ : Type u} [Field k₁] [Field k₂] {B Q : Scheme.{u}}
    (pB : B ⟶ Spec (CommRingCat.of k₁)) (w378386 : B.IdealSheafData) (w734432 : ℕ)
    (EB : List B.IdealSheafData) (q : Q ⟶ B)
    (w261217 w922929 : Q ⟶ Spec (CommRingCat.of k₂)) (w717728 w996772 : Q.IdealSheafData) (w760170 w074003 : ℕ)
    (w342381 w517377 : List Q.IdealSheafData)
    (hp : w261217 = w922929) (hI : w717728 = w996772) (hm : w760170 = w074003) (hE : w342381 = w517377)
    (h : w543961 q (F (w933046.mk k₂ Q w261217 w717728 w760170 w342381)).tow129261
        (F (w933046.mk k₁ B pB w378386 w734432 EB)).tow129261) :
    w543961 q (F (w933046.mk k₂ Q w922929 w996772 w074003 w517377)).tow129261
      (F (w933046.mk k₁ B pB w378386 w734432 EB)).tow129261 := by
  subst hp
  subst hI
  subst hm
  subst hE
  exact h

theorem w267252 {k : Type u} [Field k] {X : Scheme.{u}}
    (p₁ p₂ : X ⟶ Spec (CommRingCat.of k)) (I₁ I₂ : X.IdealSheafData) (m₁ m₂ : ℕ)
    (E₁ E₂ : List X.IdealSheafData)
    (hp : p₁ = p₂) (hI : I₁ = I₂) (hm : m₁ = m₂) (hE : E₁ = E₂)
    (h : w067216.w006461 (w933046.mk k X p₁ I₁ m₁ E₁)) :
    w067216.w006461 (w933046.mk k X p₂ I₂ m₂ E₂) := by
  subst hp
  subst hI
  subst hm
  subst hE
  exact h

theorem w389887.w249280 {X : Scheme.{u}} (s : w129261 X) :
    (w389887.w572565 s).v751272.length = s.length := by
  rw [w389887.w390034]
  rfl

private theorem w975610 {X : Scheme.{u}} (s : w129261 X) (j : ℕ) :
    (w389887.w572565 s).v751272.v482225 j = s.v482225 j :=
  (w389887.w482395 _ j).trans (w389887.w311909 s j)

private theorem w860311 {X : Scheme.{u}} (s : w129261 X) {j : ℕ}
    (hj : j ≤ (w389887.w572565 s).v751272.length) : j ≤ s.length := by
  rw [w389887.w249280] at hj
  exact hj

private theorem w767411 {X : Scheme.{u}} (s : w129261 X) {j : ℕ}
    (hj : j ≤ s.length) : j ≤ (w389887.w572565 s).v751272.length := by
  rw [w389887.w249280]
  exact hj

theorem w389887.w774455 {X : Scheme.{u}} (t : w129261 X) (j : ℕ) :
    (w389887.w572565 t).v751272.w011900 j = t.w011900 j :=
  (w389887.w553969 (w389887.w572565 t) j).trans (w389887.w293577 t j)

namespace w648944

variable {X X' : Scheme.{u}} {φ : X' ⟶ X} {s' : w129261 X'} {s : w129261 X}

private def w258303 (c : w648944 φ s' s) (j : ℕ)
    (hj : j ≤ (w389887.w572565 s').v751272.length) :
    (w389887.w572565 s').v751272.v482225 j ⟶ (w389887.w572565 s).v751272.v482225 (c.idx j) :=
  eqToHom (w975610 s' j) ≫ c.map j (w860311 s' hj) ≫
    eqToHom (w975610 s (c.idx j)).symm

private theorem w989029 (c : w648944 φ s' s) :
    c.idx (w389887.w572565 s').v751272.length = (w389887.w572565 s).v751272.length := by
  rw [w389887.w249280 s', w389887.w249280 s]
  exact c.w042116

private theorem w249656 (c : w648944 φ s' s) :
    ∀ j : ℕ, j < (w389887.w572565 s').v751272.length →
      c.idx j < (w389887.w572565 s).v751272.length := by
  intro j hj
  rw [w389887.w249280] at hj
  rw [w389887.w249280]
  exact c.w385908 j hj

private theorem w393424 (c : w648944 φ s' s) :
    ∀ j : ℕ, j < (w389887.w572565 s').v751272.length → c.idx j < c.idx (j + 1) := by
  intro j hj
  rw [w389887.w249280] at hj
  exact c.w521986 j hj

private theorem w494416 (c : w648944 φ s' s) (j : ℕ)
    (hj : j ≤ (w389887.w572565 s').v751272.length) :
    w258303 c j hj = c.map j (w860311 s' hj) := by
  show 𝟙 (s'.v482225 j) ≫ c.map j (w860311 s' hj) ≫ 𝟙 (s.v482225 (c.idx j))
      = c.map j (w860311 s' hj)
  exact (Category.id_comp _).trans (Category.comp_id _)

private theorem w044851 {A B C D : Scheme.{u}} {f f' : A ⟶ B} {g g' : A ⟶ C}
    {h h' : B ⟶ D} {k k' : C ⟶ D} (hf : f = f') (hg : g = g') (hh : h = h') (hk : k = k')
    (H : IsPullback f g h k) : IsPullback f' g' h' k' := by
  subst hf
  subst hg
  subst hh
  subst hk
  exact H

private theorem w655839 (c : w648944 φ s' s) :
    ∀ (j : ℕ) (hj : j ≤ (w389887.w572565 s').v751272.length),
      IsPullback (w258303 c j hj) ((w389887.w572565 s').v751272.w011900 j)
        ((w389887.w572565 s).v751272.w011900 (c.idx j)) φ := by
  intro j hj
  exact w044851 (w494416 c j hj).symm
    (w389887.w774455 s' j).symm
    (w389887.w774455 s (c.idx j)).symm rfl
    (c.isPullback j (w860311 s' hj))

private theorem w722690 {W : Scheme.{u}} (t : w129261 W) {i i' : ℕ}
    (h : i ≤ i') : (w389887.w572565 t).v105279 h = t.v105279 h := by
  induction h with
  | refl =>
      have e1 : (w389887.w572565 t).v105279 (le_refl i) = 𝟙 ((w389887.w572565 t).obj i) := by
        rw [w389887.w206739]
      have e2 : t.v105279 (le_refl i) = 𝟙 (t.v482225 i) := by
        rw [w129261.w841421]
      exact e1.trans e2.symm
  | @step m hm ih =>
      have w428092 : (w389887.w572565 t).v105279 (Nat.le_succ m) = t.w058096 m :=
        (w389887.w855945 (w389887.w572565 t) m).trans (w389887.w488157 t m)
      have h1 : (w389887.w572565 t).v105279 (Nat.le_trans hm (Nat.le_succ m))
          = (w389887.w572565 t).v105279 (Nat.le_succ m) ≫ (w389887.w572565 t).v105279 hm :=
        (w389887.v966372 (w389887.w572565 t) hm (Nat.le_succ m)).symm
      have w536068 : (w389887.w572565 t).v105279 (Nat.le_succ m) ≫ (w389887.w572565 t).v105279 hm
          = t.w058096 m ≫ (w389887.w572565 t).v105279 hm :=
        congrArg (fun f : t.v482225 (m + 1) ⟶ t.v482225 m => f ≫ (w389887.w572565 t).v105279 hm) w428092
      have h2b : t.w058096 m ≫ (w389887.w572565 t).v105279 hm
          = t.w058096 m ≫ t.v105279 hm :=
        congrArg (fun g : t.v482225 m ⟶ t.v482225 i => t.w058096 m ≫ g) ih
      have h3 : t.w058096 m ≫ t.v105279 hm = t.v105279 (Nat.le_trans hm (Nat.le_succ m)) := by
        rw [w129261.w576399]
        exact w129261.w579160 t hm (Nat.le_succ m)
      exact h1.trans (w536068.trans (h2b.trans h3))

private theorem w032769 {W : Scheme.{u}} (t : w129261 W) {i i' : ℕ}
    (h : i ≤ i') : (w389887.w572565 t).v751272.v105279 h = t.v105279 h :=
  (w389887.w969356 (w389887.w572565 t) h).trans (w722690 t h)

private theorem w316505 {W : Scheme.{u}} (t : w129261 W) (i : ℕ) :
    (w389887.w572565 t).v751272.w058096 i = t.w058096 i :=
  (w129261.w576399 ((w389887.w572565 t).v751272) i).trans
    ((w032769 t (Nat.le_succ i)).trans
      (w129261.w576399 t i).symm)

private theorem w793781 (c : w648944 φ s' s) :
    ∀ (j : ℕ) (hj : j < (w389887.w572565 s').v751272.length),
      (w389887.w572565 s').v751272.w058096 j ≫ w258303 c j (le_of_lt hj) =
        w258303 c (j + 1) hj ≫
          (w389887.w572565 s).v751272.v105279 (le_of_lt (w393424 c j hj)) := by
  intro j hj
  have hlt : j < s'.length := by
    have h := hj
    rw [w389887.w249280] at h
    exact h
  rw [w494416 c j (le_of_lt hj), w494416 c (j + 1) hj,
    w316505, w032769]
  exact c.step j hlt

private theorem w028242 {A B : Scheme.{u}} (hA : A = A) (hB : B = B)
    (f : A ⟶ B) : eqToHom hA ≫ f ≫ eqToHom hB = f := by
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private theorem w311620 (c : w648944 φ s' s) :
    ∀ (j : ℕ) (hj : j < (w389887.w572565 s').v751272.length),
      (w389887.w572565 s').v751272.center j =
        ((w389887.w572565 s).v751272.center (c.idx j)).comap (w258303 c j (le_of_lt hj)) := by
  intro j hj
  have hj' : j < s'.length := lt_of_lt_of_le hj (le_of_eq (w389887.w249280 s'))
  have w428092 : w258303 c j (le_of_lt hj) = c.map j (le_of_lt hj') :=
    w028242 (w975610 s' j) (w975610 s (c.idx j)).symm
      (c.map j (w860311 s' (le_of_lt hj)))
  rw [w428092]
  exact c.w056331 j hj'

private theorem w487795 (c : w648944 φ s' s) :
    ∀ j : ℕ, j < (w389887.w572565 s').v751272.length →
      (w389887.w572565 s').v751272.center j ≠ ⊤ := by
  intro j hj
  have hj' : j < s'.length := lt_of_lt_of_le hj (le_of_eq (w389887.w249280 s'))
  exact c.w263337 j hj'

private theorem w733620 (c : w648944 φ s' s) :
    ∀ i : ℕ, i < (w389887.w572565 s).v751272.length →
      (∀ j : ℕ, j < (w389887.w572565 s').v751272.length → c.idx j ≠ i) →
      ∀ z : ↥((w389887.w572565 s).v751272.v482225 i),
        z ∈ ((w389887.w572565 s).v751272.center i).support →
        ∀ x' : ↥X', φ.base x' ≠ ((w389887.w572565 s).v751272.w011900 i).base z := by
  intro i hi w779270 z hz x'
  have hi' : i < s.length := by
    rw [w389887.w249280] at hi
    exact hi
  have w206066 : ∀ j : ℕ, j < s'.length → c.idx j ≠ i := by
    intro j hj
    refine w779270 j ?_
    rw [w389887.w249280]
    exact hj
  have h := c.omitted i hi' w206066 z hz x'
  rw [w389887.w774455 s i]
  exact h

def tov999155 (c : w648944 φ s' s) :
    w648944 φ (w389887.w572565 s').v751272 (w389887.w572565 s).v751272 where
  idx := c.idx
  map := w258303 c
  w042116 := w989029 c
  w385908 := w249656 c
  w521986 := w393424 c
  isPullback := w655839 c
  step := w793781 c
  w056331 := w311620 c
  w263337 := w487795 c
  omitted := w733620 c

private def w446875
    (c : w648944 φ (w389887.w572565 s').v751272 (w389887.w572565 s).v751272)
    (j : ℕ) (hj : j ≤ s'.length) : s'.v482225 j ⟶ s.v482225 (c.idx j) :=
  eqToHom (w975610 s' j).symm ≫ c.map j (w767411 s' hj) ≫
    eqToHom (w975610 s (c.idx j))

private theorem w471554
    (c : w648944 φ (w389887.w572565 s').v751272 (w389887.w572565 s).v751272) :
    c.idx s'.length = s.length := by
  have h := c.w042116
  rw [w389887.w249280 s', w389887.w249280 s] at h
  exact h

private theorem w054559
    (c : w648944 φ (w389887.w572565 s').v751272 (w389887.w572565 s).v751272) :
    ∀ j : ℕ, j < s'.length → c.idx j < s.length := by
  intro j hj
  have hj' : j < (w389887.w572565 s').v751272.length := by
    rw [w389887.w249280]
    exact hj
  have h := c.w385908 j hj'
  rw [w389887.w249280] at h
  exact h

private theorem w561378
    (c : w648944 φ (w389887.w572565 s').v751272 (w389887.w572565 s).v751272) :
    ∀ j : ℕ, j < s'.length → c.idx j < c.idx (j + 1) := by
  intro j hj
  refine c.w521986 j ?_
  rw [w389887.w249280]
  exact hj

private theorem w940906
    (c : w648944 φ (w389887.w572565 s').v751272 (w389887.w572565 s).v751272)
    (j : ℕ) (hj : j ≤ s'.length) :
    w446875 c j hj = c.map j (w767411 s' hj) :=
  w028242 (w975610 s' j).symm (w975610 s (c.idx j))
    (c.map j (w767411 s' hj))

private theorem w345142
    (c : w648944 φ (w389887.w572565 s').v751272 (w389887.w572565 s).v751272) :
    ∀ (j : ℕ) (hj : j ≤ s'.length),
      IsPullback (w446875 c j hj) (s'.w011900 j) (s.w011900 (c.idx j)) φ := by
  intro j hj
  exact w044851 (w940906 c j hj).symm (w389887.w774455 s' j)
    (w389887.w774455 s (c.idx j)) rfl
    (c.isPullback j (w767411 s' hj))

private theorem w597274
    (c : w648944 φ (w389887.w572565 s').v751272 (w389887.w572565 s).v751272) :
    ∀ (j : ℕ) (hj : j < s'.length),
      s'.w058096 j ≫ w446875 c j (le_of_lt hj) =
        w446875 c (j + 1) hj ≫ s.v105279 (le_of_lt (w561378 c j hj)) := by
  intro j hj
  have hj' : j < (w389887.w572565 s').v751272.length := by
    rw [w389887.w249280]
    exact hj
  have key := c.step j hj'
  rw [w316505, w032769] at key
  rw [w940906 c j (le_of_lt hj), w940906 c (j + 1) hj]
  exact key

private theorem w525162
    (c : w648944 φ (w389887.w572565 s').v751272 (w389887.w572565 s).v751272) :
    ∀ (j : ℕ) (hj : j < s'.length),
      s'.center j = (s.center (c.idx j)).comap (w446875 c j (le_of_lt hj)) := by
  intro j hj
  have hj' : j < (w389887.w572565 s').v751272.length := by
    rw [w389887.w249280]
    exact hj
  have w428092 : w446875 c j (le_of_lt hj) = c.map j (le_of_lt hj') :=
    w028242 (w975610 s' j).symm (w975610 s (c.idx j))
      (c.map j (w767411 s' (le_of_lt hj)))
  rw [w428092]
  exact c.w056331 j hj'

private theorem w710539
    (c : w648944 φ (w389887.w572565 s').v751272 (w389887.w572565 s).v751272) :
    ∀ j : ℕ, j < s'.length → s'.center j ≠ ⊤ := by
  intro j hj
  have hj' : j < (w389887.w572565 s').v751272.length := by
    rw [w389887.w249280]
    exact hj
  exact c.w263337 j hj'

private theorem w409095
    (c : w648944 φ (w389887.w572565 s').v751272 (w389887.w572565 s).v751272) :
    ∀ i : ℕ, i < s.length → (∀ j : ℕ, j < s'.length → c.idx j ≠ i) →
      ∀ z : ↥(s.v482225 i), z ∈ (s.center i).support →
        ∀ x' : ↥X', φ.base x' ≠ (s.w011900 i).base z := by
  intro i hi w779270 z hz x'
  have hi' : i < (w389887.w572565 s).v751272.length := by
    rw [w389887.w249280]
    exact hi
  have w206066 : ∀ j : ℕ, j < (w389887.w572565 s').v751272.length → c.idx j ≠ i := by
    intro j hj
    refine w779270 j ?_
    rw [w389887.w249280] at hj
    exact hj
  have h := c.omitted i hi' w206066 z hz x'
  rw [w389887.w774455 s i] at h
  exact h

def w134502 (c : w648944 φ (w389887.w572565 s').v751272 (w389887.w572565 s).v751272) :
    w648944 φ s' s where
  idx := c.idx
  map := w446875 c
  w042116 := w471554 c
  w385908 := w054559 c
  w521986 := w561378 c
  isPullback := w345142 c
  step := w597274 c
  w056331 := w525162 c
  w263337 := w710539 c
  omitted := w409095 c

end w648944

end w947660

end
