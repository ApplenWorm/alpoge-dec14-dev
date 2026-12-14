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
import R.M04346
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

private def w263478 {T : w933046.{u}} {Y : Scheme.{u}} (g : Y ⟶ T.scheme)
    (hT : T.v225906) : w424359 T g where
  w916324 := T.scheme
  w137512 := Y
  w057773 := 𝟙 T.scheme
  w011900 := T.w011900
  ideal := T.ideal
  mult := T.mult
  boundary := T.boundary
  left := g
  top := 𝟙 Y
  w697370 := Category.id_comp T.w011900
  dim_le := le_rfl
  isPullback := (IsPullback.of_horiz_isIso ⟨by simp⟩).flip
  valid := hT

theorem w739488 (hinv : w863653.{u}) (F : w015599.{u}) (n : ℕ)
    (T : w933046.{u}) (hT : T.v225906) {Y : Scheme.{u}} (g : Y ⟶ T.scheme)
    (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (hbc : w723206 hinv F n T g k' q)
    (A : T.scheme.IdealSheafData) (y : ↥Y) :
    w900427 (A.comap g) y = w900427 A (g.base y) :=
  w424359.w377838 (w263478 g hT) hT hbc.order A y

theorem w198142 (hinv : w863653.{u})
    (F : w015599.{u}) (n : ℕ) (T : w933046.{u}) (hT : T.v225906)
    {Y : Scheme.{u}} (g : Y ⟶ T.scheme) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (hbc : w723206 hinv F n T g k' q)
    (h : w185976 T.ideal T.mult = ∅) :
    w185976 (T.ideal.comap g) T.mult = ∅ := by
  refine Set.eq_empty_of_subset_empty ?_
  intro y hy
  have hy' := (w995370 (T.ideal.comap g) T.mult y).1 hy
  rw [w739488 hinv F n T hT g k' q hbc T.ideal y] at hy'
  have hmem := (w995370 T.ideal T.mult _).2 hy'
  rw [h] at hmem
  simp only [Set.mem_empty_iff_false] at hmem

private theorem w707073 (T : w933046.{u}) (s : T.v623521) (i : ℕ) :
    T.v538031 s i =
      w933046.mk T.base (s.v482225 i) (s.w011900 i ≫ T.w011900) (s.ideal i) T.mult
        (s.boundary i) := rfl

theorem w565862.w870317 (w575453 : w565862.{u})
    (T : w933046.{u}) (hT : T.v225906)
    (s : w519411 T.w011900 T.ideal T.mult T.boundary) :
    w217395 (s.obj s.length) ≤ T.dim :=
  w575453.w031506 T hT s.w134221 s.length le_rfl

theorem w565862.w588117 (w575453 : w565862.{u}) (T : w933046.{u})
    (hT : T.v225906) (s : w519411 T.w011900 T.ideal T.mult T.boundary) :
    (w933046.mk T.base (s.obj s.length) (s.proj s.length ≫ T.w011900)
      (s.ideal s.length) T.mult (s.boundary s.length)).v225906 := by
  have h := w575453.w857543 T hT s.w134221 s.length le_rfl
  rw [w707073 T s.w134221 s.length,
    w850997 s s.length] at h
  exact h

private theorem w706285 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I₁ I₂ : X.IdealSheafData} {m₁ m₂ : ℕ}
    {E : List X.IdealSheafData} (hI : I₁ = I₂) (hm : m₁ = m₂)
    (h : (w933046.mk k X p I₁ m₁ E).v225906) : (w933046.mk k X p I₂ m₂ E).v225906 := by
  subst hI
  subst hm
  exact h

def w648944.w360634 {T T' : w933046.{u}} (g : T'.scheme ⟶ T.scheme)
    (s : w519411 T.w011900 T.ideal T.mult T.boundary)
    (s' : w519411 T'.w011900 T'.ideal T'.mult T'.boundary)
    (c : w648944 g s'.w134221.tow129261 s.w134221.tow129261)
    (hdim : w217395 (s.obj s.length) ≤ T.dim)
    (w107972 : (w933046.mk T.base (s.obj s.length) (s.proj s.length ≫ T.w011900)
      (s.ideal s.length) T.mult (s.boundary s.length)).v225906) :
    w424359 T g where
  w916324 := s.obj s.length
  w137512 := s'.obj s'.length
  w057773 := s.proj s.length
  w011900 := s.proj s.length ≫ T.w011900
  ideal := s.ideal s.length
  mult := T.mult
  boundary := s.boundary s.length
  left := c.v387898
  top := s'.proj s'.length
  w697370 := rfl
  dim_le := hdim
  isPullback := by
    have h := c.w387715
    rwa [w850997, w850997] at h
  valid := w107972

theorem w838244 (hG : w649854.{u}) (hinv : w863653.{u})
    (n : ℕ) (A : w015599.{u}) (T T' : w933046.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.v225906) (hT' : T'.v225906) (w131722 : T.dim ≤ n) (w394587 : T'.dim ≤ n)
    (w098827 : T'.mult = T.mult) (w080744 : T'.ideal = T.ideal.comap g)
    (w174395 : w933046.w189128 T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : w723206 hinv A n T g T'.base T'.w011900)
    (s : w519411 T.w011900 T.ideal T.mult T.boundary)
    (s' : w519411 T'.w011900 T'.ideal T'.mult T'.boundary)
    (c : w648944 g s'.w134221.tow129261 s.w134221.tow129261)
    (w956261 : s'.ideal s'.length = (s.ideal s.length).comap c.v387898)
    (w880685 : w933046.w189128 (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.v387898)) :
    w679905 T' s' = (w679905 T s).comap c.v387898 := by
  have w575453 := hG.w657666
  have w544281 := w565862.w870317 w575453 T hT s
  have w333117 := w565862.w588117 w575453 T hT s
  have w011392 := w565862.w588117 w575453 T' hT' s'
  have w823993 := w706285 w956261 w098827 w011392
  have w137697 := hbc.w924910 (w648944.w360634 g s s' c w544281 w333117)
    (s'.boundary s'.length) w880685.symm w823993
  have h0 : w679905 T' s' = w610157 (s'.boundary s'.length) (s'.ideal s'.length) :=
    rfl
  have h1 : w679905 T s = w610157 (s.boundary s.length) (s.ideal s.length) := rfl
  rw [h0, h1, w956261]
  exact w137697

theorem w093012 (hG : w649854.{u}) (hinv : w863653.{u})
    (n : ℕ) (A : w015599.{u}) (T T' : w933046.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.v225906) (hT' : T'.v225906) (hdim : T.dim ≤ n) (w005108 : T'.dim ≤ n)
    (w098827 : T'.mult = T.mult) (w547959 : T'.ideal = T.ideal.comap g)
    (w340201 : w933046.w189128 T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : w723206 hinv A n T g T'.base T'.w011900)
    (s : w519411 T.w011900 T.ideal T.mult T.boundary)
    (s' : w519411 T'.w011900 T'.ideal T'.mult T'.boundary)
    (c : w648944 g s'.w134221.tow129261 s.w134221.tow129261)
    (w956261 : s'.ideal s'.length = (s.ideal s.length).comap c.v387898)
    (w880685 : w933046.w189128 (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.v387898)) :
    w568880 T' s' ≤ w568880 T s := by
  have key : w679905 T' s' = (w679905 T s).comap c.v387898 :=
    w838244 hG hinv n A T T' g hT hT' hdim w005108 w098827 w547959
      w340201 hbc s s' c w956261 w880685
  have hvalid : (w933046.mk T.base (s.obj s.length) (s.w134221.w468724 s.length)
      (s.ideal s.length) T.mult (s.boundary s.length)).v225906 :=
    hG.w657666.w857543 T hT s.w134221 s.length le_rfl
  have w472461 : ∀ (J : (s.obj s.length).IdealSheafData) (y : ↥(s'.obj s'.length)),
      w900427 (J.comap c.v387898) y = w900427 J (c.v387898.base y) :=
    hbc.order (s.obj s.length) (s.w134221.tow129261.w011900 s.length)
      (s.w134221.w468724 s.length) (s.ideal s.length) (s.boundary s.length) hvalid
      (w570236.w636240 s.w134221 s.length).symm
      (s'.obj s'.length) c.v387898 (s'.w134221.tow129261.w011900 s'.length)
      c.w387715
  have w137697 : ∀ y : ↥(s'.obj s'.length),
      w900427 (w679905 T' s') y ≤ (w568880 T s : ℕ∞) := by
    intro y
    have h1 : w900427 (w679905 T' s') y
        = w900427 (w679905 T s) (c.v387898.base y) :=
      (congrArg (fun I : (s'.obj s'.length).IdealSheafData => w900427 I y) key).trans
        (w472461 (w679905 T s) y)
    exact le_of_eq_of_le h1
      (w442930 hG hT s (c.v387898.base y))
  show sSup {m : ℕ | ∃ x : ↥(s'.obj s'.length), (m : ℕ∞) ≤ w900427 (w679905 T' s') x}
      ≤ w568880 T s
  refine csSup_le' ?_
  intro m hm
  obtain ⟨y, hy⟩ := hm
  have hcast : (m : ℕ∞) ≤ (w568880 T s : ℕ∞) := hy.trans (w137697 y)
  exact_mod_cast hcast

private theorem w694309 {X : Scheme.{u}} (N : X.IdealSheafData) (S : Set ↥X)
    (K : ℕ) (h : ∀ m : ℕ, ∀ x ∈ S, (m : ℕ∞) ≤ w900427 N x → m ≤ K) :
    w479661 N S ≤ K := by
  unfold w479661
  refine csSup_le' ?_
  intro m hmem
  obtain ⟨x, hx, w978027⟩ := hmem
  exact h m x hx w978027

theorem w887124 (hG : w649854.{u}) (hinv : w863653.{u})
    (n : ℕ) (A : w015599.{u}) (T T' : w933046.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.v225906) (hT' : T'.v225906) (hdim : T.dim ≤ n) (w005108 : T'.dim ≤ n)
    (w098827 : T'.mult = T.mult) (w547959 : T'.ideal = T.ideal.comap g)
    (w340201 : w933046.w189128 T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : w723206 hinv A n T g T'.base T'.w011900)
    (s : w519411 T.w011900 T.ideal T.mult T.boundary)
    (s' : w519411 T'.w011900 T'.ideal T'.mult T'.boundary)
    (c : w648944 g s'.w134221.tow129261 s.w134221.tow129261)
    (w956261 : s'.ideal s'.length = (s.ideal s.length).comap c.v387898)
    (w880685 : w933046.w189128 (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.v387898)) :
    w735689 T' s' ≤ w735689 T s := by
  have w575453 := hG.w657666
  have w544281 := w565862.w870317 w575453 T hT s
  have w333117 := w565862.w588117 w575453 T hT s
  have w071256 : ∀ (w697665 : (s.obj s.length).IdealSheafData) (y : ↥(s'.obj s'.length)),
      w900427 (w697665.comap c.v387898) y = w900427 w697665 (c.v387898.base y) :=
    fun w697665 y =>
      w424359.w377838 (w648944.w360634 g s s' c w544281 w333117) hT
        hbc.order w697665 y
  have hNM : w679905 T' s' = (w679905 T s).comap c.v387898 :=
    w838244 hG hinv n A T T' g hT hT' hdim w005108 w098827 w547959
      w340201 hbc s s' c w956261 w880685
  have w137697 : w735689 T' s' =
      w479661 (w679905 T' s') (w185976 (s'.ideal s'.length) T'.mult) := rfl
  rw [w137697]
  refine w694309 _ _ _ ?_
  intro m x' hx' hm
  have hEq1 : w900427 (s'.ideal s'.length) x' = w900427 (s.ideal s.length) (c.v387898.base x') :=
    (congrArg (fun I => w900427 I x') w956261).trans (w071256 (s.ideal s.length) x')
  have w012235 : w900427 (w679905 T' s') x'
      = w900427 (w679905 T s) (c.v387898.base x') :=
    (congrArg (fun I => w900427 I x') hNM).trans (w071256 (w679905 T s) x')
  have h1 : ((T'.mult : ℕ) : ℕ∞) ≤ w900427 (s'.ideal s'.length) x' :=
    (w995370 _ _ _).1 hx'
  have w308635 : ((T.mult : ℕ) : ℕ∞) = ((T'.mult : ℕ) : ℕ∞) := by rw [w098827]
  have h3 : ((T.mult : ℕ) : ℕ∞) ≤ w900427 (s.ideal s.length) (c.v387898.base x') :=
    w308635.trans_le (h1.trans_eq hEq1)
  have w940419 : c.v387898.base x' ∈ w185976 (s.ideal s.length) T.mult :=
    (w995370 _ _ _).2 h3
  have hle := w900895 hG hT s (c.v387898.base x') w940419
  have hfin : ((m : ℕ) : ℕ∞) ≤ ((w735689 T s : ℕ) : ℕ∞) := (hm.trans_eq w012235).trans hle
  exact_mod_cast hfin

private theorem w922728 {X : Scheme.{u}} (N : X.IdealSheafData)
    (x₀ : ↥X)
    (hbound : ∀ x : ↥X,
      w900427 N x ≤ ((sSup {m : ℕ | ∃ y : ↥X, (m : ℕ∞) ≤ w900427 N y} : ℕ) : ℕ∞)) :
    (w185976 N (sSup {m : ℕ | ∃ y : ↥X, (m : ℕ∞) ≤ w900427 N y})).Nonempty := by
  have w713276 : {m : ℕ | ∃ y : ↥X, (m : ℕ∞) ≤ w900427 N y}.Nonempty := by
    refine ⟨0, x₀, ?_⟩
    simp
  have hbdd : BddAbove {m : ℕ | ∃ y : ↥X, (m : ℕ∞) ≤ w900427 N y} := by
    refine ⟨sSup {m : ℕ | ∃ y : ↥X, (m : ℕ∞) ≤ w900427 N y}, ?_⟩
    intro m hm
    obtain ⟨y, hy⟩ := hm
    have h := hy.trans (hbound y)
    exact_mod_cast h
  obtain ⟨y, hy⟩ := Nat.sSup_mem w713276 hbdd
  exact ⟨y, (w995370 N _ y).2 hy⟩

theorem w257882 (hG : w649854.{u}) (hinv : w863653.{u})
    (n : ℕ) (A : w015599.{u}) (T T' : w933046.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.v225906) (hT' : T'.v225906) (hdim : T.dim ≤ n) (w005108 : T'.dim ≤ n)
    (w098827 : T'.mult = T.mult) (w547959 : T'.ideal = T.ideal.comap g)
    (w340201 : w933046.w189128 T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : w723206 hinv A n T g T'.base T'.w011900)
    (s : w519411 T.w011900 T.ideal T.mult T.boundary)
    (s' : w519411 T'.w011900 T'.ideal T'.mult T'.boundary)
    (c : w648944 g s'.w134221.tow129261 s.w134221.tow129261)
    (w956261 : s'.ideal s'.length = (s.ideal s.length).comap c.v387898)
    (w880685 : w933046.w189128 (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.v387898))
    (hcont : w730499 T' s') : w730499 T s := by
  have hle : w568880 T' s' ≤ w568880 T s :=
    w093012 hG hinv n A T T' g hT hT' hdim w005108 w098827 w547959 w340201 hbc s s'
      c w956261 w880685
  unfold w730499 at hcont ⊢
  obtain ⟨h1, h2⟩ := hcont
  obtain ⟨x', -⟩ := h2
  rw [w098827] at h1
  refine ⟨le_trans h1 hle, ?_⟩
  have hbound : ∀ x : ↥(s.obj s.length),
      w900427 (w679905 T s) x ≤ ((w568880 T s : ℕ) : ℕ∞) :=
    fun x => w442930 hG hT s x
  exact w922728 (w679905 T s) (c.v387898.base x') hbound

theorem w029937 (hG : w649854.{u}) (hinv : w863653.{u})
    (n : ℕ) (A : w015599.{u}) (T T' : w933046.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.v225906) (hT' : T'.v225906) (hdim : T.dim ≤ n) (w005108 : T'.dim ≤ n)
    (w098827 : T'.mult = T.mult) (w547959 : T'.ideal = T.ideal.comap g)
    (w340201 : w933046.w189128 T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : w723206 hinv A n T g T'.base T'.w011900)
    (s : w519411 T.w011900 T.ideal T.mult T.boundary)
    (s' : w519411 T'.w011900 T'.ideal T'.mult T'.boundary)
    (c : w648944 g s'.w134221.tow129261 s.w134221.tow129261)
    (w956261 : s'.ideal s'.length = (s.ideal s.length).comap c.v387898)
    (w880685 : w933046.w189128 (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.v387898))
    (hcont : w383044 T' s') : w383044 T s := by
  have hle : w735689 T' s' ≤ w735689 T s :=
    w887124 hG hinv n A T T' g hT hT' hdim w005108 w098827 w547959 w340201 hbc
      s s' c w956261 w880685
  unfold w383044 at hcont ⊢
  omega

private theorem w046048 {A B : Scheme.{u}} (f : A ⟶ B) (N J : B.IdealSheafData)
    (a b : ℕ) : (N ^ a ⊔ J ^ b).comap f = (N.comap f) ^ a ⊔ (J.comap f) ^ b := by
  simp only [Scheme.IdealSheafData.comap_sup, Scheme.IdealSheafData.w074049]

private theorem w387722 {A B : Scheme.{u}} (f : A ⟶ B)
    (N₁ N₂ : B.IdealSheafData) (M₁ M₂ : A.IdealSheafData) (a a' b b' : ℕ)
    (h₁ : M₁ = N₁.comap f) (h₂ : M₂ = N₂.comap f) (ha : a = a') (hb : b = b') :
    M₁ ^ a ⊔ M₂ ^ b = (N₁ ^ a' ⊔ N₂ ^ b').comap f := by
  subst h₁
  subst h₂
  subst ha
  subst hb
  exact (w046048 f N₁ N₂ _ _).symm

theorem w623703 (hG : w649854.{u}) (hinv : w863653.{u})
    (n : ℕ) (A : w015599.{u}) (T T' : w933046.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.v225906) (hT' : T'.v225906) (hdim : T.dim ≤ n) (w005108 : T'.dim ≤ n)
    (w098827 : T'.mult = T.mult) (w547959 : T'.ideal = T.ideal.comap g)
    (w340201 : w933046.w189128 T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : w723206 hinv A n T g T'.base T'.w011900)
    (s : w519411 T.w011900 T.ideal T.mult T.boundary)
    (s' : w519411 T'.w011900 T'.ideal T'.mult T'.boundary)
    (c : w648944 g s'.w134221.tow129261 s.w134221.tow129261)
    (w956261 : s'.ideal s'.length = (s.ideal s.length).comap c.v387898)
    (w880685 : w933046.w189128 (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.v387898))
    (w197954 : w735689 T' s' = w735689 T s) :
    w461359 T' s' = (w461359 T s).comap c.v387898 := by
  have hNM := w838244 hG hinv n A T T' g hT hT' hdim w005108
    w098827 w547959 w340201 hbc s s' c w956261 w880685
  unfold w461359
  exact w387722 _ _ _ _ _ T'.mult T.mult (w735689 T' s') (w735689 T s)
    hNM w956261 w098827 w197954

private theorem w641239 (hinv : w863653.{u})
    (T : w933046.{u}) (rc : (S : w933046.{u}) → S.dim ≤ T.dim → S.v623521)
    (s : w519411 T.w011900 T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (hd : (w414024 T s J μ).dim ≤ T.dim)
    (h : w130758 s J μ (rc (w414024 T s J μ) hd) = none) :
    w562648 hinv T rc s J μ = s := by
  have h1 : w562648 hinv T rc s J μ = w084874 hinv s J μ (rc (w414024 T s J μ) hd) := by
    unfold w562648
    exact dif_pos hd
  rw [h1]
  unfold w084874
  rw [h]

private theorem w711993 (hinv : w863653.{u})
    (T : w933046.{u}) (rc : (S : w933046.{u}) → S.dim ≤ T.dim → S.v623521)
    (s : w519411 T.w011900 T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (hd : (w414024 T s J μ).dim ≤ T.dim)
    (d : w519411 (s.proj s.length ≫ T.w011900) (s.ideal s.length) T.mult
      (s.boundary s.length))
    (h : w130758 s J μ (rc (w414024 T s J μ) hd) = some d) :
    w562648 hinv T rc s J μ = s.v986445 d hinv := by
  have h1 : w562648 hinv T rc s J μ = w084874 hinv s J μ (rc (w414024 T s J μ) hd) := by
    unfold w562648
    exact dif_pos hd
  rw [h1]
  unfold w084874
  rw [h]

private def w290800 (T T' : w933046.{u}) (g : T'.scheme ⟶ T.scheme)
    (s : w519411 T.w011900 T.ideal T.mult T.boundary)
    (s' : w519411 T'.w011900 T'.ideal T'.mult T'.boundary)
    (c : w648944 g s'.w134221.tow129261 s.w134221.tow129261)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (hdim : w217395 (s.obj s.length) ≤ T.dim)
    (w513829 : (w414024 T s J μ).v225906) :
    w424359 T g where
  w916324 := s.obj s.length
  w137512 := s'.obj s'.length
  w057773 := s.proj s.length
  w011900 := s.proj s.length ≫ T.w011900
  ideal := J
  mult := μ
  boundary := s.boundary s.length
  left := c.v387898
  top := s'.proj s'.length
  w697370 := rfl
  dim_le := hdim
  isPullback := by
    have h := c.w387715
    rwa [w850997, w850997] at h
  valid := w513829

private theorem w485867 {k₁ k₂ : Type u} [Field k₁] [Field k₂]
    {X Y : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k₁)} {q : Y ⟶ Spec (CommRingCat.of k₂)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    {I' : Y.IdealSheafData} {m' : ℕ} {E' : List Y.IdealSheafData}
    (s : w519411 p I m E) (s' : w519411 q I' m' E')
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (K : (s'.obj s'.length).IdealSheafData) (ν : ℕ)
    (f : s'.obj s'.length ⟶ s.obj s.length)
    (σ : w570236 (s.proj s.length ≫ p) J μ (s.boundary s.length))
    (σ' : w570236 (s'.proj s'.length ≫ q) K ν (s'.boundary s'.length))
    (d : w519411 (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length))
    (d' : w519411 (s'.proj s'.length ≫ q) (s'.ideal s'.length) m' (s'.boundary s'.length))
    (w035530 : w130758 s J μ σ = some d) (w839551 : w130758 s' K ν σ' = some d')
    (cc : w648944 f σ'.tow129261 σ.tow129261) :
    Nonempty (w648944 f d'.v751272 d.v751272) := by
  classical
  by_cases hm : (w519411.w673309 σ).w817765 (s.proj s.length ≫ p)
      (s.ideal s.length) m (s.boundary s.length)
  · by_cases hm' : (w519411.w673309 σ').w817765 (s'.proj s'.length ≫ q)
        (s'.ideal s'.length) m' (s'.boundary s'.length)
    · have he : w130758 s J μ σ = some ((w519411.w673309 σ).w796055
          (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length) hm) := by
        unfold w130758
        exact dif_pos hm
      have w681963 : w130758 s' K ν σ' = some ((w519411.w673309 σ').w796055
          (s'.proj s'.length ≫ q) (s'.ideal s'.length) m' (s'.boundary s'.length) hm') := by
        unfold w130758
        exact dif_pos hm'
      have w223204 := Option.some.inj (w035530.symm.trans he)
      have hdd' := Option.some.inj (w839551.symm.trans w681963)
      subst w223204
      subst hdd'
      exact ⟨w648944.tov999155 cc⟩
    · have hnone : w130758 s' K ν σ' = none := by
        unfold w130758
        exact dif_neg hm'
      exact absurd (w839551.symm.trans hnone) (Option.some_ne_none d')
  · have hnone : w130758 s J μ σ = none := by
      unfold w130758
      exact dif_neg hm
    exact absurd (w035530.symm.trans hnone) (Option.some_ne_none d)

theorem w148993 (hG : w649854.{u}) (hinv : w863653.{u})
    (n : ℕ) (A B : w015599.{u}) (w821582 : w398405 (fun d => d ≤ n) A B)
    (T T' : w933046.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.v225906) (hT' : T'.v225906) (w131722 : T.dim ≤ n) (w005108 : T'.dim ≤ n)
    (w010808 : T'.mult = T.mult) (w080744 : T'.ideal = T.ideal.comap g)
    (w174395 : w933046.w189128 T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : w723206 hinv A n T g T'.base T'.w011900)
    (s : w519411 T.w011900 T.ideal T.mult T.boundary)
    (s' : w519411 T'.w011900 T'.ideal T'.mult T'.boundary)
    (c : w648944 g s'.w134221.tow129261 s.w134221.tow129261)
    (w369680 : s'.ideal s'.length = (s.ideal s.length).comap c.v387898)
    (w880685 : w933046.w189128 (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.v387898))
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (w513829 : (w414024 T s J μ).v225906)
    (hJ' : (w414024 T' s' (J.comap c.v387898) μ).v225906)
    (w472461 : ∀ x : ↥(s.obj s.length), w900427 J x ≤ (μ : ℕ∞))
    (w015246 : ∀ (h : (w414024 T s J μ).dim ≤ T.dim)
      (h' : (w414024 T' s' (J.comap c.v387898) μ).dim ≤ T'.dim),
      w130758 s J μ (w726988 T A (w414024 T s J μ) h) = none ↔
        w130758 s' (J.comap c.v387898) μ
          (w726988 T' A (w414024 T' s' (J.comap c.v387898) μ) h') = none) :
    Nonempty (w648944 g
      (w562648 hinv T' (w726988 T' A) s' (J.comap c.v387898) μ).w134221.tow129261
      (w562648 hinv T (w726988 T A) s J μ).w134221.tow129261) := by
  classical
  have w575453 := hG.w657666
  have w544281 : w217395 (s.obj s.length) ≤ T.dim :=
    w565862.w870317 w575453 T hT s
  have w535459 : w217395 (s'.obj s'.length) ≤ T'.dim :=
    w565862.w870317 w575453 T' hT' s'
  have w166472 : w217395 (s'.obj s'.length) ≤ n := le_trans w535459 w005108
  have hd : (w414024 T s J μ).dim ≤ T.dim := w544281
  have hd' : (w414024 T' s' (J.comap c.v387898) μ).dim ≤ T'.dim := w535459
  have hiff := w015246 hd hd'
  cases hq : w130758 s J μ (w726988 T A (w414024 T s J μ) hd) with
  | none =>
      have w423175 : w130758 s' (J.comap c.v387898) μ
          (w726988 T' A (w414024 T' s' (J.comap c.v387898) μ) hd') = none := hiff.mp hq
      rw [w641239 hinv T (w726988 T A) s J μ hd hq,
        w641239 hinv T' (w726988 T' A) s' (J.comap c.v387898) μ hd' w423175]
      exact ⟨c⟩
  | some d =>
      cases hq' : w130758 s' (J.comap c.v387898) μ
          (w726988 T' A (w414024 T' s' (J.comap c.v387898) μ) hd') with
      | none => exact absurd (hq.symm.trans (hiff.mpr hq')) (Option.some_ne_none d)
      | some d' =>
          have w693142 : w543961 c.v387898
              (w726988 T' A (w414024 T' s' (J.comap c.v387898) μ) hd').tow129261
              (w726988 T A (w414024 T s J μ) hd).tow129261 :=
            hbc.rule (w290800 T T' g s s' c J μ w544281 w513829) w472461 (s'.boundary s'.length)
              w880685.symm hJ' w166472
          obtain ⟨cc⟩ := w693142.w469216
          obtain ⟨e⟩ := w485867 s s' J μ (J.comap c.v387898) μ
            c.v387898 (w726988 T A (w414024 T s J μ) hd)
            (w726988 T' A (w414024 T' s' (J.comap c.v387898) μ) hd') d d' hq hq' cc
          rw [w711993 hinv T (w726988 T A) s J μ hd d hq,
            w711993 hinv T' (w726988 T' A) s' (J.comap c.v387898) μ
              hd' d' hq']
          exact (w490613 g s d s' d' hinv c e).w469216

private theorem w415700 {A B C D : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D)
    (a : ↥A) : (f ≫ g ≫ h).base a = h.base (g.base (f.base a)) := rfl

private noncomputable def w146382 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : w519411 p I m E) (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (σ : w570236 (s.proj s.length ≫ p) J μ (s.boundary s.length))
    (hm : (w519411.w673309 σ).w817765 (s.proj s.length ≫ p) (s.ideal s.length) m
      (s.boundary s.length)) :
    w519411 (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length) :=
  (w519411.w673309 σ).w796055 (s.proj s.length ≫ p) (s.ideal s.length) m
    (s.boundary s.length) hm

private theorem w436745 (hG : w649854.{u}) (hinv : w863653.{u})
    (T : w933046.{u})
    (s : w519411 T.w011900 T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ) (w513829 : (w414024 T s J μ).v225906)
    (σ : w570236 (s.proj s.length ≫ T.w011900) J μ (s.boundary s.length))
    (j : ℕ) (hj : j ≤ σ.tow129261.length) (z : ↥(σ.tow129261.v482225 j))
    (hz : z ∈ w185976 (σ.ideal j) μ) :
    (σ.tow129261.w011900 j).base z ∈ w185976 J μ := by
  have w107972 : ∀ l ≤ σ.tow129261.length, ((w414024 T s J μ).v538031 σ l).v225906 := by
    intro l hl
    exact hG.w657666.w857543 (w414024 T s J μ) w513829 σ l hl
  have hsub := w570236.w549749
    (w359120 hG.w657666)
    (w414024 T s J μ) σ w107972 μ le_rfl 0 j (Nat.zero_le j) hj
  have h0 : (σ.tow129261.v105279 (Nat.zero_le j)).base z ∈ w185976 (σ.ideal 0) μ := hsub hz
  rw [σ.w263128, hinv.w193103 σ.tow129261.isoZero J μ] at h0
  have hcomp : (σ.tow129261.w011900 j).base z
      = (σ.tow129261.isoZero.hom).base ((σ.tow129261.v105279 (Nat.zero_le j)).base z) := by
    rw [w129261.w521459]
    simp
  rw [hcomp]
  exact h0

private theorem w865707 (hG : w649854.{u})
    (hinv : w863653.{u}) (T : w933046.{u})
    (s : w519411 T.w011900 T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ) (w513829 : (w414024 T s J μ).v225906)
    (σ : w570236 (s.proj s.length ≫ T.w011900) J μ (s.boundary s.length))
    (hm : (w519411.w673309 σ).w817765 (s.proj s.length ≫ T.w011900)
      (s.ideal s.length) T.mult (s.boundary s.length))
    (i : ℕ) (hi₀ : s.length ≤ i)
    (hi : i < (s.v986445 (w146382 s J μ σ hm) hinv).length)
    (z : ↥((s.v986445 (w146382 s J μ σ hm) hinv).obj i))
    (hz : z ∈ ((s.v986445 (w146382 s J μ σ hm) hinv).center i).support) :
    ∃ x : ↥(s.obj s.length), x ∈ w185976 J μ ∧
      ((s.v986445 (w146382 s J μ σ hm) hinv).proj i).base z = (s.proj s.length).base x := by
  have hdl : (w146382 s J μ σ hm).length = σ.tow129261.length := rfl
  rw [w519411.w811290, hdl] at hi
  have w865572 : ∀ j : ℕ, (w146382 s J μ σ hm).proj j = σ.tow129261.w011900 j := by
    intro j
    refine Eq.trans (w519411.w850957 (w146382 s J μ σ hm) j) ?_
    exact w389887.w774455 σ.tow129261 j
  rcases Nat.eq_or_lt_of_le hi₀ with heq | hlt
  · subst heq
    have w732630 : 0 < σ.tow129261.length := by omega
    have w922698 : z ∈ ((s.w978381 (w146382 s J μ σ hm)).center s.length).support := hz
    rw [w519411.w800260 s (w146382 s J μ σ hm)] at w922698
    have hz2 := AlgebraicGeometry.Scheme.IdealSheafData.w987728.1 w922698
    have hz3 := AlgebraicGeometry.Scheme.IdealSheafData.w987728.1 hz2
    have w188328 : (σ.tow129261.isoZero.inv).base
        ((eqToHom (w519411.w570400 s (w146382 s J μ σ hm)
          (le_refl s.length))).base z) ∈ w185976 (σ.ideal 0) μ :=
      σ.w425098 0 w732630 hz3
    have hx0 := w436745 hG hinv T s J μ w513829 σ 0 (Nat.zero_le _) _ w188328
    refine ⟨(eqToHom (w519411.w570400 s (w146382 s J μ σ hm)
      (le_refl s.length))).base z, ?_, ?_⟩
    · rw [w129261.w019596] at hx0
      have hcan : ∀ u : ↥(s.obj s.length),
          (σ.tow129261.isoZero.hom).base ((σ.tow129261.isoZero.inv).base u) = u := by
        intro u
        simp
      rwa [hcan] at hx0
    · rw [w519411.w361930,
        w519411.w058621 s (w146382 s J μ σ hm) (le_refl s.length)]
      exact AlgebraicGeometry.Scheme.Hom.comp_apply _ _ z
  · have w293437 : i - s.length < σ.tow129261.length := by omega
    have w922698 : z ∈ ((s.w978381 (w146382 s J μ σ         hm)).center i).support := hz
    rw [w519411.w375188 s (w146382                          s J μ σ hm) hlt] at w922698
    have hz2 := AlgebraicGeometry.Scheme.IdealSheafData.w987728.1 w922698
    have hz3 : ((eqToHom (w519411.w545773                   s (w146382 s J μ σ hm)
        hlt)).base z) ∈ w185976 (σ.ideal (i - s.length))    μ :=
      σ.w425098 (i - s.length) w293437 hz2
    have hx0 := w436745 hG hinv T s J                       μ w513829 σ (i - s.length)
      (le_of_lt w293437) _ hz3
    refine ⟨_, hx0, ?_⟩
    rw [w519411.w361930,
      w519411.w078420 s (w146382 s J                        μ σ hm) hlt, w865572]
    exact w415700 _ _ _ z

private theorem w585089 (hG : w649854.{u})
    (hinv : w863653.{u})
    (T T' : w933046.{u}) (g : T'.scheme ⟶ T.scheme) (hT : T.v225906)
    (n : ℕ) (A : w015599.{u})
    (hbc : w723206 hinv A n T g T'.base T'.w011900)
    (s : w519411 T.w011900 T.ideal T.mult T.boundary)
    (s' : w519411 T'.w011900 T'.ideal T'.mult T'.boundary)
    (c : w648944 g s'.w134221.tow129261 s.w134221.tow129261)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ) (w513829 : (w414024 T s J μ).v225906)
    (hempty : w185976 (J.comap c.v387898) μ = ∅)
    (σ : w570236 (s.proj s.length ≫ T.w011900) J μ (s.boundary s.length))
    (hm : (w519411.w673309 σ).w817765 (s.proj s.length ≫ T.w011900)
      (s.ideal s.length) T.mult (s.boundary s.length))
    (D : w519411 T.w011900 T.ideal T.mult T.boundary)
    (hD : D = s.v986445 (w146382 s J μ σ hm) hinv)
    (i : ℕ) (hi₀ : s.length ≤ i) (hi : i < D.length)
    (z : ↥(D.obj i)) (hz : z ∈ (D.center i).support) (y : ↥T'.scheme) :
    g.base y ≠ ((D.proj i).base z) := by
  subst hD
  obtain ⟨x, hx, w424751⟩ :=
    w865707 hG hinv T s J μ w513829 σ hm i hi₀ hi z hz
  intro hcon
  rw [w424751] at hcon
  have hsq : IsPullback c.v387898 (s'.proj s'.length) (s.proj s.length) g := by
    have h := c.w387715
    rwa [w850997, w850997] at h
  obtain ⟨w, hw, -⟩ := Scheme.exists_preimage_of_isPullback hsq x y hcon.symm
  have w544281 := w565862.w870317 hG.w657666 T hT s
  have w333117 := w565862.w588117 hG.w657666 T hT s
  have w472461 : w900427 (J.comap c.v387898) w = w900427 J (c.v387898.base w) :=
    w424359.w377838 (w648944.w360634 g s s' c w544281 w333117) hT
      hbc.order J w
  have hmem : w ∈ w185976 (J.comap c.v387898) μ := by
    rw [w995370, w472461, hw]
    exact (w995370 J μ x).1 hx
  rw [hempty] at hmem
  simp only [Set.mem_empty_iff_false] at hmem

theorem w015886 (hG : w649854.{u}) (hinv : w863653.{u})
    (n : ℕ) (A B : w015599.{u}) (w821582 : w398405 (fun d => d ≤ n) A B)
    (T T' : w933046.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.v225906) (w145549 : T'.v225906) (w131722 : T.dim ≤ n) (w394587 : T'.dim ≤ n)
    (w010808 : T'.mult = T.mult) (w080744 : T'.ideal = T.ideal.comap g)
    (w174395 : w933046.w189128 T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : w723206 hinv A n T g T'.base T'.w011900)
    (s : w519411 T.w011900 T.ideal T.mult T.boundary)
    (s' : w519411 T'.w011900 T'.ideal T'.mult T'.boundary)
    (c : w648944 g s'.w134221.tow129261 s.w134221.tow129261)
    (w369680 : s'.ideal s'.length = (s.ideal s.length).comap c.v387898)
    (w648466 : w933046.w189128 (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.v387898))
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (w513829 : (w414024 T s J μ).v225906)
    (hempty : w185976 (J.comap c.v387898) μ = ∅)
    (i : ℕ) (hi₀ : s.length ≤ i) (hi : i < (w562648 hinv T (w726988 T A) s J μ).length)
    (z : ↥((w562648 hinv T (w726988 T A) s J μ).obj i))
    (hz : z ∈ ((w562648 hinv T (w726988 T A) s J μ).center i).support) (y : ↥T'.scheme) :
    g.base y ≠ ((w562648 hinv T (w726988 T A) s J μ).proj i).base z := by
  classical
  by_cases hd : (w414024 T s J μ).dim ≤ T.dim
  · by_cases hm : (w519411.w673309 (w055030 T (w726988 T A) s J μ hd)).w817765
        (s.proj s.length ≫ T.w011900) (s.ideal s.length) T.mult (s.boundary s.length)
    · exact w585089 hG hinv T T' g hT n A hbc s s' c J μ w513829 hempty
        (w055030 T (w726988 T A) s J μ hd) hm (w562648 hinv T (w726988 T A) s J μ)
        (w063499 hinv T (w726988 T A) s J μ hd hm) i hi₀ hi z hz y
    · exfalso
      have hrs : w130758 s J μ (w726988 T A (w414024 T s J μ) hd) = none := by
        unfold w130758
        exact dif_neg hm
      have h1 : w562648 hinv T (w726988 T A) s J μ
          = w084874 hinv s J μ (w726988 T A (w414024 T s J μ) hd) := by
        unfold w562648
        exact dif_pos hd
      have he : w562648 hinv T (w726988 T A) s J μ = s := by
        rw [h1]
        unfold w084874
        rw [hrs]
      rw [he] at hi
      omega
  · exfalso
    have he : w562648 hinv T (w726988 T A) s J μ = s := by
      unfold w562648
      exact dif_neg hd
    rw [he] at hi
    omega

private theorem w409013 (hinv : w863653.{u}) (T : w933046.{u})
    (rc : (S : w933046.{u}) → S.dim ≤ T.dim → S.v623521)
    (s : w519411 T.w011900 T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ) :
    w562648 hinv T rc s J μ = s ∨
      ∃ t : w519411 (s.proj s.length ≫ T.w011900) (s.ideal s.length) T.mult
        (s.boundary s.length), w562648 hinv T rc s J μ = s.v986445 t hinv := by
  unfold w562648
  by_cases hd : (w414024 T s J μ).dim ≤ T.dim
  · rw [dif_pos hd]
    unfold w084874
    cases w035530 : w130758 s J μ (rc (w414024 T s J μ) hd) with
    | none => exact Or.inl rfl
    | some d => exact Or.inr ⟨d, rfl⟩
  · rw [dif_neg hd]
    exact Or.inl rfl

theorem w950672 (hG : w649854.{u}) (hinv : w863653.{u})
    (n : ℕ) (A B : w015599.{u}) (hspec : w398405 (fun d => d ≤ n) A B)
    (T T' : w933046.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.v225906) (hT' : T'.v225906) (hdim : T.dim ≤ n) (w005108 : T'.dim ≤ n)
    (w098827 : T'.mult = T.mult) (w547959 : T'.ideal = T.ideal.comap g)
    (w340201 : w933046.w189128 T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : w723206 hinv A n T g T'.base T'.w011900)
    (s : w519411 T.w011900 T.ideal T.mult T.boundary)
    (s' : w519411 T'.w011900 T'.ideal T'.mult T'.boundary)
    (c : w648944 g s'.w134221.tow129261 s.w134221.tow129261)
    (w956261 : s'.ideal s'.length = (s.ideal s.length).comap c.v387898)
    (w880685 : w933046.w189128 (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.v387898))
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (w513829 : (w414024 T s J μ).v225906)
    (hempty : w185976 (J.comap c.v387898) μ = ∅) :
    Nonempty (w648944 g s'.w134221.tow129261
      (w562648 hinv T (w726988 T A) s J μ).w134221.tow129261) := by
  rcases w409013 hinv T (w726988 T A) s J μ with heq | ⟨t, heq⟩
  · rw [heq]
    exact ⟨c⟩
  · have w779270 := w015886 hG hinv n A B hspec T T' g hT hT' hdim
      w005108 w098827 w547959 w340201 hbc s s' c w956261 w880685 J μ w513829 hempty
    have w174058 : (s.v986445 t hinv).tow389887
        = s.tow389887.v986445 t.tow389887 := by
      rw [w519411.w186791]
      rfl
    have hseq : (s.v986445 t hinv).w134221.tow129261
        = (s.tow389887.v986445 t.tow389887).v751272 :=
      congrArg (fun D : w389887 T.scheme => D.v751272) w174058
    have h0 : ∀ i : ℕ, s.length ≤ i → i < (s.v986445 t hinv).length →
        ∀ z : ↥((s.v986445 t hinv).obj i), z ∈ ((s.v986445 t hinv).center i).support →
          ∀ y : ↥T'.scheme, g.base y ≠ ((s.v986445 t hinv).proj i).base z := by
      rw [← heq]
      exact w779270
    have w918091 : ∀ i : ℕ, s.length ≤ i → i < s.length + t.length →
        ∀ z : ↥((s.v986445 t hinv).obj i), z ∈ ((s.v986445 t hinv).center i).support →
          ∀ y : ↥T'.scheme, g.base y ≠ ((s.v986445 t hinv).proj i).base z := by
      intro i w802658 hi
      refine h0 i w802658 ?_
      rw [w519411.w811290]
      exact hi
    have w424751 : ∀ i : ℕ,
        (s.v986445 t hinv).tow389887.proj i = (s.v986445 t hinv).proj i := by
      intro i
      rw [w519411.w850957]
      exact (w389887.w553969 (s.v986445 t hinv).tow389887 i).symm
    have key : ∀ i : ℕ, s.tow389887.length ≤ i →
        i < s.tow389887.length + t.tow389887.length →
        ∀ z : ↥((s.tow389887.v986445 t.tow389887).obj i),
          z ∈ ((s.tow389887.v986445 t.tow389887).center i).support →
          ∀ y : ↥T'.scheme,
            g.base y ≠ ((s.tow389887.v986445 t.tow389887).proj i).base z := by
      rw [← w174058]
      intro i w802658 hi z hz y
      rw [w424751 i]
      exact w918091 i w802658 hi z hz y
    rw [heq, hseq]
    exact w648944.w527971 g s'.tow389887 s.tow389887
      t.tow389887 c key

theorem w442621 (hG : w649854.{u}) (hinv : w863653.{u})
    (n : ℕ) (A B : w015599.{u}) (hspec : w398405 (fun d => d ≤ n) A B)
    (T T' : w933046.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.v225906) (hT' : T'.v225906) (hdim : T.dim ≤ n) (w005108 : T'.dim ≤ n)
    (w098827 : T'.mult = T.mult) (w547959 : T'.ideal = T.ideal.comap g)
    (w340201 : w933046.w189128 T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : w723206 hinv A n T g T'.base T'.w011900)
    (s : w519411 T.w011900 T.ideal T.mult T.boundary)
    (s' : w519411 T'.w011900 T'.ideal T'.mult T'.boundary)
    (c : w648944 g s'.w134221.tow129261 s.w134221.tow129261)
    (w956261 : s'.ideal s'.length = (s.ideal s.length).comap c.v387898)
    (w880685 : w933046.w189128 (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.v387898))
    (hcont : w730499 T s) (hcont' : w730499 T' s')
    (w197954 : w568880 T' s' = w568880 T s)
    (w015246 : ∀ (h : (w414024 T s (w679905 T s) (w568880 T s)).dim ≤ T.dim)
      (h' : (w414024 T' s' ((w679905 T s).comap c.v387898)
        (w568880 T s)).dim ≤ T'.dim),
      w130758 s (w679905 T s) (w568880 T s)
          (w726988 T A (w414024 T s (w679905 T s) (w568880 T s)) h) = none ↔
        w130758 s' ((w679905 T s).comap c.v387898) (w568880 T s)
          (w726988 T' A
            (w414024 T' s' ((w679905 T s).comap c.v387898) (w568880 T s)) h')
          = none) :
    Nonempty (w648944 g
      (w869936 hinv T' (w726988 T' A) s').w134221.tow129261
      (w869936 hinv T (w726988 T A) s).w134221.tow129261) := by
  have hNM : w679905 T' s' = (w679905 T s).comap c.v387898 :=
    w838244 hG hinv n A T T' g hT hT' hdim w005108 w098827 w547959
      w340201 hbc s s' c w956261 w880685
  have w513829 : (w414024 T s (w679905 T s) (w568880 T s)).v225906 :=
    w536762 hG hT s hcont
  have hJ' : (w414024 T' s' (w679905 T' s') (w568880 T' s')).v225906 :=
    w536762 hG hT' s' hcont'
  rw [hNM, w197954] at hJ'
  have w472461 : ∀ x : ↥(s.obj s.length),
      w900427 (w679905 T s) x ≤ ((w568880 T s : ℕ) : ℕ∞) :=
    fun x => w442930 hG hT s x
  have key := w148993 hG hinv n A B hspec T T' g hT hT' hdim w005108
    w098827 w547959 w340201 hbc s s' c w956261 w880685 (w679905 T s) (w568880 T s)
    w513829 hJ' w472461 w015246
  have hL : w869936 hinv T (w726988 T A) s
      = w562648 hinv T (w726988 T A) s (w679905 T s) (w568880 T s) := rfl
  have hU : w869936 hinv T' (w726988 T' A) s'
      = w562648 hinv T' (w726988 T' A) s' (w679905 T' s') (w568880 T' s') := rfl
  rw [hNM, w197954] at hU
  rw [hL, hU]
  exact key

private theorem w465392 (hinv : w863653.{u}) (T : w933046.{u})
    (rc : (S : w933046.{u}) → S.dim ≤ T.dim → S.v623521)
    (s : w519411 T.w011900 T.ideal T.mult T.boundary)
    (J K : (s.obj s.length).IdealSheafData) (μ ν : ℕ) (hJK : J = K) (hμν : μ = ν) :
    w562648 hinv T rc s J μ = w562648 hinv T rc s K ν := by
  subst hJK
  subst hμν
  rfl

private theorem w654376 (T : w933046.{u})
    (s : w519411 T.w011900 T.ideal T.mult T.boundary)
    (J K : (s.obj s.length).IdealSheafData) (μ ν : ℕ) (hJK : J = K) (hμν : μ = ν)
    (h : (w414024 T s J μ).v225906) : (w414024 T s K ν).v225906 := by
  subst hJK
  subst hμν
  exact h

theorem w566461 (hG : w649854.{u}) (hinv : w863653.{u})
    (n : ℕ) (A B : w015599.{u}) (hspec : w398405 (fun d => d ≤ n) A B)
    (T T' : w933046.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.v225906) (hT' : T'.v225906) (hdim : T.dim ≤ n) (w005108 : T'.dim ≤ n)
    (w098827 : T'.mult = T.mult) (w547959 : T'.ideal = T.ideal.comap g)
    (w340201 : w933046.w189128 T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : w723206 hinv A n T g T'.base T'.w011900)
    (s : w519411 T.w011900 T.ideal T.mult T.boundary)
    (s' : w519411 T'.w011900 T'.ideal T'.mult T'.boundary)
    (c : w648944 g s'.w134221.tow129261 s.w134221.tow129261)
    (w956261 : s'.ideal s'.length = (s.ideal s.length).comap c.v387898)
    (w880685 : w933046.w189128 (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.v387898))
    (hcont : w383044 T s) (hcont' : w383044 T' s')
    (w197954 : w735689 T' s' = w735689 T s)
    (w015246 : ∀ (h : (w414024 T s (w461359 T s)
        (T.mult * w735689 T s)).dim ≤ T.dim)
      (h' : (w414024 T' s' ((w461359 T s).comap c.v387898)
        (T.mult * w735689 T s)).dim ≤ T'.dim),
      w130758 s (w461359 T s) (T.mult * w735689 T s)
          (w726988 T A
            (w414024 T s (w461359 T s) (T.mult * w735689 T s)) h) = none ↔
        w130758 s' ((w461359 T s).comap c.v387898) (T.mult * w735689 T s)
          (w726988 T' A
            (w414024 T' s' ((w461359 T s).comap c.v387898)
              (T.mult * w735689 T s)) h') = none) :
    Nonempty (w648944 g
      (w194352 hinv T' (w726988 T' A) s').w134221.tow129261
      (w194352 hinv T (w726988 T A) s).w134221.tow129261) := by
  have w371861 : w461359 T' s' = (w461359 T s).comap c.v387898 :=
    w623703 hG hinv n A T T' g hT hT' hdim w005108 w098827 w547959
      w340201 hbc s s' c w956261 w880685 w197954
  have w952903 : T'.mult * w735689 T' s' = T.mult * w735689 T s := by
    rw [w197954, w098827]
  have w513829 : (w414024 T s (w461359 T s) (T.mult * w735689 T s)).v225906 :=
    w956789 hG hT s hcont
  have w915102 : (w414024 T' s' (w461359 T' s') (T'.mult * w735689 T' s')).v225906 :=
    w956789 hG hT' s' hcont'
  have hJ' : (w414024 T' s' ((w461359 T s).comap c.v387898)
      (T.mult * w735689 T s)).v225906 :=
    w654376 T' s' (w461359 T' s')
      ((w461359 T s).comap c.v387898) (T'.mult * w735689 T' s')
      (T.mult * w735689 T s) w371861 w952903 w915102
  have w472461 := w726538 hG hT s hcont
  have hA : w194352 hinv T (w726988 T A) s
      = w562648 hinv T (w726988 T A) s (w461359 T s) (T.mult * w735689 T s) := rfl
  have hB0 : w194352 hinv T' (w726988 T' A) s'
      = w562648 hinv T' (w726988 T' A) s' (w461359 T' s')
        (T'.mult * w735689 T' s') := rfl
  have hB : w194352 hinv T' (w726988 T' A) s'
      = w562648 hinv T' (w726988 T' A) s' ((w461359 T s).comap c.v387898)
        (T.mult * w735689 T s) :=
    hB0.trans
      (w465392 hinv T' (w726988 T' A) s' (w461359 T' s')
        ((w461359 T s).comap c.v387898) (T'.mult * w735689 T' s')
        (T.mult * w735689 T s) w371861 w952903)
  rw [hA, hB]
  exact w148993 hG hinv n A B hspec T T' g hT hT' hdim w005108 w098827
    w547959 w340201 hbc s s' c w956261 w880685 (w461359 T s) (T.mult * w735689 T s)
    w513829 hJ' w472461 w015246

theorem w989727 (hG : w649854.{u})
    (hinv : w863653.{u}) (n : ℕ) (A : w015599.{u})
    (T T' : w933046.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.v225906) (hT' : T'.v225906) (hdim : T.dim ≤ n) (w005108 : T'.dim ≤ n)
    (w098827 : T'.mult = T.mult) (w547959 : T'.ideal = T.ideal.comap g)
    (w340201 : w933046.w189128 T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : w723206 hinv A n T g T'.base T'.w011900)
    (s : w519411 T.w011900 T.ideal T.mult T.boundary)
    (s' : w519411 T'.w011900 T'.ideal T'.mult T'.boundary)
    (c : w648944 g s'.w134221.tow129261 s.w134221.tow129261)
    (w956261 : s'.ideal s'.length = (s.ideal s.length).comap c.v387898)
    (w880685 : w933046.w189128 (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.v387898))
    (hlt : w568880 T' s' < w568880 T s) :
    w185976 ((w679905 T s).comap c.v387898) (w568880 T s) = ∅ := by
  have hNM : w679905 T' s' = (w679905 T s).comap c.v387898 :=
    w838244 hG hinv n A T T' g hT hT' hdim w005108 w098827 w547959
      w340201 hbc s s' c w956261 w880685
  refine Set.eq_empty_of_subset_empty ?_
  intro y hy
  have hy' := (w995370 ((w679905 T s).comap c.v387898) (w568880 T s) y).1 hy
  rw [← hNM] at hy'
  have hle : w900427 (w679905 T' s') y ≤ ((w568880 T' s' : ℕ) : ℕ∞) :=
    w442930 hG hT' s' y
  have hcast : ((w568880 T s : ℕ) : ℕ∞) ≤ ((w568880 T' s' : ℕ) : ℕ∞) := hy'.trans hle
  have w083233 : w568880 T s ≤ w568880 T' s' := by exact_mod_cast hcast
  exact absurd w083233 (not_le.mpr hlt)

private theorem w426584 (m p : ℕ) (hp : 1 ≤ p) (a : ℕ∞)
    (h : ((m * p : ℕ) : ℕ∞) ≤ ((p : ℕ) : ℕ∞) * a) : ((m : ℕ) : ℕ∞) ≤ a := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · exact le_top
  · obtain ⟨a₀, rfl⟩ := ENat.ne_top_iff_exists.mp ha
    have h' : m * p ≤ p * a₀ := by exact_mod_cast h
    have h'' : p * m ≤ p * a₀ := by
      rw [Nat.mul_comm p m]
      exact h'
    have hle : m ≤ a₀ := Nat.le_of_mul_le_mul_left h'' (by omega)
    exact_mod_cast hle

theorem w558072 (hG : w649854.{u})
    (hinv : w863653.{u}) (n : ℕ) (A : w015599.{u})
    (T T' : w933046.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.v225906) (hT' : T'.v225906) (hdim : T.dim ≤ n) (w005108 : T'.dim ≤ n)
    (w098827 : T'.mult = T.mult) (w547959 : T'.ideal = T.ideal.comap g)
    (w340201 : w933046.w189128 T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : w723206 hinv A n T g T'.base T'.w011900)
    (s : w519411 T.w011900 T.ideal T.mult T.boundary)
    (s' : w519411 T'.w011900 T'.ideal T'.mult T'.boundary)
    (c : w648944 g s'.w134221.tow129261 s.w134221.tow129261)
    (w956261 : s'.ideal s'.length = (s.ideal s.length).comap c.v387898)
    (w880685 : w933046.w189128 (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.v387898))
    (hlt : w735689 T' s' < w735689 T s) :
    w185976 ((w461359 T s).comap c.v387898) (T.mult * w735689 T s) = ∅ := by
  have w575453 := hG.w657666
  have w823993 := w565862.w588117 w575453 T' hT' s'
  have hchar : CharZero T'.base := w823993.charZero
  have hsmooth : AlgebraicGeometry.Smooth (s'.proj s'.length ≫ T'.w011900) := w823993.smooth
  have hm1 : 1 ≤ T.mult := hT.one_le_mult
  have hp1 : 1 ≤ w735689 T s := by omega
  have hNM : w679905 T' s' = (w679905 T s).comap c.v387898 :=
    w838244 hG hinv n A T T' g hT hT' hdim w005108 w098827 w547959
      w340201 hbc s s' c w956261 w880685
  have w790002 : (w461359 T s).comap c.v387898
      = w679905 T' s' ^ T.mult ⊔ s'.ideal s'.length ^ w735689 T s := by
    unfold w461359
    rw [hNM, w956261]
    exact w046048 c.v387898 (w679905 T s) (s.ideal s.length) T.mult
      (w735689 T s)
  rw [w790002]
  refine Set.eq_empty_of_subset_empty ?_
  intro x hx
  exfalso
  have hx0 : ((T.mult * w735689 T s : ℕ) : ℕ∞)
      ≤ w900427 (w679905 T' s' ^ T.mult ⊔ s'.ideal s'.length ^ w735689 T s) x :=
    (w995370 _ _ _).1 hx
  have hsup : w900427 (w679905 T' s' ^ T.mult ⊔ s'.ideal s'.length ^ w735689 T s) x
      = min (w900427 (w679905 T' s' ^ T.mult) x)
        (w900427 (s'.ideal s'.length ^ w735689 T s) x) :=
    w852962 _ _ x
  have w159613 := le_trans hx0 (le_of_eq hsup)
  have w254376 : ((T.mult * w735689 T s : ℕ) : ℕ∞)
      ≤ w900427 (w679905 T' s' ^ T.mult) x := le_trans w159613 (min_le_left _ _)
  have hxI : ((T.mult * w735689 T s : ℕ) : ℕ∞)
      ≤ w900427 (s'.ideal s'.length ^ w735689 T s) x := le_trans w159613 (min_le_right _ _)
  have w944866 : w900427 (s'.ideal s'.length ^ w735689 T s) x
      = ((w735689 T s : ℕ) : ℕ∞) * w900427 (s'.ideal s'.length) x :=
    w839362 T'.base (s'.proj s'.length ≫ T'.w011900) (s'.ideal s'.length)
      (w735689 T s) x
  have w761054 : w900427 (w679905 T' s' ^ T.mult) x
      = ((T.mult : ℕ) : ℕ∞) * w900427 (w679905 T' s') x :=
    w839362 T'.base (s'.proj s'.length ≫ T'.w011900) (w679905 T' s') T.mult x
  have hA : ((T.mult : ℕ) : ℕ∞) ≤ w900427 (s'.ideal s'.length) x :=
    w426584 T.mult (w735689 T s) hp1 (w900427 (s'.ideal s'.length) x)
      (le_trans hxI (le_of_eq w944866))
  have w539475 : ((T'.mult : ℕ) : ℕ∞) = ((T.mult : ℕ) : ℕ∞) := by rw [w098827]
  have hmem : x ∈ w185976 (s'.ideal s'.length) T'.mult :=
    (w995370 _ _ _).2 (w539475.trans_le hA)
  have hb := w900895 hG hT' s' x hmem
  have w282443 : ((T.mult * w735689 T s : ℕ) : ℕ∞)
      ≤ ((T.mult : ℕ) : ℕ∞) * w900427 (w679905 T' s') x :=
    le_trans w254376 (le_of_eq w761054)
  have w971561 : ((w735689 T s * T.mult : ℕ) : ℕ∞)
      ≤ ((T.mult : ℕ) : ℕ∞) * w900427 (w679905 T' s') x := by
    rw [Nat.mul_comm (w735689 T s) T.mult]
    exact w282443
  have hC : ((w735689 T s : ℕ) : ℕ∞) ≤ w900427 (w679905 T' s') x :=
    w426584 (w735689 T s) T.mult hm1 (w900427 (w679905 T' s') x) w971561
  have hfin : ((w735689 T s : ℕ) : ℕ∞) ≤ ((w735689 T' s' : ℕ) : ℕ∞) := le_trans hC hb
  have w083233 : w735689 T s ≤ w735689 T' s' := by exact_mod_cast hfin
  omega

end w947660

end
