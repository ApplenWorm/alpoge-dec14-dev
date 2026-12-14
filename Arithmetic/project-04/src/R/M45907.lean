import Mathlib
import R.M94334
import R.M25534
import R.M73586
import R.M66304
import R.M09965
import R.M97060
import R.M97966
import R.M29553
import R.M20108
import R.M55916
import R.M95754
import R.M17658
import R.M12810
import R.M91027
import R.M37445
import R.M24460
import R.M42939
import R.M20838
import R.M65158
import R.M63390
import R.M19847
import R.M99152
import R.M25883
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

def w990406 (T : w933046.{u}) {X' : Scheme.{u}} (π : X' ⟶ T.scheme)
    (q : X' ⟶ Spec (CommRingCat.of T.base)) (I' : X'.IdealSheafData) : w933046.{u} where
  base := T.base
  instField := inferInstance
  scheme := X'
  w011900 := q
  ideal := I'
  mult := T.mult
  boundary := w442340 π (w842287 T.ideal T.mult T.boundary) T.boundary

theorem w673334 (T : w933046.{u}) {X' : Scheme.{u}} (π : X' ⟶ T.scheme)
    (q : X' ⟶ Spec (CommRingCat.of T.base)) (I' : X'.IdealSheafData) :
    (w990406 T π q I').base = T.base := rfl

@[simp] theorem w292001 (T : w933046.{u}) {X' : Scheme.{u}} (π : X' ⟶ T.scheme)
    (q : X' ⟶ Spec (CommRingCat.of T.base)) (I' : X'.IdealSheafData) :
    (w990406 T π q I').scheme = X' := rfl

theorem w499063 (T : w933046.{u}) {X' : Scheme.{u}} (π : X' ⟶ T.scheme)
    (q : X' ⟶ Spec (CommRingCat.of T.base)) (I' : X'.IdealSheafData) :
    (w990406 T π q I').w011900 = q := rfl

@[simp] theorem w417564 (T : w933046.{u}) {X' : Scheme.{u}} (π : X' ⟶ T.scheme)
    (q : X' ⟶ Spec (CommRingCat.of T.base)) (I' : X'.IdealSheafData) :
    (w990406 T π q I').ideal = I' := rfl

@[simp] theorem w830174 (T : w933046.{u}) {X' : Scheme.{u}} (π : X' ⟶ T.scheme)
    (q : X' ⟶ Spec (CommRingCat.of T.base)) (I' : X'.IdealSheafData) :
    (w990406 T π q I').mult = T.mult := rfl

@[simp] theorem w598668 (T : w933046.{u}) {X' : Scheme.{u}}
    (π : X' ⟶ T.scheme) (q : X' ⟶ Spec (CommRingCat.of T.base)) (I' : X'.IdealSheafData) :
    (w990406 T π q I').boundary =
      w442340 π (w842287 T.ideal T.mult T.boundary) T.boundary := rfl

theorem w893672 (w012606 : w565862.{u})
    {T : w933046.{u}} (hT : w067216.w006461 T)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme)
    (hπ : w718279 π (w842287 T.ideal T.mult T.boundary))
    (I' : X'.IdealSheafData)
    (hI' : (w842287 T.ideal T.mult T.boundary).comap π ^ T.mult * I' =
      T.ideal.comap π)
    (x' : ↥X')
    (hx' : x' ∉ (w642662 π (w842287 T.ideal T.mult T.boundary)).support) :
    w900427 I' x' = w900427 T.ideal (π x') := by
  have hE : w642662 π (w842287 T.ideal T.mult T.boundary)
      = (w842287 T.ideal T.mult T.boundary).comap π := by
    rw [w319826]
  have hx2 : x' ∉ ((w842287 T.ideal T.mult T.boundary).comap π).support := by
    rw [← hE]
    exact hx'
  have htop : w787969 ((w842287 T.ideal T.mult T.boundary).comap π) x' = ⊤ := by
    by_contra w713276
    exact hx2 ((w784718 _ _).2 w713276)
  have hst : w787969 (T.ideal.comap π) x' = w787969 I' x' := by
    rw [← hI', w826513, w519673, htop, ← Ideal.one_eq_top, one_pow, one_mul]
  exact (w653286 hst).symm.trans
    (w012606.w696851 T hT.valid X' π
      (w842287 T.ideal T.mult T.boundary) hπ x' hx' T.ideal)

theorem w204696 (w012606 : w565862.{u})
    {T : w933046.{u}} (hT : w067216.w006461 T)
    (_h : w814858 T.ideal T.mult T.boundary ≠ 0)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme)
    (hπ : w718279 π (w842287 T.ideal T.mult T.boundary))
    (I' : X'.IdealSheafData)
    (hI' : (w842287 T.ideal T.mult T.boundary).comap π ^ T.mult * I' =
      T.ideal.comap π)
    {J : Finset (Fin T.boundary.length)} {C' : Set ↥X'}
    (hC' : C' ∈ v932612
      (w442340 π (w842287 T.ideal T.mult T.boundary) T.boundary)
      (J.image (w141035 π (w842287 T.ideal T.mult T.boundary) T.boundary)))
    (hoff : (w740098 hC').genericPoint ∉
      (w642662 π (w842287 T.ideal T.mult T.boundary)).support) :
    w477513 I' C' = w477513 T.ideal (⇑π '' C') := by
  have hgen : IsGenericPoint (w740098 hC').genericPoint C' :=
    w317474 hC'
  have w722790 : IsIrreducible (⇑π '' C') :=
    (w740098 hC').image _ π.continuous.continuousOn
  have w839707 : closure (⇑π '' C')
      = closure ({π (w740098 hC').genericPoint} : Set ↥T.scheme) :=
    w596947 (f := ⇑π) π.continuous hgen
  have h2 : w477513 T.ideal (⇑π '' C')
      = w900427 T.ideal (π (w740098 hC').genericPoint) := by
    rw [w083282 T.ideal w722790]
    have h3 : closure ({w722790.genericPoint} : Set ↥T.scheme)
        = closure ({π (w740098 hC').genericPoint} : Set ↥T.scheme) := by
      rw [← w839707]
      simp
    rw [(inseparable_iff_closure_eq.mpr h3).eq]
  rw [w828090 I' hC', h2]
  exact w893672 w012606 hT π hπ I' hI' _ hoff

private theorem w452823 {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData) (j : Fin L.length) :
    (w442340 π Z L).get (w141035 π Z L j) = w138317 π Z (L.get j) := by
  have hlt : ((w141035 π Z L j : Fin (w442340 π Z L).length) : ℕ)
      < (L.map (w138317 π Z)).length := by
    rw [w293569]
    simp
  simp only [List.get_eq_getElem]
  rw [List.getElem_append_left hlt]
  exact List.getElem_map _

private theorem w072467 {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData) :
    (w442340 π Z L).get (w690447 π Z L) = w642662 π Z := by
  have w112245 : (L.map (w138317 π Z)).length
      ≤ ((w690447 π Z L : Fin (w442340 π Z L).length) : ℕ) := by
    rw [w533821]
    simp
  simp only [List.get_eq_getElem]
  rw [List.getElem_append_right w112245]
  simp [w533821]

private theorem w002943 {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) : Function.Injective (w141035 π Z L) := by
  intro i j hij
  have w573381 : ((w141035 π Z L i : Fin (w442340 π Z L).length) : ℕ)
      = ((w141035 π Z L j : Fin (w442340 π Z L).length) : ℕ) := by rw [hij]
  rw [w293569, w293569] at w573381
  exact Fin.val_injective w573381

private theorem w034355 {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData)
    (i : Fin (w442340 π Z L).length) :
    i = w690447 π Z L ∨ ∃ j : Fin L.length, w141035 π Z L j = i := by
  have hlen := w011648 π Z L
  have hi : (i : ℕ) < (w442340 π Z L).length := i.isLt
  have hlt : (i : ℕ) < L.length + 1 := by omega
  rcases Nat.lt_or_ge (i : ℕ) L.length with hj | hj
  · exact Or.inr ⟨⟨(i : ℕ), hj⟩, Fin.val_injective (by rw [w293569])⟩
  · refine Or.inl (Fin.val_injective ?_)
    rw [w533821]
    omega

private theorem w581432 {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData)
    (J' : Finset (Fin (w442340 π Z L).length))
    (hnew : w690447 π Z L ∉ J') :
    (w102035 π Z L J').image (w141035 π Z L) = J' := by
  classical
  ext i
  simp only [Finset.mem_image, w055642]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact hj
  · intro hi
    rcases w034355 π Z L i with rfl | ⟨j, rfl⟩
    · exact absurd hi hnew
    · exact ⟨j, hi, rfl⟩

private theorem w328957 {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData)
    (J' : Finset (Fin (w442340 π Z L).length)) (hnew : w690447 π Z L ∉ J') :
    (w102035 π Z L J').card = J'.card := by
  classical
  have h1 := Finset.card_image_of_injective (w102035 π Z L J') (w002943 π Z L)
  rw [w581432 π Z L J' hnew] at h1
  exact h1.symm

private theorem w775180 {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData)
    (J' : Finset (Fin (w442340 π Z L).length)) (hnew : w690447 π Z L ∈ J') :
    (w102035 π Z L J').card + 1 = J'.card := by
  classical
  have w102701 : (w102035 π Z L J').image (w141035 π Z L) = J'.erase (w690447 π Z L) := by
    ext i
    simp only [Finset.mem_image, w055642, Finset.mem_erase]
    constructor
    · rintro ⟨j, hj, rfl⟩
      refine ⟨?_, hj⟩
      intro hc
      have w107972 : ((w141035 π Z L j : Fin (w442340 π Z L).length) : ℕ)
          = ((w690447 π Z L : Fin (w442340 π Z L).length) : ℕ) := by rw [hc]
      rw [w293569, w533821] at w107972
      exact absurd w107972 (Nat.ne_of_lt j.isLt)
    · rintro ⟨w713276, hi⟩
      rcases w034355 π Z L i with rfl | ⟨j, rfl⟩
      · exact absurd rfl w713276
      · exact ⟨j, hi, rfl⟩
  have h1 := Finset.card_image_of_injective (w102035 π Z L J') (w002943 π Z L)
  rw [w102701, Finset.card_erase_of_mem hnew] at h1
  have h2 : 1 ≤ J'.card := Finset.card_pos.2 ⟨_, hnew⟩
  omega

private theorem w919665 (w012606 : w565862.{u})
    {T : w933046.{u}} (hT : w067216.w006461 T)
    (h : w814858 T.ideal T.mult T.boundary ≠ 0)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme) (q : X' ⟶ Spec (CommRingCat.of T.base))
    (hq : AlgebraicGeometry.Smooth q)
    (hπ : w718279 π (w842287 T.ideal T.mult T.boundary))
    (i : Fin T.boundary.length) (x' : ↥X') :
    ∃ ε : ℕ, (ε = 0 ∨ ε = 1) ∧
      (ε = 1 ↔ ∃ V : T.scheme.Opens, π x' ∈ V ∧
        ((↑(w842287 T.ideal T.mult T.boundary).support : Set ↥T.scheme) ∩
            (V : Set ↥T.scheme)) ⊆ (↑(T.boundary.get i).support : Set ↥T.scheme)) ∧
      w900427 ((T.boundary.get i).comap π) x'
        = w900427 (w138317 π (w842287 T.ideal T.mult T.boundary)
            (T.boundary.get i)) x'
          + (ε : ℕ∞) *
            w900427 (w642662 π (w842287 T.ideal T.mult T.boundary)) x' := by
  classical
  have : CharZero T.base := hT.valid.charZero
  have : AlgebraicGeometry.Smooth q := hq
  have w857003 : T.boundary.get i ∈ T.boundary := by simp
  obtain ⟨U', ε, w537835, w701913, w388397, w618006⟩ :=
    w012606.w563350 T hT.valid (w842287 T.ideal T.mult T.boundary)
      (w036516 w012606 hT h) (w536827 w012606 hT h) X' π hπ
      (T.boundary.get i) w857003 x'
  refine ⟨ε, w701913, w388397, ?_⟩
  have : AlgebraicGeometry.Smooth U'.ι := inferInstance
  have : AlgebraicGeometry.Smooth (U'.ι ≫ q) := inferInstance
  have e1 : w900427 (((T.boundary.get i).comap π).comap U'.ι) ⟨x', w537835⟩
      = w900427 ((T.boundary.get i).comap π) x' :=
    w682443 T.base q U'.ι ((T.boundary.get i).comap π) ⟨x', w537835⟩
  have e2 : w900427 ((w138317 π (w842287 T.ideal T.mult T.boundary)
        (T.boundary.get i)).comap U'.ι) ⟨x', w537835⟩
      = w900427 (w138317 π (w842287 T.ideal T.mult T.boundary)
          (T.boundary.get i)) x' :=
    w682443 T.base q U'.ι
      (w138317 π (w842287 T.ideal T.mult T.boundary) (T.boundary.get i))
      ⟨x', w537835⟩
  have w694113 : w900427 ((w642662 π (w842287 T.ideal T.mult T.boundary)).comap U'.ι)
        ⟨x', w537835⟩
      = w900427 (w642662 π (w842287 T.ideal T.mult T.boundary)) x' :=
    w682443 T.base q U'.ι
      (w642662 π (w842287 T.ideal T.mult T.boundary)) ⟨x', w537835⟩
  have hmul := w539693 T.base (U'.ι ≫ q)
      ((w138317 π (w842287 T.ideal T.mult T.boundary)
        (T.boundary.get i)).comap U'.ι)
      (((w642662 π (w842287 T.ideal T.mult T.boundary)).comap U'.ι) ^ ε)
      ⟨x', w537835⟩
  have w462571 := w839362 T.base (U'.ι ≫ q)
      ((w642662 π (w842287 T.ideal T.mult T.boundary)).comap U'.ι) ε
      ⟨x', w537835⟩
  have h4 : w900427 (((w642662 π (w842287 T.ideal T.mult T.boundary)).comap U'.ι)
        ^ ε) ⟨x', w537835⟩
      = (ε : ℕ∞) *
        w900427 (w642662 π (w842287 T.ideal T.mult T.boundary)) x' :=
    w462571.trans (congrArg (fun z : ℕ∞ => (ε : ℕ∞) * z) w694113)
  calc w900427 ((T.boundary.get i).comap π) x'
      = w900427 (((T.boundary.get i).comap π).comap U'.ι) ⟨x', w537835⟩ := e1.symm
    _ = w900427 ((w138317 π (w842287 T.ideal T.mult T.boundary)
            (T.boundary.get i)).comap U'.ι *
          ((w642662 π (w842287 T.ideal T.mult T.boundary)).comap U'.ι) ^ ε)
          ⟨x', w537835⟩ := by rw [w618006]
    _ = w900427 ((w138317 π (w842287 T.ideal T.mult T.boundary)
            (T.boundary.get i)).comap U'.ι) ⟨x', w537835⟩
        + w900427 (((w642662 π (w842287 T.ideal T.mult T.boundary)).comap U'.ι)
            ^ ε) ⟨x', w537835⟩ := hmul
    _ = w900427 (w138317 π (w842287 T.ideal T.mult T.boundary)
            (T.boundary.get i)) x'
        + (ε : ℕ∞) *
          w900427 (w642662 π (w842287 T.ideal T.mult T.boundary)) x' := by
        rw [e2, h4]

private theorem w567585 {X Y : Scheme.{u}} (f : Y ⟶ X) (l : List X.IdealSheafData) :
    (l.foldr (· * ·) ⊤).comap f = (l.map (fun A => A.comap f)).foldr (· * ·) ⊤ := by
  induction l with
  | nil => simp
  | cons A l ih =>
    simp only [List.foldr_cons, List.map_cons,
      AlgebraicGeometry.Scheme.IdealSheafData.w918994, ih]

theorem w185054 (w012606 : w565862.{u})
    {T : w933046.{u}} (hT : w067216.w006461 T)
    (h : w814858 T.ideal T.mult T.boundary ≠ 0)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme) (q : X' ⟶ Spec (CommRingCat.of T.base))
    (hπ : w718279 π (w842287 T.ideal T.mult T.boundary))
    (I' : X'.IdealSheafData)
    (hI' : (w842287 T.ideal T.mult T.boundary).comap π ^ T.mult * I' =
      T.ideal.comap π)
    (hT' : w067216.w006461 (w990406 T π q I'))
    {J' : Finset (Fin (w442340 π (w842287 T.ideal T.mult T.boundary)
      T.boundary).length)}
    (hJ' : w690447 π (w842287 T.ideal T.mult T.boundary) T.boundary ∈ J')
    {C' : Set ↥X'}
    (hC' : C' ∈ v932612
      (w442340 π (w842287 T.ideal T.mult T.boundary) T.boundary) J')
    (U : T.scheme.Opens)
    (hU : π (w740098 hC').genericPoint ∈ U)
    (a : Fin T.boundary.length → ℕ)
    (w295639 : T.ideal.comap U.ι =
      (List.ofFn fun i : Fin T.boundary.length =>
        (T.boundary.get i).comap U.ι ^ a i).foldr (· * ·) ⊤)
    {C₀ : Set ↥T.scheme}
    (hC₀ : C₀ ∈ w833911 T.ideal T.mult T.boundary)
    (w489349 : π (w740098 hC').genericPoint ∈ C₀) :
    w477513 I' C' + (T.mult : ℕ∞) =
      ((∑ i ∈ w102035 π (w842287 T.ideal T.mult T.boundary) T.boundary J', a i : ℕ) : ℕ∞)
        + w477513 T.ideal C₀ := by
  classical
  have : CharZero T.base := hT.valid.charZero
  have : AlgebraicGeometry.Smooth q := hT'.valid.smooth
  have hC'' : C' ∈ v932612 (w990406 T π q I').boundary J' := hC'
  have w152006 : ∀ i : Fin (w442340 π
      (w842287 T.ideal T.mult T.boundary) T.boundary).length,
      ((w740098 hC').genericPoint ∈
        ((w442340 π (w842287 T.ideal T.mult T.boundary)
          T.boundary).get i).support) ↔ i ∈ J' :=
    fun i => w628220 w012606 hT' hC'' i
  have w558622 : (w740098 hC').genericPoint ∈
      (w642662 π (w842287 T.ideal T.mult T.boundary)).support := by
    have hx := (w152006 (w690447 π (w842287 T.ideal T.mult T.boundary) T.boundary)).2 hJ'
    rwa [w072467] at hx
  have w486313 : w642662 π (w842287 T.ideal T.mult T.boundary)
      ∈ (w990406 T π q I').boundary := by
    simp only [w598668]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  have w672451 : w900427 (w642662 π (w842287 T.ideal T.mult T.boundary))
      (w740098 hC').genericPoint = 1 :=
    w012606.w744815 (w990406 T π q I') hT'.valid
      (w642662 π (w842287 T.ideal T.mult T.boundary)) w486313
      (w740098 hC').genericPoint w558622
  have w508763 : w900427 ((w842287 T.ideal T.mult T.boundary).comap π)
      (w740098 hC').genericPoint = 1 := by
    rw [← w319826]
    exact w672451
  have h3 : w900427 (T.ideal.comap π) (w740098 hC').genericPoint
      = (T.mult : ℕ∞) + w900427 I' (w740098 hC').genericPoint := by
    rw [← hI', w539693 T.base q, w839362 T.base q, w508763, mul_one]
  have w070465 : ∀ i ∈ w488380 T.ideal T.mult T.boundary,
      (↑(w842287 T.ideal T.mult T.boundary).support : Set ↥T.scheme)
        ⊆ (↑(T.boundary.get i).support : Set ↥T.scheme) := by
    intro i hi
    rw [w927588 w012606 hT h, w016026]
    rintro y ⟨C, w485066, w567796⟩
    exact (w588695 w012606 hT
      (w023270 T.ideal T.mult T.boundary w485066) i).2 hi w567796
  have w047946 : ∀ (i : Fin T.boundary.length) (V : T.scheme.Opens),
      π (w740098 hC').genericPoint ∈ V →
      ((↑(w842287 T.ideal T.mult T.boundary).support : Set ↥T.scheme)
          ∩ (V : Set ↥T.scheme)) ⊆ (↑(T.boundary.get i).support : Set ↥T.scheme) →
      i ∈ w488380 T.ideal T.mult T.boundary := by
    intro i V w552039 w069016
    have w238892 : C₀ ∈ v932612 T.boundary (w488380 T.ideal T.mult T.boundary) :=
      w023270 T.ideal T.mult T.boundary hC₀
    have w218855 : IsIrreducible C₀ := w740098 w238892
    have w147067 : C₀ ⊆ (↑(w842287 T.ideal T.mult T.boundary).support : Set ↥T.scheme) := by
      rw [w927588 w012606 hT h, w016026]
      intro y hy
      exact ⟨C₀, hC₀, hy⟩
    have hclosed : IsClosed (↑(T.boundary.get i).support : Set ↥T.scheme) :=
      (T.boundary.get i).support.2
    have w005232 : closure (C₀ ∩ (V : Set ↥T.scheme))
        ⊆ (↑(T.boundary.get i).support : Set ↥T.scheme) :=
      closure_minimal (fun z hz => w069016 ⟨w147067 hz.1, hz.2⟩) hclosed
    have w804401 : C₀ ⊆ (↑(T.boundary.get i).support : Set ↥T.scheme) := by
      intro y hy
      refine w005232 ?_
      rw [mem_closure_iff]
      intro W hW w072924
      obtain ⟨z, hzC, w925840, hzV⟩ :=
        w218855.2 W (V : Set ↥T.scheme) hW V.isOpen ⟨y, hy, w072924⟩
          ⟨π (w740098 hC').genericPoint, w489349, w552039⟩
      exact ⟨z, w925840, hzC, hzV⟩
    exact (w588695 w012606 hT w238892 i).1 w804401
  have w272338 : (w740098 hC').genericPoint ∈ π ⁻¹ᵁ U := hU
  have w121497 : ∀ A : T.scheme.IdealSheafData,
      (A.comap U.ι).comap (π ∣_ U) = (A.comap π).comap (π ⁻¹ᵁ U).ι := by
    intro A
    have h1 : A.comap ((π ∣_ U) ≫ U.ι) = A.comap ((π ⁻¹ᵁ U).ι ≫ π) := by
      rw [morphismRestrict_ι]
    simpa only [AlgebraicGeometry.Scheme.IdealSheafData.comap_comp] using h1
  have w690994 : (T.ideal.comap π).comap (π ⁻¹ᵁ U).ι
      = (List.ofFn fun i : Fin T.boundary.length =>
          ((T.boundary.get i).comap π).comap (π ⁻¹ᵁ U).ι ^ a i).foldr (· * ·) ⊤ := by
    rw [← w121497 T.ideal, w295639, w567585]
    congr 1
    rw [List.map_ofFn]
    refine congrArg List.ofFn (funext fun i => ?_)
    simp only [Function.comp_apply]
    rw [AlgebraicGeometry.Scheme.IdealSheafData.w074049, w121497]
  have : AlgebraicGeometry.Smooth (π ⁻¹ᵁ U).ι := inferInstance
  have : AlgebraicGeometry.Smooth ((π ⁻¹ᵁ U).ι ≫ q) := inferInstance
  have e0 : w900427 ((T.ideal.comap π).comap (π ⁻¹ᵁ U).ι)
      ⟨(w740098 hC').genericPoint, w272338⟩
      = w900427 (T.ideal.comap π) (w740098 hC').genericPoint :=
    w682443 T.base q (π ⁻¹ᵁ U).ι (T.ideal.comap π)
      ⟨(w740098 hC').genericPoint, w272338⟩
  have w383593 : ∀ i : Fin T.boundary.length,
      w900427 (((T.boundary.get i).comap π).comap (π ⁻¹ᵁ U).ι)
          ⟨(w740098 hC').genericPoint, w272338⟩
        = w900427 ((T.boundary.get i).comap π)
            (w740098 hC').genericPoint :=
    fun i => w682443 T.base q (π ⁻¹ᵁ U).ι ((T.boundary.get i).comap π)
      ⟨(w740098 hC').genericPoint, w272338⟩
  have e2 : w900427 ((T.ideal.comap π).comap (π ⁻¹ᵁ U).ι)
      ⟨(w740098 hC').genericPoint, w272338⟩
      = ∑ i : Fin T.boundary.length,
          w900427 (((T.boundary.get i).comap π).comap (π ⁻¹ᵁ U).ι ^ a i)
            ⟨(w740098 hC').genericPoint, w272338⟩ := by
    rw [w690994, w822099 T.base ((π ⁻¹ᵁ U).ι ≫ q)
      ⟨(w740098 hC').genericPoint, w272338⟩]
    simp [List.map_ofFn, List.sum_ofFn]
  have w694113 : ∀ i : Fin T.boundary.length,
      w900427 (((T.boundary.get i).comap π).comap (π ⁻¹ᵁ U).ι ^ a i)
          ⟨(w740098 hC').genericPoint, w272338⟩
        = (a i : ℕ∞) * w900427 ((T.boundary.get i).comap π)
            (w740098 hC').genericPoint := by
    intro i
    have hp := w839362 T.base ((π ⁻¹ᵁ U).ι ≫ q)
      (((T.boundary.get i).comap π).comap (π ⁻¹ᵁ U).ι) (a i)
      ⟨(w740098 hC').genericPoint, w272338⟩
    exact hp.trans (congrArg (fun z : ℕ∞ => (a i : ℕ∞) * z) (w383593 i))
  have h1 : w900427 (T.ideal.comap π) (w740098 hC').genericPoint
      = ∑ i : Fin T.boundary.length, (a i : ℕ∞) *
          w900427 ((T.boundary.get i).comap π)
            (w740098 hC').genericPoint := by
    rw [← e0, e2]
    exact Finset.sum_congr rfl fun i _ => w694113 i
  have w642795 : ∀ i : Fin T.boundary.length,
      w900427 ((T.boundary.get i).comap π)
          (w740098 hC').genericPoint
        = (((if w141035 π (w842287 T.ideal T.mult T.boundary) T.boundary i ∈ J'
              then 1 else 0)
            + (if i ∈ w488380 T.ideal T.mult T.boundary then 1 else 0) : ℕ) : ℕ∞) := by
    intro i
    obtain ⟨ε, w701913, w388397, w618006⟩ :=
      w919665 w012606 hT h π q hT'.valid.smooth hπ i
        (w740098 hC').genericPoint
    have w213175 : w138317 π (w842287 T.ideal T.mult T.boundary)
        (T.boundary.get i) ∈ (w990406 T π q I').boundary := by
      simp only [w598668]
      exact List.mem_append_left _
        (List.mem_map_of_mem
          (f := w138317 π (w842287 T.ideal T.mult T.boundary)) (by simp))
    have hstrict : w900427 (w138317 π (w842287 T.ideal T.mult T.boundary)
          (T.boundary.get i)) (w740098 hC').genericPoint
        = ((if w141035 π (w842287 T.ideal T.mult T.boundary) T.boundary i ∈ J'
            then 1 else 0 : ℕ) : ℕ∞) := by
      by_cases hi : w141035 π (w842287 T.ideal T.mult T.boundary) T.boundary i ∈ J'
      · have hmem := (w152006
          (w141035 π (w842287 T.ideal T.mult T.boundary) T.boundary i)).2 hi
        rw [w452823] at hmem
        have w313712 : w900427 (w138317 π (w842287 T.ideal T.mult T.boundary)
            (T.boundary.get i)) (w740098 hC').genericPoint = 1 :=
          w012606.w744815 (w990406 T π q I') hT'.valid _ w213175 _ hmem
        rw [w313712]
        simp [hi]
      · have hnot : (w740098 hC').genericPoint ∉
            (w138317 π (w842287 T.ideal T.mult T.boundary)
              (T.boundary.get i)).support := by
          intro hc
          refine hi ((w152006
            (w141035 π (w842287 T.ideal T.mult T.boundary) T.boundary i)).1 ?_)
          rw [w452823]
          exact hc
        rw [(w392610 _ _).2 hnot]
        simp [hi]
    have w064700 : ε = (if i ∈ w488380 T.ideal T.mult T.boundary then 1 else 0) := by
      by_cases hi : i ∈ w488380 T.ideal T.mult T.boundary
      · rw [if_pos hi]
        exact w388397.2 ⟨⊤, trivial, fun y hy => w070465 i hi hy.1⟩
      · rw [if_neg hi]
        rcases w701913 with h0 | h1
        · exact h0
        · exfalso
          obtain ⟨V, w552039, w069016⟩ := w388397.1 h1
          exact hi (w047946 i V w552039 w069016)
    rw [w618006, hstrict, w672451, mul_one, w064700, Nat.cast_add]
  have hA : ∑ i : Fin T.boundary.length,
      a i * ((if w141035 π (w842287 T.ideal T.mult T.boundary) T.boundary i ∈ J'
        then 1 else 0 : ℕ))
      = ∑ i ∈ w102035 π (w842287 T.ideal T.mult T.boundary) T.boundary J', a i := by
    simp [w102035, mul_ite, mul_one, mul_zero, Finset.sum_filter]
  have hB : ∑ i : Fin T.boundary.length,
      a i * ((if i ∈ w488380 T.ideal T.mult T.boundary then 1 else 0 : ℕ))
      = ∑ j ∈ w488380 T.ideal T.mult T.boundary, a j := by
    simp [mul_ite, mul_one, mul_zero, Finset.sum_ite_mem]
  have w083233 : ∑ i : Fin T.boundary.length,
      a i * ((if w141035 π (w842287 T.ideal T.mult T.boundary) T.boundary i ∈ J'
          then 1 else 0)
        + (if i ∈ w488380 T.ideal T.mult T.boundary then 1 else 0))
      = (∑ i ∈ w102035 π (w842287 T.ideal T.mult T.boundary) T.boundary J', a i)
        + ∑ j ∈ w488380 T.ideal T.mult T.boundary, a j := by
    calc ∑ i : Fin T.boundary.length,
        a i * ((if w141035 π (w842287 T.ideal T.mult T.boundary) T.boundary i ∈ J'
            then 1 else 0)
          + (if i ∈ w488380 T.ideal T.mult T.boundary then 1 else 0))
        = ∑ i : Fin T.boundary.length,
            (a i * (if w141035 π (w842287 T.ideal T.mult T.boundary) T.boundary i ∈ J'
              then 1 else 0)
              + a i * (if i ∈ w488380 T.ideal T.mult T.boundary then 1 else 0)) :=
          Finset.sum_congr rfl fun i _ => mul_add _ _ _
      _ = (∑ i : Fin T.boundary.length,
            a i * (if w141035 π (w842287 T.ideal T.mult T.boundary) T.boundary i ∈ J'
              then 1 else 0))
          + ∑ i : Fin T.boundary.length,
            a i * (if i ∈ w488380 T.ideal T.mult T.boundary then 1 else 0) :=
          Finset.sum_add_distrib
      _ = (∑ i ∈ w102035 π (w842287 T.ideal T.mult T.boundary) T.boundary J', a i)
          + ∑ j ∈ w488380 T.ideal T.mult T.boundary, a j := by rw [hA, hB]
  have w024439 : w477513 T.ideal C₀
      = ((∑ j ∈ w488380 T.ideal T.mult T.boundary, a j : ℕ) : ℕ∞) :=
    w494606 w012606 hT
      (w023270 T.ideal T.mult T.boundary hC₀) w489349 U hU a w295639
  have w758797 : ∑ i : Fin T.boundary.length, (a i : ℕ∞) *
        w900427 ((T.boundary.get i).comap π)
          (w740098 hC').genericPoint
      = ((∑ i : Fin T.boundary.length,
          a i * ((if w141035 π (w842287 T.ideal T.mult T.boundary) T.boundary i ∈ J'
              then 1 else 0)
            + (if i ∈ w488380 T.ideal T.mult T.boundary then 1 else 0)) : ℕ) : ℕ∞) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [w642795 i, Nat.cast_mul]
  have key : (T.mult : ℕ∞) + w900427 I' (w740098 hC').genericPoint
      = ((∑ i ∈ w102035 π (w842287 T.ideal T.mult T.boundary) T.boundary J', a i : ℕ) : ℕ∞)
        + ((∑ j ∈ w488380 T.ideal T.mult T.boundary, a j : ℕ) : ℕ∞) := by
    rw [← h3, h1, w758797, w083233, Nat.cast_add]
  rw [w828090 I' hC', w024439,
    add_comm (w900427 I' (w740098 hC').genericPoint) ((T.mult : ℕ∞))]
  exact key

private theorem w465033 (w012606 : w565862.{u})
    {T : w933046.{u}} (hT : w067216.w006461 T)
    (h : w814858 T.ideal T.mult T.boundary ≠ 0)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme) (q : X' ⟶ Spec (CommRingCat.of T.base))
    (hπ : w718279 π (w842287 T.ideal T.mult T.boundary))
    (I' : X'.IdealSheafData)
    (hI' : (w842287 T.ideal T.mult T.boundary).comap π ^ T.mult * I' =
      T.ideal.comap π)
    (hT' : w067216.w006461 (w990406 T π q I'))
    (hr : w814858 I' T.mult
        (w442340 π (w842287 T.ideal T.mult T.boundary) T.boundary)
      = w814858 T.ideal T.mult T.boundary)
    (w573381 : w265872 I' T.mult
             (w442340 π (w842287 T.ideal T.mult T.boundary) T.boundary)
      = w265872 T.ideal T.mult T.boundary)
    {J' : Finset (Fin (w442340 π (w842287 T.ideal T.mult T.boundary)
      T.boundary).length)}
    {C' : Set ↥X'}
    (w000358 : w549788 I' T.mult
      (w442340 π (w842287 T.ideal T.mult T.boundary) T.boundary)
      (w814858 I' T.mult
        (w442340 π (w842287 T.ideal T.mult T.boundary) T.boundary)) J' C')
    (w933945 : w477513 I' C'
      = w265872 I' T.mult
        (w442340 π (w842287 T.ideal T.mult T.boundary) T.boundary)) :
    w690447 π (w842287 T.ideal T.mult T.boundary) T.boundary ∉ J' := by
  classical
  intro hnew
  have : CharZero T.base := hT.valid.charZero
  have : AlgebraicGeometry.Smooth q := hT'.valid.smooth
  have w987736 : C' ∈ v932612
      (w442340 π (w842287 T.ideal T.mult T.boundary) T.boundary) J' := by
    have hc := w000358
    unfold w549788 at hc
    tauto
  have hC'' : C' ∈ v932612 (w990406 T π q I').boundary J' := w987736
  have w152006 : ∀ i : Fin (w442340 π
      (w842287 T.ideal T.mult T.boundary) T.boundary).length,
      ((w740098 w987736).genericPoint ∈
        ((w442340 π (w842287 T.ideal T.mult T.boundary)
          T.boundary).get i).support) ↔ i ∈ J' :=
    fun i => w628220 w012606 hT' hC'' i
  have w558622 : (w740098 w987736).genericPoint ∈
      (w642662 π (w842287 T.ideal T.mult T.boundary)).support := by
    have hx := (w152006 (w690447 π (w842287 T.ideal T.mult T.boundary) T.boundary)).2 hnew
    rwa [w072467] at hx
  have w230561 : (w740098 w987736).genericPoint ∈
      ((w842287 T.ideal T.mult T.boundary).comap π).support := by
    rw [← w319826]
    exact w558622
  have w451939 : π (w740098 w987736).genericPoint ∈
      (w842287 T.ideal T.mult T.boundary).support :=
    (AlgebraicGeometry.Scheme.IdealSheafData.w987728 ..).mp w230561
  have w680443 : π (w740098 w987736).genericPoint ∈
      (↑(w842287 T.ideal T.mult T.boundary).support : Set ↥T.scheme) := w451939
  have hcos : π (w740098 w987736).genericPoint ∈
      w185976 T.ideal T.mult := w471561 w012606 hT h w680443
  obtain ⟨U, hU, a, w295639⟩ := hT.w901108 _ hcos
  have w567342 : π (w740098 w987736).genericPoint ∈
      w970183 T.ideal T.mult T.boundary := by
    rw [← w927588 w012606 hT h]
    exact w680443
  rw [w016026] at w567342
  obtain ⟨C₀, hC₀, w489349⟩ := Set.mem_sUnion.1 w567342
  have w435385 := w185054 w012606 hT h π q hπ I' hI' hT'
    hnew w987736 U hU a w295639 hC₀ w489349
  have w961853 : w477513 T.ideal C₀ = w265872 T.ideal T.mult T.boundary :=
    ((w226698 T.ideal T.mult T.boundary C₀).1 hC₀).2
  have hvU : w477513 I' C' = w265872 T.ideal T.mult T.boundary := by rw [w933945, w573381]
  rw [hvU, w961853] at w435385
  have w922674 : w265872 T.ideal T.mult T.boundary < ⊤ := (w259122 w012606 hT h).2.2.2
  obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.1 (ne_of_lt w922674)
  rw [← hN] at w435385
  have w727316 : N + T.mult
      = (∑ i ∈ w102035 π (w842287 T.ideal T.mult T.boundary) T.boundary J', a i) + N := by
    exact_mod_cast w435385
  have w498260 : (∑ i ∈ w102035 π (w842287 T.ideal T.mult T.boundary) T.boundary J', a i)
      = T.mult := by omega
  have w155656 : 1 ≤ T.mult := hT.valid.one_le_mult
  have w773853 :
      1 ≤ (w102035 π (w842287 T.ideal T.mult T.boundary) T.boundary J').card := by
    rcases Finset.eq_empty_or_nonempty
        (w102035 π (w842287 T.ideal T.mult T.boundary) T.boundary J') with he | w713276
    · exfalso
      rw [he, Finset.sum_empty] at w498260
      omega
    · exact Finset.card_pos.2 w713276
  have w157548 : ∀ j ∈ w102035 π (w842287 T.ideal T.mult T.boundary) T.boundary J',
      π (w740098 w987736).genericPoint ∈ (T.boundary.get j).support := by
    intro j hj
    have hj' : w141035 π (w842287 T.ideal T.mult T.boundary) T.boundary j ∈ J' :=
      (w055642 π (w842287 T.ideal T.mult T.boundary) T.boundary J' j).1 hj
    have hmem := (w152006
      (w141035 π (w842287 T.ideal T.mult T.boundary) T.boundary j)).2 hj'
    rw [w452823] at hmem
    obtain ⟨ε, w701913, w388397, w618006⟩ :=
      w919665 w012606 hT h π q hT'.valid.smooth hπ j
        (w740098 w987736).genericPoint
    have h1 : (1 : ℕ∞) ≤ w900427 (w138317 π (w842287 T.ideal T.mult T.boundary)
        (T.boundary.get j)) (w740098 w987736).genericPoint :=
      (w723165 _ _).2 hmem
    have h2 : (1 : ℕ∞) ≤ w900427 ((T.boundary.get j).comap π)
        (w740098 w987736).genericPoint := by
      rw [w618006]
      exact le_trans h1 le_self_add
    have h3 : (w740098 w987736).genericPoint ∈
        ((T.boundary.get j).comap π).support :=
      (w723165 _ _).1 h2
    exact (AlgebraicGeometry.Scheme.IdealSheafData.w987728 ..).mp h3
  have hsupp : π (w740098 w987736).genericPoint ∈
      (w265349 T.boundary
        (w102035 π (w842287 T.ideal T.mult T.boundary) T.boundary J')).support :=
    w834449 T.boundary
      (w102035 π (w842287 T.ideal T.mult T.boundary) T.boundary J') _ w157548
  obtain ⟨C₁, w096432, w383272⟩ := w529173
    (↑(w265349 T.boundary
      (w102035 π (w842287 T.ideal T.mult T.boundary) T.boundary J')).support :
        Set ↥T.scheme) _ hsupp
  have hC₁ : C₁ ∈ v932612 T.boundary
      (w102035 π (w842287 T.ideal T.mult T.boundary) T.boundary J') :=
    (w050688 _ _ _).2 w383272
  have w045211 : w477513 T.ideal C₁
      = ((∑ i ∈ w102035 π (w842287 T.ideal T.mult T.boundary) T.boundary J',
          a i : ℕ) : ℕ∞) :=
    w494606 w012606 hT hC₁ w096432 U hU a w295639
  have w573297 : w549788 T.ideal T.mult T.boundary
      (w102035 π (w842287 T.ideal T.mult T.boundary) T.boundary J').card
      (w102035 π (w842287 T.ideal T.mult T.boundary) T.boundary J') C₁ := by
    unfold w549788
    refine ⟨rfl, hC₁, ?_⟩
    rw [w045211, w498260]
  have hex : ∃ r : ℕ, 1 ≤ r ∧ ∃ (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme),
      w549788 T.ideal T.mult T.boundary r J C :=
    ⟨_, w773853, _, _, w573297⟩
  have hle := (w539173 T.ideal T.mult T.boundary hex).2.2 _ w773853 _ _ w573297
  have w554222 : J'.card = w814858 I' T.mult
      (w442340 π (w842287 T.ideal T.mult T.boundary) T.boundary) := by
    have hc := w000358
    unfold w549788 at hc
    exact hc.1
  have w132578 : (w102035 π (w842287 T.ideal T.mult T.boundary) T.boundary J').card + 1
      = J'.card :=
    w775180 π (w842287 T.ideal T.mult T.boundary) T.boundary J' hnew
  rw [hr] at w554222
  omega

theorem w398813 (w012606 : w565862.{u})
    {T : w933046.{u}} (hT : w067216.w006461 T)
    (h : w814858 T.ideal T.mult T.boundary ≠ 0)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme) (q : X' ⟶ Spec (CommRingCat.of T.base))
    (hπ : w718279 π (w842287 T.ideal T.mult T.boundary))
    (I' : X'.IdealSheafData)
    (hI' : (w842287 T.ideal T.mult T.boundary).comap π ^ T.mult * I' =
      T.ideal.comap π)
    (hT' : w067216.w006461 (w990406 T π q I'))
    (_h' : w814858 I' T.mult
      (w442340 π (w842287 T.ideal T.mult T.boundary) T.boundary) ≠ 0)
    (hr : w814858 I' T.mult
        (w442340 π (w842287 T.ideal T.mult T.boundary) T.boundary)
      = w814858 T.ideal T.mult T.boundary)
    (w573381 : w265872 I' T.mult
             (w442340 π (w842287 T.ideal T.mult T.boundary) T.boundary)
      = w265872 T.ideal T.mult T.boundary) :
    (w992990 I' T.mult
        (w442340 π (w842287 T.ideal T.mult T.boundary) T.boundary)).ncard
      < (w992990 T.ideal T.mult T.boundary).ncard := by
  classical
  have : CharZero T.base := hT.valid.charZero
  have : AlgebraicGeometry.Smooth q := hT'.valid.smooth
  have w051397 : (w992990 T.ideal T.mult T.boundary).Finite :=
    w733359 w012606 hT
  have w113067 := (w590766 w012606 hT h).1
  unfold w912014 at w113067
  obtain ⟨C₀, w909845, w417522⟩ := w113067
  have w124155 : C₀ ∈ w833911 T.ideal T.mult T.boundary :=
    (w226698 T.ideal T.mult T.boundary C₀).2 ⟨w909845, w417522⟩
  have hp₀ : (w488380 T.ideal T.mult T.boundary, C₀)
      ∈ w992990 T.ideal T.mult T.boundary :=
    (w047894 T.ideal T.mult T.boundary _).2 ⟨w909845, w417522⟩
  have hπ' : w718279 π (w890471 T.boundary (w488380 T.ideal T.mult T.boundary)
      (w833911 T.ideal T.mult T.boundary)
      (w249848 w012606 hT)) := by
    rw [← w525109 w012606 hT h]
    exact hπ
  have htc := w012606.w481819 T hT.valid
    (w488380 T.ideal T.mult T.boundary)
    (w833911 T.ideal T.mult T.boundary)
    (w023270 T.ideal T.mult T.boundary)
    (w249848 w012606 hT) X' π hπ'
  rw [← w525109 w012606 hT h] at htc
  have w036682 : ∀ p ∈ w992990 I' T.mult
      (w442340 π (w842287 T.ideal T.mult T.boundary) T.boundary),
      ((w102035 π (w842287 T.ideal T.mult T.boundary) T.boundary p.1,
          closure (⇑π '' p.2)) ∈ w992990 T.ideal T.mult T.boundary) ∧
        closure (⇑π '' p.2) ∉ w833911 T.ideal T.mult T.boundary ∧
        w690447 π (w842287 T.ideal T.mult T.boundary) T.boundary ∉ p.1 ∧
        p.2 = closure ((⇑π ⁻¹' closure (⇑π '' p.2)) \
          (↑(w642662 π (w842287 T.ideal T.mult T.boundary)).support :
            Set ↥X')) := by
    intro p hp
    obtain ⟨w000358, w933945⟩ := (w047894 I' T.mult
      (w442340 π (w842287 T.ideal T.mult T.boundary) T.boundary) p).1 hp
    have hnew := w465033 w012606 hT h π q hπ I' hI' hT' hr w573381
      w000358 w933945
    have w987736 : p.2 ∈ v932612
        (w442340 π (w842287 T.ideal T.mult T.boundary) T.boundary) p.1 := by
      have hc := w000358
      unfold w549788 at hc
      tauto
    have w093376 : p.2 ∈ v932612
        (w442340 π (w842287 T.ideal T.mult T.boundary) T.boundary)
        ((w102035 π (w842287 T.ideal T.mult T.boundary) T.boundary p.1).image
          (w141035 π (w842287 T.ideal T.mult T.boundary) T.boundary)) := by
      rw [w581432 π (w842287 T.ideal T.mult T.boundary) T.boundary p.1
        hnew]
      exact w987736
    have hgen : IsGenericPoint (w740098 w093376).genericPoint p.2 :=
      w317474 w093376
    obtain ⟨hoff, C, hC, w296080, w702438, hlast⟩ :=
      htc (w102035 π (w842287 T.ideal T.mult T.boundary) T.boundary p.1) p.2 w093376 _ hgen
    have w714616 : IsIrreducible C := w740098 hC
    have w746262 : IsClosed C := w050575 hC
    have w830851 : IsGenericPoint w714616.genericPoint C :=
      w317474 hC
    have w949084 : π (w740098 w093376).genericPoint = w714616.genericPoint :=
      hlast _ w830851
    have w839707 : closure (⇑π '' p.2) = C := by
      rw [w596947 (f := ⇑π) π.continuous hgen, w949084, w830851]
    have w722790 : IsIrreducible (⇑π '' p.2) :=
      (w740098 w093376).image _ π.continuous.continuousOn
    have w147230 : closure (⇑π '' p.2) = closure C := by
      rw [w839707, w746262.closure_eq]
    have w030996 : w477513 I' p.2 = w477513 T.ideal C := by
      have h1 := w204696 w012606 hT h π hπ I' hI' w093376 hoff
      rw [h1]
      exact w493484 T.ideal w722790 w714616 w147230
    have w486666 : w477513 T.ideal C = w265872 T.ideal T.mult T.boundary := by
      rw [← w030996, w933945, w573381]
    refine ⟨?_, ?_, hnew, ?_⟩
    · refine (w047894 T.ideal T.mult T.boundary _).2 ⟨?_, ?_⟩
      · unfold w549788
        refine ⟨?_, ?_, ?_⟩
        · rw [w328957 π (w842287 T.ideal T.mult T.boundary)
            T.boundary p.1 hnew]
          have hc := w000358
          unfold w549788 at hc
          rw [hc.1]
          exact hr
        · rw [w839707]
          exact hC
        · rw [w839707, w486666]
          exact (w259122 w012606 hT h).2.2.1
      · rw [w839707, w486666]
    · rw [w839707]
      exact w296080
    · rw [w839707]
      exact w702438
  have hinj : Set.InjOn
      (fun p : Finset (Fin (w442340 π
          (w842287 T.ideal T.mult T.boundary) T.boundary).length) × Set ↥X' =>
        (w102035 π (w842287 T.ideal T.mult T.boundary) T.boundary p.1,
          closure (⇑π '' p.2)))
      (w992990 I' T.mult
        (w442340 π (w842287 T.ideal T.mult T.boundary) T.boundary)) := by
    intro p hp p' hp' heq
    obtain ⟨-, -, hnew1, w161531⟩ := w036682 p hp
    obtain ⟨-, -, hnew2, w596742⟩ := w036682 p' hp'
    have w513829 : w102035 π (w842287 T.ideal T.mult T.boundary) T.boundary p.1
        = w102035 π (w842287 T.ideal T.mult T.boundary) T.boundary p'.1 :=
      congrArg Prod.fst heq
    have hC : closure (⇑π '' p.2) = closure (⇑π '' p'.2) := congrArg Prod.snd heq
    have hfst : p.1 = p'.1 := by
      rw [← w581432 π (w842287 T.ideal T.mult T.boundary) T.boundary p.1
          hnew1,
        ← w581432 π (w842287 T.ideal T.mult T.boundary) T.boundary p'.1
          hnew2,
        w513829]
    have hsnd : p.2 = p'.2 := by
      rw [w161531, hC]
      exact w596742.symm
    exact Prod.ext hfst hsnd
  have w102701 : (fun p : Finset (Fin (w442340 π
        (w842287 T.ideal T.mult T.boundary) T.boundary).length) × Set ↥X' =>
      (w102035 π (w842287 T.ideal T.mult T.boundary) T.boundary p.1,
        closure (⇑π '' p.2))) ''
      (w992990 I' T.mult
        (w442340 π (w842287 T.ideal T.mult T.boundary) T.boundary))
      ⊆ w992990 T.ideal T.mult T.boundary := by
    rintro _ ⟨p, hp, rfl⟩
    exact (w036682 p hp).1
  have w997734 : (w488380 T.ideal T.mult T.boundary, C₀) ∉
      (fun p : Finset (Fin (w442340 π
          (w842287 T.ideal T.mult T.boundary) T.boundary).length) × Set ↥X' =>
        (w102035 π (w842287 T.ideal T.mult T.boundary) T.boundary p.1,
          closure (⇑π '' p.2))) ''
      (w992990 I' T.mult
        (w442340 π (w842287 T.ideal T.mult T.boundary) T.boundary)) := by
    rintro ⟨p, hp, heq⟩
    have hsnd : closure (⇑π '' p.2) = C₀ := congrArg Prod.snd heq
    refine (w036682 p hp).2.1 ?_
    rw [hsnd]
    exact w124155
  have hss : (fun p : Finset (Fin (w442340 π
        (w842287 T.ideal T.mult T.boundary) T.boundary).length) × Set ↥X' =>
      (w102035 π (w842287 T.ideal T.mult T.boundary) T.boundary p.1,
        closure (⇑π '' p.2))) ''
      (w992990 I' T.mult
        (w442340 π (w842287 T.ideal T.mult T.boundary) T.boundary))
      ⊂ w992990 T.ideal T.mult T.boundary := by
    refine Set.ssubset_iff_subset_ne.2 ⟨w102701, ?_⟩
    intro w214820
    apply w997734
    rw [w214820]
    exact hp₀
  have hlt := Set.ncard_lt_ncard hss w051397
  rwa [Set.InjOn.ncard_image hinj] at hlt

end w947660

end
