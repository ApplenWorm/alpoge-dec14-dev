import Mathlib
import R.M97060
import R.M29553
import R.M91027
import R.M53566
import R.M67285
import R.M44920
import R.M28420
import R.M44529
import R.M37079
import R.M91976
import R.M11996
import R.M17238
import R.M23214
import R.M62783
import R.M29989
import R.M96559
import R.M47902
import R.M47130
import R.M88987
import R.M04054
import R.M49967
import R.M19847
import R.M99152
import R.M25883
import R.M94005
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

def w676591 {k : Type u} [Field k] (D : w626797.{u} k) : Prop :=
  w082766 D.w678970 D.w011900 D.ideal 1 D.w355948 D.center

theorem w348038 (k : Type u) [Field k] :
    w357905 (fun D : w626797.{u} k => w676591 D) := by
  intro D A e hD
  show w082766 (D.v412612 e).w678970 (D.v412612 e).w011900 (D.v412612 e).ideal 1
      (D.v412612 e).w355948 (D.v412612 e).center
  rw [w626797.w606141, w626797.w895622, w626797.w251100,
    w626797.w696643]
  exact w082766.w519220 e hD

namespace w180780

def w879272 (hinv : w863653.{u}) (A : ℕ → w015599.{u}) (P : ℕ → Prop)
    (T : w933046.{u}) (h : w266125.v724991 P T) : Prop :=
  ∀ hft : AlgebraicGeometry.LocallyOfFiniteType
      ((w329585 T h.valid hinv A).proj (w329585 T h.valid hinv A).length ≫
        (w461099.w679634 T h.valid).w011900),
    ∀ w062960 : (w389887.w572565 (A 0 (w908688 T h.valid hinv A hft)).tow129261).w817765
        ((w329585 T h.valid hinv A).proj (w329585 T h.valid hinv A).length ≫
          (w461099.w679634 T h.valid).w011900)
        ((w329585 T h.valid hinv A).ideal (w329585 T h.valid hinv A).length)
        (w461099.w679634 T h.valid).mult
        ((w329585 T h.valid hinv A).boundary (w329585 T h.valid hinv A).length),
      ∀ i < (A 0 (w908688 T h.valid hinv A hft)).length,
        w676591
          ((w281069 (w461099.w679634 T h.valid)
              (w329585 T h.valid hinv A) hft
              [w302673.w850510 (w329585 T h.valid hinv A)
                (w461099.w347473 T h.valid)]
              (w461099.w679634 T h.valid).boundary.length
              (A 0 (w908688 T h.valid hinv A hft)) w062960).w767405 i)

private theorem w675906 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (u : w519411 p I m E) (D : (u.obj 0).IdealSheafData) (C : X.IdealSheafData)
    (hC : C ∈ E) (hD : D = C.comap u.tow389887.isoZero.hom) :
    D ∈ u.boundary 0 := by
  subst hD
  rw [u.boundary_zero]
  exact List.mem_map.2 ⟨C, hC, rfl⟩

private theorem w807541 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (u : w519411 p I m E)
    (hN : ∀ i ≤ u.length, AlgebraicGeometry.IsLocallyNoetherian (u.obj i))
    {t : ℕ} (ht : t < u.length) (x : ↥(u.obj (t + 1)))
    (hx : ∃ J ∈ u.boundary t, (u.map t) x ∈ (J.support : Set ↥(u.obj t))) :
    ∃ J ∈ u.boundary (t + 1), x ∈ (J.support : Set ↥(u.obj (t + 1))) := by
  obtain ⟨J, w513829, hJx⟩ := hx
  have h1 : x ∈ ⇑(u.map t) ⁻¹' (⋃ C ∈ u.boundary t, (C.support : Set ↥(u.obj t))) := by
    simp only [Set.mem_preimage, Set.mem_iUnion, exists_prop]
    exact ⟨J, w513829, hJx⟩
  have h2 := u.w469671 hN ht h1
  simp only [Set.mem_iUnion, exists_prop] at h2
  exact h2

private theorem w745684 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (u : w519411 p I m E)
    (hN : ∀ i ≤ u.length, AlgebraicGeometry.IsLocallyNoetherian (u.obj i))
    (D : ∀ t : ℕ, (u.obj t).IdealSheafData)
    (hD0 : D 0 ∈ u.boundary 0)
    (w424931 : ∀ t, t < u.length → ∀ x : ↥(u.obj (t + 1)),
      x ∈ ((D (t + 1)).support : Set ↥(u.obj (t + 1))) →
        (u.map t) x ∈ ((D t).support : Set ↥(u.obj t))) :
    ∀ t, t ≤ u.length → ∀ x : ↥(u.obj t), x ∈ ((D t).support : Set ↥(u.obj t)) →
      ∃ J ∈ u.boundary t, x ∈ (J.support : Set ↥(u.obj t)) := by
  intro t
  induction t with
  | zero =>
      intro _ x hx
      exact ⟨D 0, hD0, hx⟩
  | succ n ih =>
      intro hn x hx
      have hn' : n < u.length := hn
      exact w807541 u hN hn' x (ih (le_of_lt hn') _ (w424931 n hn' x hx))

private theorem w928574 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (u : w519411 p I m E)
    (hN : ∀ i ≤ u.length, AlgebraicGeometry.IsLocallyNoetherian (u.obj i))
    (D : ∀ t : ℕ, (u.obj t).IdealSheafData)
    (hD0 : D 0 ∈ u.boundary 0)
    (w424931 : ∀ t, t < u.length → ∀ x : ↥(u.obj (t + 1)),
      x ∈ ((D (t + 1)).support : Set ↥(u.obj (t + 1))) →
        (u.map t) x ∈ ((D t).support : Set ↥(u.obj t)))
    (w362383 : ∀ t, t < u.length →
      ((u.center t).support : Set ↥(u.obj t)) ⊆ ((D t).support : Set ↥(u.obj t))) :
    ∀ i < u.length, w676591 (u.w767405 i) := by
  intro i hi
  refine w082766.w386966 ?_
  intro x hx
  have hx' : x ∈ ((u.center i).support : Set ↥(u.obj i)) := hx
  obtain ⟨J, w513829, hJx⟩ := w745684 u hN D hD0 w424931 i (le_of_lt hi) x (w362383 i hi hx')
  exact (w626797.w870822 (u.w767405 i) x).2 ⟨J, w513829, hJx⟩

private theorem w490239 (w254445 : w309387.{u}) (hinv : w863653.{u}) (P : ℕ → Prop)
    (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (A : ℕ → w015599.{u})
    (B : w015599.{u}) (j : ℕ) (hspec : w883508 P j (A j) B)
    (T S : w933046.{u}) (hV : S.v225906) (hdim : S.dim ≤ T.dim) (w790002 : P T.dim)
    (hO : ∀ x : ↥S.scheme, w900427 S.ideal x ≤ (S.mult : ℕ∞))
    (s : w519411 S.w011900 S.ideal S.mult S.boundary)
    (hj : j < S.boundary.length)
    (hs : ∀ i < s.length, w676591 (s.w767405 i)) :
    ∀ i < (w302673.w562648 hinv T (w266125.w026138 A T) S s [] 0 j).length,
      w676591
        ((w302673.w562648 hinv T (w266125.w026138 A T) S s [] 0
          j).w767405 i) := by
  have hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.w011900) :=
    w961802 w254445 S hV s s.length le_rfl
  have w745809 : w059955 (s.proj s.length ≫ S.w011900) (s.boundary s.length) := by
    have h0 := (w254445.w295505 S hV s.w134221 s.length le_rfl).w240350
    rw [w933046.w266078, w933046.w180483,
      w519411.w093766, w519411.w059440] at h0
    exact h0
  have w937731 : w059955 (s.proj s.length ≫ S.w011900)
      ([] ++ (s.boundary s.length).drop 0) := by
    rw [List.nil_append, List.drop_zero]
    exact w745809
  have hVc : (w461099.w187242 S s hft [] 0).v225906 :=
    w048870 w254445 S hV s hft [] 0 w937731
  have w883709 : (w461099.w187242 S s hft [] 0).dim ≤ T.dim :=
    w254445.w499026 hV s hft [] 0 hdim
  have w528673 : P (w461099.w187242 S s hft [] 0).dim := hmono _ _ w883709 w790002
  have hbl : (s.boundary s.length).length = S.boundary.length + s.length :=
    w519411.v187345 s s.length le_rfl
  have w346052 : j < ([] ++ (s.boundary s.length).drop 0).length := by
    simp only [List.nil_append, List.drop_zero, hbl]
    omega
  have hsep : ∀ C ∈ (s.boundary s.length).take 0,
      w185976 (s.ideal s.length) S.mult ∩ (C.support : Set ↥(s.obj s.length)) = ∅ := by
    intro C hC
    simp at hC
  have w699123 := w134973.w206861 w254445 S hV hV.one_le_mult hO s hft [] 0 hVc
  have w634891 := w134973.w654306 w254445 S hV hV.one_le_mult hO s hft [] 0 hVc
  have w839087 : j < (w461099.w187242 S s hft [] 0).boundary.length := by
    rw [w461099.w007961]
    exact w346052
  obtain ⟨w385141, bv, -, hD0, w362383, hbt, w914324, -, -⟩ :=
    hspec.shape (w461099.w187242 S s hft [] 0) hVc w528673 w699123 w634891 w839087
  obtain ⟨w062960, heq, -⟩ :=
    w134973.w063499 w254445 hinv T P A B j hspec
      (w266125.w026138 A T) (fun _ _ _ => rfl) S hV hV.one_le_mult hO s [] 0 hft
      w883709 w528673 hVc w346052 hsep
  rw [heq]
  intro i hi
  refine w519411.w096250 s _ hinv (fun w387423 => w676591 w387423)
    (w348038 S.base) hs ?_ i hi
  have w155652 : (w461099.w187242 S s hft [] 0).boundary = s.boundary s.length := by
    rw [w461099.w007961]
    simp
  have w475601 : (w461099.w187242 S s hft [] 0).boundary.get ⟨j, w839087⟩ ∈
      s.boundary s.length := by
    rw [← w155652]
    exact List.getElem_mem w839087
  refine w928574 _ ?_ w385141 ?_ ?_ ?_
  · intro n hn
    exact w569533 w254445 S hV s hft [] 0 hVc
      (A j (w461099.w187242 S s hft [] 0)) n hn
  · exact w675906
      ((w389887.w572565 (A j (w461099.w187242 S s hft [] 0)).tow129261).w796055
        (s.proj s.length ≫ S.w011900) (s.ideal s.length) S.mult (s.boundary s.length) w062960)
      (w385141 0) ((w461099.w187242 S s hft [] 0).boundary.get ⟨j, w839087⟩) w475601 hD0
  · intro n hn x hx
    by_cases w055743 : bv = true ∧ n = 0
    · have w316677 : w385141 (n + 1) = (w385141 n).comap
          ((A j (w461099.w187242 S s hft [] 0)).w058096 n) := by
        obtain ⟨w812845, rfl⟩ := w055743
        exact (hbt w812845).2.2
      rw [w316677] at hx
      have hx2 : x ∈ ((w385141 n).comap
          ((A j (w461099.w187242 S s hft [] 0)).w058096 n)).support := hx
      exact (w325226 _ _ x).1 hx2
    · rw [w914324 n hn w055743] at hx
      exact w746250 _ _ _ hx
  · exact w362383

theorem w167046 (w254445 : w309387.{u}) (hinv : w863653.{u}) (P : ℕ → Prop)
    (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (A : ℕ → w015599.{u})
    (B : w015599.{u}) (hspec : ∀ j : ℕ, w883508 P j (A j) B)
    (T : w933046.{u}) (h : w266125.v724991 P T)
    (w632393 : w879272 hinv A P T h) (w010808 : T.mult = 1) (t : ℕ)
    (ht : t <
      (w461099.w381094 T h.valid hinv (w266125.w026138 A T)).length) :
    w082766
      ((w461099.w381094 T h.valid hinv
        (w266125.w026138 A T)).w134221.v482225 t)
      ((w461099.w381094 T h.valid hinv
          (w266125.w026138 A T)).w134221.w011900 t ≫
        (w461099.w679634 T h.valid).w011900)
      ((w461099.w381094 T h.valid hinv
        (w266125.w026138 A T)).w134221.ideal t) 1
      ((w461099.w381094 T h.valid hinv
        (w266125.w026138 A T)).w134221.w157866 t)
      ((w461099.w381094 T h.valid hinv
        (w266125.w026138 A T)).w134221.center t) := by
  have hV : (w461099.w679634 T h.valid).v225906 := w469634 w254445 P T h
  have hO := w438046 w254445 P T h
  have w544281 : (w461099.w679634 T h.valid).dim ≤ T.dim :=
    w254445.w604523 T h.valid
  have main : ∀ j : ℕ, j ≤ (w461099.w679634 T h.valid).boundary.length →
      ∀ i < (w302673.w080757 hinv T (w266125.w026138 A T)
          (w461099.w679634 T h.valid) j).length,
        w676591 ((w302673.w080757 hinv T (w266125.w026138 A T)
          (w461099.w679634 T h.valid) j).w767405 i) := by
    intro j
    induction j with
    | zero =>
        intro _ i hi
        rw [w461099.w065790] at hi
        exact absurd hi (Nat.not_lt_zero i)
    | succ n ih =>
        intro hn
        have hnlt : n < (w461099.w679634 T h.valid).boundary.length := hn
        rw [w461099.w526323]
        exact w490239 w254445 hinv P hmono A B n (hspec n) T
          (w461099.w679634 T h.valid) hV w544281 h.w644766 hO _ hnlt
          (ih (le_of_lt hnlt))
  obtain ⟨hft, -, -, w062960, heq, -⟩ := w472380 w254445 hinv P hmono A B hspec T h
  have key : ∀ i < (w461099.w381094 T h.valid hinv
      (w266125.w026138 A T)).length,
      w676591 ((w461099.w381094 T h.valid hinv
        (w266125.w026138 A T)).w767405 i) := by
    rw [heq]
    intro i hi
    exact w519411.w096250 _ _ hinv (fun w387423 => w676591 w387423)
      (w348038 (w461099.w679634 T h.valid).base)
      (main _ le_rfl) (w632393 hft w062960) i hi
  have hk := key t ht
  unfold w676591 at hk
  rw [w519411.w798409] at hk
  rw [w519411.w559401]
  exact hk

end w180780

end w947660

end
