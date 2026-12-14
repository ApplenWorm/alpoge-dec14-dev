import Mathlib
import R.M61719
import R.M29553
import R.M91027
import R.M78032
import R.M37205
import R.M63285
import R.M50169
import R.M72912
import R.M28420
import R.M99844
import R.M81764
import R.M44066
import R.M03391
import R.M37445
import R.M20838
import R.M01475
import R.M88987
import R.M04054
import R.M49967
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

theorem w129261.w930373 {X : Scheme.{u}} (B B' : w129261 X)
    (h : B.length = 0) (h' : B'.length = 0) : B.v472058 B' := by
  have hl : (w389887.w572565 B).length = 0 := by
    rw [w389887.w196063]; exact h
  have hl' : (w389887.w572565 B').length = 0 := by
    rw [w389887.w196063]; exact h'
  have hz : ∀ i : ℕ, i ≤ (w389887.w572565 B).length → i = 0 := by
    intro i hi
    rw [hl] at hi
    exact Nat.le_zero.mp hi
  have w927688 : ∀ p : (w389887.w572565 B).obj 0 = (w389887.w572565 B).obj 0,
      eqToIso p = Iso.refl ((w389887.w572565 B).obj 0) := fun _ => rfl
  have w446625 : ∀ p : (w389887.w572565 B').obj 0 = (w389887.w572565 B').obj 0,
      eqToIso p = Iso.refl ((w389887.w572565 B').obj 0) := fun _ => rfl
  have key : (w389887.w572565 B).v751272.v472058 (w389887.w572565 B').v751272 := by
    refine w389887.w947526 (w389887.w572565 B) (w389887.w572565 B')
      (by rw [hl, hl'])
      (fun i hi => eqToIso (congrArg (w389887.w572565 B).obj (hz i hi)) ≪≫
        (w389887.w572565 B).isoZero ≪≫ (w389887.w572565 B').isoZero.symm ≪≫
          eqToIso (congrArg (w389887.w572565 B').obj (hz i hi).symm)) ?_ ?_ ?_
    · simp only [w927688, w446625, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, Category.assoc,
        Category.id_comp, Category.comp_id, Iso.inv_hom_id]
    · intro i hi
      exact absurd hi (by rw [hl]; exact Nat.not_lt_zero i)
    · intro i hi
      exact absurd hi (by rw [hl]; exact Nat.not_lt_zero i)
  exact ((w389887.w978116 B).symm.trans key).trans (w389887.w978116 B')

theorem w519411.w687664 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (d d' : w519411 p I m E) (h : d = d') :
    d.w134221.tow129261.v472058 d'.w134221.tow129261 := by
  subst h
  exact w129261.w151141 _

theorem w729554 (f : w015599.{u}) (T : w933046.{u})
    (p : T.scheme ⟶ Spec (CommRingCat.of T.base)) (I : T.scheme.IdealSheafData) (m : ℕ)
    (E : List T.scheme.IdealSheafData) (hp : p = T.w011900) (hI : I = T.ideal)
    (hm : m = T.mult) (hE : E = T.boundary) :
    (f { base := T.base, instField := T.instField, scheme := T.scheme, w011900 := p,
          ideal := I, mult := m, boundary := E }).tow129261.v472058 (f T).tow129261 := by
  subst hp
  subst hI
  subst hm
  subst hE
  exact w129261.w151141 _

theorem w570236.w578357 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {N : X.IdealSheafData} {μ : ℕ}
    {E : List X.IdealSheafData} (s : w570236 p N μ E) (i : ℕ) :
    s.w428175 ⊤ μ i = ⊤ := by
  induction i with
  | zero =>
      rw [w570236.w642683]
      simp
  | succ n ih =>
      rw [w570236.w877838, ih, Nat.sub_self, pow_zero, mul_one]
      simp

private theorem w418609 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : w519411 p I m E)
    (t : w519411 (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length))
    (hinv : w863653.{u}) (ht : 0 < t.length)
    (h : w185976 (t.ideal t.length) m = ∅) :
    w185976 ((s.v986445 t hinv).ideal (s.v986445 t hinv).length) m = ∅ := by
  have hlen : (s.v986445 t hinv).length = s.length + t.length :=
    w519411.w811290 s t hinv
  rw [hlen, w519411.w939334 s t hinv ht]
  exact w546575 _ _ _ h

theorem w435473 (hG : w649854.{u}) (hinv : w863653.{u})
    (w295639 : w467152 hinv) {n : ℕ} {A B : w015599.{u}}
    (hspec : w398405 (fun d => d ≤ n) A B) {T : w933046.{u}} (hT : T.v225906)
    (hdim : T.dim ≤ n) (hE : T.boundary = [])
    (w472461 : ∀ x : ↥T.scheme, w900427 T.ideal x ≤ (T.mult : ℕ∞)) :
    (w541438 hinv T (w726988 T A)).tow129261.v472058 (A T).tow129261 := by
  by_cases hcs : w185976 T.ideal T.mult = ∅
  · exact w129261.w930373 _ _
      (w161378 hinv T A hcs)
      (hspec.w695761 T hT hdim w472461 hcs)
  · obtain ⟨x₁, hx₁⟩ : (w185976 T.ideal T.mult).Nonempty := Set.nonempty_iff_ne_empty.mpr hcs
    have : Nonempty ↥T.scheme := ⟨x₁⟩
    obtain ⟨x₀, hx₀⟩ := w843717 T.ideal w472461
    have hmax : w347878 T.ideal = T.mult := by
      refine le_antisymm ?_ ?_
      · have h := w472461 x₀
        rw [hx₀] at h
        exact_mod_cast h
      · have h1 : (T.mult : ℕ∞) ≤ w900427 T.ideal x₁ := hx₁
        have h2 := w187433 T.ideal w472461 x₁
        have h3 : (T.mult : ℕ∞) ≤ ((w347878 T.ideal : ℕ) : ℕ∞) := le_trans h1 h2
        exact_mod_cast h3
    have w632629 : w679905 T (w819959 T.w011900 T.ideal T.mult T.boundary)
        = T.ideal :=
      hG.w019086 T hT hE
    have hμ0 : w568880 T (w819959 T.w011900 T.ideal T.mult T.boundary)
        = T.mult := by
      have h := congrArg (fun N => w347878 N) w632629
      exact h.trans hmax
    have hmem : ((w568880 T (w819959 T.w011900 T.ideal T.mult T.boundary) : ℕ) : ℕ∞)
        ≤ w900427 (w679905 T
          (w819959 T.w011900 T.ideal T.mult T.boundary)) x₁ := by
      rw [hμ0, w632629]
      exact hx₁
    have hcont : w730499 T (w819959 T.w011900 T.ideal T.mult T.boundary) :=
      ⟨le_of_eq hμ0.symm, ⟨x₁, hmem⟩⟩
    have hlt := w032170 hG hinv hspec hT hdim
      (w819959 T.w011900 T.ideal T.mult T.boundary) hcont
    rw [hμ0] at hlt
    have hnot : ¬ w730499 T (w869936 hinv T (w726988 T A)
        (w819959 T.w011900 T.ideal T.mult T.boundary)) := by
      intro hc
      have h1 : T.mult ≤ w568880 T (w869936 hinv T (w726988 T A)
        (w819959 T.w011900 T.ideal T.mult T.boundary)) := hc.1
      omega
    have w579418 : w829392 hinv T (w726988 T A) 0
        = w819959 T.w011900 T.ideal T.mult T.boundary := by
      simp only [w829392]
    have w030394 : ∀ j : ℕ, w730499 T (w829392 hinv T (w726988 T A) j) →
        w829392 hinv T (w726988 T A) (j + 1)
          = w869936 hinv T (w726988 T A) (w829392 hinv T (w726988 T A) j) := by
      intro j hj
      simp only [w829392]
      split_ifs with h
      · rfl
      · exact absurd hj h
    have w124850 : ∀ j : ℕ, ¬ w730499 T (w829392 hinv T (w726988 T A) j) →
        w829392 hinv T (w726988 T A) (j + 1) = w829392 hinv T (w726988 T A) j := by
      intro j hj
      simp only [w829392]
      split_ifs with h
      · exact absurd h hj
      · rfl
    have w139471 : ∀ j : ℕ, w829392 hinv T (w726988 T A) (j + 1)
        = w869936 hinv T (w726988 T A)
            (w819959 T.w011900 T.ideal T.mult T.boundary) := by
      intro j
      induction j with
      | zero =>
          rw [w030394 0 (by rw [w579418]; exact hcont), w579418]
      | succ j ih =>
          rw [w124850 (j + 1) (by rw [ih]; exact hnot), ih]
    have w988036 : w299262 hinv T (w726988 T A)
        = w869936 hinv T (w726988 T A)
            (w819959 T.w011900 T.ideal T.mult T.boundary) := by
      simp only [w299262]
      exact w139471 _
    have w174058 := w145643 hG hinv hspec hT hdim
      (w819959 T.w011900 T.ideal T.mult T.boundary) hcont
    have w112853 : 0 < (w957725 hG hspec hT hdim
        (w819959 T.w011900 T.ideal T.mult T.boundary) hcont).length := by
      rw [w248491 hG hspec hT hdim _ hcont]
      exact w495836 hG hspec hT hdim _ hcont
    have hcong : ∀ (Y : Scheme.{u}) (d : w389887 Y) (I₁ I₂ : Y.IdealSheafData) (m₁ m₂ j : ℕ),
        I₁ = I₂ → m₁ = m₂ → d.w152738 I₁ m₁ j = d.w152738 I₂ m₂ j := by
      intro Y d I₁ I₂ m₁ m₂ j h1 h2
      rw [h1, h2]
    have w316976 : ∀ (Y : Scheme.{u}) (w269734 : Y.IdealSheafData) (m₁ m₂ : ℕ), m₁ = m₂ →
        w185976 w269734 m₁ = ∅ → w185976 w269734 m₂ = ∅ := by
      intro Y w269734 m₁ m₂ h hh
      subst h
      exact hh
    have hTop : (w741322 T
        (w819959 T.w011900 T.ideal T.mult T.boundary)).v225906 :=
      w536762 hG hT _ hcont
    have w825441 : (w741322 T
        (w819959 T.w011900 T.ideal T.mult T.boundary)).dim ≤ n :=
      le_trans (w732371 hG hT _ _ _) hdim
    have w504449 : (w741322 T
        (w819959 T.w011900 T.ideal T.mult T.boundary)).w498137 := by
      rw [w933046.w498137.eq_def]
      intro x
      exact w442930 hG hT
        (w819959 T.w011900 T.ideal T.mult T.boundary) x
    have w798650 : w570236.w814892
        (A (w741322 T (w819959 T.w011900 T.ideal T.mult T.boundary))) :=
      hspec.w127779 _ hTop w825441 w504449
    have w471838 : w185976
        ((A (w741322 T (w819959 T.w011900 T.ideal T.mult T.boundary))).ideal
          (A (w741322 T
            (w819959 T.w011900 T.ideal T.mult T.boundary))).length) T.mult = ∅ := by
      have h := (w570236.w643998 _).mp w798650
      rw [w570236.w433139] at h
      exact w316976 _ _ _ _ hμ0 h
    have w759487 : (w957725 hG hspec hT hdim
          (w819959 T.w011900 T.ideal T.mult T.boundary) hcont).ideal
        (w957725 hG hspec hT hdim
          (w819959 T.w011900 T.ideal T.mult T.boundary) hcont).length
        = (A (w741322 T (w819959 T.w011900 T.ideal T.mult T.boundary))).ideal
          (A (w741322 T
            (w819959 T.w011900 T.ideal T.mult T.boundary))).length := by
      have h1 := w519411.w512469
        (w519411.w673309
          (A (w741322 T (w819959 T.w011900 T.ideal T.mult T.boundary))))
        (A (w741322 T (w819959 T.w011900 T.ideal T.mult T.boundary))).length
        (le_of_eq (w519411.w661809 _).symm)
      have h2 := w519411.w908849
        (A (w741322 T (w819959 T.w011900 T.ideal T.mult T.boundary)))
        (A (w741322 T (w819959 T.w011900 T.ideal T.mult T.boundary))).length
      have h3 := hcong _
        (w519411.w673309
          (A (w741322 T
            (w819959 T.w011900 T.ideal T.mult T.boundary)))).tow389887
        ((w819959 T.w011900 T.ideal T.mult T.boundary).ideal
          (w819959 T.w011900 T.ideal T.mult T.boundary).length)
        (w679905 T (w819959 T.w011900 T.ideal T.mult T.boundary))
        T.mult (w568880 T (w819959 T.w011900 T.ideal T.mult T.boundary))
        (A (w741322 T (w819959 T.w011900 T.ideal T.mult T.boundary))).length
        w632629.symm hμ0.symm
      exact h3.trans (h1.trans h2)
    have w417284 : w185976 ((w957725 hG hspec hT hdim
          (w819959 T.w011900 T.ideal T.mult T.boundary) hcont).ideal
        (w957725 hG hspec hT hdim
          (w819959 T.w011900 T.ideal T.mult T.boundary) hcont).length) T.mult = ∅ := by
      rw [w759487]
      exact w471838
    have w688451 : w185976 ((w869936 hinv T (w726988 T A)
          (w819959 T.w011900 T.ideal T.mult T.boundary)).ideal
        (w869936 hinv T (w726988 T A)
          (w819959 T.w011900 T.ideal T.mult T.boundary)).length) T.mult = ∅ := by
      rw [w174058]
      exact w418609 _ _ hinv w112853 w417284
    have w074016 : ∀ (Y : Scheme.{u}) (N : Y.IdealSheafData),
        w479661 N (∅ : Set ↥Y) = 0 := by
      intro Y N
      rw [w479661.eq_def]
      simp
    have w369876 : ¬ w383044 T (w869936 hinv T (w726988 T A)
        (w819959 T.w011900 T.ideal T.mult T.boundary)) := by
      intro hc
      have h1 : 1 ≤ w479661
          (w679905 T (w869936 hinv T (w726988 T A)
            (w819959 T.w011900 T.ideal T.mult T.boundary)))
          (w185976 ((w869936 hinv T (w726988 T A)
            (w819959 T.w011900 T.ideal T.mult T.boundary)).ideal
            (w869936 hinv T (w726988 T A)
              (w819959 T.w011900 T.ideal T.mult T.boundary)).length) T.mult) := hc
      rw [w688451, w074016] at h1
      omega
    have w218769 : ¬ w383044 T (w299262 hinv T (w726988 T A)) := by
      rw [w988036]
      exact w369876
    have w131462 : ∀ (s : w519411 T.w011900 T.ideal T.mult T.boundary) (j : ℕ),
        ¬ w383044 T (w988906 hinv T (w726988 T A) s j) →
        w988906 hinv T (w726988 T A) s (j + 1)
          = w988906 hinv T (w726988 T A) s j := by
      intro s j hj
      simp only [w988906]
      split_ifs with h
      · exact absurd h hj
      · rfl
    have hp2 : ∀ j : ℕ, w988906 hinv T (w726988 T A) (w299262 hinv T (w726988 T A)) j
        = w299262 hinv T (w726988 T A) := by
      intro j
      induction j with
      | zero => simp only [w988906]
      | succ j ih =>
          rw [w131462 _ j (by rw [ih]; exact w218769), ih]
    have w820882 : w778981 hinv T (w726988 T A) = w299262 hinv T (w726988 T A) := by
      simp only [w778981]
      exact hp2 _
    have w626430 : w185976 ((w778981 hinv T (w726988 T A)).ideal
        (w778981 hinv T (w726988 T A)).length) T.mult = ∅ := by
      rw [w820882, w988036]
      exact w688451
    have w912233 : (w774772 hinv T A).length = 0 := by
      show (w519411.w673309
        (w596037 hinv (w082647 hinv T A))).length = 0
      rw [w519411.w661809]
      exact w295639.w695761 _
        (w913190 hG hinv hspec hT hdim) w626430
    have hAlg : w541438 hinv T (w726988 T A)
        = (w458997 hinv T (w726988 T A)).w134221 := by
      unfold w541438
      rw [if_neg hcs]
    rw [hAlg]
    have e1 : ((w458997 hinv T (w726988 T A)).w134221).tow129261.v472058
        ((w778981 hinv T (w726988 T A)).w134221).tow129261 := by
      rw [w007059 hinv T A]
      exact w519411.w804986 _ _ hinv w912233
    have e2 : ((w778981 hinv T (w726988 T A)).w134221).tow129261.v472058
        ((w957725 hG hspec hT hdim
          (w819959 T.w011900 T.ideal T.mult T.boundary)
          hcont).w134221).tow129261 := by
      rw [w820882, w988036, w174058]
      exact w519411.w551127 T.w011900 T.ideal T.mult T.boundary _ hinv
    have w694113 : ((w957725 hG hspec hT hdim
          (w819959 T.w011900 T.ideal T.mult T.boundary)
          hcont).w134221).tow129261.v472058
        (A (w741322 T
          (w819959 T.w011900 T.ideal T.mult T.boundary))).tow129261 := by
      simp only [w957725, w389887.w053695,
        w519411.w544967]
      exact w389887.w978116 _
    have w033666 : (A (w741322 T
          (w819959 T.w011900 T.ideal T.mult T.boundary))).tow129261.v472058
        (A T).tow129261 :=
      w729554 A T
        ((w819959 T.w011900 T.ideal T.mult T.boundary).proj
          (w819959 T.w011900 T.ideal T.mult T.boundary).length ≫ T.w011900)
        (w679905 T (w819959 T.w011900 T.ideal T.mult T.boundary))
        (w568880 T (w819959 T.w011900 T.ideal T.mult T.boundary))
        ((w819959 T.w011900 T.ideal T.mult T.boundary).boundary
          (w819959 T.w011900 T.ideal T.mult T.boundary).length)
        (by rw [w327065, Category.id_comp]) w632629 hμ0 rfl
    exact e1.trans (e2.trans (w694113.trans w033666))

end w947660

end
