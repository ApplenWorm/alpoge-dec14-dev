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
import R.M32318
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

private theorem w342387 (T : w933046.{u}) (hT : T.v225906)
    (u : w519411 T.w011900 T.ideal T.mult T.boundary) (i : ℕ) (hi : i ≤ u.length) :
    AlgebraicGeometry.IsNoetherian (u.obj i) := by
  have hlen : i ≤ u.w134221.length := hi.trans_eq (w519411.w610928 u).symm
  have h := w570236.w052950 w653086 hT u.w134221 i hlen
  rwa [w519411.w967116] at h

private theorem w971969 {X Y : Scheme.{u}} (g : Y ⟶ X)
    (w947021 : AlgebraicGeometry.Flat g) (w563522 : w129261 X) (sU : w129261 Y)
    (hD : w563522.length = 0) (hU : sU.length = 0) :
    Nonempty (w648944 g sU w563522) := by
  have := w947021
  refine ⟨w648944.w134502 (w648944.w921632 g (w389887.w572565 w563522) ?_
    (w389887.w572565 sU) ?_)⟩
  · intro i hi
    rw [w389887.w196063 w563522, hD] at hi
    exact absurd hi (Nat.not_lt_zero i)
  · exact (w389887.w196063 sU).trans hU

private theorem w247681 (hinv : w863653.{u}) (T : w933046.{u})
    (rc : (S : w933046.{u}) → S.dim ≤ T.dim → S.v623521) :
    (w829392 hinv T rc 0).w134221.tow129261.length = 0 := by
  have h : (w829392 hinv T rc 0).length = 0 := by
    rw [w242249, w099519]
  exact (w519411.w610928 (w829392 hinv T rc 0)).trans h

private theorem w071758 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : w519411 p I m E) (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (σ : w570236 (s.proj s.length ≫ p) J μ (s.boundary s.length))
    (hm : (w519411.w673309 σ).w817765 (s.proj s.length ≫ p) (s.ideal s.length) m
      (s.boundary s.length)) :
    w130758 s J μ σ ≠ none := by
  have he : w130758 s J μ σ = some ((w519411.w673309 σ).w796055
      (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length) hm) := by
    unfold w130758
    exact dif_pos hm
  rw [he]
  exact Option.some_ne_none _

private theorem w300875 {k k' : Type u} [Field k] [Field k'] {X Y : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k')} {g : Y ⟶ X}
    {I : X.IdealSheafData} {I' : Y.IdealSheafData} {m m' : ℕ}
    {E : List X.IdealSheafData} {E' : List Y.IdealSheafData}
    (s : w519411 p I m E) (s' : w519411 q I' m' E') (hm : m' = m)
    (c : w648944 g s'.w134221.tow129261 s.w134221.tow129261)
    (w947021 : AlgebraicGeometry.Flat g)
    (hI : I' = I.comap g)
    (hE : w933046.w189128 E' (E.map fun D => D.comap g))
    (hN : ∀ i : ℕ, i ≤ s.length → AlgebraicGeometry.IsNoetherian (s.obj i))
    (hN' : ∀ j : ℕ, j ≤ s'.length → AlgebraicGeometry.IsNoetherian (s'.obj j)) :
    s'.ideal s'.length = (s.ideal s.length).comap c.v387898 ∧
      w933046.w189128 (s'.boundary s'.length)
        ((s.boundary s.length).map fun D => D.comap c.v387898) := by
  subst hm
  have := w947021
  exact w648944.w536708 s s' c hI hE hN hN'

private theorem w040341 (hG : w649854.{u}) (hinv : w863653.{u})
    (n : ℕ) (A B : w015599.{u}) (hspec : w398405 (fun d => d ≤ n) A B)
    (T T' : w933046.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.v225906) (hT' : T'.v225906) (hdim : T.dim ≤ n) (w005108 : T'.dim ≤ n)
    (w098827 : T'.mult = T.mult) (w547959 : T'.ideal = T.ideal.comap g)
    (w340201 : w933046.w189128 T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : w723206 hinv A n T g T'.base T'.w011900)
    (s : w519411 T.w011900 T.ideal T.mult T.boundary)
    (s' : w519411 T'.w011900 T'.ideal T'.mult T'.boundary)
    (c : w648944 g s'.w134221.tow129261 s.w134221.tow129261)
    (hcont : w730499 T s) :
    (w730499 T' s' ∧ Nonempty (w648944 g
        (w869936 hinv T' (w726988 T' A) s').w134221.tow129261
        (w869936 hinv T (w726988 T A) s).w134221.tow129261)) ∨
      Nonempty (w648944 g s'.w134221.tow129261
        (w869936 hinv T (w726988 T A) s).w134221.tow129261) := by
  classical
  obtain ⟨w956261, w880685⟩ :=
    w300875 s s' w098827 c hbc.flat w547959 w340201
      (w342387 T hT s) (w342387 T' hT' s')
  have hle : w568880 T' s' ≤ w568880 T s :=
    w093012 hG hinv n A T T' g hT hT' hdim w005108 w098827 w547959 w340201 hbc
      s s' c w956261 w880685
  have hNM : w679905 T' s' = (w679905 T s).comap c.v387898 :=
    w838244 hG hinv n A T T' g hT hT' hdim w005108 w098827 w547959
      w340201 hbc s s' c w956261 w880685
  have w513829 : (w414024 T s (w679905 T s) (w568880 T s)).v225906 :=
    w536762 hG hT s hcont
  have w585681 : w185976 ((w679905 T s).comap c.v387898) (w568880 T s) = ∅ →
      Nonempty (w648944 g s'.w134221.tow129261
        (w869936 hinv T (w726988 T A) s).w134221.tow129261) := by
    intro hempty
    have hL : w869936 hinv T (w726988 T A) s
        = w562648 hinv T (w726988 T A) s (w679905 T s) (w568880 T s) := rfl
    rw [hL]
    exact w950672 hG hinv n A B hspec T T' g hT hT' hdim w005108
      w098827 w547959 w340201 hbc s s' c w956261 w880685 (w679905 T s) (w568880 T s)
      w513829 hempty
  by_cases hcont' : w730499 T' s'
  · by_cases heq : w568880 T' s' = w568880 T s
    · refine Or.inl ⟨hcont', ?_⟩
      refine w442621 hG hinv n A B hspec T T' g hT hT' hdim
        w005108 w098827 w547959 w340201 hbc s s' c w956261 w880685 hcont hcont' heq ?_
      intro h h'
      refine iff_of_false ?_ ?_
      · exact w071758 s (w679905 T s) (w568880 T s) _
          (w663684 hG hspec hT hdim s hcont)
      · have w705933 := w663684 hG hspec hT' w005108 s' hcont'
        rw [hNM, heq] at w705933
        exact w071758 s' ((w679905 T s).comap c.v387898) (w568880 T s) _
          w705933
    · refine Or.inr (w585681 ?_)
      exact w989727 hG hinv n A T T' g hT hT'
        hdim w005108 w098827 w547959 w340201 hbc s s' c w956261 w880685 (lt_of_le_of_ne hle heq)
  · refine Or.inr (w585681 ?_)
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact w989727 hG hinv n A T T' g hT hT'
        hdim w005108 w098827 w547959 w340201 hbc s s' c w956261 w880685 hlt
    · have h1 : T'.mult ≤ w568880 T' s' := by
        rw [w098827, heq]
        exact ((w130027 T s).1 hcont).1
      have h2 : ¬ (w185976 (w679905 T' s') (w568880 T' s')).Nonempty := fun hx =>
        hcont' ((w130027 T' s').2 ⟨h1, hx⟩)
      have h3 := Set.not_nonempty_iff_eq_empty.mp h2
      rw [hNM, heq] at h3
      exact h3

theorem w437438 (hG : w649854.{u}) (hinv : w863653.{u})
    (n : ℕ) (A B : w015599.{u}) (hspec : w398405 (fun d => d ≤ n) A B)
    (T T' : w933046.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.v225906) (hT' : T'.v225906) (hdim : T.dim ≤ n) (w005108 : T'.dim ≤ n)
    (w098827 : T'.mult = T.mult) (w547959 : T'.ideal = T.ideal.comap g)
    (w340201 : w933046.w189128 T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : w723206 hinv A n T g T'.base T'.w011900) (f : ℕ) :
    ∃ (f' : ℕ) (c : w648944 g
        (w829392 hinv T' (w726988 T' A) f').w134221.tow129261
        (w829392 hinv T (w726988 T A) f).w134221.tow129261),
      (w829392 hinv T' (w726988 T' A) f').ideal
          (w829392 hinv T' (w726988 T' A) f').length =
        ((w829392 hinv T (w726988 T A) f).ideal
          (w829392 hinv T (w726988 T A) f).length).comap c.v387898 ∧
      w933046.w189128
        ((w829392 hinv T' (w726988 T' A) f').boundary
          (w829392 hinv T' (w726988 T' A) f').length)
        (((w829392 hinv T (w726988 T A) f).boundary
          (w829392 hinv T (w726988 T A) f).length).map fun D => D.comap c.v387898) := by
  classical
  have key : ∀ j : ℕ, ∃ f' : ℕ, Nonempty (w648944 g
      (w829392 hinv T' (w726988 T' A) f').w134221.tow129261
      (w829392 hinv T (w726988 T A) j).w134221.tow129261) := by
    intro j
    induction j with
    | zero =>
        exact ⟨0, w971969 g hbc.flat _ _
          (w247681 hinv T (w726988 T A))
          (w247681 hinv T' (w726988 T' A))⟩
    | succ j ih =>
        obtain ⟨f', hc⟩ := ih
        obtain ⟨c⟩ := hc
        by_cases hcont : w730499 T (w829392 hinv T (w726988 T A) j)
        · rcases w040341 hG hinv n A B hspec T T' g hT hT' hdim w005108 w098827
            w547959 w340201 hbc (w829392 hinv T (w726988 T A) j)
            (w829392 hinv T' (w726988 T' A) f') c hcont with ⟨hcont', hcmp⟩ | hcmp
          · refine ⟨f' + 1, ?_⟩
            rw [w550585 hinv T (w726988 T A) j hcont,
              w550585 hinv T' (w726988 T' A) f' hcont']
            exact hcmp
          · refine ⟨f', ?_⟩
            rw [w550585 hinv T (w726988 T A) j hcont]
            exact hcmp
        · refine ⟨f', ?_⟩
          rw [w068784 hinv T (w726988 T A) j hcont]
          exact ⟨c⟩
  obtain ⟨f', hc⟩ := key f
  obtain ⟨c⟩ := hc
  refine ⟨f', c, ?_⟩
  exact w300875 (w829392 hinv T (w726988 T A) f)
    (w829392 hinv T' (w726988 T' A) f') w098827 c hbc.flat w547959 w340201
    (w342387 T hT (w829392 hinv T (w726988 T A) f))
    (w342387 T' hT' (w829392 hinv T' (w726988 T' A) f'))

private theorem w376888 (T T' : w933046.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.v225906) (hT' : T'.v225906) (w947021 : AlgebraicGeometry.Flat g)
    (w098827 : T'.mult = T.mult) (w547959 : T'.ideal = T.ideal.comap g)
    (w340201 : w933046.w189128 T'.boundary (T.boundary.map fun D => D.comap g))
    (s : w519411 T.w011900 T.ideal T.mult T.boundary)
    (s' : w519411 T'.w011900 T'.ideal T'.mult T'.boundary)
    (c : w648944 g s'.w134221.tow129261 s.w134221.tow129261) :
    s'.ideal s'.length = (s.ideal s.length).comap c.v387898 ∧
      w933046.w189128 (s'.boundary s'.length)
        ((s.boundary s.length).map fun D => D.comap c.v387898) := by
  have hN : ∀ i : ℕ, i ≤ s.length → AlgebraicGeometry.IsNoetherian (s.obj i) := by
    intro i hi
    have h := w570236.w052950 w653086 hT s.w134221 i
      (by rw [w519411.w610928]; exact hi)
    rwa [w519411.w967116] at h
  have hN' : ∀ j : ℕ, j ≤ s'.length → AlgebraicGeometry.IsNoetherian (s'.obj j) := by
    intro j hj
    have h := w570236.w052950 w653086 hT' s'.w134221 j
      (by rw [w519411.w610928]; exact hj)
    rwa [w519411.w967116] at h
  exact w300875 s s' w098827 c w947021 w547959 w340201 hN hN'

private theorem w699881 (hG : w649854.{u}) (T : w933046.{u})
    (hT : T.v225906) (A : w015599.{u})
    (s : w519411 T.w011900 T.ideal T.mult T.boundary)
    (hcont : w383044 T s) (K : (s.obj s.length).IdealSheafData) (ν : ℕ)
    (hK : w461359 T s = K) (hν : T.mult * w735689 T s = ν)
    (h : (w414024 T s K ν).dim ≤ T.dim) :
    ¬ (w130758 s K ν (w726988 T A (w414024 T s K ν) h) = none) := by
  subst hK
  subst hν
  exact w071758 s (w461359 T s) (T.mult * w735689 T s)
    (w726988 T A (w414024 T s (w461359 T s) (T.mult * w735689 T s)) h)
    (w075112 hG hT A s hcont)

private theorem w999203 (hG : w649854.{u}) (hinv : w863653.{u})
    (n : ℕ) (A B : w015599.{u}) (hspec : w398405 (fun d => d ≤ n) A B)
    (T T' : w933046.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.v225906) (hT' : T'.v225906) (hdim : T.dim ≤ n) (w005108 : T'.dim ≤ n)
    (w098827 : T'.mult = T.mult) (w547959 : T'.ideal = T.ideal.comap g)
    (w340201 : w933046.w189128 T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : w723206 hinv A n T g T'.base T'.w011900) :
    Nonempty (w648944 g
      (w299262 hinv T' (w726988 T' A)).w134221.tow129261
      (w299262 hinv T (w726988 T A)).w134221.tow129261) := by
  obtain ⟨f₁, c, hI, hB⟩ := w437438 hG hinv n A B hspec T T' g hT
    hT' hdim w005108 w098827 w547959 w340201 hbc (w347878 (w610157 T.boundary T.ideal) + 1)
  have w800715 : w829392 hinv T (w726988 T A)
      (w347878 (w610157 T.boundary T.ideal) + 1) = w299262 hinv T (w726988 T A) :=
    (w235941 hinv T (w726988 T A)).symm
  have w301968 : ¬ w730499 T (w829392 hinv T (w726988 T A)
      (w347878 (w610157 T.boundary T.ideal) + 1)) := by
    rw [w800715]
    exact w605184 hG hinv hspec hT hdim
  have w481173 : ¬ w730499 T' (w829392 hinv T' (w726988 T' A) f₁) := by
    intro hc
    exact w301968 (w257882 hG hinv n A T T' g hT hT' hdim w005108 w098827 w547959
      w340201 hbc
      (w829392 hinv T (w726988 T A) (w347878 (w610157 T.boundary T.ideal) + 1))
      (w829392 hinv T' (w726988 T' A) f₁) c hI hB hc)
  have h1 : w829392 hinv T' (w726988 T' A)
      (max f₁ (w347878 (w610157 T'.boundary T'.ideal) + 1))
      = w829392 hinv T' (w726988 T' A) f₁ :=
    w412355 hinv T' (w726988 T' A) f₁ w481173
      (max f₁ (w347878 (w610157 T'.boundary T'.ideal) + 1)) (le_max_left _ _)
  have h2 : w829392 hinv T' (w726988 T' A)
      (max f₁ (w347878 (w610157 T'.boundary T'.ideal) + 1))
      = w299262 hinv T' (w726988 T' A) :=
    w610828 hG hinv hspec hT' w005108
      (max f₁ (w347878 (w610157 T'.boundary T'.ideal) + 1)) (le_max_right _ _)
  have w974735 : w829392 hinv T' (w726988 T' A) f₁ = w299262 hinv T' (w726988 T' A) :=
    h1.symm.trans h2
  refine ⟨?_⟩
  rw [← w974735, ← w800715]
  exact c

theorem w864097 (hG : w649854.{u}) (hinv : w863653.{u})
    (n : ℕ) (A B : w015599.{u}) (hspec : w398405 (fun d => d ≤ n) A B)
    (T T' : w933046.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.v225906) (hT' : T'.v225906) (hdim : T.dim ≤ n) (w005108 : T'.dim ≤ n)
    (w098827 : T'.mult = T.mult) (w547959 : T'.ideal = T.ideal.comap g)
    (w340201 : w933046.w189128 T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : w723206 hinv A n T g T'.base T'.w011900) (f : ℕ) :
    ∃ (f' : ℕ) (c : w648944 g
        (w988906 hinv T' (w726988 T' A) (w299262 hinv T' (w726988 T' A))
          f').w134221.tow129261
        (w988906 hinv T (w726988 T A) (w299262 hinv T (w726988 T A))
          f).w134221.tow129261),
      (w988906 hinv T' (w726988 T' A) (w299262 hinv T' (w726988 T' A)) f').ideal
          (w988906 hinv T' (w726988 T' A) (w299262 hinv T' (w726988 T' A)) f').length =
        ((w988906 hinv T (w726988 T A) (w299262 hinv T (w726988 T A)) f).ideal
          (w988906 hinv T (w726988 T A) (w299262 hinv T (w726988 T A)) f).length).comap
            c.v387898 ∧
      w933046.w189128
        ((w988906 hinv T' (w726988 T' A) (w299262 hinv T' (w726988 T' A)) f').boundary
          (w988906 hinv T' (w726988 T' A) (w299262 hinv T' (w726988 T' A)) f').length)
        (((w988906 hinv T (w726988 T A) (w299262 hinv T (w726988 T A)) f).boundary
          (w988906 hinv T (w726988 T A) (w299262 hinv T (w726988 T A)) f).length).map
            fun D => D.comap c.v387898) := by
  have w947021 : AlgebraicGeometry.Flat g := hbc.flat
  have key : ∀ m : ℕ, ∃ f' : ℕ, Nonempty (w648944 g
      (w988906 hinv T' (w726988 T' A) (w299262 hinv T' (w726988 T' A))
        f').w134221.tow129261
      (w988906 hinv T (w726988 T A) (w299262 hinv T (w726988 T A))
        m).w134221.tow129261) := by
    intro m
    induction m with
    | zero =>
        exact ⟨0, w999203 hG hinv n A B hspec T T' g hT hT' hdim w005108 w098827
          w547959 w340201 hbc⟩
    | succ m ih =>
        obtain ⟨f₁, hc⟩ := ih
        obtain ⟨c⟩ := hc
        by_cases hcont : w383044 T
            (w988906 hinv T (w726988 T A) (w299262 hinv T (w726988 T A)) m)
        · obtain ⟨hI, hB⟩ := w376888 T T' g hT hT' w947021 w098827 w547959 w340201
            (w988906 hinv T (w726988 T A) (w299262 hinv T (w726988 T A)) m)
            (w988906 hinv T' (w726988 T' A) (w299262 hinv T' (w726988 T' A)) f₁) c
          have w317507 := w529069 hinv T (w726988 T A)
            (w299262 hinv T (w726988 T A)) m hcont
          have hle := w887124 hG hinv n A T T' g hT hT' hdim w005108 w098827
            w547959 w340201 hbc
            (w988906 hinv T (w726988 T A) (w299262 hinv T (w726988 T A)) m)
            (w988906 hinv T' (w726988 T' A) (w299262 hinv T' (w726988 T' A)) f₁) c hI hB
          rcases hle.lt_or_eq with hlt | heq
          · have w513829 := w956789 hG hT
              (w988906 hinv T (w726988 T A) (w299262 hinv T (w726988 T A)) m) hcont
            have hempty := w558072 hG hinv n A
              T T' g hT hT' hdim w005108 w098827 w547959 w340201 hbc
              (w988906 hinv T (w726988 T A) (w299262 hinv T (w726988 T A)) m)
              (w988906 hinv T' (w726988 T' A) (w299262 hinv T' (w726988 T' A)) f₁) c hI hB
              hlt
            refine ⟨f₁, ?_⟩
            rw [w317507]
            exact w950672 hG hinv n A B hspec T T' g hT hT'
              hdim w005108 w098827 w547959 w340201 hbc
              (w988906 hinv T (w726988 T A) (w299262 hinv T (w726988 T A)) m)
              (w988906 hinv T' (w726988 T' A) (w299262 hinv T' (w726988 T' A)) f₁) c hI hB
              (w461359 T
                (w988906 hinv T (w726988 T A) (w299262 hinv T (w726988 T A)) m))
              (T.mult * w735689 T
                (w988906 hinv T (w726988 T A) (w299262 hinv T (w726988 T A)) m)) w513829 hempty
          · have w062429 : (1 : ℕ) ≤ w735689 T
                (w988906 hinv T (w726988 T A) (w299262 hinv T (w726988 T A)) m) := hcont
            have hcont' : w383044 T'
                (w988906 hinv T' (w726988 T' A) (w299262 hinv T' (w726988 T' A)) f₁) := by
              show (1 : ℕ) ≤ w735689 T'
                (w988906 hinv T' (w726988 T' A) (w299262 hinv T' (w726988 T' A)) f₁)
              exact le_trans w062429 heq.ge
            have w303391 := w623703 hG hinv n A T T' g hT hT' hdim
              w005108 w098827 w547959 w340201 hbc
              (w988906 hinv T (w726988 T A) (w299262 hinv T (w726988 T A)) m)
              (w988906 hinv T' (w726988 T' A) (w299262 hinv T' (w726988 T' A)) f₁) c hI hB
              heq
            have w460291 : T'.mult * w735689 T'
                (w988906 hinv T' (w726988 T' A) (w299262 hinv T' (w726988 T' A)) f₁)
                = T.mult * w735689 T
                  (w988906 hinv T (w726988 T A) (w299262 hinv T (w726988 T A)) m) := by
              rw [w098827, heq]
            refine ⟨f₁ + 1, ?_⟩
            rw [w317507, w529069 hinv T' (w726988 T' A)
              (w299262 hinv T' (w726988 T' A)) f₁ hcont']
            refine w566461 hG hinv n A B hspec T T' g hT hT'
              hdim w005108 w098827 w547959 w340201 hbc
              (w988906 hinv T (w726988 T A) (w299262 hinv T (w726988 T A)) m)
              (w988906 hinv T' (w726988 T' A) (w299262 hinv T' (w726988 T' A)) f₁) c hI hB
              hcont hcont' heq ?_
            intro h h'
            refine iff_of_false ?_ ?_
            · exact w699881 hG T hT A
                (w988906 hinv T (w726988 T A) (w299262 hinv T (w726988 T A)) m) hcont
                (w461359 T
                  (w988906 hinv T (w726988 T A) (w299262 hinv T (w726988 T A)) m))
                (T.mult * w735689 T
                  (w988906 hinv T (w726988 T A) (w299262 hinv T (w726988 T A)) m))
                rfl rfl h
            · exact w699881 hG T' hT' A
                (w988906 hinv T' (w726988 T' A) (w299262 hinv T' (w726988 T' A)) f₁) hcont'
                ((w461359 T
                  (w988906 hinv T (w726988 T A) (w299262 hinv T (w726988 T A)) m)).comap
                    c.v387898)
                (T.mult * w735689 T
                  (w988906 hinv T (w726988 T A) (w299262 hinv T (w726988 T A)) m))
                w303391 w460291 h'
        · refine ⟨f₁, ?_⟩
          rw [w574319 hinv T (w726988 T A)
            (w299262 hinv T (w726988 T A)) m hcont]
          exact ⟨c⟩
  obtain ⟨f', hn⟩ := key f
  obtain ⟨c⟩ := hn
  exact ⟨f', c, w376888 T T' g hT hT' w947021 w098827 w547959 w340201
    (w988906 hinv T (w726988 T A) (w299262 hinv T (w726988 T A)) f)
    (w988906 hinv T' (w726988 T' A) (w299262 hinv T' (w726988 T' A)) f') c⟩

private theorem w950788 (hG : w649854.{u}) (hinv : w863653.{u})
    (T : w933046.{u}) (hT : T.v225906) (σ : T.v623521)
    (j : ℕ) (hj : j ≤ σ.tow129261.length) (z : ↥(σ.tow129261.v482225 j))
    (hz : z ∈ w185976 (σ.ideal j) T.mult) :
    (σ.tow129261.w011900 j).base z ∈ w185976 T.ideal T.mult := by
  have w107972 : ∀ l ≤ σ.tow129261.length, (T.v538031 σ l).v225906 := by
    intro l hl
    exact hG.w657666.w857543 T hT σ l hl
  have hsub := w570236.w549749
    (w359120 hG.w657666)
    T σ w107972 T.mult le_rfl 0 j (Nat.zero_le j) hj
  have h0 : (σ.tow129261.v105279 (Nat.zero_le j)).base z ∈ w185976 (σ.ideal 0) T.mult := hsub hz
  rw [σ.w263128, hinv.w193103 σ.tow129261.isoZero T.ideal T.mult] at h0
  have hcomp : (σ.tow129261.w011900 j).base z
      = (σ.tow129261.isoZero.hom).base ((σ.tow129261.v105279 (Nat.zero_le j)).base z) := by
    rw [w129261.w521459]
    simp
  rw [hcomp]
  exact h0

private theorem w671692 {X Y : Scheme.{u}} (g : Y ⟶ X)
    (w947021 : AlgebraicGeometry.Flat g) (w563522 : w129261 X) (sU : w129261 Y)
    (hU : sU.length = 0)
    (w986228 : ∀ i : ℕ, i < w563522.length → ∀ z : ↥(w563522.v482225 i), z ∈ (w563522.center i).support →
      ∀ y : ↥Y, g.base y ≠ (w563522.w011900 i).base z) :
    Nonempty (w648944 g sU w563522) := by
  have := w947021
  refine ⟨w648944.w134502 (w648944.w921632 g (w389887.w572565 w563522) ?_
    (w389887.w572565 sU) ?_)⟩
  · intro i hi z hz y
    rw [w389887.w196063 w563522] at hi
    have w424751 : (w389887.w572565 w563522).proj i = w563522.w011900 i :=
      (w389887.w553969 (w389887.w572565 w563522) i).symm.trans
        (w389887.w774455 w563522 i)
    rw [w424751]
    exact w986228 i hi z hz y
  · exact (w389887.w196063 sU).trans hU

private theorem w020780 {T T' : w933046.{u}} (g : T'.scheme ⟶ T.scheme)
    (S₁ S₂ : w519411 T'.w011900 T'.ideal T'.mult T'.boundary)
    (R₁ R₂ : w519411 T.w011900 T.ideal T.mult T.boundary)
    (hS : S₁ = S₂) (hR : R₁ = R₂)
    (hex : ∃ c : w648944 g S₁.w134221.tow129261 R₁.w134221.tow129261,
      S₁.ideal S₁.length = (R₁.ideal R₁.length).comap c.v387898 ∧
      w933046.w189128 (S₁.boundary S₁.length)
        ((R₁.boundary R₁.length).map fun D => D.comap c.v387898)) :
    ∃ c : w648944 g S₂.w134221.tow129261 R₂.w134221.tow129261,
      S₂.ideal S₂.length = (R₂.ideal R₂.length).comap c.v387898 ∧
      w933046.w189128 (S₂.boundary S₂.length)
        ((R₂.boundary R₂.length).map fun D => D.comap c.v387898) := by
  subst hS
  subst hR
  exact hex

private theorem w641133 (T : w933046.{u})
    (s : w519411 T.w011900 T.ideal T.mult T.boundary)
    (J K : (s.obj s.length).IdealSheafData) (μ ν : ℕ) (hJK : J = K) (hμν : μ = ν)
    (h : w067216.w006461 (w414024 T s J μ)) :
    w067216.w006461 (w414024 T s K ν) := by
  subst hJK
  subst hμν
  exact h

private theorem w806944 (hinv : w863653.{u})
    (T T' : w933046.{u})
    (S : w519411 T.w011900 T.ideal T.mult T.boundary)
    (S' : w519411 T'.w011900 T'.ideal T'.mult T'.boundary)
    (f : S'.obj S'.length ⟶ S.obj S.length)
    (J : (S.obj S.length).IdealSheafData) (μ : ℕ)
    (K₁ K₂ : (S'.obj S'.length).IdealSheafData) (ν₁ ν₂ : ℕ)
    (hK : K₁ = K₂) (hν : ν₁ = ν₂)
    (h : w543961 f (w596037 hinv (w414024 T' S' K₁ ν₁)).tow129261
      (w596037 hinv (w414024 T S J μ)).tow129261) :
    w543961 f (w596037 hinv (w414024 T' S' K₂ ν₂)).tow129261
      (w596037 hinv (w414024 T S J μ)).tow129261 := by
  subst hK
  subst hν
  exact h

private theorem w802931 (hinv : w863653.{u})
    (w575453 : w565862.{u})
    (n : ℕ) (A : w015599.{u}) (T T' : w933046.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.v225906) (hbc : w723206 hinv A n T g T'.base T'.w011900)
    (S : w519411 T.w011900 T.ideal T.mult T.boundary)
    (S' : w519411 T'.w011900 T'.ideal T'.mult T'.boundary)
    (c : w648944 g S'.w134221.tow129261 S.w134221.tow129261)
    (w098827 : T'.mult = T.mult)
    (w241008 : S'.ideal S'.length = (S.ideal S.length).comap c.v387898)
    (w337865 : w933046.w189128 (S'.boundary S'.length)
      ((S.boundary S.length).map fun D => D.comap c.v387898))
    (w171928 : w067216.w006461 (w414024 T S (S.ideal S.length) T.mult))
    (w386821 : w067216.w006461
      (w414024 T' S' (S'.ideal S'.length) T'.mult)) :
    w543961 c.v387898
      (w596037 hinv (w414024 T' S' (S'.ideal S'.length) T'.mult)).tow129261
      (w596037 hinv (w414024 T S (S.ideal S.length) T.mult)).tow129261 := by
  have w544281 := w565862.w870317 w575453 T hT S
  have w333117 := w565862.w588117 w575453 T hT S
  have w770056 : w067216.w006461
      (w414024 T' S' ((S.ideal S.length).comap c.v387898) T.mult) :=
    w641133 T' S' (S'.ideal S'.length)
      ((S.ideal S.length).comap c.v387898) T'.mult T.mult w241008 w098827 w386821
  have w137697 := hbc.w382250 (w648944.w360634 g S S' c w544281 w333117) w171928
    (S'.boundary S'.length) w337865.symm w770056
  exact w806944 hinv T T' S S' c.v387898 (S.ideal S.length)
    T.mult ((S.ideal S.length).comap c.v387898) (S'.ideal S'.length) T.mult T'.mult w241008.symm
    w098827.symm w137697

private theorem w463825 (hG : w649854.{u})
    (hinv : w863653.{u}) (n : ℕ)
    (A B : w015599.{u}) (hspec : w398405 (fun d => d ≤ n) A B)
    (T T' : w933046.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.v225906) (hT' : T'.v225906) (hdim : T.dim ≤ n) (w005108 : T'.dim ≤ n)
    (w098827 : T'.mult = T.mult) (w547959 : T'.ideal = T.ideal.comap g)
    (w340201 : w933046.w189128 T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : w723206 hinv A n T g T'.base T'.w011900) :
    w543961 g (w541438 hinv T' (w726988 T' A)).tow129261
      (w541438 hinv T (w726988 T A)).tow129261 := by
  classical
  by_cases hemp : w185976 T'.ideal T'.mult = ∅
  · have hU : (w541438 hinv T' (w726988 T' A)).tow129261.length = 0 :=
      w161378 hinv T' A hemp
    have w986228 : ∀ i : ℕ, i < (w541438 hinv T (w726988 T A)).tow129261.length →
        ∀ z : ↥((w541438 hinv T (w726988 T A)).tow129261.v482225 i),
          z ∈ ((w541438 hinv T (w726988 T A)).tow129261.center i).support →
          ∀ y : ↥T'.scheme,
            g.base y ≠ ((w541438 hinv T (w726988 T A)).tow129261.w011900 i).base z := by
      intro i hi z hz y hcon
      have hz' : z ∈ w185976 ((w541438 hinv T (w726988 T A)).ideal i) T.mult :=
        (w541438 hinv T (w726988 T A)).w425098 i hi hz
      have w036682 := w950788 hG hinv T hT (w541438 hinv T (w726988 T A)) i
        (le_of_lt hi) z hz'
      rw [← hcon] at w036682
      have w573898 := w739488 hinv A n T hT g T'.base T'.w011900 hbc T.ideal y
      have hmem : y ∈ w185976 T'.ideal T'.mult := by
        rw [w995370, w547959, w098827, w573898]
        exact (w995370 T.ideal T.mult (g.base y)).1 w036682
      rw [hemp] at hmem
      simp only [Set.mem_empty_iff_false] at hmem
    obtain ⟨cc⟩ := w671692 g hbc.flat
      (w541438 hinv T (w726988 T A)).tow129261
      (w541438 hinv T' (w726988 T' A)).tow129261 hU w986228
    exact cc.w030392
  · have w083698 : (w185976 T'.ideal T'.mult).Nonempty := Set.nonempty_iff_ne_empty.2 hemp
    have w172530 : (w185976 T.ideal T.mult).Nonempty := by
      rcases Set.eq_empty_or_nonempty (w185976 T.ideal T.mult) with h | h
      · exfalso
        apply hemp
        rw [w547959, w098827]
        exact w198142 hinv A n T hT g T'.base T'.w011900 hbc h
      · exact h
    obtain ⟨f', hc⟩ := w864097 hG hinv n A B hspec T T' g hT hT'
      hdim w005108 w098827 w547959 w340201 hbc (w735689 T (w299262 hinv T (w726988 T A)) + 1)
    have w238991 : ¬ w383044 T
        (w988906 hinv T (w726988 T A) (w299262 hinv T (w726988 T A))
          (w735689 T (w299262 hinv T (w726988 T A)) + 1)) := by
      rw [← w955137 hinv T (w726988 T A)]
      exact w178817 hG hinv hspec hT hdim
    have w009655 : ¬ w383044 T'
        (w988906 hinv T' (w726988 T' A) (w299262 hinv T' (w726988 T' A)) f') := by
      obtain ⟨c0, h1, h2⟩ := hc
      intro hcont
      exact w238991 (w029937 hG hinv n A T T' g hT hT' hdim w005108 w098827
        w547959 w340201 hbc _ _ c0 h1 h2 hcont)
    have w351535 : ¬ w383044 T'
        (w988906 hinv T' (w726988 T' A) (w299262 hinv T' (w726988 T' A))
          (w735689 T' (w299262 hinv T' (w726988 T' A)) + 1)) := by
      rw [← w955137 hinv T' (w726988 T' A)]
      exact w178817 hG hinv hspec hT' w005108
    have w706768 : w988906 hinv T' (w726988 T' A) (w299262 hinv T' (w726988 T' A)) f'
        = w778981 hinv T' (w726988 T' A) := by
      rw [w955137 hinv T' (w726988 T' A)]
      rcases le_total f' (w735689 T' (w299262 hinv T' (w726988 T' A)) + 1) with h | h
      · exact (w228262 hinv T' (w726988 T' A)
          (w299262 hinv T' (w726988 T' A)) f' w009655 _ h).symm
      · exact w228262 hinv T' (w726988 T' A)
          (w299262 hinv T' (w726988 T' A)) _ w351535 f' h
    obtain ⟨c, w241008, w337865⟩ := w020780 g _ _ _ _ w706768
      (w955137 hinv T (w726988 T A)).symm hc
    have w171928 : w067216.w006461
        (w414024 T (w778981 hinv T (w726988 T A))
          ((w778981 hinv T (w726988 T A)).ideal (w778981 hinv T (w726988 T A)).length) T.mult) :=
      w913190 hG hinv hspec hT hdim
    have w386821 : w067216.w006461
        (w414024 T' (w778981 hinv T' (w726988 T' A))
          ((w778981 hinv T' (w726988 T' A)).ideal
            (w778981 hinv T' (w726988 T' A)).length) T'.mult) :=
      w913190 hG hinv hspec hT' w005108
    have hIP := w802931 hinv hG.w657666 n A
      T T' g hT hbc (w778981 hinv T (w726988 T A)) (w778981 hinv T' (w726988 T' A)) c w098827
      w241008 w337865 w171928 w386821
    obtain ⟨cc⟩ := hIP.w469216
    rw [w365948 hinv T (w726988 T A) w172530, w365948 hinv T' (w726988 T' A) w083698,
      w007059 hinv T A, w007059 hinv T' A]
    exact w490613 g (w778981 hinv T (w726988 T A)) (w774772 hinv T A)
      (w778981 hinv T' (w726988 T' A)) (w774772 hinv T' A) hinv c
      (w648944.tov999155 cc)

theorem w586771 (hG : w649854.{u}) (hinv : w863653.{u}) (n : ℕ)
    (A B : w015599.{u}) (hspec : w398405 (fun d => d ≤ n) A B)
    (T : w933046.{u}) (hT : T.v225906) (hdim : T.dim ≤ n)
    {Y : Scheme.{u}} (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) (E' : List Y.IdealSheafData)
    (hE : w933046.w189128 E' (T.boundary.map fun D => D.comap g))
    (hT' : (w933046.mk k' Y q (T.ideal.comap g) T.mult E').v225906)
    (w005108 : (w933046.mk k' Y q (T.ideal.comap g) T.mult E').dim ≤ n)
    (hbc : w723206 hinv A n T g k' q) :
    w543961 g
      (w541438 hinv (w933046.mk k' Y q (T.ideal.comap g) T.mult E')
        (w726988 (w933046.mk k' Y q (T.ideal.comap g) T.mult E') A)).tow129261
      (w541438 hinv T (w726988 T A)).tow129261 :=
  w463825 hG hinv n A B hspec T
    (w933046.mk k' Y q (T.ideal.comap g) T.mult E') g hT hT' hdim w005108 rfl rfl hE hbc

theorem w733700 (hG : w649854.{u}) (hinv : w863653.{u})
    (n : ℕ) (A B : w015599.{u}) (hspec : w398405 (fun d => d ≤ n) A B)
    (T : w933046.{u}) (hT : T.v225906) (hdim : T.dim ≤ n)
    {Y : Scheme.{u}} (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) (E' : List Y.IdealSheafData)
    (hE : w933046.w189128 E' (T.boundary.map fun D => D.comap g))
    (hT' : ((T.w375917 Y k' q g).w430183 E').v225906)
    (w005108 : ((T.w375917 Y k' q g).w430183 E').dim ≤ n)
    (hbc : w723206 hinv A n T g k' q) :
    w543961 g
      (w541438 hinv ((T.w375917 Y k' q g).w430183 E')
        (w726988 ((T.w375917 Y k' q g).w430183 E') A)).tow129261
      (w541438 hinv T (w726988 T A)).tow129261 := by
  have w944431 : (w933046.mk k' Y q (T.ideal.comap g) T.mult E').v225906 := hT'
  have w285257 : (w933046.mk k' Y q (T.ideal.comap g) T.mult E').dim ≤ n := w005108
  exact w586771 hG hinv n A B hspec T hT hdim k' q g E' hE w944431 w285257 hbc

end w947660

end
