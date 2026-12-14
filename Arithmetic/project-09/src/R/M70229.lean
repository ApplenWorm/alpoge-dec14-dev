import Mathlib
import R.M25534
import R.M73586
import R.M61719
import R.M84029
import R.M86516
import R.M73645
import R.M97060
import R.M93428
import R.M29553
import R.M55916
import R.M04576
import R.M28136
import R.M40628
import R.M50573
import R.M91027
import R.M50372
import R.M43797
import R.M39533
import R.M19502
import R.M59561
import R.M52914
import R.M14736
import R.M69620
import R.M70941
import R.M49707
import R.M87560
import R.M38357
import R.M17238
import R.M25903
import R.M28606
import R.M88987
import R.M07460
import R.M19847
import R.M99152
import R.M94005
import R.M95276
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace w947660

def w914352 : Prop :=
  ∀ (T : w933046.{u}), T.v225906 → ∀ (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.QuasiCompact q],
      h ≫ T.w011900 = q → (T.w140027 Y q h).v225906

theorem w082960 : w914352.{u} := by
  intro T hV Y q h hs hqc hq
  have := hs
  have := hqc
  exact w933046.w987641 T hV Y q h hq

private theorem w601408 (w413114 : w696434.{u}) (k : Type u) [Field k]
    (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) (N : ℕ) (h : w217395 X ≤ N) :
    (w413114.w022994 N).w899051 (w899520 k X p I E) = w413114.w043250 k X p I E :=
  w413114.w199836 (w899520 k X p I E) h

private theorem w978116 {X : Scheme.{u}} (s : w129261 X) :
    (w389887.w572565 s).v751272.v472058 s := by
  refine ⟨rfl, fun i _ => Iso.refl _, ?_, ?_, ?_⟩
  · exact Category.id_comp _
  · intro i hi
    simp only [w389887.w901122, w389887.w488157, Iso.refl_hom]
    exact (Category.id_comp (s.w058096 i)).trans (Category.comp_id (s.w058096 i)).symm
  · intro i hi
    exact Scheme.IdealSheafData.comap_id _

private theorem w553009 {S X : Scheme.{u}} {f g : S ⟶ X}
    [AlgebraicGeometry.IsClosedImmersion f] [AlgebraicGeometry.IsClosedImmersion g]
    (h : f = g) {w175482 : w129261 S} {w053045 : w129261 X}
    (hp : w974216 f w175482 w053045) : w974216 g w175482 w053045 := by
  subst h
  exact hp

private theorem w231575 {X : Scheme.{u}} (s : w129261 X)
    [AlgebraicGeometry.IsNoetherian X] (i : ℕ) (hi : i ≤ s.length) :
    AlgebraicGeometry.IsLocallyNoetherian (s.v482225 i) := by
  have := w972076 s i hi
  infer_instance

private theorem w483317 {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) (τ : X ⟶ X')
    [AlgebraicGeometry.IsClosedImmersion τ] [AlgebraicGeometry.IsNoetherian X'] {c : ℕ}
    (hc : 1 ≤ c) (w875786 : w626325 p τ c) :
    w378854 (Scheme.Hom.ker τ) := by
  refine w693049 p (Scheme.Hom.ker τ)
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents ?_
  intro y hy
  have hsupp := Scheme.Hom.support_ker τ
  have hy' : y ∈ closure (Set.range (⇑τ)) := by
    rw [← hsupp]
    exact hy
  have w005232 : IsClosed (Set.range (⇑τ)) :=
    (AlgebraicGeometry.Scheme.Hom.isClosedEmbedding τ).isClosed_range
  rw [w005232.closure_eq] at hy'
  obtain ⟨x, rfl⟩ := hy'
  obtain ⟨U, hxU, mm, ch, S, hcard, heq⟩ := w875786 x
  exact ⟨U, hxU, mm, ch, S, Finset.card_pos.mp (by omega), heq⟩

namespace w526329

variable {X X' : Scheme.{u}} {k : Type u} [Field k] {p : X' ⟶ Spec (CommRingCat.of k)}
  {τ : X ⟶ X'} {I : X.IdealSheafData} {c : ℕ}

theorem w490719 [AlgebraicGeometry.LocallyOfFiniteType p]
    (C : w526329 p τ I c) :
    AlgebraicGeometry.IsNoetherian C.w345594.v333875 :=
  w811734 (C.proj ≫ p)

instance w827236 [AlgebraicGeometry.LocallyOfFiniteType p]
    (C : w526329 p τ I c) :
    AlgebraicGeometry.IsNoetherian C.w345594.v333875 :=
  w490719 C

theorem w910387 [AlgebraicGeometry.LocallyOfFiniteType p]
    (C : w526329 p τ I c) :
    AlgebraicGeometry.IsNoetherian C.w345594.w065798.subscheme := by
  have := w490719 C
  exact w811734 C.w345594.w065798.subschemeι

instance w634398 [AlgebraicGeometry.LocallyOfFiniteType p]
    (C : w526329 p τ I c) :
    AlgebraicGeometry.IsNoetherian C.w345594.w065798.subscheme :=
  w910387 C

end w526329

private def w593527 (w413114 : w696434.{u}) (c : ℕ) : Prop :=
  ∀ (k : Type u) [Field k], CharZero k → ∀ (X X' : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (p' : X' ⟶ Spec (CommRingCat.of k)) (j : X ⟶ X')
    [AlgebraicGeometry.IsClosedImmersion j],
    AlgebraicGeometry.Smooth p → AlgebraicGeometry.LocallyOfFiniteType p →
    AlgebraicGeometry.QuasiCompact p → AlgebraicGeometry.Smooth p' →
    AlgebraicGeometry.LocallyOfFiniteType p' → AlgebraicGeometry.QuasiCompact p' →
    j ≫ p' = p → 1 ≤ c → w626325 p' j c →
    ∀ I : X.IdealSheafData, w378854 I → w378854 (w896909 j I) →
      w974216 j (w413114.w043250 k X p I []).tow129261
        (w413114.w043250 k X' p' (w896909 j I) []).tow129261

private theorem w822134 (w413114 : w696434.{u}) (hB : w413114.w089194)
    (w710571 : w914352.{u}) : ∀ c : ℕ, w593527 w413114 c := by
  intro c
  induction c with
  | zero =>
      intro k _ _ X X' p p' j _ _ _ _ _ _ _ _ hc
      exact absurd hc (by omega)
  | succ c' ih =>
      intro k _ hcz X X' p p' j hji w387345 hft hqc w480449 w661649 w303694 w070888 hc w875786 I hI w399299
      have := hcz
      have := w387345
      have := hft
      have := hqc
      have := w480449
      have := w661649
      have := w303694
      have hNX : AlgebraicGeometry.IsNoetherian X := w811734 p
      have w372767 : AlgebraicGeometry.IsNoetherian X' := w811734 p'
      have w992246 : (w899520 k X p I []).v225906 :=
        w490135 k X p I hI [] (w215506 p)
      have w685584 : (w899520 k X' p' (w896909 j I) []).v225906 :=
        w490135 k X' p' (w896909 j I) w399299 [] (w215506 p')
      rcases isEmpty_or_nonempty ↥X with hXe | w822548
      · have := hXe
        have w350932 : IsEmpty ↥I.subscheme := Function.isEmpty (fun y => I.subschemeι y)
        have w102701 : w896909 j I = ⊤ := by
          rw [Scheme.IdealSheafData.w241542, w630929 j I,
            Scheme.Hom.support_ker (I.subschemeι ≫ j), Set.range_eq_empty, closure_empty]
        have w521865 : w185976 I 1 = (∅ : Set ↥X) := Set.eq_empty_of_isEmpty _
        have w316976 : w185976 (w896909 j I) 1 = (∅ : Set ↥X') := by
          rw [w102701]
          exact w891125 1 le_rfl
        have hspec := w413114.w254489 hB (w217395 X + w217395 X')
        have h1 := hspec.w695761 (w899520 k X p I []) w992246
          (show w217395 X ≤ w217395 X + w217395 X' by omega) w521865
        have h2 := hspec.w695761
          (w899520 k X' p' (w896909 j I) []) w685584
          (show w217395 X' ≤ w217395 X + w217395 X' by omega) w316976
        rw [w601408 w413114 k X p I [] (w217395 X + w217395 X')
          (show w217395 X ≤ w217395 X + w217395 X' by omega)] at h1
        rw [w601408 w413114 k X' p' (w896909 j I) [] (w217395 X + w217395 X')
          (show w217395 X' ≤ w217395 X + w217395 X' by omega)] at h2
        exact w974216.w306336 j _ _ h1 h2
      · have hch : w010268 p' := by
          intro y
          obtain ⟨U, mm, hyU, w718637, w713276⟩ := w313078 p' y
          exact ⟨U, hyU, mm, w713276⟩
        obtain ⟨C⟩ := w999172 p' j I (c' + 1) hc w875786 hch
        have w493987 : AlgebraicGeometry.IsNoetherian C.w345594.v333875 :=
          w526329.w490719 C
        have w055025 : AlgebraicGeometry.IsNoetherian C.w345594.w065798.subscheme :=
          w526329.w910387 C
        have w345508 : TopologicalSpace.NoetherianSpace ↥C.w345594.v333875 := inferInstance
        have w044365 : TopologicalSpace.NoetherianSpace ↥C.w794843 := inferInstance
        have w438695 : AlgebraicGeometry.Smooth C.w860604 := C.w540467
        have w915103 : AlgebraicGeometry.Smooth C.proj := by
          rw [C.v180796]
          exact C.w345594.w896353
        have w109534 : AlgebraicGeometry.Surjective C.proj := C.v135367
        have w663474 : AlgebraicGeometry.Smooth C.w762513 := C.w006141
        have w127200 : AlgebraicGeometry.Surjective C.w762513 := C.w354704
        have w607300 : AlgebraicGeometry.QuasiCompact C.w860604 := inferInstance
        have w372172 : AlgebraicGeometry.QuasiCompact (C.proj ≫ p') := C.w998695
        have w353937 : AlgebraicGeometry.IsClosedImmersion C.w345594.w065798.subschemeι :=
          inferInstance
        have w539715 : C.w762513 ≫ j = C.w023789 ≫ C.proj := C.w437194.w
        have w615254 : C.w762513 ≫ p = C.w023789 ≫ (C.proj ≫ p') := by
          rw [← w070888, ← Category.assoc, w539715, Category.assoc]
        have w878991 : AlgebraicGeometry.QuasiCompact (C.w762513 ≫ p) := by
          rw [w615254]
          infer_instance
        obtain ⟨x0⟩ := w822548
        have w824613 : Nonempty ↥C.w245282 := by
          obtain ⟨y, -⟩ := AlgebraicGeometry.Surjective.surj (f := C.w762513) x0
          exact ⟨y⟩
        have w807800 : Nonempty ↥C.w794843 := by
          obtain ⟨y⟩ := w824613
          exact ⟨C.w778591.base y⟩
        have w520568 : w217395 C.w794843 < w217395 C.w345594.v333875 :=
          C.w247897
        obtain ⟨m, hm⟩ : ∃ m : ℕ, m = w217395 X + w217395 X'
            + w217395 C.w345594.v333875 + w217395 C.w245282
            + w217395 C.w794843 := ⟨_, rfl⟩
        have w442980 : AlgebraicGeometry.Smooth (j ≫ p') := by
          rw [w070888]
          infer_instance
        have w612328 : w378854 (Scheme.Hom.ker j) :=
          w483317 p' j hc w875786
        have horder : ∀ x : ↥X', w900427 (w896909 j I) x ≤ 1 := by
          intro x
          exact w415914 p' j w612328 I x
        have w949767 : C.w778591 ≫ C.w860604 = C.w762513 ≫ p := by
          show C.w778591 ≫ (C.w345594.w065798.subschemeι ≫ C.proj ≫ p')
            = C.w762513 ≫ p
          rw [C.w685346 (C.proj ≫ p'), ← Category.assoc, ← w539715,
            Category.assoc, w070888]
        have w213359 : (w896909 j I).comap C.proj
            = w896909 C.w345594.w065798.subschemeι C.w500246 := by
          rw [← C.w014631]
          exact C.w701563
        have w252812 : C.w500246 = w896909 C.w778591 (I.comap C.w762513) :=
          C.w734226
        have w002246 : (w899520 k C.w345594.v333875 (C.proj ≫ p')
            ((w896909 j I).comap C.proj) []).v225906 :=
          @w710571 (w899520 k X' p' (w896909 j I) []) w685584 C.w345594.v333875
            (C.proj ≫ p') C.proj w915103 w372172 rfl
        have w651042 : (w899520 k C.w245282 (C.w762513 ≫ p)
            (I.comap C.w762513) []).v225906 :=
          @w710571 (w899520 k X p I []) w992246 C.w245282 (C.w762513 ≫ p)
            C.w762513 w663474 w878991 rfl
        have w989563 : w378854 (I.comap C.w762513) := w651042.w388907
        have w012181 : w378854 C.w500246 := by
          rcases Nat.eq_zero_or_pos c' with hc0 | hc1
          · have hiso : IsIso C.w778591 := C.w449906 (by omega)
            have hinv : w896909 C.w778591 (I.comap C.w762513)
                = (I.comap C.w762513).comap (CategoryTheory.inv C.w778591) :=
              w719630 C.w778591 (I.comap C.w762513)
            have h2 : w378854
                ((I.comap C.w762513).comap (asIso C.w778591).symm.hom) :=
              w393985 (asIso C.w778591).symm
                (I.comap C.w762513) w989563
            rw [w252812, hinv]
            exact h2
          · have w667389 : w626325 C.w860604 C.w778591 c' :=
              C.w758617
            refine C.w090243 ?_
            intro x
            obtain ⟨U, hxU, mm, ch, S, hcard, heq⟩ := w667389 x
            exact ⟨U, hxU, mm, ch, S, Finset.card_pos.mp (by omega), heq⟩
        have w013285 : (w899520 k C.w794843 C.w860604 C.w500246 []).v225906 :=
          w490135 k C.w794843 C.w860604 C.w500246 w012181 []
            (w215506 C.w860604)
        have hspec := w413114.w254489 hB (m + 1)
        have w834983 := w413114.w150632 hB (m + 1)
        have hA : w974216 C.w778591
            (w413114.w043250 k C.w245282 (C.w762513 ≫ p) (I.comap C.w762513) []).tow129261
            (w413114.w043250 k C.w794843 C.w860604 C.w500246 []).tow129261 := by
          rcases Nat.eq_zero_or_pos c' with hc0 | hc1
          · have hiso : IsIso C.w778591 := C.w449906 (by omega)
            have w116999 : AlgebraicGeometry.Smooth C.w778591 := inferInstance
            have w439736 : AlgebraicGeometry.Surjective C.w778591 := inferInstance
            have hcomap : C.w500246.comap C.w778591 = I.comap C.w762513 := by
              rw [w252812]
              exact w351367 C.w778591 (I.comap C.w762513)
            have w747721 : (w899520 k C.w245282 (C.w762513 ≫ p)
                (C.w500246.comap C.w778591) []).v225906 := by
              rw [hcomap]
              exact w651042
            have w217862 : w095652 C.w778591
                ((w413114.w022994 (m + 1)).w899051 (w899520 k C.w245282
                  (C.w762513 ≫ p) (C.w500246.comap C.w778591) [])).tow129261
                ((w413114.w022994 (m + 1)).w899051 (w899520 k C.w794843
                  C.w860604 C.w500246 [])).tow129261 :=
              @w715467.w025229 _ _ _ hspec
                (w899520 k C.w794843 C.w860604 C.w500246 []) w013285
                (show w217395 C.w794843 ≤ m + 1 by omega)
                C.w245282 (C.w762513 ≫ p) C.w778591 w116999 w439736 w949767 w747721
                (show w217395 C.w245282 ≤ m + 1 by omega)
            rw [hcomap] at w217862
            rw [w601408 w413114 k C.w245282 (C.w762513 ≫ p)
                (I.comap C.w762513) [] (m + 1) (by omega),
              w601408 w413114 k C.w794843 C.w860604 C.w500246 []
                (m + 1) (by omega)] at w217862
            exact w974216.w953170 C.w778591 w217862
          · have w667389 : w626325 C.w860604 C.w778591 c' :=
              C.w758617
            rw [w252812]
            exact ih k hcz C.w245282 C.w794843 (C.w762513 ≫ p) C.w860604
              C.w778591 inferInstance inferInstance w878991 w438695 inferInstance w607300
              w949767 hc1 w667389 (I.comap C.w762513) w989563
              (by rw [← w252812]; exact w012181)
        have w148001 : (w899520 k C.w345594.v333875 (C.proj ≫ p')
            ((w896909 j I).comap C.proj) []).w498137 := by
          rw [w933046.w078772]
          intro x
          have h1 : w900427 ((w896909 j I).comap C.proj) x ≤ 1 := by
            rw [w682443 k p' C.proj (w896909 j I) x]
            exact horder (C.proj.base x)
          refine le_trans h1 (le_of_eq ?_)
          exact Nat.cast_one.symm
        have w157548 : w208929 (C.proj ≫ p')
            (Scheme.Hom.ker C.w345594.w065798.subschemeι) := by
          rw [Scheme.IdealSheafData.ker_subschemeι]
          exact C.w995428
        have w254575 : w974216 C.w345594.w065798.subschemeι
            ((w413114.w721574 (m + 1)).w899051 (w899520 k C.w794843 C.w860604
              C.w500246 [])).tow129261
            ((w413114.w022994 (m + 1)).w196899 (w899520 k C.w345594.v333875
              (C.proj ≫ p') ((w896909 j I).comap C.proj) [])).tow129261 :=
          @w398405.pushforward _ _ _ w834983
            (w899520 k C.w345594.v333875 (C.proj ≫ p')
              ((w896909 j I).comap C.proj) []) w002246
            (show w217395 C.w345594.v333875 ≤ m + 1 by omega) w148001 rfl rfl
            C.w794843 C.w860604 C.w345594.w065798.subschemeι w353937 rfl w157548
            C.w500246 w013285 w520568 w213359
        rw [w413114.w215762 m, w601408 w413114 k C.w794843 C.w860604
          C.w500246 [] m (by omega)] at w254575
        have w130021 : ((w413114.w022994 (m + 1)).w899051 (w899520 k
            C.w345594.v333875 (C.proj ≫ p') ((w896909 j I).comap C.proj) [])).v472058
            ((w413114.w022994 (m + 1)).w196899 (w899520 k C.w345594.v333875
              (C.proj ≫ p') ((w896909 j I).comap C.proj) [])).tow129261 :=
          hspec.w013738 (w899520 k C.w345594.v333875 (C.proj ≫ p')
            ((w896909 j I).comap C.proj) []) w002246
            (show w217395 C.w345594.v333875 ≤ m + 1 by omega) rfl w148001
        rw [w601408 w413114 k C.w345594.v333875 (C.proj ≫ p')
          ((w896909 j I).comap C.proj) [] (m + 1) (by omega)] at w130021
        have w221239 := w974216.v230986 C.w345594.w065798.subschemeι
          w254575 (w129261.v472058.symm w130021)
        have w430334 : ∀ i : ℕ, i ≤ (w413114.w043250 k C.w794843 C.w860604
            C.w500246 []).tow129261.length →
            AlgebraicGeometry.IsNoetherian ((w413114.w043250 k C.w794843 C.w860604
              C.w500246 []).tow129261.v482225 i) :=
          fun i hi => w972076 _ i hi
        have w043102 : ∀ i : ℕ, i ≤ (w413114.w043250 k C.w345594.v333875 (C.proj ≫ p')
            ((w896909 j I).comap C.proj) []).tow129261.length →
            AlgebraicGeometry.IsNoetherian ((w413114.w043250 k C.w345594.v333875 (C.proj ≫ p')
              ((w896909 j I).comap C.proj) []).tow129261.v482225 i) :=
          fun i hi => w972076 _ i hi
        have hcomp := w974216.comp C.w778591 C.w345594.w065798.subschemeι
          w430334 w043102 hA w221239
        have w330850 : w974216 C.w023789
            (w413114.w043250 k C.w245282 (C.w762513 ≫ p) (I.comap C.w762513) []).tow129261
            (w413114.w043250 k C.w345594.v333875 (C.proj ≫ p')
              ((w896909 j I).comap C.proj) []).tow129261 :=
          w553009 C.w672936 hcomp
        have hres : w818840.{u} := w957296
        have w846563 : w949953.{u} := w653086
        have w240785 := w570236.w276155 w846563 w992246
          (w413114.w043250 k X p I [])
        have w125541 := w904547 j
          (w389887.w572565 (w413114.w043250 k X p I []).tow129261) hres
          w901071 w240785
        obtain ⟨u0, w240453⟩ : ∃ u0 : w129261 X',
            w974216 j (w413114.w043250 k X p I []).tow129261 u0 :=
          ⟨_, w974216.w198772 j (w978116 _) w125541⟩
        have ht' : w095652 C.proj (u0.w254409 C.proj) u0 :=
          w804897 u0 C.proj
        have hsS : w095652 C.w762513
            ((w413114.w022994 (m + 1)).w899051 (w899520 k C.w245282
              (C.w762513 ≫ p) (I.comap C.w762513) [])).tow129261
            ((w413114.w022994 (m + 1)).w899051 (w899520 k X p I [])).tow129261 :=
          @w715467.w025229 _ _ _ hspec
            (w899520 k X p I []) w992246 (show w217395 X ≤ m + 1 by omega)
            C.w245282 (C.w762513 ≫ p) C.w762513 w663474 w127200 rfl w651042
            (show w217395 C.w245282 ≤ m + 1 by omega)
        rw [w601408 w413114 k C.w245282 (C.w762513 ≫ p) (I.comap C.w762513) []
            (m + 1) (by omega),
          w601408 w413114 k X p I [] (m + 1) (by omega)] at hsS
        have w226031 : w095652 C.proj
            ((w413114.w022994 (m + 1)).w899051 (w899520 k C.w345594.v333875
              (C.proj ≫ p') ((w896909 j I).comap C.proj) [])).tow129261
            ((w413114.w022994 (m + 1)).w899051
              (w899520 k X' p' (w896909 j I) [])).tow129261 :=
          @w715467.w025229 _ _ _ hspec
            (w899520 k X' p' (w896909 j I) []) w685584
            (show w217395 X' ≤ m + 1 by omega) C.w345594.v333875 (C.proj ≫ p')
            C.proj w915103 w109534 rfl w002246
            (show w217395 C.w345594.v333875 ≤ m + 1 by omega)
        rw [w601408 w413114 k C.w345594.v333875 (C.proj ≫ p')
            ((w896909 j I).comap C.proj) [] (m + 1) (by omega),
          w601408 w413114 k X' p' (w896909 j I) [] (m + 1) (by omega)] at w226031
        have w974735 := w974216.w814290 j C.w023789 C.proj C.w762513
          C.w437194.flip (w413114.w043250 k X p I []).tow129261 u0
          (w413114.w043250 k C.w245282 (C.w762513 ≫ p) (I.comap C.w762513) []).tow129261
          (u0.w254409 C.proj)
          (fun i hi => w231575 u0 i hi)
          (fun i hi => w231575 (u0.w254409 C.proj) i hi)
          w240453 hsS ht'
        have huniq := w974216.w318296 C.w023789 w974735 w330850
        have hdesc := w095652.v478784 ht' w226031 huniq
        exact w974216.v230986 j w240453 hdesc

theorem w473107 (B : w696434.{u}) (hB : B.w089194)
    (w710571 : w914352.{u}) : w690946.{u} B := by
  intro k w919495 w494898 X X' p ism w387650 w415705 p' w507447 w541531 w101680 j w842588 w070888 c hc w875786 I hI w399299 _ _
  exact w822134 B hB w710571 c k w494898 X X' p p' j ism w387650 w415705 w507447 w541531 w101680 w070888 hc w875786 I hI w399299

theorem w767882 (B : w696434.{u}) (hB : B.w089194) :
    w690946.{u} B :=
  w473107 B hB w082960

end w947660
