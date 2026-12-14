import Mathlib
import R.M94334
import R.M25534
import R.M47406
import R.M43716
import R.M66304
import R.M97060
import R.M26590
import R.M29553
import R.M55916
import R.M95754
import R.M17658
import R.M99909
import R.M80962
import R.M10459
import R.M91027
import R.M28420
import R.M91976
import R.M11996
import R.M17238
import R.M23214
import R.M29989
import R.M96559
import R.M47130
import R.M89651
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

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

namespace w180780

private theorem w014144 (k : Type u) [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (A : P.IdealSheafData) (m : ℕ) (hm : 1 ≤ m) :
    w185976 A m = ((w054139 k p A m).support : Set ↥P) := by
  have hlt : m - 1 < m := by omega
  have hd := w556442 k p A (r := m - 1) (m := m) hlt
  rw [show m - (m - 1) = 1 from by omega] at hd
  ext x
  rw [← hd]
  exact w344998 _ x

private theorem w680503 {X : Scheme.{u}} (D : X.IdealSheafData) (V : X.Opens) :
    w360251 D V = D.comap V.ι := rfl

private theorem w836024 {k : Type u} [Field k]
    {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : w519411 p I m E) (H : X.IdealSheafData) (i : ℕ)
    (x : ↥(s.obj i))
    (hx : x ∈ ((w302673.w664967 s H i).support : Set ↥(s.obj i))) :
    x ∈ ((s.tow389887.v412612 i H).support : Set ↥(s.obj i)) := by
  have he := w819105 s H i
  rw [← he]
  exact hx

private theorem w264694 (k : Type u) [Field k]
    [CharZero k] {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    (A H : P.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ)
    (hH : w636910 k p A μ H) :
    w185976 A μ ⊆ (H.support : Set ↥P) := by
  intro x hx
  obtain ⟨U, _, hxU, w869464⟩ := hH x
  rcases w869464 with ⟨hdisj, _⟩ | ⟨_, _, _, w721131, w691273⟩
  · exact absurd hxU (Set.disjoint_left.1 hdisj hx)
  · have w171211 : x ∈ ((w054139 k p A μ).support : Set ↥P) := by
      rw [← w014144 k p A μ hμ]
      exact hx
    have hbase : (U.ι).base (⟨x, hxU⟩ : ↥U) = x := rfl
    have h1 : (⟨x, hxU⟩ : ↥U) ∈ ((w054139 k p A μ).comap U.ι).support := by
      refine AlgebraicGeometry.Scheme.IdealSheafData.w987728.2 ?_
      rw [hbase]
      exact w171211
    have hle : (H.comap U.ι) ≤ ((w054139 k p A μ).comap U.ι) := by
      rw [← w680503, ← w680503, w721131]
      exact w691273
    have h2 : (⟨x, hxU⟩ : ↥U) ∈ (H.comap U.ι).support :=
      Scheme.IdealSheafData.support_antitone hle h1
    have h3 := AlgebraicGeometry.Scheme.IdealSheafData.w987728.1 h2
    rw [hbase] at h3
    exact h3

private theorem w444160 {X Y : Scheme.{u}} (e : X ≅ Y)
    (J : Y.IdealSheafData) (n : ℕ) (w513829 : w185976 J n = ∅) :
    w185976 (J.comap e.hom) n = ∅ := by
  rw [w476542 e J n, w513829, Set.preimage_empty]

private theorem w329346 {X Y : Scheme.{u}} (e : X ≅ Y)
    (J : Y.IdealSheafData) (n : ℕ) (w513829 : w185976 (J.comap e.hom) n = ∅) :
    w185976 J n = ∅ := by
  rw [w476542 e J n] at w513829
  have hsurj : ∀ y : ↥Y, ∃ x : ↥X, e.hom x = y := by
    intro y
    refine ⟨e.inv y, ?_⟩
    simp
  ext y
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hy
  obtain ⟨x, hx⟩ := hsurj y
  have hmem : x ∈ (⇑e.hom ⁻¹' w185976 J n) := by
    simp only [Set.mem_preimage, hx]
    exact hy
  rw [w513829] at hmem
  exact hmem

private theorem w418609 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : w519411 p I m E)
    (t : w519411 (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length))
    (hinv : w863653.{u}) (n : ℕ)
    (ht : ∀ i : ℕ, i = t.length → w185976 (t.ideal i) n = ∅)
    (hs : t.length = 0 → ∀ i : ℕ, i = s.length → w185976 (s.ideal i) n = ∅) :
    w185976 ((s.v986445 t hinv).ideal (s.v986445 t hinv).length) n = ∅ := by
  have key : ∀ i : ℕ, i = s.length + t.length →
      w185976 ((s.v986445 t hinv).ideal i) n = ∅ := by
    rintro i rfl
    rw [w519411.w956625]
    rcases Nat.eq_zero_or_pos t.length with hz | hpos
    · have hle : s.length + t.length ≤ s.length := by omega
      have hobj : (s.w978381 t).obj (s.length + t.length) = s.obj (s.length + t.length) :=
        w519411.w570400 s t hle
      rw [w519411.w473342 s t hle]
      exact w444160 (eqToIso hobj) _ _                 (hs hz _ (by omega))
    · have hgt : s.length < s.length + t.length := by omega
      have hobj : (s.w978381 t).obj (s.length + t.length)
          = t.obj (s.length + t.length - s.length) :=
        w519411.w545773 s t hgt
      rw [w519411.w730339 s t hgt]
      exact w444160 (eqToIso hobj) _ _                 (ht _ (by omega))
  exact key _ (w519411.w811290 s t hinv)

private theorem w269120 (w254445 : w309387.{u}) (P : ℕ → Prop)
    (A : ℕ → w015599.{u}) (B : w015599.{u})
    (hspec : ∀ j : ℕ, w883508 P j (A j) B)
    (S : w933046.{u}) (w939350 : S.v225906) (w351207 : 1 ≤ S.mult)
    (w799368 : ∀ x : ↥S.scheme, w900427 S.ideal x ≤ (S.mult : ℕ∞))
    (s : w519411 S.w011900 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.w011900))
    (w387345 : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.w011900))
    (Hc : (s.obj s.length).IdealSheafData)
    (w069535 : @w636910 S.base _ (s.obj s.length)
      (s.proj s.length ≫ S.w011900) hft (s.ideal s.length) S.mult Hc)
    (keep : ℕ)
    (hVc : (w461099.w187242 S s hft [Hc] keep).v225906)
    (w178455 : P (w461099.w187242 S s hft [Hc] keep).dim)
    (hN : ∀ i ≤ (w519411.w673309
          (A 0 (w461099.w187242 S s hft [Hc] keep))).tow389887.length,
        AlgebraicGeometry.IsLocallyNoetherian
          ((w519411.w673309
            (A 0 (w461099.w187242 S s hft [Hc] keep))).tow389887.obj i)) :
    ∀ i : ℕ, i = (A 0 (w461099.w187242 S s hft [Hc] keep)).length →
      w185976 ((A 0 (w461099.w187242 S s hft [Hc] keep)).ideal i)
        (w461099.w187242 S s hft [Hc] keep).mult = ∅ := by
  rintro i rfl
  have := hft
  have := w387345
  have : CharZero S.base := w939350.charZero
  have w699123 : (w461099.w187242 S s hft [Hc] keep).w498137 :=
    w134973.w206861 w254445 S w939350 w351207 w799368 s hft [Hc] keep hVc
  have w634891 : (w461099.w187242 S s hft [Hc] keep).w634298 hVc.w921582 :=
    w134973.w654306 w254445 S w939350 w351207 w799368 s hft [Hc] keep hVc
  have hj : 0 < (w461099.w187242 S s hft [Hc] keep).boundary.length := by
    rw [w461099.w007961]
    simp
  obtain ⟨w385141, bv, _, w221389, _, w726338, w522864, w312752, _⟩ :=
    (hspec 0).shape (w461099.w187242 S s hft [Hc] keep) hVc w178455 w699123 w634891 hj
  have w797189 : @w636910 S.base _ (s.obj s.length)
      (s.proj s.length ≫ S.w011900) hft (w134973.w674287 S s hft) (w827359 S.mult) Hc :=
    w217990 w254445 S.base (s.proj s.length ≫ S.w011900)
      (s.ideal s.length) S.mult w351207 (w134973.w331085 w254445 S w939350 w799368 s) Hc w069535
  have w177612 : @w636910 (w461099.w187242 S s hft [Hc] keep).base _
      (w461099.w187242 S s hft [Hc] keep).scheme
      (w461099.w187242 S s hft [Hc] keep).w011900 hVc.w921582
      (w461099.w187242 S s hft [Hc] keep).ideal
      (w461099.w187242 S s hft [Hc] keep).mult Hc := by
    rw [w461099.w218998]
    exact @w381562 S.base _ (s.obj s.length)
      (s.proj s.length ≫ S.w011900)
      (w461099.w187242 S s hft [Hc] keep).w011900 hft hVc.w921582
      (w134973.w674287 S s hft) (w461099.w187242 S s hft [Hc] keep).ideal Hc Hc
      (w827359 S.mult)
      (w461099.w273132 S s hft [Hc] keep).symm
      (w134973.w722761 S s hft [Hc] keep).symm rfl w797189
  have w622704 : ∀ x : ↥(w461099.w187242 S s hft [Hc] keep).scheme,
      w900427 (w461099.w187242 S s hft [Hc] keep).ideal x
        ≤ (((w461099.w187242 S s hft [Hc] keep).mult : ℕ) : ℕ∞) :=
    (w933046.w078772 _).1 w699123
  have : CharZero (w461099.w187242 S s hft [Hc] keep).base := hVc.charZero
  have w255449 := w961802 w254445 (w461099.w187242 S s hft [Hc] keep)
    hVc (w519411.w673309 (A 0 (w461099.w187242 S s hft [Hc] keep)))
    (w519411.w673309
      (A 0 (w461099.w187242 S s hft [Hc] keep))).length (le_refl _)
  have w274821 := w748699 w254445 (w461099.w187242 S s hft [Hc] keep)
    hVc (w519411.w673309 (A 0 (w461099.w187242 S s hft [Hc] keep)))
    (w519411.w673309
      (A 0 (w461099.w187242 S s hft [Hc] keep))).length (le_refl _)
  have w549136 := w449485 w254445
    (w461099.w187242 S s hft [Hc] keep) hVc w622704 Hc w177612
    (w519411.w673309 (A 0 (w461099.w187242 S s hft [Hc] keep)))
    (w519411.w673309
      (A 0 (w461099.w187242 S s hft [Hc] keep))).length (le_refl _)
  have w255330 := @w264694
    (w461099.w187242 S s hft [Hc] keep).base _ _ _
    ((w519411.w673309 (A 0 (w461099.w187242 S s hft [Hc] keep))).proj
        (w519411.w673309
          (A 0 (w461099.w187242 S s hft [Hc] keep))).length ≫
      (w461099.w187242 S s hft [Hc] keep).w011900) w274821 w255449
    ((w519411.w673309 (A 0 (w461099.w187242 S s hft [Hc] keep))).ideal
      (w519411.w673309
        (A 0 (w461099.w187242 S s hft [Hc] keep))).length)
    (w302673.w664967
      (w519411.w673309 (A 0 (w461099.w187242 S s hft [Hc] keep))) Hc
      (w519411.w673309
        (A 0 (w461099.w187242 S s hft [Hc] keep))).length)
    (w461099.w187242 S s hft [Hc] keep).mult hVc.one_le_mult w549136
  have h0 : w385141 0 = Hc.comap (w519411.w673309
      (A 0 (w461099.w187242 S s hft [Hc] keep))).tow389887.isoZero.hom := by
    rw [w221389]
    rfl
  have w424931 : ∀ tt : ℕ, tt < (w519411.w673309
        (A 0 (w461099.w187242 S s hft [Hc] keep))).tow389887.length →
      w385141 (tt + 1) = w138317
               ((w519411.w673309
                 (A 0 (w461099.w187242 S s hft [Hc] keep))).tow389887.map tt)
               ((w519411.w673309
                 (A 0 (w461099.w187242 S s hft [Hc] keep))).tow389887.center tt) (w385141 tt) ∨
        w385141 (tt + 1) = (w385141 tt).comap
          ((w519411.w673309
            (A 0 (w461099.w187242 S s hft [Hc] keep))).tow389887.map tt) := by
    intro tt w654578
    by_cases hb : bv = true ∧ tt = 0
    · obtain ⟨hb1, hb2⟩ := hb
      subst hb2
      exact Or.inr (w726338 hb1).2.2
    · exact Or.inl (w522864 tt w654578 hb)
  have w895383 := w389887.w369904
    (w519411.w673309
      (A 0 (w461099.w187242 S s hft [Hc] keep))).tow389887 hN Hc w385141 h0 w424931
    (w519411.w673309
      (A 0 (w461099.w187242 S s hft [Hc] keep))).length (le_refl _)
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  have hx2 := w836024 _ _ _ _ (w255330 hx)
  have hmem : x ∈ w185976 (w570236.w160347
        (A 0 (w461099.w187242 S s hft [Hc] keep)))
        (w461099.w187242 S s hft [Hc] keep).mult ∩
      (((w385141 (A 0 (w461099.w187242 S s hft [Hc] keep)).length).support) :
        Set ↥((A 0 (w461099.w187242 S s hft [Hc] keep)).v482225
          (A 0 (w461099.w187242 S s hft [Hc] keep)).length)) :=
    ⟨hx, w895383 hx2⟩
  rw [w312752] at hmem
  exact hmem

theorem w097300 (w254445 : w309387.{u}) (hinv : w863653.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (A : ℕ → w015599.{u})
    (B : w015599.{u}) (hspec : ∀ j : ℕ, w883508 P j (A j) B)
    (T : w933046.{u}) (h : w266125.v724991 P T) :
    w185976
        ((w461099.w381094 T h.valid hinv (w266125.w026138 A T)).ideal
          (w461099.w381094 T h.valid hinv (w266125.w026138 A T)).length)
        (w461099.w821039 T) = ∅ := by
  obtain ⟨hft, hVc, w178455, w062960, heq, hcs⟩ := w472380 w254445 hinv P hmono A B hspec T h
  have w328020 : (w461099.w679634 T h.valid).v225906 := w469634 w254445 P T h
  have w994159 := w438046 w254445 P T h
  have w026332 : AlgebraicGeometry.Smooth
      ((w329585 T h.valid hinv A).proj (w329585 T h.valid hinv A).length ≫
        (w461099.w679634 T h.valid).w011900) :=
    w748699 w254445 (w461099.w679634 T h.valid) w328020
      (w329585 T h.valid hinv A) (w329585 T h.valid hinv A).length (le_refl _)
  have w824459 : @w636910 (w461099.w679634 T h.valid).base _
      ((w329585 T h.valid hinv A).obj (w329585 T h.valid hinv A).length)
      ((w329585 T h.valid hinv A).proj (w329585 T h.valid hinv A).length ≫
        (w461099.w679634 T h.valid).w011900) hft
      ((w329585 T h.valid hinv A).ideal (w329585 T h.valid hinv A).length)
      (w461099.w679634 T h.valid).mult
      (w302673.w850510 (w329585 T h.valid hinv A)
        (w461099.w347473 T h.valid)) :=
    w449485 w254445 (w461099.w679634 T h.valid) w328020 w994159
      (w461099.w347473 T h.valid) (w759994 w254445 P T h)
      (w329585 T h.valid hinv A) (w329585 T h.valid hinv A).length (le_refl _)
  have w194282 : ∀ i ≤ (w519411.w673309
        (A 0 (w908688 T h.valid hinv A hft))).tow389887.length,
      AlgebraicGeometry.IsLocallyNoetherian
        ((w519411.w673309
          (A 0 (w908688 T h.valid hinv A hft))).tow389887.obj i) := by
    intro i hi
    exact w569533 w254445 (w461099.w679634 T h.valid) w328020
      (w329585 T h.valid hinv A) hft
      [w302673.w850510 (w329585 T h.valid hinv A)
        (w461099.w347473 T h.valid)]
      (w461099.w679634 T h.valid).boundary.length hVc
      (A 0 (w908688 T h.valid hinv A hft)) i hi
  have w800715 := w269120 w254445 P A B hspec
    (w461099.w679634 T h.valid) w328020 w328020.one_le_mult w994159
    (w329585 T h.valid hinv A) hft w026332
    (w302673.w850510 (w329585 T h.valid hinv A)
      (w461099.w347473 T h.valid)) w824459
    (w461099.w679634 T h.valid).boundary.length hVc w178455 w194282
  rw [heq, ← w461099.w435549 T h.valid]
  refine w418609 (w329585 T h.valid hinv A)
    (w281069 (w461099.w679634 T h.valid) (w329585 T h.valid hinv A) hft
      [w302673.w850510 (w329585 T h.valid hinv A)
        (w461099.w347473 T h.valid)]
      (w461099.w679634 T h.valid).boundary.length
      (A 0 (w908688 T h.valid hinv A hft)) w062960) hinv
    (w461099.w679634 T h.valid).mult ?_ ?_
  · rintro i rfl
    refine Eq.trans (hcs (A 0 (w908688 T h.valid hinv A hft)).tow129261.length
      (le_refl _)) ?_
    rw [← w461099.w218998 (w461099.w679634 T h.valid)
      (w329585 T h.valid hinv A) hft
      [w302673.w850510 (w329585 T h.valid hinv A)
        (w461099.w347473 T h.valid)]
      (w461099.w679634 T h.valid).boundary.length]
    exact w800715 _ rfl
  · intro hz i hi
    subst hi
    refine w329346
      (w389887.w572565 (A 0 (w908688 T h.valid hinv A hft)).tow129261).isoZero
      _ _ ?_
    refine Eq.trans (hcs 0 (Nat.zero_le _)) ?_
    rw [← w461099.w218998 (w461099.w679634 T h.valid)
      (w329585 T h.valid hinv A) hft
      [w302673.w850510 (w329585 T h.valid hinv A)
        (w461099.w347473 T h.valid)]
      (w461099.w679634 T h.valid).boundary.length]
    exact w800715 0 hz.symm

private theorem w567934 {X Y : Scheme.{u}} (f : Y ⟶ X)
    (hf : ∀ x : ↥X, ∃ y : ↥Y, f.base y = x) (J : X.IdealSheafData) (w513829 : J ≠ ⊤) :
    J.comap f ≠ ⊤ := by
  intro htop
  refine w513829 ((Scheme.IdealSheafData.w241542 J).2 ?_)
  have h0 : ((J.comap f).support : Set ↥Y) = ∅ :=
    (Scheme.IdealSheafData.w241542 (J.comap f)).1 htop
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  obtain ⟨y, hy⟩ := hf x
  have h1 : (1 : ℕ∞) ≤ w900427 J (f.base y) := by
    rw [hy]
    exact (w723165 J x).2 hx
  have h2 : y ∈ ((J.comap f).support : Set ↥Y) :=
    (w723165 (J.comap f) y).1
      (le_trans h1 (w924105 f J y))
  rw [h0] at h2
  exact (Set.mem_empty_iff_false y).1 h2

private theorem w667123 {X Y : Scheme.{u}} (h : X = Y) (x : ↥Y) :
    ∃ y : ↥X, (CategoryTheory.eqToHom h).base y = x := by
  subst h
  refine ⟨x, ?_⟩
  simp

private theorem w972936 {X Y : Scheme.{u}} (e : X ≅ Y) (x : ↥X) :
    ∃ y : ↥Y, e.inv.base y = x := by
  refine ⟨e.hom.base x, ?_⟩
  exact congrArg (fun f : X ⟶ X => f.base x) e.hom_inv_id

private theorem w631677 {α : Type*} {L : List α} {a : α} {M : List α}
    (h : L = a :: M) : 0 < L.length := by
  subst h
  exact Nat.succ_pos _

private theorem w786061 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : w519411 p I m E)
    (t : w519411 (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length))
    (hinv : w863653.{u})
    (hs : ∀ i < s.length, s.center i ≠ ⊤)
    (ht : ∀ i < t.length, t.center i ≠ ⊤) :
    ∀ i < (s.v986445 t hinv).length, (s.v986445 t hinv).center i ≠ ⊤ := by
  intro i hi
  rw [w519411.w811290] at hi
  rw [w519411.w186791]
  rcases lt_trichotomy i s.length with hlt | hmid | hgt
  · rw [w519411.w290759 s t hlt]
    exact w567934 _ (w667123 _) _ (hs i hlt)
  · subst hmid
    rw [w519411.w800260 s t]
    refine w567934 _ (w667123 _) _ ?_
    refine w567934 _ (w972936 _) _ ?_
    exact ht 0 (by omega)
  · rw [w519411.w375188 s t hgt]
    exact w567934 _ (w667123 _) _ (ht _ (by omega))

theorem w433338 (w254445 : w309387.{u}) (hinv : w863653.{u}) (P : ℕ → Prop)
    (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (A : ℕ → w015599.{u})
    (B : w015599.{u}) (hspec : ∀ j : ℕ, w883508 P j (A j) B)
    (T : w933046.{u}) (h : w266125.v724991 P T) :
    ∀ i < (w461099.w381094 T h.valid hinv (w266125.w026138 A T)).length,
      (w461099.w381094 T h.valid hinv (w266125.w026138 A T)).center i
        ≠ ⊤ := by
  obtain ⟨hft, hVc, hP, w062960, heq, _⟩ :=
    w472380 w254445 hinv P hmono A B hspec T h
  have hV : (w461099.w679634 T h.valid).v225906 := w469634 w254445 P T h
  have hO := w438046 w254445 P T h
  have w699123 : (w908688 T h.valid hinv A hft).w498137 :=
    w134973.w206861 w254445 (w461099.w679634 T h.valid) hV
      hV.one_le_mult hO (w329585 T h.valid hinv A) hft
      [w302673.w850510 (w329585 T h.valid hinv A)
        (w461099.w347473 T h.valid)]
      (w461099.w679634 T h.valid).boundary.length hVc
  have w634891 : (w908688 T h.valid hinv A hft).w634298 hVc.w921582 :=
    w134973.w654306 w254445 (w461099.w679634 T h.valid) hV
      hV.one_le_mult hO (w329585 T h.valid hinv A) hft
      [w302673.w850510 (w329585 T h.valid hinv A)
        (w461099.w347473 T h.valid)]
      (w461099.w679634 T h.valid).boundary.length hVc
  have hb : (w908688 T h.valid hinv A hft).boundary =
      w302673.w850510 (w329585 T h.valid hinv A)
          (w461099.w347473 T h.valid) ::
        ((w329585 T h.valid hinv A).boundary
          (w329585 T h.valid hinv A).length).drop
            (w461099.w679634 T h.valid).boundary.length :=
    w461099.w007961 (w461099.w679634 T h.valid)
      (w329585 T h.valid hinv A) hft
      [w302673.w850510 (w329585 T h.valid hinv A)
        (w461099.w347473 T h.valid)]
      (w461099.w679634 T h.valid).boundary.length
  have w700477 : 0 < (w908688 T h.valid hinv A hft).boundary.length :=
    w631677 hb
  have w621878 := (hspec 0).center_nonempty (w908688 T h.valid hinv A hft) hVc hP w699123 w634891 w700477
  have w828552 := w303491 w254445 hinv P hmono A B hspec T h
    (w461099.w679634 T h.valid).boundary.length (le_refl _)
  rw [heq]
  refine w786061 _ _ _ (And.left (And.right w828552)) ?_
  intro i hi htop
  have hi' : i < (A 0 (w908688 T h.valid hinv A hft)).length := hi
  exact (w621878 i hi').ne_empty
    ((Scheme.IdealSheafData.w241542 _).1 htop)

end w180780

end w947660

end
