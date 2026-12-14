import Mathlib
import R.M73586
import R.M77542
import R.M29553
import R.M55916
import R.M91027
import R.M77298
import R.M16430
import R.M93968
import R.M37445
import R.M42939
import R.M63390
import R.M81686
import R.M04086
import R.M00128
import R.M29715
import R.M85715
import R.M87107
import R.M85126
import R.M88987
import R.M04054
import R.M19847
import R.M99152
import R.M25883
import R.M94005
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

def w648944.w272054 {k k' : Type u} [Field k] [Field k'] {X Y : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k')} (g : Y ⟶ X)
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    {I' : Y.IdealSheafData} {m' : ℕ} {E' : List Y.IdealSheafData}
    {s₁ s₂ : w519411 q I' m' E'} {t₁ t₂ : w519411 p I m E}
    (hs : s₁ = s₂) (ht : t₁ = t₂)
    (c : w648944 g s₁.w134221.tow129261 t₁.w134221.tow129261) :
    w648944 g s₂.w134221.tow129261 t₂.w134221.tow129261 := by
  subst hs
  subst ht
  exact c

noncomputable abbrev w933046.w091062 (T : w933046.{u}) (Y : Scheme.{u})
    (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (E' : List Y.IdealSheafData) : w933046.{u} :=
  (T.w375917 Y k' q g).w430183 E'

private theorem w234471 {X : Scheme.{u}} (y : ↥X)
    (h : y ∈ (⊤ : X.IdealSheafData).support) : False := by
  have hb : (⊤ : X.IdealSheafData).support = ⊥ :=
    (Scheme.IdealSheafData.support_eq_bot_iff _).mpr rfl
  rw [hb] at h
  have h' : y ∈ ((⊥ : TopologicalSpace.Closeds ↥X) : Set ↥X) := h
  rw [TopologicalSpace.Closeds.coe_bot] at h'
  simp at h'

private theorem w834396 {A B : Scheme.{u}} (u : B ⟶ A)
    (I : A.IdealSheafData) (htop : I.comap u = ⊤) (y : ↥B) (hz : u.base y ∈ I.support) : False := by
  have hmem : y ∈ (I.comap u).support := Scheme.IdealSheafData.w987728.mpr hz
  rw [htop] at hmem
  exact w234471 y hmem

private theorem w324870 {X X' : Scheme.{u}} {φ : X' ⟶ X}
    [AlgebraicGeometry.Flat φ] {s' : w129261 X'} {s : w129261 X}
    (c : w648944 φ s' s) : AlgebraicGeometry.Flat c.v387898 :=
  MorphismProperty.of_isPullback c.w387715.flip inferInstance

private theorem w206649 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (hX : AlgebraicGeometry.IsNoetherian X) (d : w519411 p I m E) :
    ∀ i ≤ d.length, AlgebraicGeometry.IsNoetherian (d.obj i) := by
  have : AlgebraicGeometry.IsNoetherian X := hX
  intro i
  induction i with
  | zero =>
      intro _
      exact w458587 d.tow389887.isoZero.symm
  | succ n ih =>
      intro hn
      have : AlgebraicGeometry.IsNoetherian (d.obj n) := ih (le_of_lt hn)
      exact w090975 (d.tow389887.w422292 n hn)

private theorem w100106 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : w519411 p I m E) (h : w519411.w653826 s) : s.w791424 ≠ ⊤ := h.1

private theorem w941645 (hinv : w863653.{u}) (T : w933046.{u}) :
    (w091563 hinv T 0).length = 0 := w099519 _ _ _ _

private theorem w769508 {A B : Scheme.{u}} (φ : B ⟶ A)
    (t : w389887 A) (t' : w389887 B) (ht : t.length = 1) (ht' : t'.length = 1)
    (ψ : t'.obj 0 ⟶ t.obj 0)
    (hψ : t'.isoZero.hom ≫ φ ≫ t.isoZero.inv = ψ) (w947021 : AlgebraicGeometry.Flat ψ)
    (w362383 : t'.center 0 = (t.center 0).comap ψ) (w713276 : t'.center 0 ≠ ⊤) :
    Nonempty (w648944 φ t'.v751272 t.v751272) := by
  have := w947021
  have hlt : (0 : ℕ) < t.length := by rw [ht]; omega
  have hlt' : (0 : ℕ) < t'.length := by rw [ht']; omega
  have hB : w718279 (t.map 0) (t.center 0) := t.w422292 0 hlt
  have hB' : w718279 (t'.map 0) ((t.center 0).comap ψ) := by
    have h := t'.w422292 0 hlt'
    rwa [w362383] at h
  obtain ⟨qq, -, w985840⟩ := hB.w580605 ψ hB'
  refine ⟨w648944.w533551 φ t t' ht ht' qq ?_ ?_ w713276⟩
  · rw [hψ]
    exact w985840
  · rw [hψ]
    exact w362383

private theorem w268162 {k₁ k₂ : Type u}
    [Field k₁] [Field k₂] {X₁ X₂ : Scheme.{u}}
    {p₁ : X₁ ⟶ Spec (CommRingCat.of k₁)} {I₁ : X₁.IdealSheafData} {m₁ : ℕ}
    {E₁ : List X₁.IdealSheafData} {p₂ : X₂ ⟶ Spec (CommRingCat.of k₂)} {I₂ : X₂.IdealSheafData}
    {m₂ : ℕ} {E₂ : List X₂.IdealSheafData} (g : X₂ ⟶ X₁) (hg : AlgebraicGeometry.Flat g)
    (hinv : w863653.{u}) (S : w519411 p₁ I₁ m₁ E₁)
    (S' : w519411 p₂ I₂ m₂ E₂) (hS : w519411.w653826 S)
    (c : w648944 g S'.v751272 S.v751272)
    (htop : (S.w791424).comap c.v387898 = ⊤) :
    Nonempty (w648944 g S'.v751272 (w519411.w227349 hinv S).v751272) := by
  have := hg
  have : AlgebraicGeometry.Flat c.v387898 := w324870 c
  have w986228 : ∀ i : ℕ, i < (S.w868407 hS).tow389887.length →
      ∀ z : ↥((S.w868407 hS).tow389887.obj i),
        z ∈ ((S.w868407 hS).tow389887.center i).support →
        ∀ y : ↥(S'.obj S'.length),
          c.v387898.base y ≠ ((S.w868407 hS).tow389887.proj i).base z := by
    intro i hi z hz y heq
    have hlen : (S.w868407 hS).tow389887.length = 1 :=
      w519411.w324064 ..
    have w802658 : i = 0 := by omega
    subst w802658
    have w808970 : ((S.w868407 hS).tow389887.proj 0).base z ∈ S.w791424.support := hz
    have hz2 : c.v387898.base y ∈ S.w791424.support := by
      rw [heq]
      exact w808970
    exact w834396 c.v387898 S.w791424 htop y hz2
  have w076856 : (w819959 (S'.proj S'.length ≫ p₂) (S'.ideal S'.length) m₂
      (S'.boundary S'.length)).tow389887.length = 0 := w099519 _ _ _ _
  have e := w648944.w921632 c.v387898 (S.w868407 hS).tow389887 w986228
    (w819959 (S'.proj S'.length ≫ p₂) (S'.ideal S'.length) m₂
      (S'.boundary S'.length)).tow389887 w076856
  have c2 := w648944.v986445 S.tow389887 (S.w868407 hS).tow389887
    S'.tow389887
    (w819959 (S'.proj S'.length ≫ p₂) (S'.ideal S'.length) m₂
      (S'.boundary S'.length)).tow389887 c e
  refine ⟨?_⟩
  rw [w519411.w216189 hinv S hS, w519411.w186791]
  exact w648944.w910629 g S'.tow389887
    (S.w978381 (S.w868407 hS)).v751272
    (w819959 (S'.proj S'.length ≫ p₂) (S'.ideal S'.length) m₂
      (S'.boundary S'.length)).tow389887 w076856 c2

private theorem w018437 {k₁ k₂ : Type u} [Field k₁] [Field k₂]
    {X₁ X₂ : Scheme.{u}}
    {p₁ : X₁ ⟶ Spec (CommRingCat.of k₁)} {I₁ : X₁.IdealSheafData} {m₁ : ℕ}
    {E₁ : List X₁.IdealSheafData} {p₂ : X₂ ⟶ Spec (CommRingCat.of k₂)} {I₂ : X₂.IdealSheafData}
    {m₂ : ℕ} {E₂ : List X₂.IdealSheafData} (g : X₂ ⟶ X₁) (hg : AlgebraicGeometry.Flat g)
    (hinv : w863653.{u}) (S : w519411 p₁ I₁ m₁ E₁)
    (S' : w519411 p₂ I₂ m₂ E₂) (hS : w519411.w653826 S)
    (hS' : w519411.w653826 S') (c : w648944 g S'.v751272 S.v751272)
    (w362383 : S'.w791424 = (S.w791424).comap c.v387898) :
    Nonempty (w648944 g (w519411.w227349 hinv S').v751272
      (w519411.w227349 hinv S).v751272) := by
  have := hg
  have : AlgebraicGeometry.Flat c.v387898 := w324870 c
  have h1 : (S'.w868407 hS').tow389887.isoZero.hom ≫ c.v387898 ≫
      (S.w868407 hS).tow389887.isoZero.inv
      = c.v387898 ≫ (S.w868407 hS).tow389887.isoZero.inv :=
    Category.id_comp _
  have h2 : c.v387898 ≫ (S.w868407 hS).tow389887.isoZero.inv = c.v387898 :=
    Category.comp_id _
  have hconj : (S'.w868407 hS').tow389887.isoZero.hom ≫ c.v387898 ≫
      (S.w868407 hS).tow389887.isoZero.inv = c.v387898 := h1.trans h2
  obtain ⟨e⟩ := w769508 c.v387898
    (S.w868407 hS).tow389887
    (S'.w868407 hS').tow389887 (w519411.w324064 ..)
    (w519411.w324064 ..) c.v387898 hconj
    (w324870 c) w362383 (w100106 S' hS')
  refine ⟨?_⟩
  rw [w519411.w216189 hinv S hS,
    w519411.w216189 hinv S' hS',
    w519411.w186791, w519411.w186791]
  exact w648944.v986445 S.tow389887 (S.w868407 hS).tow389887
    S'.tow389887 (S'.w868407 hS').tow389887 c e

private theorem w343244 (w012606 : w565862.{u})
    (w599387 : w933046.{u})
    (w148821 : Scheme.{u}) (k' : Type u) [w241287 : Field k'] (w868977 : w148821 ⟶ Spec (CommRingCat.of k'))
    (φ : w148821 ⟶ w599387.scheme) (hφ : AlgebraicGeometry.Flat φ)
    (I' : w148821.IdealSheafData) (E2 : List w148821.IdealSheafData)
    (w536135 : w067216.w006461 w599387)
    (w022437 : w067216.w006461 (@w933046.mk k' w241287 w148821 w868977 I' w599387.mult E2))
    (hI' : I' = w599387.ideal.comap φ)
    (w238992 : w933046.w189128 E2 (w599387.boundary.map fun D => D.comap φ))
    (w476402 : ∀ (A : w599387.scheme.IdealSheafData) (y : ↥w148821),
      w900427 (A.comap φ) y = w900427 A (φ y)) :
    (w814858 I' w599387.mult E2 ≠ 0 → w814858 w599387.ideal w599387.mult w599387.boundary ≠ 0) ∧
      (w814858 w599387.ideal w599387.mult w599387.boundary ≠ 0 →
        ((w842287 w599387.ideal w599387.mult w599387.boundary).comap φ = ⊤ ∨
          (w814858 I' w599387.mult E2 ≠ 0 ∧
            w842287 I' w599387.mult E2 = (w842287 w599387.ideal w599387.mult w599387.boundary).comap φ))) := by
  classical
  have := hφ
  subst hI'
  have w392885 : (@w933046.mk k' w241287 w148821 w868977 (w599387.ideal.comap φ) w599387.mult E2).w430183
      (w599387.boundary.map fun D => D.comap φ) = w599387.w375917 w148821 k' w868977 φ :=
    w933046.v116813 w148821 w599387.mult rfl rfl rfl
  have w793644 : w067216.w006461 (w599387.w375917 w148821 k' w868977 φ) := by
    rw [← w392885]
    exact w067216.w004460 w012606 _ w022437 _ w238992
  have hP : w067216.w640592 w599387 w148821 k' w868977 φ :=
    w067216.w640592.v889274 w012606 w599387 w536135.valid w148821 k' w868977 φ w793644.valid w476402
  have w159613 : w814858 (w599387.w375917 w148821 k' w868977 φ).ideal (w599387.w375917 w148821 k' w868977 φ).mult
      (w599387.w375917 w148821 k' w868977 φ).boundary = w814858 (w599387.ideal.comap φ) w599387.mult E2 :=
    (w067216.w663688 (w599387.ideal.comap φ) w599387.mult w238992).symm
  have w740794 : w842287 (w599387.w375917 w148821 k' w868977 φ).ideal (w599387.w375917 w148821 k' w868977 φ).mult
      (w599387.w375917 w148821 k' w868977 φ).boundary = w842287 (w599387.ideal.comap φ) w599387.mult E2 :=
    (w067216.w106817 (w599387.ideal.comap φ) w599387.mult w238992).symm
  refine ⟨?_, ?_⟩
  · intro w713276
    have hne' : w814858 (w599387.w375917 w148821 k' w868977 φ).ideal (w599387.w375917 w148821 k' w868977 φ).mult
        (w599387.w375917 w148821 k' w868977 φ).boundary ≠ 0 := by
      rw [w159613]
      exact w713276
    exact (w067216.w013110 w012606 w599387 w148821 k' w868977 φ w536135 w793644 hP hne').1
  · intro h0
    by_cases hz : w814858 (w599387.w375917 w148821 k' w868977 φ).ideal (w599387.w375917 w148821 k' w868977 φ).mult
        (w599387.w375917 w148821 k' w868977 φ).boundary = 0
    · exact Or.inl (w067216.w028506 w012606 w599387 w148821 k' w868977 φ w536135 w793644 hP h0
        (Or.inl hz))
    · have hle := (w067216.w923190 w012606 w599387 w148821 k' w868977 φ w536135 w793644
        hP).resolve_left hz
      rw [w067216.w142768] at hle
      rcases hle with hlt | ⟨hm, hx, hs⟩
      · exact Or.inl (w067216.w028506 w012606 w599387 w148821 k' w868977 φ w536135 w793644 hP h0
          (Or.inr hlt))
      · refine Or.inr ⟨?_, ?_⟩
        · rw [← w159613]
          exact hz
        · rw [← w740794]
          exact w067216.w435569 w012606 w599387 w148821 k' w868977 φ w536135 w793644 hP
            hm.symm hx.symm
            (w067216.w623422 w599387 w148821 k' w868977 φ hs)

private theorem w102911
    (w012606 : w565862.{u}) (hinv : w863653.{u}) (T : w933046.{u})
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) (hg : AlgebraicGeometry.Flat g) (E' : List Y.IdealSheafData)
    (hT : w067216.w006461 T)
    (hE : w933046.w189128 E' (T.boundary.map fun D => D.comap g))
    (hT' : w067216.w006461 (T.w091062 Y k' q g E'))
    (w472461 : ∀ (B : Scheme.{u}) (b : B ⟶ T.scheme) (pB : B ⟶ Spec (CommRingCat.of T.base)),
      b ≫ T.w011900 = pB →
      ∀ (w378386 : B.IdealSheafData) (EB : List B.IdealSheafData),
        (@w933046.mk T.base T.instField B pB w378386 T.mult EB).v225906 →
        ∀ (Q : Scheme.{u}) (a : Q ⟶ B) (b' : Q ⟶ Y), IsPullback a b' b g →
          ∀ (A : B.IdealSheafData) (z : ↥Q), w900427 (A.comap a) z = w900427 A (a z))
    (S : w519411 T.w011900 T.ideal T.mult T.boundary)
    (S' : w519411 (T.w091062 Y k' q g E').w011900
      (T.w091062 Y k' q g E').ideal (T.w091062 Y k' q g E').mult
      (T.w091062 Y k' q g E').boundary)
    (w536135 : w067216.w006461 (w153310 T S))
    (w022437 : w067216.w006461
      (w153310 (T.w091062 Y k' q g E') S'))
    (c : w648944 g S'.v751272 S.v751272) :
    (w519411.w653826 S' →
        w814858 (w153310 T S).ideal (w153310 T S).mult
          (w153310 T S).boundary ≠ 0) ∧
      (w519411.w653826 S →
        Nonempty (w648944 g S'.v751272
            (w519411.w227349 hinv S).v751272) ∨
          (w519411.w653826 S' ∧
            Nonempty (w648944 g
              (w519411.w227349 hinv S').v751272
              (w519411.w227349 hinv S).v751272))) := by
  classical
  have w133685 : AlgebraicGeometry.Flat g := hg
  have w193468 : @AlgebraicGeometry.Flat (T.w091062 Y k' q g E').scheme T.scheme g := hg
  have hflt : AlgebraicGeometry.Flat c.v387898 := w324870 c
  have hN : ∀ i : ℕ, i ≤ S.length → AlgebraicGeometry.IsNoetherian (S.obj i) :=
    w206649 hT.valid.v980632 S
  have hN' : ∀ i : ℕ, i ≤ S'.length → AlgebraicGeometry.IsNoetherian (S'.obj i) :=
    w206649 hT'.valid.v980632 S'
  obtain ⟨w128825, w819108⟩ := w648944.w536708 S S' c rfl hE hN hN'
  have hsq : IsPullback c.v387898 (S'.proj S'.length) (S.proj S.length) g := by
    rw [w519411.w850957 S S.length,
      w519411.w850957 S' S'.length]
    exact c.w387715
  have w476402 : ∀ (A : (S.obj S.length).IdealSheafData) (y : ↥(S'.obj S'.length)),
      w900427 (A.comap c.v387898) y = w900427 A (c.v387898 y) :=
    fun A y => w472461 (S.obj S.length) (S.proj S.length) (S.proj S.length ≫ T.w011900) rfl
      (S.ideal S.length) (S.boundary S.length) w536135.valid (S'.obj S'.length) c.v387898
      (S'.proj S'.length) hsq A y
  have w359813 := w343244 w012606 (w153310 T S)
    (S'.obj S'.length) k' (S'.proj S'.length ≫ q) c.v387898
    (w324870 c) (S'.ideal S'.length) (S'.boundary S'.length)
    w536135 w022437 w128825 w819108 w476402
  refine ⟨fun w501082 => w359813.1
    (w312313 (T.w091062 Y k' q g E') S' w501082), ?_⟩
  intro w112801
  have h0 := w312313 T S w112801
  rcases w359813.2 h0 with w986228 | ⟨hne', w832399⟩
  · exact Or.inl
      (w268162 g hg hinv S S' w112801 c w986228)
  · have w501082 : w519411.w653826 S' :=
      w206090 w012606 (T.w091062 Y k' q g E') S'
        w022437 hne'
    exact Or.inr ⟨w501082, w018437 g hg hinv S S' w112801 w501082 c w832399⟩

private theorem w037846
    (w012606 : w565862.{u}) (hinv : w863653.{u}) (T : w933046.{u})
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) (hg : AlgebraicGeometry.Flat g) (E' : List Y.IdealSheafData)
    (hT : w067216.w006461 T)
    (hE : w933046.w189128 E' (T.boundary.map fun D => D.comap g))
    (hT' : w067216.w006461 (T.w091062 Y k' q g E'))
    (w472461 : ∀ (B : Scheme.{u}) (b : B ⟶ T.scheme) (pB : B ⟶ Spec (CommRingCat.of T.base)),
      b ≫ T.w011900 = pB →
      ∀ (w378386 : B.IdealSheafData) (EB : List B.IdealSheafData),
        (@w933046.mk T.base T.instField B pB w378386 T.mult EB).v225906 →
        ∀ (Q : Scheme.{u}) (a : Q ⟶ B) (b' : Q ⟶ Y), IsPullback a b' b g →
          ∀ (A : B.IdealSheafData) (z : ↥Q), w900427 (A.comap a) z = w900427 A (a z))
    (n : ℕ) :
    n ≤ w934587 hinv T →
    ∃ j : ℕ,
      (∀ j' : ℕ, j' < j →
        w519411.w653826 (w091563 hinv (T.w091062 Y k' q g E') j')) ∧
      Nonempty (w648944 g
        (w091563 hinv (T.w091062 Y k' q g E') j).v751272
        (w091563 hinv T n).v751272) := by
  have := hg
  induction n with
  | zero =>
    intro _
    refine ⟨0, fun j' hj' => absurd hj' (Nat.not_lt_zero j'), ⟨?_⟩⟩
    refine w648944.w921632 g (w091563 hinv T 0).tow389887 ?_
      (w091563 hinv (T.w091062 Y k' q g E') 0).tow389887
      (w941645 hinv (T.w091062 Y k' q g E'))
    intro i hi
    exact absurd hi (by rw [w941645 hinv T]; exact Nat.not_lt_zero i)
  | succ n ih =>
    intro hn
    have hn' : n < w934587 hinv T := lt_of_lt_of_le (Nat.lt_succ_self n) hn
    obtain ⟨j, w647688, hc⟩ := ih (le_of_lt hn')
    obtain ⟨c⟩ := hc
    have w112801 : w519411.w653826 (w091563 hinv T n) :=
      w541678 hinv T.w011900 T.ideal T.mult T.boundary n hn'
    rcases (w102911 w012606 hinv T Y k' q g hg E' hT hE hT' w472461
      (w091563 hinv T n)
      (w091563 hinv (T.w091062 Y k' q g E') j)
      (w359964 w012606 hinv T hT n)
      (w359964 w012606 hinv
        (T.w091062 Y k' q g E') hT' j) c).2 w112801 with h | ⟨w501082, h⟩
    · exact ⟨j, w647688, h⟩
    · refine ⟨j + 1, ?_, h⟩
      intro j' hj'
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj') with h1 | h1
      · exact w647688 j' h1
      · rw [h1]
        exact w501082

theorem w027423
    (w012606 : w565862.{u}) (hinv : w863653.{u}) (T : w933046.{u})
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) [AlgebraicGeometry.Flat g] (E' : List Y.IdealSheafData)
    (hT : w067216.w006461 T)
    (hE : w933046.w189128 E' (T.boundary.map fun D => D.comap g))
    (hT' : w067216.w006461 (T.w091062 Y k' q g E'))
    (w472461 : ∀ (B : Scheme.{u}) (b : B ⟶ T.scheme) (pB : B ⟶ Spec (CommRingCat.of T.base)),
      b ≫ T.w011900 = pB →
      ∀ (w378386 : B.IdealSheafData) (EB : List B.IdealSheafData),
        (@w933046.mk T.base T.instField B pB w378386 T.mult EB).v225906 →
        ∀ (Q : Scheme.{u}) (a : Q ⟶ B) (b' : Q ⟶ Y), IsPullback a b' b g →
          ∀ (A : B.IdealSheafData) (z : ↥Q), w900427 (A.comap a) z = w900427 A (a z)) :
    w543961 g
      (w596037 hinv (T.w091062 Y k' q g E')).tow129261
      (w596037 hinv T).tow129261 := by
  classical
  have hg : AlgebraicGeometry.Flat g := inferInstance
  obtain ⟨j, w647688, hc⟩ := w037846 w012606 hinv T Y k' q g hg E'
    hT hE hT' w472461 (w934587 hinv T) le_rfl
  obtain ⟨c⟩ := hc
  have w279669 : ¬ w519411.w653826
      (w091563 hinv (T.w091062 Y k' q g E') j) := by
    intro w501082
    refine (w102911 w012606 hinv T Y k' q g hg E' hT hE hT' w472461
      (w091563 hinv T (w934587 hinv T))
      (w091563 hinv (T.w091062 Y k' q g E') j)
      (w359964 w012606 hinv T hT
        (w934587 hinv T))
      (w359964 w012606 hinv
        (T.w091062 Y k' q g E') hT' j) c).1 w501082 ?_
    exact w765176 w012606 hinv T hT
  have w851637 : w592994 hinv (T.w091062 Y k' q g E').w011900
      (T.w091062 Y k' q g E').ideal (T.w091062 Y k' q g E').mult
      (T.w091062 Y k' q g E').boundary = j :=
    w239104 hinv (T.w091062 Y k' q g E').w011900
      (T.w091062 Y k' q g E').ideal (T.w091062 Y k' q g E').mult
      (T.w091062 Y k' q g E').boundary j
      ((w519411.w157929 hinv
        (w819959 (T.w091062 Y k' q g E').w011900
          (T.w091062 Y k' q g E').ideal (T.w091062 Y k' q g E').mult
          (T.w091062 Y k' q g E').boundary) j).mpr w279669) w647688
  rw [w173514, w173514, w897950,
    w897950, w851637]
  exact w648944.w030392 c

private theorem w155797 {X Y B Q : Scheme.{u}} {hm : Y ⟶ X}
    [AlgebraicGeometry.Smooth hm] {b : B ⟶ X} {a : Q ⟶ B} {b' : Q ⟶ Y}
    (hsq : IsPullback a b' b hm) : AlgebraicGeometry.Smooth a :=
  MorphismProperty.of_isPullback hsq.flip inferInstance

theorem w144970
    (w012606 : w565862.{u}) (hinv : w863653.{u}) (T : w933046.{u})
    (hT : w067216.w006461 T)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] (_hq : h ≫ T.w011900 = q) (E' : List Y.IdealSheafData)
    (hE : w933046.w189128 (T.w140027 Y q h).boundary E')
    (hT' : w067216.w006461 ((T.w140027 Y q h).w430183 E')) :
    w543961 h
      (w596037 hinv ((T.w140027 Y q h).w430183 E')).tow129261
      (w596037 hinv T).tow129261 := by
  have : AlgebraicGeometry.Flat h := inferInstance
  have w238992 : w933046.w189128 E' (T.boundary.map fun D => D.comap h) := hE.symm
  have w944431 : w067216.w006461 (T.w091062 Y T.base q h E') := hT'
  have w472461 : ∀ (B : Scheme.{u}) (b : B ⟶ T.scheme) (pB : B ⟶ Spec (CommRingCat.of T.base)),
      b ≫ T.w011900 = pB →
      ∀ (w378386 : B.IdealSheafData) (EB : List B.IdealSheafData),
        (@w933046.mk T.base T.instField B pB w378386 T.mult EB).v225906 →
        ∀ (Q : Scheme.{u}) (a : Q ⟶ B) (b' : Q ⟶ Y), IsPullback a b' b h →
          ∀ (A : B.IdealSheafData) (z : ↥Q), w900427 (A.comap a) z = w900427 A (a z) := by
    intro B b pB w539633 w378386 EB hvalid Q a b' hsq A z
    have : CharZero T.base := hvalid.charZero
    have : AlgebraicGeometry.Smooth pB := hvalid.smooth
    have : AlgebraicGeometry.Smooth a := w155797 hsq
    exact w682443 T.base pB a A z
  exact w027423 w012606 hinv T Y T.base q h E' hT w238992 w944431 w472461

end w947660

end
