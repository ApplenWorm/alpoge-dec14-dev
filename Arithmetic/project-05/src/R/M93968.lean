import Mathlib
import R.M92452
import R.M25534
import R.M98547
import R.M43716
import R.M78301
import R.M66304
import R.M77542
import R.M09965
import R.M83154
import R.M04576
import R.M17658
import R.M91027
import R.M49707
import R.M10244
import R.M16430
import R.M85715
import R.M88987
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite

noncomputable section

namespace w947660

private theorem w171848 {X : Scheme.{u}} (L : List X.IdealSheafData) :
    w933046.w189128 (L ++ [⊤]) L := by
  rw [w933046.w384787]
  induction L with
  | nil => simp [w933046.w063304]
  | cons D t ih =>
      simp only [w933046.w063304, List.cons_append, List.filter_cons] at ih ⊢
      rw [ih]

private theorem w990297 {X : Scheme.{u}} {A B C : List X.IdealSheafData}
    (h : w933046.w189128 A B) (e : C = B) : w933046.w189128 A C := by
  subst e
  exact h

private theorem w761236 {X : Scheme.{u}} (J : X.IdealSheafData) (m : ℕ) :
    (⊤ : X.IdealSheafData) ^ m * J = J := by
  have e : (1 : X.IdealSheafData) = ⊤ := rfl
  rw [← e, one_pow, one_mul]

private theorem w209839 {F : ℕ → Scheme.{u}} (G : ∀ n, (F n).IdealSheafData)
    {a b : ℕ} (h : a = b) {W : Scheme.{u}} (f : W ⟶ F a) :
    (G b).comap (f ≫ eqToHom (congrArg F h)) = (G a).comap f := by
  cases h
  have e : (eqToHom (congrArg F (rfl : a = a)) : F a ⟶ F a) = 𝟙 (F a) := rfl
  rw [e, Category.comp_id]

private theorem w318989 {F : ℕ → Scheme.{u}} (G : ∀ n, List (F n).IdealSheafData)
    {a b : ℕ} (h : a = b) {W : Scheme.{u}} (f : W ⟶ F a) :
    (G b).map (fun D => D.comap (f ≫ eqToHom (congrArg F h)))
      = (G a).map (fun D => D.comap f) := by
  cases h
  have e : (eqToHom (congrArg F (rfl : a = a)) : F a ⟶ F a) = 𝟙 (F a) := rfl
  rw [e]
  simp

private theorem w187687 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : w519411 p I m E) (n : ℕ) (hn : n < s.length)
    {W : Scheme.{u}} (f : W ⟶ s.obj (n + 1))
    (w482465 : AlgebraicGeometry.IsNoetherian (s.obj (n + 1)))
    (hf : (s.center n).comap (f ≫ s.map n) = ⊤) :
    (s.ideal n).comap (f ≫ s.map n) = (s.ideal (n + 1)).comap f ∧
      w933046.w189128 ((s.boundary (n + 1)).map (fun D => D.comap f))
        ((s.boundary n).map (fun D => D.comap (f ≫ s.map n))) := by
  have := w482465
  have he : ((s.center n).comap (s.map n)).comap f = ⊤ := by
    rw [← Scheme.IdealSheafData.comap_comp]
    exact hf
  have hST : ∀ D : (s.obj n).IdealSheafData,
      (w138317 (s.map n) (s.center n) D).comap f = D.comap (f ≫ s.map n) := by
    intro D
    rw [w709069 (s.map n) (s.center n) D f he,
      ← Scheme.IdealSheafData.comap_comp]
  constructor
  · have h1 := s.w723795 n hn
    simp only [w319826] at h1
    have h2 := congrArg (fun J : (s.obj (n + 1)).IdealSheafData => J.comap f) h1
    rw [Scheme.IdealSheafData.w918994, Scheme.IdealSheafData.w074049, he,
      w761236] at h2
    simpa [Scheme.IdealSheafData.comap_comp] using h2.symm
  · have w990265 : ((fun D : (s.obj (n + 1)).IdealSheafData => D.comap f) ∘
        w138317 (s.map n) (s.center n))
        = fun D => D.comap (f ≫ s.map n) := by
      funext D
      exact hST D
    rw [s.w014886 n hn, List.map_append, List.map_map, List.map_cons, List.map_nil,
      w319826, he, w990265]
    exact w171848 _

namespace w648944

variable {X X' : Scheme.{u}} {φ : X' ⟶ X}

def w713498 {s' : w129261 X'} {s : w129261 X} (c : w648944 φ s' s)
    (j : ℕ) (hj : j ≤ s'.length) (i : ℕ) (hi : i ≤ c.idx j) : s'.v482225 j ⟶ s.v482225 i :=
  c.map j hj ≫ s.v105279 hi

theorem w041726 {s' : w129261 X'} {s : w129261 X} (c : w648944 φ s' s)
    (j : ℕ) (hj : j ≤ s'.length) (i : ℕ) (hi : i ≤ c.idx j) :
    c.w713498 j hj i hi = c.map j hj ≫ s.v105279 hi := rfl

theorem w286009 {s' : w129261 X'} {s : w129261 X} (c : w648944 φ s' s)
    (j : ℕ) (hj : j ≤ s'.length) :
    c.w713498 j hj (c.idx j) le_rfl = c.map j hj := by
  rw [w041726, w129261.w841421, Category.comp_id]

theorem w515966 {s' : w129261 X'} {s : w129261 X} (c : w648944 φ s' s)
    (j : ℕ) (hj : j ≤ s'.length) (i : ℕ) (hi : i < c.idx j) :
    c.w713498 j hj i (le_of_lt hi) = c.w713498 j hj (i + 1) hi ≫ s.w058096 i := by
  simp only [w041726, w129261.w576399, Category.assoc, w129261.w579160]

theorem w542907 {s' : w129261 X'} {s : w129261 X} (c : w648944 φ s' s)
    (j : ℕ) (hj : j ≤ s'.length) (i : ℕ) (hi : i ≤ c.idx j) :
    c.w713498 j hj i hi ≫ s.w011900 i = s'.w011900 j ≫ φ := by
  rw [w041726, Category.assoc, w129261.w258410]
  exact (c.isPullback j hj).w

private theorem w961695 {s' : w129261 X'} {s : w129261 X}
    (c : w648944 φ s' s) :
    ∀ b : ℕ, b ≤ s'.length → ∀ a : ℕ, a ≤ b → c.idx a ≤ c.idx b := by
  intro b
  induction b with
  | zero =>
      intro _ a ha
      rw [Nat.le_zero.1 ha]
  | succ n ih =>
      intro hb a ha
      rcases Nat.lt_or_ge a (n + 1) with h | h
      · exact le_trans (ih (Nat.le_of_succ_le hb) a (Nat.lt_succ_iff.1 h))
          (le_of_lt (c.w521986 n hb))
      · have hae : a = n + 1 := le_antisymm ha h
        subst hae
        exact le_rfl

theorem w315665 {s' : w129261 X'} {s : w129261 X} (c : w648944 φ s' s)
    (j : ℕ) (hj : j ≤ s'.length) : c.idx j ≤ s.length := by
  rcases Nat.lt_or_ge j s'.length with h | h
  · exact le_of_lt (c.w385908 j h)
  · have w862095 : j = s'.length := le_antisymm hj h
    subst w862095
    exact le_of_eq c.w042116

theorem w289798 {s' : w129261 X'} {s : w129261 X}
    (c : w648944 φ s' s) (j : ℕ) (hj : j ≤ s'.length) (i : ℕ) (hi : i < c.idx j)
    (w779270 : ∀ j' : ℕ, j' < s'.length → c.idx j' ≠ i) :
    (s.center i).comap (c.w713498 j hj i (le_of_lt hi)) = ⊤ := by
  have hilt : i < s.length := lt_of_lt_of_le hi (c.w315665 j hj)
  have hw : c.w713498 j hj i (le_of_lt hi) ≫ s.w011900 i = s'.w011900 j ≫ φ :=
    c.w542907 j hj i (le_of_lt hi)
  rw [Scheme.IdealSheafData.w241542]
  ext y
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hy
  rw [Scheme.IdealSheafData.support_comap] at hy
  refine c.omitted i hilt w779270 _ hy ((s'.w011900 j).base y) ?_
  have hb : (c.w713498 j hj i (le_of_lt hi) ≫ s.w011900 i).base y
      = (s'.w011900 j ≫ φ).base y := by rw [hw]
  simpa using hb.symm

theorem w948520 {s' : w129261 X'} {s : w129261 X}
    (c : w648944 φ s' s) (j : ℕ) (hj : j + 1 ≤ s'.length) (i : ℕ)
    (hlo : c.idx j < i) (hhi : i < c.idx (j + 1)) :
    ∀ j' : ℕ, j' < s'.length → c.idx j' ≠ i := by
  intro j' hj' w214820
  rcases Nat.lt_or_ge j' (j + 1) with h | h
  · have hm := w961695 c j (Nat.le_of_succ_le hj) j' (Nat.lt_succ_iff.1 h)
    omega
  · have hm := w961695 c j' (le_of_lt hj') (j + 1) h
    omega

theorem w498096 {s' : w129261 X'} {s : w129261 X}
    (c : w648944 φ s' s) (i : ℕ) (hi : i < c.idx 0) :
    ∀ j' : ℕ, j' < s'.length → c.idx j' ≠ i := by
  intro j' hj' w214820
  have hm := w961695 c j' (le_of_lt hj') 0 (Nat.zero_le _)
  omega

theorem w933898 {s' : w129261 X'} {s : w129261 X} (c : w648944 φ s' s)
    [AlgebraicGeometry.Flat φ] (j : ℕ) (hj : j ≤ s'.length) :
    AlgebraicGeometry.Flat (c.map j hj) := by
  have h : MorphismProperty.IsStableUnderBaseChange (@AlgebraicGeometry.Flat) := inferInstance
  exact h.of_isPullback (c.isPullback j hj).flip inferInstance

theorem w309828 {s' : w129261 X'} {s : w129261 X} (c : w648944 φ s' s)
    [AlgebraicGeometry.Flat φ] (j : ℕ) (hj : j < s'.length) :
    IsPullback (c.w713498 (j + 1) hj (c.idx j + 1) (c.w521986 j hj))
      (s'.w058096 j) (s.w058096 (c.idx j)) (c.map j (le_of_lt hj)) := by
  have w578226 : c.idx j < s.length := c.w385908 j hj
  have hbl : w718279 (s.w058096 (c.idx j)) (s.center (c.idx j)) :=
    s.w836267 _ w578226
  have : AlgebraicGeometry.Flat (c.map j (le_of_lt hj)) := c.w933898 j (le_of_lt hj)
  have hbj : w718279 (s'.w058096 j) (s'.center j) := s'.w836267 j hj
  have w393659 : w718279 (s'.w058096 j) ((s.center (c.idx j)).comap (c.map j (le_of_lt hj))) := by
    rw [← c.w056331 j hj]
    exact hbj
  obtain ⟨q, hq, hsq⟩ := hbl.w580605 (c.map j (le_of_lt hj)) w393659
  have w305724 : w700544 ((s'.center j).comap (s'.w058096 j)) := by
    unfold w947660.w718279 at hbj
    exact hbj.1
  have w846563 : w700544
      ((s.center (c.idx j)).comap (s'.w058096 j ≫ c.map j (le_of_lt hj))) := by
    rw [AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, ← c.w056331 j hj]
    exact w305724
  have w424931 : c.w713498 (j + 1) hj (c.idx j + 1) (c.w521986 j hj) ≫ s.w058096 (c.idx j)
      = s'.w058096 j ≫ c.map j (le_of_lt hj) := by
    rw [← c.w515966 (j + 1) hj (c.idx j) (c.w521986 j hj), w041726]
    exact (c.step j hj).symm
  have heq : c.w713498 (j + 1) hj (c.idx j + 1) (c.w521986 j hj) = q :=
    hbl.v849161 w846563 w424931 hq
  rw [heq]
  exact hsq

private def w443961 {k k' : Type u} [Field k] [Field k'] {A B : Scheme.{u}}
    {p : A ⟶ Spec (CommRingCat.of k)} {q : B ⟶ Spec (CommRingCat.of k')} {g : B ⟶ A}
    {I : A.IdealSheafData} {I' : B.IdealSheafData} {m : ℕ} {E : List A.IdealSheafData}
    {E' : List B.IdealSheafData} (s : w519411 p I m E) (s' : w519411 q I' m E')
    (c : w648944 g s'.w134221.tow129261 s.w134221.tow129261)
    (j : ℕ) (hj : j ≤ s'.length) (i : ℕ) (hi : i ≤ c.idx j) : s'.obj j ⟶ s.obj i :=
  c.w713498 j hj i hi

private def w889660 {k k' : Type u} [Field k] [Field k'] {A B : Scheme.{u}}
    {p : A ⟶ Spec (CommRingCat.of k)} {q : B ⟶ Spec (CommRingCat.of k')} {g : B ⟶ A}
    {I : A.IdealSheafData} {I' : B.IdealSheafData} {m : ℕ} {E : List A.IdealSheafData}
    {E' : List B.IdealSheafData} (s : w519411 p I m E) (s' : w519411 q I' m E')
    (c : w648944 g s'.w134221.tow129261 s.w134221.tow129261)
    (j : ℕ) (hj : j ≤ s'.length) : s'.obj j ⟶ s.obj (c.idx j) :=
  c.map j hj

private theorem w267120 {k k' : Type u} [Field k] [Field k'] {A B : Scheme.{u}}
    {p : A ⟶ Spec (CommRingCat.of k)} {q : B ⟶ Spec (CommRingCat.of k')} {g : B ⟶ A}
    {I : A.IdealSheafData} {I' : B.IdealSheafData} {m : ℕ} {E : List A.IdealSheafData}
    {E' : List B.IdealSheafData} (s : w519411 p I m E) (s' : w519411 q I' m E')
    (c : w648944 g s'.w134221.tow129261 s.w134221.tow129261)
    (j : ℕ) (hj : j ≤ s'.length) (i : ℕ) (hi : i ≤ c.idx j) :
    w443961 s s' c j hj i hi ≫ s.proj i = s'.proj j ≫ g := by
  have h := c.w542907 j hj i hi
  rw [w519411.w559401, w519411.w559401] at h
  exact h

private theorem w169794 {k k' : Type u} [Field k] [Field k'] {A B : Scheme.{u}}
    {p : A ⟶ Spec (CommRingCat.of k)} {q : B ⟶ Spec (CommRingCat.of k')} {g : B ⟶ A}
    {I : A.IdealSheafData} {I' : B.IdealSheafData} {m : ℕ} {E : List A.IdealSheafData}
    {E' : List B.IdealSheafData} (s : w519411 p I m E) (s' : w519411 q I' m E')
    (c : w648944 g s'.w134221.tow129261 s.w134221.tow129261)
    (j : ℕ) (hj : j ≤ s'.length) :
    w443961 s s' c j hj (c.idx j) le_rfl = w889660 s s' c j hj :=
  c.w286009 j hj

theorem w536708 {k k' : Type u} [Field k] [Field k'] {X Y : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k')}
    {g : Y ⟶ X} [AlgebraicGeometry.Flat g]
    {I : X.IdealSheafData} {I' : Y.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} {E' : List Y.IdealSheafData}
    (s : w519411 p I m E) (s' : w519411 q I' m E')
    (c : w648944 g s'.w134221.tow129261 s.w134221.tow129261)
    (hI : I' = I.comap g)
    (hE : w933046.w189128 E' (E.map (fun D => D.comap g)))
    (hN : ∀ i : ℕ, i ≤ s.length → AlgebraicGeometry.IsNoetherian (s.obj i))
    (hN' : ∀ j : ℕ, j ≤ s'.length → AlgebraicGeometry.IsNoetherian (s'.obj j)) :
    s'.ideal s'.length = (s.ideal s.length).comap c.v387898 ∧
      w933046.w189128 (s'.boundary s'.length)
        ((s.boundary s.length).map (fun D => D.comap c.v387898)) := by
  subst hI
  have w907166 : ∀ (j : ℕ) (hj : j ≤ s'.length) (b : ℕ) (hb : b ≤ c.idx j) (a : ℕ) (hab : a ≤ b),
      (∀ t : ℕ, a ≤ t → t < b → ∀ j' : ℕ, j' < s'.length → c.idx j' ≠ t) →
        (s.ideal a).comap (w443961 s s' c j hj a (le_trans hab hb)) =
            (s.ideal b).comap (w443961 s s' c j hj b hb) ∧
          w933046.w189128
            ((s.boundary a).map (fun D => D.comap (w443961 s s' c j hj a (le_trans hab hb))))
            ((s.boundary b).map (fun D => D.comap (w443961 s s' c j hj b hb))) := by
    intro j hj b
    induction b with
    | zero =>
        intro hb a hab _
        have ha0 : a = 0 := Nat.le_zero.1 hab
        subst ha0
        exact ⟨rfl, w933046.w189128.v419109 _⟩
    | succ nn ihb =>
        intro hb a hab w916552
        rcases Nat.lt_or_ge a (nn + 1) with h | h
        · have han : a ≤ nn := Nat.lt_succ_iff.1 h
          have hnb : nn ≤ c.idx j := le_trans (Nat.le_succ nn) hb
          obtain ⟨w674330, w747348⟩ := ihb hnb a han (fun t ht w342257 => w916552 t ht (Nat.lt_succ_of_lt w342257))
          have hnlt : nn < c.idx j := lt_of_lt_of_le (Nat.lt_succ_self nn) hb
          have hlen : c.idx j ≤ s.length := c.w315665 j hj
          have w759867 : nn < s.length := lt_of_lt_of_le hnlt hlen
          have w848656 : (s.center nn).comap (w443961 s s' c j hj nn hnb) = ⊤ := by
            have h0 := c.w289798 j hj nn hnlt (w916552 nn han (Nat.lt_succ_self nn))
            rw [w519411.w502449] at h0
            exact h0
          have hmt : w443961 s s' c j hj nn hnb
              = w443961 s s' c j hj (nn + 1) hb ≫ s.map nn := by
            have h0 := c.w515966 j hj nn hnlt
            rw [w519411.w717568] at h0
            exact h0
          have w841570 : (s.center nn).comap
              (w443961 s s' c j hj (nn + 1) hb ≫ s.map nn) = ⊤ := by
            rw [← hmt]
            exact w848656
          obtain ⟨w399631, w583709⟩ := w187687 s nn w759867 (w443961 s s' c j hj (nn + 1) hb)
            (hN (nn + 1) w759867) w841570
          constructor
          · refine w674330.trans ?_
            rw [hmt]
            exact w399631
          · refine w747348.trans ?_
            rw [hmt]
            exact w583709.symm
        · have hae : a = nn + 1 := le_antisymm hab h
          subst hae
          exact ⟨rfl, w933046.w189128.v419109 _⟩
  have main : ∀ (j : ℕ) (hj : j ≤ s'.length),
      s'.ideal j = (s.ideal (c.idx j)).comap (w889660 s s' c j hj) ∧
        w933046.w189128 (s'.boundary j)
          ((s.boundary (c.idx j)).map (fun D => D.comap (w889660 s s' c j hj))) := by
    intro j
    induction j with
    | zero =>
        intro hj0
        have hz : (0 : ℕ) ≤ c.idx 0 := Nat.zero_le _
        obtain ⟨r1, r2⟩ := w907166 0 hj0 (c.idx 0) le_rfl 0 hz
          (fun t _ ht => c.w498096 t ht)
        have hmi : w443961 s s' c 0 hj0 (c.idx 0) le_rfl = w889660 s s' c 0 hj0 :=
          w169794 s s' c 0 hj0
        have e1 : s'.ideal 0 = (s.ideal 0).comap (w443961 s s' c 0 hj0 0 hz) := by
          rw [s'.w263128, s.w263128, ← s.proj_zero, ← s'.proj_zero,
            ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
            w267120]
        constructor
        · refine e1.trans ?_
          rw [← hmi]
          exact r1
        · have w428092 : w933046.w189128
              (E'.map (fun D => D.comap (s'.proj 0)))
              ((E.map (fun D => D.comap g)).map (fun D => D.comap (s'.proj 0))) :=
            w933046.w189128.map _ (by simp) hE
          have hlist : (E.map (fun D => D.comap g)).map (fun D => D.comap (s'.proj 0))
              = (E.map (fun D => D.comap (s.proj 0))).map
                (fun D => D.comap (w443961 s s' c 0 hj0 0 hz)) := by
            simp only [List.map_map]
            apply List.map_congr_left
            intro D _
            simp only [Function.comp_apply]
            rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
              w267120]
          have w055743 : s'.boundary 0 = E'.map (fun D => D.comap (s'.proj 0)) := by
            rw [s'.boundary_zero, ← s'.proj_zero]
          have w845681 : s.boundary 0 = E.map (fun D => D.comap (s.proj 0)) := by
            rw [s.boundary_zero, ← s.proj_zero]
          rw [w055743]
          refine w428092.trans ?_
          rw [hlist, ← w845681, ← hmi]
          exact r2
    | succ n ih =>
        intro hj
        have hn : n < s'.length := hj
        have hnle : n ≤ s'.length := le_of_lt hn
        obtain ⟨w274438, w941401⟩ := ih hnle
        have w578226 : c.idx n < s.length := c.w385908 n hn
        have w598901 : c.idx n < c.idx (n + 1) := c.w521986 n hn
        have w362383 : s'.center n = (s.center (c.idx n)).comap (w889660 s s' c n hnle) := by
          have h0 := c.w056331 n hn
          rw [w519411.w502449, w519411.w502449] at h0
          exact h0
        have hsq : IsPullback (w443961 s s' c (n + 1) hj (c.idx n + 1) w598901) (s'.map n)
            (s.map (c.idx n)) (w889660 s s' c n hnle) := by
          have h0 := c.w309828 n hn
          rw [w519411.w717568, w519411.w717568] at h0
          exact h0
        have hw := hsq.w
        have w647923 : (s'.center n).comap (s'.map n)
            = ((s.center (c.idx n)).comap (s.map (c.idx n))).comap
              (w443961 s s' c (n + 1) hj (c.idx n + 1) w598901) := by
          rw [w362383, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hw]
        have w289653 : w718279 (s.map (c.idx n)) (s.center (c.idx n)) := s.w422292 _ w578226
        have hb' : w718279 (s'.map n) (s'.center n) := s'.w422292 n hn
        have w846563 : w700544 ((s'.center n).comap (s'.map n)) := by
          unfold w947660.w718279 at hb'
          exact hb'.1
        have w501853 : s'.ideal (n + 1)
            = (s.ideal (c.idx n + 1)).comap
              (w443961 s s' c (n + 1) hj (c.idx n + 1) w598901) := by
          refine (w846563.pow m).w345241 ?_
          have h1 := s'.w723795 n hn
          have h2 := s.w723795 (c.idx n) w578226
          simp only [w319826] at h1 h2
          rw [h1, w274438, ← Scheme.IdealSheafData.comap_comp, ← hw,
            Scheme.IdealSheafData.comap_comp, ← h2, Scheme.IdealSheafData.w918994,
            Scheme.IdealSheafData.w074049, ← w647923]
        have : AlgebraicGeometry.Flat (w889660 s s' c n hnle) := c.w933898 n hnle
        have := hN (c.idx n + 1) w578226
        have := hN' (n + 1) hj
        have hST : ∀ D : (s.obj (c.idx n)).IdealSheafData,
            (w138317 (s.map (c.idx n)) (s.center (c.idx n)) D).comap
                (w443961 s s' c (n + 1) hj (c.idx n + 1) w598901)
              = w138317 (s'.map n) (s'.center n) (D.comap (w889660 s s' c n hnle)) := by
          intro D
          rw [w711354 (s.map (c.idx n))
            (w889660 s s' c n hnle) (s'.map n)
            (w443961 s s' c (n + 1) hj (c.idx n + 1) w598901) hsq
            (s.center (c.idx n)) D w289653, ← w362383]
        have w347809 : ((s.boundary (c.idx n)).map (fun D => D.comap (w889660 s s' c n hnle))).map
              (w138317 (s'.map n) (s'.center n)) ++ [(s'.center n).comap (s'.map n)]
            = (s.boundary (c.idx n + 1)).map
              (fun D => D.comap (w443961 s s' c (n + 1) hj (c.idx n + 1) w598901)) := by
          rw [s.w014886 (c.idx n) w578226, List.map_append, List.map_map, List.map_map,
            List.map_cons, List.map_nil, w319826, ← w647923]
          congr 1
          apply List.map_congr_left
          intro D _
          exact (hST D).symm
        have hB1 : w933046.w189128 (s'.boundary (n + 1))
            (((s.boundary (c.idx n)).map (fun D => D.comap (w889660 s s' c n hnle))).map
              (w138317 (s'.map n) (s'.center n)) ++
                [(s'.center n).comap (s'.map n)]) := by
          rw [s'.w014886 n hn, w319826]
          exact w067216.w998750
            (w933046.w189128.map _ (w879736 _ _) w941401)
            (w933046.w189128.v419109 _)
        obtain ⟨r1, r2⟩ := w907166 (n + 1) hj (c.idx (n + 1)) le_rfl (c.idx n + 1) w598901
          (fun t ht w342257 => c.w948520 n hj t (by omega) w342257)
        have hmi :
            w443961 s s' c (n + 1) hj (c.idx (n + 1)) le_rfl = w889660 s s' c (n + 1) hj :=
          w169794 s s' c (n + 1) hj
        constructor
        · refine w501853.trans ?_
          rw [← hmi]
          exact r1
        · refine hB1.trans ?_
          rw [w347809, ← hmi]
          exact r2
  obtain ⟨w438260, w172686⟩ := main s'.length le_rfl
  have e1 : (s.ideal s.length).comap c.v387898
      = (s.ideal (c.idx s'.length)).comap (w889660 s s' c s'.length le_rfl) :=
    w209839 (F := s.w134221.tow129261.v482225) (fun n => s.ideal n) c.w042116
      (c.map s'.length le_rfl)
  have e2 : (s.boundary s.length).map (fun D => D.comap c.v387898)
      = (s.boundary (c.idx s'.length)).map
        (fun D => D.comap (w889660 s s' c s'.length le_rfl)) :=
    w318989 (F := s.w134221.tow129261.v482225) (fun n => s.boundary n) c.w042116
      (c.map s'.length le_rfl)
  exact ⟨w438260.trans e1.symm, w990297 w172686 e2⟩

end w648944

end w947660

end
