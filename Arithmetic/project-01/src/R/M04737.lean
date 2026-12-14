import Mathlib
import R.M98547
import R.M66304
import R.M29553
import R.M91027
import R.M28420
import R.M99844
import R.M77298
import R.M16430
import R.M81686
import R.M91048
import R.M91976
import R.M11996
import R.M49351
import R.M17238
import R.M29989
import R.M96559
import R.M47130
import R.M62695
import R.M44925
import R.M88987
import R.M04054
import R.M49967
import R.M19847
import R.M99152
import R.M25883
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

namespace w530533

private theorem apply_congr {A B : Scheme.{u}} {f g : A ⟶ B} (h : f = g) (x : ↥A) : f x = g x := by
  subst h; rfl

private theorem w702547 {A : Scheme.{u}} {M : A.IdealSheafData} {x y : ↥A} (h : x = y)
    (hx : y ∈ M.support) : x ∈ M.support := by
  subst h; exact hx

private theorem w366726 {W : Scheme.{u}} (n : w947660.w389887 W) (w : ↥W) :
    (n.proj 0) (n.isoZero.inv w) = w := by
  have h1 := apply_congr (w947660.w389887.v161519 n) (n.isoZero.inv w)
  exact h1.trans (Scheme.inv_hom_apply n.isoZero w)

private theorem w076428 {A : Scheme.{u}} {M : A.IdealSheafData} (h : M = ⊤)
    (x : ↥A) : x ∉ M.support := by
  have h2 : (↑M.support : Set ↥A) = ∅ :=
    (AlgebraicGeometry.Scheme.IdealSheafData.w241542 M).mp h
  intro hx
  have hx' : x ∈ (↑M.support : Set ↥A) := hx
  rw [h2] at hx'
  exact hx'

private theorem w691416 {X' Y W Z : Scheme.{u}} (q : X' ⟶ Y) (pr : W ⟶ Y)
    (M : W.IdealSheafData)
    (w369628 : ∀ y : ↥W, y ∈ M.support → ∀ x : ↥X', q x ≠ pr y)
    (g : Z ⟶ W) (z : ↥Z) (x : ↥X') (hx : q x = (g ≫ pr) z)
    (hz : g z ∈ M.support) : False :=
  w369628 (g z) hz x hx

private theorem w980559 {X' Y W Z Z' : Scheme.{u}} (q : X' ⟶ Y)
    (pr : W ⟶ Y) (M : W.IdealSheafData)
    (w369628 : ∀ y : ↥W, y ∈ M.support → ∀ x : ↥X', q x ≠ pr y)
    (g : Z ⟶ Z') (h : Z' ⟶ W) (z : ↥Z) (x : ↥X') (hx : q x = (g ≫ (h ≫ pr)) z)
    (hz : h (g z) ∈ M.support) : False :=
  w369628 (h (g z)) hz x hx

theorem w365053
    (P : ℕ → Prop) (w016837 : ℕ → w015599.{u}) (w664806 : w015599.{u}) (j₁ : ℕ)
    (S : w933046.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q]
    (s : w519411 S.w011900 S.ideal S.mult S.boundary)
    (s' : w519411 (w535969.w016908 S q).w011900
      (w535969.w016908 S q).ideal (w535969.w016908 S q).mult
      (w535969.w016908 S q).boundary)
    (D : w648944 q s'.w134221.tow129261 s.w134221.tow129261)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.w011900))
    (w254445 : w309387.{u}) (hspec : w883508 P j₁ (w016837 j₁) w664806)
    (hV : S.v225906) (hm : 1 ≤ S.mult)
    (hO : ∀ x : S.scheme, w900427 S.ideal x ≤ (S.mult : ℕ∞))
    (hP : P (w461099.w187242 S s hft [] 0).dim)
    (hVc : (w461099.w187242 S s hft [] 0).v225906)
    (hj : j₁ < (s.boundary s.length).length)
    (w986228 : ((s.boundary s.length).get ⟨j₁, hj⟩).comap D.v387898 = ⊤)
    (hinv : w863653.{u}) (T : w933046.{u})
    (hdim : (w461099.w187242 S s hft [] 0).dim ≤ T.dim) :
    Nonempty (w648944 q s'.w134221.tow129261
      (w302673.w562648 hinv T (fun S' _ i => w016837 i S') S s [] 0
        j₁).w134221.tow129261) := by
  classical
  set w731205 := (s.boundary s.length).get ⟨j₁, hj⟩ with w058504
  have w909957 : s.w134221.w011900 s.w134221.length = s.tow389887.proj s.length :=
    w947660.w389887.w553969 s.tow389887 s.length
  have w369628 : ∀ y : ↥(s.obj s.length), y ∈ w731205.support →
      ∀ x'' : ↥X', q x'' ≠ (s.tow389887.proj s.length) y := by
    intro y hy x'' hxy
    have hpb := D.w387715
    have hcomm : (s.w134221.w011900 s.w134221.length) y = q x'' :=
      (apply_congr w909957 y).trans hxy.symm
    obtain ⟨w, hw1, -⟩ :=
      AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback y x'' hcomm
    have h3 := apply_congr hpb.isoPullback_inv_fst w
    have h1 : D.v387898 (hpb.isoPullback.inv w) = y := h3.trans hw1
    have h4 : (hpb.isoPullback.inv w) ∈ (w731205.comap D.v387898).support :=
      Scheme.IdealSheafData.w987728.mpr (w702547 h1 hy)
    exact w076428 w986228 _ h4
  have hb : (w947660.w461099.w187242 S s hft [] 0).boundary = s.boundary s.length := by
    rw [w947660.w461099.w007961]
    simp
  have hj' : j₁ < (w947660.w461099.w187242 S s hft [] 0).boundary.length := by
    rw [hb]; exact hj
  have w515234 : (w947660.w461099.w187242 S s hft [] 0).boundary.get ⟨j₁, hj'⟩ = w731205 := by
    rw [w058504]
    have hgen : ∀ (L L' : List (s.obj s.length).IdealSheafData), L = L' →
        ∀ (h1 : j₁ < L.length) (h2 : j₁ < L'.length), L.get ⟨j₁, h1⟩ = L'.get ⟨j₁, h2⟩ := by
      rintro L L' rfl h1 h2
      rfl
    exact hgen _ _ hb hj' hj
  have w699123 := w947660.w134973.w206861 w254445 S hV hm hO s hft [] 0 hVc
  have w634891 := w947660.w134973.w654306 w254445 S hV hm hO s hft [] 0 hVc
  obtain ⟨w385141, w128421, -, hD0, w362383, w812845, w069165, -, -⟩ :=
    hspec.shape (w947660.w461099.w187242 S s hft [] 0) hVc hP w699123 w634891 hj'
  have w192150 : ∀ r : ℕ,
      r ≤ (w016837 j₁ (w947660.w461099.w187242 S s hft [] 0)).length →
      ∀ z : ↥((w016837 j₁ (w947660.w461099.w187242 S s hft [] 0)).v482225 r),
        z ∈ (w385141 r).support →
        ((w016837 j₁ (w947660.w461099.w187242 S s hft [] 0)).w011900 r) z
          ∈ w731205.support := by
    intro r
    induction r with
    | zero =>
      intro _ z hz
      rw [hD0, w515234] at hz
      exact w702547 (apply_congr (w947660.w129261.w019596 _) z)
        (Scheme.IdealSheafData.w987728.mp hz)
    | succ r ih =>
      intro hr z hz
      have w581739 : r < (w016837 j₁ (w947660.w461099.w187242 S s hft [] 0)).length := hr
      have hmem : ((w016837 j₁ (w947660.w461099.w187242 S s hft [] 0)).w058096 r) z
          ∈ (w385141 r).support := by
        by_cases hc : w128421 = true ∧ r = 0
        · obtain ⟨hb1, hb2⟩ := hc
          subst hb2
          obtain ⟨-, -, hD1⟩ := w812845 hb1
          have hz' : z ∈ (w385141 1).support := hz
          rw [hD1] at hz'
          exact Scheme.IdealSheafData.w987728.mp hz'
        · rw [w069165 r w581739 hc] at hz
          exact w947660.w746250 _ _ _ hz
      have hnext := ih (le_of_lt w581739) _ hmem
      exact w702547 (apply_congr (w947660.w129261.w877406 _ r) z) hnext
  have w951016 : ∀ nn : w947660.w389887 (s.obj s.length),
      nn = w947660.w389887.w572565
        (w016837 j₁ (w947660.w461099.w187242 S s hft [] 0)).tow129261 →
      ∀ (r : ℕ) (z : ↥(nn.obj r)), z ∈ (nn.center r).support → r < nn.length →
        (nn.proj r) z ∈ w731205.support := by
    rintro nn rfl r z hz hr
    have hr' : r < (w016837 j₁ (w947660.w461099.w187242 S s hft [] 0)).length := hr
    have hz2 : z ∈ ((w016837 j₁ (w947660.w461099.w187242 S s hft [] 0)).center r).support :=
      hz
    have hmem := w192150 r (le_of_lt hr') z (w362383 r hr' hz2)
    exact w702547 (apply_congr (w947660.w389887.w293577
      (w016837 j₁ (w947660.w461099.w187242 S s hft [] 0)).tow129261 r) z) hmem
  have c : w947660.w648944 q s'.v751272 s.v751272 := by
    rw [← w947660.w519411.w083339 s,
        ← w947660.w519411.w083339 s']
    exact D
  have hcd : ∀ (tt : w947660.w519411 (s.proj s.length ≫ S.w011900)
      (s.ideal s.length) S.mult (s.boundary s.length)),
      (s.v986445 tt hinv).v751272 = (s.tow389887.v986445 tt.tow389887).v751272 := fun tt =>
    congrArg w947660.w389887.v751272
      ((w947660.w519411.w186791 s tt hinv).trans rfl)
  have main : ∀ (tt : w947660.w519411 (s.proj s.length ≫ S.w011900)
        (s.ideal s.length) S.mult (s.boundary s.length)),
      tt.tow389887 = w947660.w389887.w572565
        (w016837 j₁ (w947660.w461099.w187242 S s hft [] 0)).tow129261 →
      Nonempty (w947660.w648944 q s'.w134221.tow129261
        (s.v986445 tt hinv).w134221.tow129261) := by
    intro tt w654578
    have w621878 := w951016 tt.tow389887 w654578
    rw [w947660.w519411.w083339 s',
        w947660.w519411.w083339 (s.v986445 tt hinv), hcd tt]
    refine w947660.w648944.w527971 q s'.tow389887 s.tow389887
      tt.tow389887 c ?_
    intro i hi1 w264240 z hz x'' hx
    rcases eq_or_lt_of_le hi1 with he | hlt
    · subst he
      rw [w947660.w389887.w552463] at hz
      rw [w947660.w389887.w047425 _ _ (le_refl _)] at hx
      have w922698 := Scheme.IdealSheafData.w987728.mp hz
      have hz2 := Scheme.IdealSheafData.w987728.mp w922698
      have hy := w621878 0 _ hz2 (by omega)
      exact w691416 q (s.tow389887.proj s.length) w731205 w369628 _ z x'' hx
        (w702547 (w366726 _ _).symm hy)
    · rw [w947660.w389887.w483132 _ _ hlt] at hz
      rw [w947660.w389887.w191700 _ _ hlt] at hx
      have w922698 := Scheme.IdealSheafData.w987728.mp hz
      have hy := w621878 (i - s.tow389887.length) _ w922698 (by omega)
      exact w980559 q (s.tow389887.proj s.length) w731205 w369628 _
        (tt.tow389887.proj (i - s.tow389887.length)) z x'' hx hy
  obtain ⟨w062960, heq, -⟩ := w947660.w134973.w063499 w254445 hinv T P w016837 w664806 j₁ hspec
      (fun S' _ i => w016837 i S') (fun _ _ _ => rfl) S hV hm hO s [] 0 hft hdim hP hVc
      (by simpa using hj) (fun w218667 w252782 => w947660.w337546.w133280 S s w218667 w252782)
  rw [heq]
  exact main _ (w947660.w389887.w769423 _ _ _ _ _ _)

def w951841
    (P : ℕ → Prop) (w016837 : ℕ → w015599.{u}) (w664806 : w015599.{u}) (j₁ : ℕ)
    (S : w933046.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q]
    (s : w519411 S.w011900 S.ideal S.mult S.boundary)
    (s' : w519411 (w535969.w016908 S q).w011900
      (w535969.w016908 S q).ideal (w535969.w016908 S q).mult
      (w535969.w016908 S q).boundary)
    (D : w648944 q s'.w134221.tow129261 s.w134221.tow129261)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.w011900))
    (w254445 : w309387.{u}) (hspec : w883508 P j₁ (w016837 j₁) w664806)
    (hV : S.v225906) (hm : 1 ≤ S.mult)
    (hO : ∀ x : S.scheme, w900427 S.ideal x ≤ (S.mult : ℕ∞))
    (hP : P (w461099.w187242 S s hft [] 0).dim)
    (hVc : (w461099.w187242 S s hft [] 0).v225906)
    (hj : j₁ < (s.boundary s.length).length)
    (w986228 : ((s.boundary s.length).get ⟨j₁, hj⟩).comap D.v387898 = ⊤)
    (hinv : w863653.{u}) (T : w933046.{u})
    (hdim : (w461099.w187242 S s hft [] 0).dim ≤ T.dim) :
    w648944 q s'.w134221.tow129261
      (w302673.w562648 hinv T (fun S' _ i => w016837 i S') S s [] 0
        j₁).w134221.tow129261 :=
  (w365053 P w016837 w664806 j₁ S q s s' D hft w254445 hspec hV hm hO hP hVc hj w986228
    hinv T hdim).some

end w530533

end w947660

end
