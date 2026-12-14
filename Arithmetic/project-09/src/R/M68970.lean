import Mathlib
import R.M25534
import R.M73586
import R.M61719
import R.M66304
import R.M97060
import R.M97966
import R.M26590
import R.M29553
import R.M74765
import R.M80962
import R.M91027
import R.M93728
import R.M40691
import R.M10244
import R.M51575
import R.M14553
import R.M95606
import R.M90263
import R.M03029
import R.M96670
import R.M38357
import R.M28606
import R.M88987
import R.M07460
import R.M49967
import R.M47355
import R.M19847
import R.M45126
import R.M99152
import R.M94005
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

def w374531 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (P : Scheme.{u})
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (H : P.IdealSheafData) (N : List P.IdealSheafData),
    w059955 p (H :: N) →
    ∀ Z : H.subscheme.IdealSheafData,
      w537593 (H.subschemeι ≫ p) Z (N.map (fun D => D.comap H.subschemeι)) →
      w537593 p (w896909 H.subschemeι Z) (H :: N)

theorem w955238 {k : Type u} [Field k] {Y : Scheme.{u}}
    (p q : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.LocallyOfFiniteType q]
    (h : p = q) (r : ℕ) (J : Y.IdealSheafData) :
    w636749 k p r J = w636749 k q r J := by
  subst h
  rfl

theorem w439585 {k : Type u} [Field k] {Y : Scheme.{u}}
    (p q : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.LocallyOfFiniteType q]
    (h : p = q) (P : Y.IdealSheafData) (r : ℕ) (J : Y.IdealSheafData) :
    w376506 k p P r J = w376506 k q P r J := by
  subst h
  rfl

theorem w758737 {A B : Scheme.{u}} (e : A ≅ B) (J : A.IdealSheafData) :
    w896909 e.hom J = J.comap e.inv := by
  rw [w947660.w719630 e.hom J,
    CategoryTheory.IsIso.Iso.inv_hom]

namespace w027093

theorem w527824 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (w053637 T j hj I₀ E₀).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916) :
    w186301 hres hno T j hj I₀ E₀ s hpr 0 = T.w011900 := by
  have h0 : (w663906 hres hno T j hj I₀ E₀ s hpr).proj 0 ≫ T.w011900 = T.w011900 := by
    rw [w389887.v161519]
    exact Category.id_comp T.w011900
  exact h0

private theorem w032730 {X : Scheme.{u}} (E : List X.IdealSheafData) :
    List.map (fun D : X.IdealSheafData => D.comap (CategoryTheory.CategoryStruct.id X)) E = E := by
  simp

theorem w857818 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (w053637 T j hj I₀ E₀).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916) :
    (w663906 hres hno T j hj I₀ E₀ s hpr).w512112 E₀ 0 = E₀ := by
  rw [w389887.w388749]
  show List.map (fun D : T.scheme.IdealSheafData =>
      D.comap (CategoryTheory.CategoryStruct.id T.scheme)) E₀ = E₀
  exact w032730 E₀

theorem w398463 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (w053637 T j hj I₀ E₀).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916) :
    Scheme.Hom.ker (w217601 hres hno T j hj I₀ E₀ s hpr 0) = T.boundary.get ⟨j, hj⟩ := by
  rw [w501677 hres hno T j hj I₀ E₀ s hpr]
  exact (Scheme.Hom.ker_comp_of_isIso s.isoZero.hom (T.boundary.get ⟨j, hj⟩).subschemeι).trans
    (Scheme.IdealSheafData.ker_subschemeι _)

private theorem w209079
    (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (w053637 T j hj I₀ E₀).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916) (t : ℕ) :
    t ≤ s.length →
      AlgebraicGeometry.IsNoetherian ((w663906 hres hno T j hj I₀ E₀ s hpr).obj t) := by
  induction t with
  | zero =>
      intro _
      exact w458587 (w663906 hres hno T j hj I₀ E₀ s hpr).isoZero.symm
  | succ n ih =>
      intro ht
      have hn : n < s.length := ht
      have : AlgebraicGeometry.IsNoetherian ((w663906 hres hno T j hj I₀ E₀ s hpr).obj n) :=
        ih (le_of_lt hn)
      have hlen : n < (w663906 hres hno T j hj I₀ E₀ s hpr).length := by
        rw [w380489 hres hno T j hj I₀ E₀ s hpr]
        exact hn
      exact w090975 ((w663906 hres hno T j hj I₀ E₀ s hpr).w422292 n hlen)

theorem w174852 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (w053637 T j hj I₀ E₀).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (t : ℕ) (ht : t ≤ s.length) :
    AlgebraicGeometry.IsNoetherian ((w663906 hres hno T j hj I₀ E₀ s hpr).obj t) :=
  w209079 hres hno T j hj I₀ E₀ s hpr t ht

theorem w147196 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (w053637 T j hj I₀ E₀).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916) (t : ℕ) :
    Scheme.Hom.ker (w217601 hres hno T j hj I₀ E₀ s hpr t) ≤
      (w663906 hres hno T j hj I₀ E₀ s hpr).center t := by
  have key : Scheme.Hom.ker (w217601 hres hno T j hj I₀ E₀ s hpr t) ≤
      Scheme.Hom.ker ((s.center t).subschemeι ≫
        w217601 hres hno T j hj I₀ E₀ s hpr t) := by
    apply Scheme.Hom.le_ker_comp
  have h2 := (w035981
    (w217601 hres hno T j hj I₀ E₀ s hpr t) (s.center t)).symm
  have h3 := (w800443 hres hno T j hj I₀ E₀ s hpr t).symm
  exact le_of_le_of_eq key (h2.trans h3)

theorem w981971 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.w011900]
    [AlgebraicGeometry.LocallyOfFiniteType T.w011900]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (w053637 T j hj I₀ E₀).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916) (l : ℕ) :
    w972738 hres hno T j hj I₀ E₀ s hpr l 0 =
      w636749 T.base T.w011900 l I₀ := by
  unfold w972738
  rw [w389887.w987355]
  show (w636749 T.base T.w011900 l I₀).comap
      (CategoryTheory.CategoryStruct.id T.scheme) =
    w636749 T.base T.w011900 l I₀
  simp

theorem w746179 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.w011900]
    [AlgebraicGeometry.LocallyOfFiniteType T.w011900]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (w053637 T j hj I₀ E₀).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916) (t : ℕ) :
    w972738 hres hno T j hj I₀ E₀ s hpr 0 t =
      (w663906 hres hno T j hj I₀ E₀ s hpr).w152738 I₀ T.mult t := by
  rfl

structure w054639 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.w011900]
    [AlgebraicGeometry.LocallyOfFiniteType T.w011900]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (w053637 T j hj I₀ E₀).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916) (t : ℕ) : Prop where
  w297371 : ∀ l ≤ T.mult, ∀ i < t,
    ∃ B : ((w663906 hres hno T j hj I₀ E₀ s hpr).obj (i + 1)).IdealSheafData,
      w642662 ((w663906 hres hno T j hj I₀ E₀ s hpr).map i)
          ((w663906 hres hno T j hj I₀ E₀ s hpr).center i) ^ (T.mult - l) * B =
        (w972738 hres hno T j hj I₀ E₀ s hpr l i).comap
          ((w663906 hres hno T j hj I₀ E₀ s hpr).map i)
  w385908 : j < ((w663906 hres hno T j hj I₀ E₀ s hpr).w512112 E₀ t).length
  w315986 : ∀ [w184197 : AlgebraicGeometry.Smooth
        (w186301 hres hno T j hj I₀ E₀ s hpr t)]
      [w778092 : AlgebraicGeometry.LocallyOfFiniteType
        (w186301 hres hno T j hj I₀ E₀ s hpr t)], ∀ n < T.mult,
      w636749 T.base (w186301 hres hno T j hj I₀ E₀ s hpr t) n
          ((w663906 hres hno T j hj I₀ E₀ s hpr).w152738 I₀ T.mult t) ≤
        ⨆ l ≤ n, w376506 T.base
          (w186301 hres hno T j hj I₀ E₀ s hpr t)
          (Scheme.Hom.ker (w217601 hres hno T j hj I₀ E₀ s hpr t)) (n - l)
          (w972738 hres hno T j hj I₀ E₀ s hpr l t)
  w468255 :
    List.map (fun D => D.comap (w217601 hres hno T j hj I₀ E₀ s hpr t))
        (((w663906 hres hno T j hj I₀ E₀ s hpr).w512112 E₀ t).eraseIdx j) = s.boundary t
  w414394 : w059955 (w186301 hres hno T j hj I₀ E₀ s hpr t)
      ((w663906 hres hno T j hj I₀ E₀ s hpr).w512112 E₀ t)
  w987021 : ((w663906 hres hno T j hj I₀ E₀ s hpr).w512112 E₀ t)[j]'w385908 =
      Scheme.Hom.ker (w217601 hres hno T j hj I₀ E₀ s hpr t)
  w324902 :
    AlgebraicGeometry.Smooth (w186301 hres hno T j hj I₀ E₀ s hpr t)

namespace w054639

theorem w868302 {hres : w818840.{u}}
    {hno : w662383.{u}} {T : w933046.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.w011900]
    [AlgebraicGeometry.LocallyOfFiniteType T.w011900]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (w053637 T j hj I₀ E₀).v623521}
    {hpr : (w519411.w673309 s).tow389887.w467916} {t : ℕ}
    (w189019 : w054639 hres hno T j hj I₀ E₀ s hpr t) :
    ∀ i < t, ∃ B : ((w663906 hres hno T j hj I₀ E₀ s hpr).obj (i + 1)).IdealSheafData,
      w642662 ((w663906 hres hno T j hj I₀ E₀ s hpr).map i)
          ((w663906 hres hno T j hj I₀ E₀ s hpr).center i) ^ T.mult * B =
        ((w663906 hres hno T j hj I₀ E₀ s hpr).w152738 I₀ T.mult i).comap
          ((w663906 hres hno T j hj I₀ E₀ s hpr).map i) := by
  intro i hi
  obtain ⟨B, hB⟩ := w189019.w297371 0 (Nat.zero_le T.mult) i hi
  refine ⟨B, ?_⟩
  rw [← w746179 hres hno T j hj I₀ E₀ s hpr i, ← hB, Nat.sub_zero]

theorem w120385 {hres : w818840.{u}}
    {hno : w662383.{u}} {T : w933046.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.w011900]
    [AlgebraicGeometry.LocallyOfFiniteType T.w011900]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (w053637 T j hj I₀ E₀).v623521}
    {hpr : (w519411.w673309 s).tow389887.w467916} {t : ℕ}
    (w189019 : w054639 hres hno T j hj I₀ E₀ s hpr t) (ht : t ≤ s.length) :
    ((w663906 hres hno T j hj I₀ E₀ s hpr).w152738 I₀ T.mult t).comap
        (w217601 hres hno T j hj I₀ E₀ s hpr t) = s.ideal t :=
  w947660.w027093.w424231 hres hno T j hj I₀ E₀ s hpr t ht w189019.w868302

private theorem w520594 {A B : Scheme.{u}} {f g : A ⟶ B} (h : f = g)
    (hg : AlgebraicGeometry.Smooth g) : AlgebraicGeometry.Smooth f := by
  rw [h]
  exact hg

theorem w819951 {hres : w818840.{u}}
    {hno : w662383.{u}} {T : w933046.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.w011900]
    [AlgebraicGeometry.LocallyOfFiniteType T.w011900] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (w053637 T j hj I₀ E₀).v623521}
    {hpr : (w519411.w673309 s).tow389887.w467916} {t : ℕ}
    (w189019 : w054639 hres hno T j hj I₀ E₀ s hpr t)
    (w766263 : w308203 T.base T.w011900 I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (w053637 T j hj I₀ E₀).v225906) (ht : t < s.length) :
    (↑((w663906 hres hno T j hj I₀ E₀ s hpr).center t).support :
        Set ↥((w663906 hres hno T j hj I₀ E₀ s hpr).obj t)) ⊆
      w185976 ((w663906 hres hno T j hj I₀ E₀ s hpr).w152738 I₀ T.mult t) T.mult := by
  have w915103 : AlgebraicGeometry.Smooth (w186301 hres hno T j hj I₀ E₀ s hpr t) :=
    w189019.w324902
  have w755840 : AlgebraicGeometry.LocallyOfFiniteType
      (w186301 hres hno T j hj I₀ E₀ s hpr t) := inferInstance
  have w563147 : w217601 hres hno T j hj I₀ E₀ s hpr t ≫
        w186301 hres hno T j hj I₀ E₀ s hpr t
      = (w217601 hres hno T j hj I₀ E₀ s hpr t ≫
          (w663906 hres hno T j hj I₀ E₀ s hpr).proj t) ≫ T.w011900 :=
    (Category.assoc _ _ _).symm
  have w866331 : (w217601 hres hno T j hj I₀ E₀ s hpr t ≫
          (w663906 hres hno T j hj I₀ E₀ s hpr).proj t) ≫ T.w011900
      = (s.w011900 t ≫ w714788 T j hj I₀ E₀) ≫ T.w011900 :=
    congrArg (fun f : (w519411.w673309 s).obj t ⟶ T.scheme => f ≫ T.w011900)
      (w081321 hres hno T j hj I₀ E₀ s hpr t)
  have w723378 : (s.w011900 t ≫ w714788 T j hj I₀ E₀) ≫ T.w011900 = s.w468724 t :=
    (Category.assoc _ _ _).trans (w570236.w636240 s t).symm
  have hcomp := w563147.trans (w866331.trans w723378)
  have w542649 : AlgebraicGeometry.Smooth (w217601 hres hno T j hj I₀ E₀ s hpr t ≫
      w186301 hres hno T j hj I₀ E₀ s hpr t) :=
    w520594 hcomp
      (w570236.w440928 w653086 hV s t (le_of_lt ht))
  have hdom := w189019.w315986 (T.mult - 1) (by omega)
  have w185738 : ∀ l < T.mult,
      w972738 hres hno T j hj I₀ E₀ s hpr l t ^ T.mult ≤
        (w663906 hres hno T j hj I₀ E₀ s hpr).w152738 I₀ T.mult t ^ (T.mult - l) := by
    intro l hl
    exact w332584 hres hno T j hj I₀ E₀ s hpr w766263 l hl t
      (le_of_lt ht) w189019.w868302 (fun i hi => w189019.w297371 l (le_of_lt hl) i hi)
  intro x hx
  rw [w774706 hres hno T j hj I₀ E₀ s hpr t] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have hy1 : y ∈ w185976 (s.ideal t) T.mult := by
    have w734129 := s.w425098 t ht
    exact w734129 hy
  have hy2 : y ∈ w185976
      (((w663906 hres hno T j hj I₀ E₀ s hpr).w152738 I₀ T.mult t).comap
        (w217601 hres hno T j hj I₀ E₀ s hpr t)) T.mult := by
    rw [w189019.w120385 (le_of_lt ht)]
    exact hy1
  exact w546477 T.base
    (w186301 hres hno T j hj I₀ E₀ s hpr t)
    (w217601 hres hno T j hj I₀ E₀ s hpr t) T.mult hm
    ((w663906 hres hno T j hj I₀ E₀ s hpr).w152738 I₀ T.mult t)
    (fun l => w972738 hres hno T j hj I₀ E₀ s hpr l t) hdom w185738 y hy2

private theorem w891632 {S X : Scheme.{u}} (f : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion f] :
    ∃ e : S ≅ (Scheme.Hom.ker f).subscheme,
      e.hom ≫ (Scheme.Hom.ker f).subschemeι = f :=
  ⟨asIso f.toImage, f.toImage_imageι⟩

private theorem w974670 {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (J : A.IdealSheafData) :
    w896909 g (w896909 f J) = w896909 (f ≫ g) J :=
  (Scheme.IdealSheafData.map_comp J f g).symm

private theorem w330025 {k : Type u} [Field k] [CharZero k]
    {P S : Scheme.{u}}
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (ι : S ⟶ P) [AlgebraicGeometry.IsClosedImmersion ι]
    (q : S ⟶ Spec (CommRingCat.of k)) (hq : ι ≫ p = q)
    (w381933 : S.IdealSheafData) (w053045 : List S.IdealSheafData) (N : List P.IdealSheafData)
    (hN : List.map (fun D : P.IdealSheafData => D.comap ι) N = w053045)
    (w937731 : w059955 p (Scheme.Hom.ker ι :: N))
    (w800715 : w537593 q w381933 w053045)
    (hlift : w374531.{u}) :
    w537593 p (w896909 ι w381933) (Scheme.Hom.ker ι :: N) := by
  obtain ⟨e, he⟩ := w891632 ι
  have hinv : e.inv ≫ ι = (Scheme.Hom.ker ι).subschemeι := by
    have h := congrArg (fun m => e.inv ≫ m) he.symm
    simpa using h
  have hq' : e.inv ≫ q = (Scheme.Hom.ker ι).subschemeι ≫ p := by
    rw [← hq, ← Category.assoc, hinv]
  have hlist : List.map (fun D : S.IdealSheafData => D.comap e.inv) w053045
      = List.map (fun D : P.IdealSheafData =>
          D.comap (Scheme.Hom.ker ι).subschemeι) N := by
    rw [← hN, List.map_map]
    refine List.map_congr_left ?_
    intro D _
    show (D.comap ι).comap e.inv = D.comap (Scheme.Hom.ker ι).subschemeι
    rw [← hinv]
    simp
  have w512847 : w537593 ((Scheme.Hom.ker ι).subschemeι ≫ p) (w381933.comap e.inv)
      (List.map (fun D : P.IdealSheafData =>
        D.comap (Scheme.Hom.ker ι).subschemeι) N) := by
    have h := w242422 q e.symm w381933 w053045 w800715
    simp only [Iso.symm_hom] at h
    rw [hq', hlist] at h
    exact h
  have hfin := hlift k P p (Scheme.Hom.ker ι) N w937731 (w381933.comap e.inv) w512847
  have w102701 : w896909 (Scheme.Hom.ker ι).subschemeι (w381933.comap e.inv)
      = w896909 ι w381933 := by
    rw [← w758737 e w381933, w974670 e.hom _ w381933, he]
  rwa [w102701] at hfin

theorem w493754 {hres : w818840.{u}}
    {hno : w662383.{u}} {T : w933046.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.w011900]
    [AlgebraicGeometry.LocallyOfFiniteType T.w011900] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (w053637 T j hj I₀ E₀).v623521}
    {hpr : (w519411.w673309 s).tow389887.w467916} {t : ℕ}
    (w189019 : w054639 hres hno T j hj I₀ E₀ s hpr t)
    (hlift : w374531.{u}) (ht : t < s.length) :
    w537593 (w186301 hres hno T j hj I₀ E₀ s hpr t)
      ((w663906 hres hno T j hj I₀ E₀ s hpr).center t)
      (Scheme.Hom.ker (w217601 hres hno T j hj I₀ E₀ s hpr t) ::
        ((w663906 hres hno T j hj I₀ E₀ s hpr).w512112 E₀ t).eraseIdx j) := by
  have hsmooth : AlgebraicGeometry.Smooth (w186301 hres hno T j hj I₀ E₀ s hpr t) :=
    w189019.w324902
  have w626311 : w059955 (w186301 hres hno T j hj I₀ E₀ s hpr t)
      (Scheme.Hom.ker (w217601 hres hno T j hj I₀ E₀ s hpr t) ::
        ((w663906 hres hno T j hj I₀ E₀ s hpr).w512112 E₀ t).eraseIdx j) := by
    have h1 := w581863 (w186301 hres hno T j hj I₀ E₀ s hpr t)
      ((w663906 hres hno T j hj I₀ E₀ s hpr).w512112 E₀ t) j w189019.w385908 w189019.w414394
    rwa [w553888 _ _ w189019.w385908, w189019.w987021] at h1
  have w563147 : w217601 hres hno T j hj I₀ E₀ s hpr t ≫
        w186301 hres hno T j hj I₀ E₀ s hpr t
      = (w217601 hres hno T j hj I₀ E₀ s hpr t ≫
          (w663906 hres hno T j hj I₀ E₀ s hpr).proj t) ≫ T.w011900 :=
    (Category.assoc _ _ _).symm
  have w866331 : (w217601 hres hno T j hj I₀ E₀ s hpr t ≫
          (w663906 hres hno T j hj I₀ E₀ s hpr).proj t) ≫ T.w011900
      = (s.w011900 t ≫ w714788 T j hj I₀ E₀) ≫ T.w011900 :=
    congrArg (fun f : (w519411.w673309 s).obj t ⟶ T.scheme => f ≫ T.w011900)
      (w081321 hres hno T j hj I₀ E₀ s hpr t)
  have w723378 : (s.w011900 t ≫ w714788 T j hj I₀ E₀) ≫ T.w011900 = s.w468724 t :=
    (Category.assoc _ _ _).trans (w570236.w636240 s t).symm
  have hq : w217601 hres hno T j hj I₀ E₀ s hpr t ≫
      w186301 hres hno T j hj I₀ E₀ s hpr t = s.w468724 t :=
    w563147.trans (w866331.trans w723378)
  have w800715 : w537593 (s.w468724 t) (s.center t) (s.boundary t) := by
    rw [w570236.w636240]
    exact s.w164846 t ht
  rw [w800443 hres hno T j hj I₀ E₀ s hpr t]
  exact w330025 (w186301 hres hno T j hj I₀ E₀ s hpr t)
    (w217601 hres hno T j hj I₀ E₀ s hpr t) (s.w468724 t) hq (s.center t)
    (s.boundary t) (((w663906 hres hno T j hj I₀ E₀ s hpr).w512112 E₀ t).eraseIdx j)
    w189019.w468255 w626311 w800715 hlift

theorem w288112 {hres : w818840.{u}}
    {hno : w662383.{u}} {T : w933046.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.w011900]
    [AlgebraicGeometry.LocallyOfFiniteType T.w011900] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (w053637 T j hj I₀ E₀).v623521}
    {hpr : (w519411.w673309 s).tow389887.w467916} {t : ℕ}
    (w189019 : w054639 hres hno T j hj I₀ E₀ s hpr t)
    (hlift : w374531.{u}) (ht : t < s.length) :
    w537593 (w186301 hres hno T j hj I₀ E₀ s hpr t)
      ((w663906 hres hno T j hj I₀ E₀ s hpr).center t)
      ((w663906 hres hno T j hj I₀ E₀ s hpr).w512112 E₀ t) := by
  have hcons := w493754 w189019 hlift ht
  refine w919721 (w186301 hres hno T j hj I₀ E₀ s hpr t)
      ((w663906 hres hno T j hj I₀ E₀ s hpr).center t)
      ((w663906 hres hno T j hj I₀ E₀ s hpr).w512112 E₀ t) j w189019.w385908 ?_
  rw [w553888 _ j w189019.w385908, w189019.w987021]
  exact hcons

theorem w295958
    {hres : w818840.{u}}
    {hno : w662383.{u}} {T : w933046.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.w011900]
    [AlgebraicGeometry.LocallyOfFiniteType T.w011900] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (w053637 T j hj I₀ E₀).v623521}
    {hpr : (w519411.w673309 s).tow389887.w467916} {t : ℕ}
    (w189019 : w054639 hres hno T j hj I₀ E₀ s hpr t)
    (w766263 : w308203 T.base T.w011900 I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (w053637 T j hj I₀ E₀).v225906) (hlift : w374531.{u})
    (ht : t < s.length) (l : ℕ) (hl : l ≤ T.mult) :
    ∃ B : ((w663906 hres hno T j hj I₀ E₀ s hpr).obj (t + 1)).IdealSheafData,
      w642662 ((w663906 hres hno T j hj I₀ E₀ s hpr).map t)
          ((w663906 hres hno T j hj I₀ E₀ s hpr).center t) ^ (T.mult - l) * B =
        (w972738 hres hno T j hj I₀ E₀ s hpr l t).comap
          ((w663906 hres hno T j hj I₀ E₀ s hpr).map t) := by
  rcases hl.lt_or_eq with hlt | h
  · have w309343 : AlgebraicGeometry.Smooth
        ((w663906 hres hno T j hj I₀ E₀ s hpr).proj t ≫ T.w011900) := w189019.w324902
    have w482465 : AlgebraicGeometry.IsNoetherian
        ((w663906 hres hno T j hj I₀ E₀ s hpr).obj (t + 1)) :=
      w174852 hres hno T j hj I₀ E₀ s hpr (t + 1) ht
    have w462571 := w332584 hres hno T j hj I₀ E₀ s hpr w766263 l hlt t
      (le_of_lt ht) w189019.w868302 (w189019.w297371 l hl)
    have hcos := w237408 T.base
      ((w663906 hres hno T j hj I₀ E₀ s hpr).proj t ≫ T.w011900)
      (w972738 hres hno T j hj I₀ E₀ s hpr l t)
      ((w663906 hres hno T j hj I₀ E₀ s hpr).w152738 I₀ T.mult t) l T.mult hlt w462571
    have w472461 := (w819951 w189019 w766263 hm hV ht).trans hcos
    have hlen : t < (w663906 hres hno T j hj I₀ E₀ s hpr).length := by
      rw [w380489 hres hno T j hj I₀ E₀ s hpr]
      exact ht
    exact w389887.w500180 (w663906 hres hno T j hj I₀ E₀ s hpr)
      T.w011900 (w636749 T.base T.w011900 l I₀) (T.mult - l) t hlen
      ((w663906 hres hno T j hj I₀ E₀ s hpr).w512112 E₀ t) (w288112 w189019 hlift ht) w472461
  · refine ⟨(w972738 hres hno T j hj I₀ E₀ s hpr l t).comap
      ((w663906 hres hno T j hj I₀ E₀ s hpr).map t), ?_⟩
    rw [h, Nat.sub_self, pow_zero, one_mul]

theorem w953689 {hres : w818840.{u}}
    {hno : w662383.{u}} {T : w933046.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.w011900]
    [AlgebraicGeometry.LocallyOfFiniteType T.w011900] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (w053637 T j hj I₀ E₀).v623521}
    {hpr : (w519411.w673309 s).tow389887.w467916} {t : ℕ}
    (w189019 : w054639 hres hno T j hj I₀ E₀ s hpr t)
    (w766263 : w308203 T.base T.w011900 I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (w053637 T j hj I₀ E₀).v225906) (hlift : w374531.{u})
    (ht : t < s.length) (l : ℕ) (hl : l ≤ T.mult) :
    w972738 hres hno T j hj I₀ E₀ s hpr l t ≤
      (w663906 hres hno T j hj I₀ E₀ s hpr).center t ^ (T.mult - l) := by
  rcases hl.lt_or_eq with hlt | h
  · have w309343 : AlgebraicGeometry.Smooth
        (w186301 hres hno T j hj I₀ E₀ s hpr t) := w189019.w324902
    have w462571 := w332584 hres hno T j hj I₀ E₀ s hpr w766263 l hlt t
      (le_of_lt ht) w189019.w868302 (w189019.w297371 l hl)
    have hcos := w237408 T.base
      (w186301 hres hno T j hj I₀ E₀ s hpr t)
      (w972738 hres hno T j hj I₀ E₀ s hpr l t)
      ((w663906 hres hno T j hj I₀ E₀ s hpr).w152738 I₀ T.mult t) l T.mult hlt w462571
    exact w545916 (w186301 hres hno T j hj I₀ E₀ s hpr t)
      ((w663906 hres hno T j hj I₀ E₀ s hpr).center t)
      (w972738 hres hno T j hj I₀ E₀ s hpr l t)
      ((w663906 hres hno T j hj I₀ E₀ s hpr).w512112 E₀ t) (w288112 w189019 hlift ht)
      (T.mult - l) ((w819951 w189019 w766263 hm hV ht).trans hcos)
  · rw [h, Nat.sub_self, pow_zero]
    exact le_top

end w054639

private theorem w488739 {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (L : List C.IdealSheafData) :
    List.map (fun D : B.IdealSheafData => D.comap f)
        (List.map (fun D : C.IdealSheafData => D.comap g) L)
      = List.map (fun D : C.IdealSheafData => D.comap (f ≫ g)) L := by
  rw [List.map_map]
  refine List.map_congr_left ?_
  intro D _
  simp

theorem w174185 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.w011900]
    [AlgebraicGeometry.LocallyOfFiniteType T.w011900] [CharZero T.base]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (w053637 T j hj I₀ E₀).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (w636585 : w059955 T.w011900 E₀) (w618255 : j < E₀.length)
    (w515234 : E₀[j]'w618255 = T.boundary[j]'hj)
    (w886106 : (E₀.eraseIdx j).take (T.boundary.length - 1) = E₀.eraseIdx j) :
    w054639 hres hno T j hj I₀ E₀ s hpr 0 := by
  have w700477 : (w663906 hres hno T j hj I₀ E₀ s hpr).w512112 E₀ 0 = E₀ :=
    w857818 hres hno T j hj I₀ E₀ s hpr
  have w387345 : w186301 hres hno T j hj I₀ E₀ s hpr 0 = T.w011900 :=
    w527824 hres hno T j hj I₀ E₀ s hpr
  have : @AlgebraicGeometry.LocallyOfFiniteType
      ((w663906 hres hno T j hj I₀ E₀ s hpr).obj 0)
      (Spec (CommRingCat.of T.base)) T.w011900 :=
    ‹AlgebraicGeometry.LocallyOfFiniteType T.w011900›
  have w541956 : (w663906 hres hno T j hj I₀ E₀ s hpr).w152738 I₀ T.mult 0 = I₀ := by
    rw [w389887.w987355]
    show I₀.comap (CategoryTheory.CategoryStruct.id T.scheme) = I₀
    simp
  have w970169 : (w053637 T j hj I₀ E₀).boundary
      = List.map (fun D : T.scheme.IdealSheafData =>
          D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
          ((E₀.eraseIdx j).take (T.boundary.length - 1)) := rfl
  have w800715 : (w053637 T j hj I₀ E₀).boundary
      = List.map (fun D : T.scheme.IdealSheafData =>
          D.comap (T.boundary.get ⟨j, hj⟩).subschemeι) (E₀.eraseIdx j) :=
    w970169.trans (congrArg (List.map (fun D : T.scheme.IdealSheafData =>
      D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)) w886106)
  have w596486 : List.map (fun D : (w053637 T j hj I₀ E₀).scheme.IdealSheafData =>
        D.comap s.isoZero.hom) (w053637 T j hj I₀ E₀).boundary
      = List.map (fun D : T.scheme.IdealSheafData =>
        D.comap (s.isoZero.hom ≫ (T.boundary.get ⟨j, hj⟩).subschemeι)) (E₀.eraseIdx j) :=
    (congrArg (List.map (fun D : (w053637 T j hj I₀ E₀).scheme.IdealSheafData =>
        D.comap s.isoZero.hom)) w800715).trans
      (w488739 s.isoZero.hom (T.boundary.get ⟨j, hj⟩).subschemeι (E₀.eraseIdx j))
  refine
    { w297371 := ?_
      w385908 := by rw [w700477]; exact w618255
      w315986 := ?_
      w468255 := ?_
      w414394 := ?_
      w987021 := ?_
      w324902 := ?_ }
  · intro l _ i hi
    exact absurd hi (Nat.not_lt_zero i)
  · intro _ _ n _
    have h1 : w636749 T.base (w186301 hres hno T j hj I₀ E₀ s hpr 0) n
          ((w663906 hres hno T j hj I₀ E₀ s hpr).w152738 I₀ T.mult 0)
        = w636749 T.base T.w011900 n
          ((w663906 hres hno T j hj I₀ E₀ s hpr).w152738 I₀ T.mult 0) :=
      w955238 _ _ w387345 n _
    have h2 : w636749 T.base T.w011900 n
          ((w663906 hres hno T j hj I₀ E₀ s hpr).w152738 I₀ T.mult 0)
        = w636749 T.base T.w011900 n I₀ := by
      rw [w541956]
    have h3 : w636749 T.base T.w011900 n I₀
        = w972738 hres hno T j hj I₀ E₀ s hpr n 0 :=
      (w981971 hres hno T j hj I₀ E₀ s hpr n).symm
    refine le_iSup₂_of_le n le_rfl ?_
    rw [Nat.sub_self, w332671]
    exact le_of_eq (h1.trans (h2.trans h3))
  · rw [w700477, w501677 hres hno T j hj I₀ E₀ s hpr,
      w570236.boundary_zero s]
    exact w596486.symm
  · rw [w700477, w387345]
    exact w636585
  · rw [w398463 hres hno T j hj I₀ E₀ s hpr]
    simp only [w700477]
    exact w515234
  · rw [w387345]
    exact ‹AlgebraicGeometry.Smooth T.w011900›

end w027093

end w947660

end
