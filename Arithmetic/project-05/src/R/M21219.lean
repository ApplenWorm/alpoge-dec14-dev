import Mathlib
import R.M25534
import R.M73586
import R.M98547
import R.M43716
import R.M66304
import R.M17658
import R.M91027
import R.M40691
import R.M48496
import R.M10244
import R.M51575
import R.M76172
import R.M03029
import R.M88980
import R.M20737
import R.M17238
import R.M28606
import R.M88987
import R.M49967
import R.M19847
import R.M99152
import R.M25883
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

namespace w027093

private theorem w208195 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (d : w389887 X) (h : d.w817765 p I m E) (n : ℕ) :
    ((d.w796055 p I m E h).w134221).w011900 n = d.proj n :=
  w389887.w553969 d n

private theorem w237613 {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (d : w389887 S) (hres : w818840.{u})
    (hno : w662383.{u})
    (w362383 : ∀ i < d.length, ∀ W ∈ irreducibleComponents ↥(d.obj i), ¬W ⊆ ↑(d.center i).support)
    (n : ℕ) :
    w376695 ι d hres hno w362383 n ≫ (w146290 ι d hres hno w362383).proj n =
      d.proj n ≫ ι := by
  induction n with
  | zero =>
    have hiso : (w146290 ι d hres hno w362383).isoZero.hom = 𝟙 X :=
      congrArg (fun e => Iso.hom e) (w498602 ι d hres hno w362383)
    rw [w389887.v161519, w389887.v161519, w817233, hiso]
    exact Category.comp_id _
  | succ m ih =>
    rw [w389887.w375097, w389887.w375097, ← Category.assoc,
      w196381 ι d hres hno w362383 m, Category.assoc, ih, ← Category.assoc]

theorem w399672
    (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (w053637 T j hj I₀ E₀).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916) (t : ℕ) :
    w217601 hres hno T j hj I₀ E₀ s hpr t ≫
        (w663906 hres hno T j hj I₀ E₀ s hpr).proj t =
      (w519411.w673309 s).proj t ≫ (T.boundary.get ⟨j, hj⟩).subschemeι := by
  have h := w237613 (T.boundary.get ⟨j, hj⟩).subschemeι
    (w519411.w673309 s).tow389887 hres hno hpr t
  have hconv : (w519411.w673309 s).proj t
      = (w519411.w673309 s).tow389887.proj t :=
    w519411.w046400 (w519411.w673309 s) t
  rw [hconv]
  exact h

theorem w758714 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (w838976 T j hj).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (w062960 : (w663906 hres hno T j hj (w411859 T) (w207566 T) s hpr).w817765
      T.w011900 T.ideal T.mult T.boundary) (t : ℕ) :
    w570236.w468724 s t =
      w217601 hres hno T j hj (w411859 T) (w207566 T) s hpr t ≫
        w570236.w468724 (w448227 hres hno T j hj s hpr w062960) t := by
  have w911673 := w399672 hres hno T j hj
    (w411859 T) (w207566 T) s hpr t
  rw [w519411.w983105] at w911673
  have hB : (w448227 hres hno T j hj s hpr w062960).w011900 t =
      (w663906 hres hno T j hj (w411859 T) (w207566 T) s hpr).proj t :=
    w208195 _ w062960 t
  have w173505 : w570236.w468724 (w448227 hres hno T j hj s hpr w062960) t =
      (w663906 hres hno T j hj (w411859 T) (w207566 T) s hpr).proj t ≫ T.w011900 := by
    rw [w570236.w636240]
    exact congrArg (fun f => f ≫ T.w011900) hB
  have e1 : w217601 hres hno T j hj (w411859 T) (w207566 T) s hpr t ≫
        ((w663906 hres hno T j hj (w411859 T) (w207566 T) s hpr).proj t ≫ T.w011900)
      = (w217601 hres hno T j hj (w411859 T) (w207566 T) s hpr t ≫
          (w663906 hres hno T j hj (w411859 T) (w207566 T) s hpr).proj t) ≫
            T.w011900 := (Category.assoc _ _ _).symm
  have e2 : (w217601 hres hno T j hj (w411859 T) (w207566 T) s hpr t ≫
          (w663906 hres hno T j hj (w411859 T) (w207566 T) s hpr).proj t) ≫ T.w011900
      = (s.w011900 t ≫ (T.boundary.get ⟨j, hj⟩).subschemeι) ≫ T.w011900 :=
    congrArg (fun f => f ≫ T.w011900) w911673
  have w694113 : (s.w011900 t ≫ (T.boundary.get ⟨j, hj⟩).subschemeι) ≫ T.w011900
      = s.w011900 t ≫ ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.w011900) :=
    Category.assoc _ _ _
  rw [w173505, w570236.w636240]
  exact ((e1.trans e2).trans w694113).symm

theorem w148161 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : w718279 (𝟙 T.scheme) (w411115 T j hj))
    (s : (w410139 T j hj).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (w062960 : (w389887.w705578 (w411115 T j hj) hb
        (w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr)).w817765
      T.w011900 T.ideal T.mult T.boundary) (t : ℕ) :
    w570236.w468724 s t =
      w217601 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr t ≫
        w570236.w468724 (w119922 hres hno T j hj hb s hpr w062960) (t + 1) := by
  have w911673 := w399672 hres hno T j hj
    (w006557 T j hj) (w969189 T j hj) s hpr t
  rw [w519411.w983105] at w911673
  have hA : (w119922 hres hno T j hj hb s hpr w062960).w011900 (t + 1) =
      (w389887.w705578 (w411115 T j hj) hb
        (w663906 hres hno T j hj (w006557 T j hj)
          (w969189 T j hj) s hpr)).proj (t + 1) :=
    w208195 _ w062960 (t + 1)
  have hB : (w119922 hres hno T j hj hb s hpr w062960).w011900 (t + 1) =
      (w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr).proj t :=
    hA.trans (w389887.w643841 (w411115 T j hj) hb
      (w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr) t)
  have w173505 : w570236.w468724 (w119922 hres hno T j hj hb s hpr w062960) (t + 1) =
      (w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr).proj t ≫
        T.w011900 := by
    rw [w570236.w636240]
    exact congrArg (fun f => f ≫ T.w011900) hB
  have e1 : w217601 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr t ≫
        ((w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr).proj t ≫
          T.w011900)
      = (w217601 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr t ≫
          (w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr).proj t) ≫
            T.w011900 := (Category.assoc _ _ _).symm
  have e2 : (w217601 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr t ≫
          (w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr).proj t) ≫
            T.w011900
      = (s.w011900 t ≫ (T.boundary.get ⟨j, hj⟩).subschemeι) ≫ T.w011900 :=
    congrArg (fun f => f ≫ T.w011900) w911673
  have w694113 : (s.w011900 t ≫ (T.boundary.get ⟨j, hj⟩).subschemeι) ≫ T.w011900
      = s.w011900 t ≫ ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.w011900) :=
    Category.assoc _ _ _
  rw [w173505, w570236.w636240]
  exact ((e1.trans e2).trans w694113).symm

private def w049427 {Y : Scheme.{u}} (L : List Y.IdealSheafData) (j : ℕ) : Set ↥Y :=
  ⋃ i : Fin L.length, ⋃ (_ : (i : ℕ) ≠ j), ((L.get i).support : Set ↥Y)

private theorem w005005 {Y : Scheme.{u}} (L : List Y.IdealSheafData) (j i : ℕ)
    (hi : i < L.length) (hij : i ≠ j) :
    ((L[i].support : Set ↥Y)) ⊆ w049427 L j := by
  intro x hx
  exact Set.mem_iUnion.2 ⟨⟨i, hi⟩, Set.mem_iUnion.2 ⟨hij, hx⟩⟩

private theorem w235244 {Y : Scheme.{u}} (L : List Y.IdealSheafData) (j : ℕ)
    {x : ↥Y} (hx : x ∈ w049427 L j) :
    ∃ i : ℕ, ∃ h : i < L.length, i ≠ j ∧ x ∈ ((L[i].support : Set ↥Y)) := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
  obtain ⟨h1, h2⟩ := Set.mem_iUnion.1 hi
  exact ⟨i.1, i.2, h1, h2⟩

private theorem w055973 {α : Type u} [TopologicalSpace α] {p : Prop} {A : Set α}
    (h : IsClosed A) : IsClosed (⋃ _ : p, A) :=
  isClosed_iUnion_of_finite fun _ => h

private theorem w063612 {Y : Scheme.{u}} (L : List Y.IdealSheafData) (j : ℕ) :
    IsClosed (w049427 L j) := by
  refine isClosed_iUnion_of_finite ?_
  intro i
  exact w055973 ((L.get i).support).2

private theorem w403763 {A B C D : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (f' : A ⟶ D) (g' : D ⟶ C) (e : f ≫ g = f' ≫ g') (x : ↥A) : ⇑g (⇑f x) = ⇑g' (⇑f' x) :=
  congrArg (fun m : A ⟶ C => ⇑m x) e

private theorem w399183 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : w570236 p I m E) (t : ℕ) (x : ↥(s.v482225 t)) :
    x ∈ w570236.w157866 s t ↔
      ∃ D ∈ s.boundary t, x ∈ ((D.support : Set ↥(s.v482225 t))) := by
  constructor
  · intro hx
    unfold w570236.w157866 at hx
    obtain ⟨D, hD, hxD⟩ := Set.mem_iUnion₂.1 hx
    exact ⟨D, hD, hxD⟩
  · rintro ⟨D, hD, hxD⟩
    unfold w570236.w157866
    exact Set.mem_iUnion₂.2 ⟨D, hD, hxD⟩

private theorem w924902 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (S : w570236 p I m E) (j t : ℕ) :
    w570236.w354560 S j t = w049427 (S.boundary t) j := rfl

private theorem w167438 {Y : Scheme.{u}} (L M : List Y.IdealSheafData)
    (j i : ℕ) (hi : i < L.length) (hij : i ≠ j) :
    ((L[i].support : Set ↥Y)) ⊆ w049427 (L ++ M) j := by
  have h1 : i < (L ++ M).length := by
    rw [List.length_append]
    omega
  have h2 := w005005 (L ++ M) j i h1 hij
  rwa [List.getElem_append_left hi] at h2

private theorem w718923 {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (e : Y.IdealSheafData) (j : ℕ) (hj : j < L.length) :
    ((e.support : Set ↥Y)) ⊆ w049427 (L ++ [e]) j := by
  have h1 : L.length < (L ++ [e]).length := by
    rw [List.length_append]
    simp
  have h2 := w005005 (L ++ [e]) j L.length h1 (by omega)
  have h3 : (L ++ [e])[L.length]'h1 = e := by simp
  rwa [h3] at h2

private theorem w383859 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (w053637 T j hj I₀ E₀).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916) :
    (w663906 hres hno T j hj I₀ E₀ s hpr).isoZero = Iso.refl T.scheme :=
  w498602 (T.boundary.get ⟨j, hj⟩).subschemeι
    (w519411.w673309 s).tow389887 hres hno hpr

private theorem w303170 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (w053637 T j hj I₀ E₀).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916) :
    w217601 hres hno T j hj I₀ E₀ s hpr 0 ≫
        (w663906 hres hno T j hj I₀ E₀ s hpr).isoZero.hom =
      s.isoZero.hom ≫ (T.boundary.get ⟨j, hj⟩).subschemeι := by
  have h := w399672 hres hno T j hj I₀ E₀ s hpr 0
  rw [w519411.w983105, w570236.w019596,
    w389887.v161519] at h
  exact h

private theorem w941606 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (w053637 T j hj I₀ E₀).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916) (t : ℕ) :
    ((w663906 hres hno T j hj I₀ E₀ s hpr).center t).comap
        (w217601 hres hno T j hj I₀ E₀ s hpr t) = s.center t := by
  have := w803419 hres hno T j hj I₀ E₀ s hpr t
  rw [w800443]
  exact w300307 (w217601 hres hno T j hj I₀ E₀ s hpr t) (s.center t)

private theorem w016561 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (w053637 T j hj I₀ E₀).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916) (t : ℕ) :
    ⇑(w217601 hres hno T j hj I₀ E₀ s hpr t) ⁻¹'
        ((((w663906 hres hno T j hj I₀ E₀ s hpr).center t).support : Set _)) =
      (((s.center t).support : Set ↥(s.v482225 t))) := by
  ext x
  have h : x ∈ (((w663906 hres hno T j hj I₀ E₀ s hpr).center t).comap
        (w217601 hres hno T j hj I₀ E₀ s hpr t)).support ↔
      ⇑(w217601 hres hno T j hj I₀ E₀ s hpr t) x ∈
        ((((w663906 hres hno T j hj I₀ E₀ s hpr).center t).support) : Set _) :=
    Scheme.IdealSheafData.w987728 ..
  rw [w941606] at h
  exact h.symm

private theorem w283120 (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length) :
    AlgebraicGeometry.IsNoetherian (T.boundary.get ⟨j, hj⟩).subscheme := by
  have : AlgebraicGeometry.LocallyOfFiniteType (T.boundary.get ⟨j, hj⟩).subschemeι :=
    inferInstance
  have : AlgebraicGeometry.QuasiCompact (T.boundary.get ⟨j, hj⟩).subschemeι := inferInstance
  exact w811734 (T.boundary.get ⟨j, hj⟩).subschemeι

private theorem w468784 (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (w053637 T j hj I₀ E₀).v623521) (i : ℕ) (hi : i ≤ s.length) :
    AlgebraicGeometry.IsNoetherian (s.v482225 i) :=
  @w972076 _ s.tow129261 (w283120 T j hj) i hi

private theorem w346763 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (w053637 T j hj I₀ E₀).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (w618255 : j < E₀.length) :
    ∀ t, t ≤ s.length →
      w570236.w157866 s t ⊆
        ⇑(w217601 hres hno T j hj I₀ E₀ s hpr t) ⁻¹'
          w049427 ((w663906 hres hno T j hj I₀ E₀ s hpr).w512112 E₀ t) j := by
  intro t
  induction t with
  | zero =>
      intro _ x hx
      obtain ⟨D, hD, hxD⟩ := (w399183 s 0 x).1 hx
      rw [w570236.boundary_zero] at hD
      obtain ⟨D₀, w341762, rfl⟩ := List.mem_map.1 hD
      have w162527 : D₀ ∈ List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
          (List.take (T.boundary.length - 1) (E₀.eraseIdx j)) := w341762
      obtain ⟨D₁, w731726, rfl⟩ := List.mem_map.1 w162527
      have w167770 : D₁ ∈ E₀.eraseIdx j := List.mem_of_mem_take w731726
      obtain ⟨i, hi, hij, w515234⟩ := List.mem_eraseIdx_iff_getElem.1 w167770
      subst w515234
      have hlen0 : i < ((w663906 hres hno T j hj I₀ E₀ s hpr).w512112 E₀ 0).length := by
        rw [w389887.w190400]
        omega
      have w446296 : ((w663906 hres hno T j hj I₀ E₀ s hpr).w512112 E₀ 0)[i]'hlen0
          = (E₀[i]'hi).comap (w663906 hres hno T j hj I₀ E₀ s hpr).isoZero.hom := by
        simp [w389887.w388749]
      have w992234 : x ∈ ((((E₀[i]'hi).comap (T.boundary.get ⟨j, hj⟩).subschemeι).comap
          s.isoZero.hom).support : Set _) := hxD
      have w632446 := Scheme.IdealSheafData.w987728.mp w992234
      have w145499 := Scheme.IdealSheafData.w987728.mp w632446
      have w036682 := w403763 (w217601 hres hno T j hj I₀ E₀ s hpr 0)
        (w663906 hres hno T j hj I₀ E₀ s hpr).isoZero.hom s.isoZero.hom
        (T.boundary.get ⟨j, hj⟩).subschemeι
        (w303170 hres hno T j hj I₀ E₀ s hpr) x
      have w852977 : ⇑(w663906 hres hno T j hj I₀ E₀ s hpr).isoZero.hom
          (⇑(w217601 hres hno T j hj I₀ E₀ s hpr 0) x) ∈ (E₀[i]'hi).support := by
        rw [w036682]
        exact w145499
      show ⇑(w217601 hres hno T j hj I₀ E₀ s hpr 0) x ∈
        w049427 ((w663906 hres hno T j hj I₀ E₀ s hpr).w512112 E₀ 0) j
      refine w005005 _ j i hlen0 hij ?_
      rw [w446296]
      exact Scheme.IdealSheafData.w987728.mpr w852977
  | succ n ih =>
      intro ht x hx
      have hn : n < s.length := ht
      have ihn := ih (Nat.le_of_lt hn)
      have : AlgebraicGeometry.IsNoetherian (s.v482225 (n + 1)) :=
        w468784 T j hj I₀ E₀ s (n + 1) hn
      have : AlgebraicGeometry.IsNoetherian
          ((w663906 hres hno T j hj I₀ E₀ s hpr).obj (n + 1)) :=
        w174852 hres hno T j hj I₀ E₀ s hpr (n + 1) hn
      have w909957 : ∀ y : ↥(s.v482225 (n + 1)),
          ⇑((w663906 hres hno T j hj I₀ E₀ s hpr).map n)
              (⇑(w217601 hres hno T j hj I₀ E₀ s hpr (n + 1)) y)
            = ⇑(w217601 hres hno T j hj I₀ E₀ s hpr n) (⇑(s.w058096 n) y) := by
        intro y
        exact w403763 _ _ _ _
          (w169098 hres hno T j hj I₀ E₀ s hpr n) y
      have w221870 := w016561 hres hno T j hj I₀ E₀ s hpr n
      obtain ⟨D, hD, hxD⟩ := (w399183 s (n + 1) x).1 hx
      rw [w570236.w014886 s n hn] at hD
      rcases List.mem_append.1 hD with hD' | hD'
      · obtain ⟨D₀, w341762, rfl⟩ := List.mem_map.1 hD'
        have w646953 : IsClosed (⇑(w217601 hres hno T j hj I₀ E₀ s hpr (n + 1)) ⁻¹'
            w049427 ((w663906 hres hno T j hj I₀ E₀ s hpr).w512112 E₀ (n + 1)) j) :=
          (w063612 _ _).preimage
            (w217601 hres hno T j hj I₀ E₀ s hpr (n + 1)).continuous
        rw [w108255 (s.w058096 n) (s.center n) D₀] at hxD
        refine w646953.closure_subset_iff.2 ?_ hxD
        intro y hy
        have hy1 : ⇑(s.w058096 n) y ∈ (D₀.support : Set _) :=
          (Scheme.IdealSheafData.w987728 ..).1 hy.1
        have hy2 : ⇑(s.w058096 n) y ∉ (((s.center n).support) : Set _) := fun hcon =>
          hy.2 ((Scheme.IdealSheafData.w987728 ..).2 hcon)
        have w563464 := ihn ((w399183 s n _).2 ⟨D₀, w341762, hy1⟩)
        have w213212 : ⇑(w217601 hres hno T j hj I₀ E₀ s hpr n) (⇑(s.w058096 n) y)
            ∈ w049427 ((w663906 hres hno T j hj I₀ E₀ s hpr).w512112 E₀ n) j := w563464
        obtain ⟨i, hi, hij, hmem⟩ :=
          w235244 ((w663906 hres hno T j hj I₀ E₀ s hpr).w512112 E₀ n) j w213212
        have w091212 : ⇑(w217601 hres hno T j hj I₀ E₀ s hpr n) (⇑(s.w058096 n) y)
            ∉ ((((w663906 hres hno T j hj I₀ E₀ s hpr).center n).support : Set _)) := by
          intro hcon
          exact hy2 ((Set.ext_iff.1 w221870 (⇑(s.w058096 n) y)).1 hcon)
        have w424931 : ⇑(w217601 hres hno T j hj I₀ E₀ s hpr (n + 1)) y ∈
            ((w138317 ((w663906 hres hno T j hj I₀ E₀ s hpr).map n)
                ((w663906 hres hno T j hj I₀ E₀ s hpr).center n)
                (((w663906 hres hno T j hj I₀ E₀ s hpr).w512112 E₀ n)[i]'hi)).support : Set _) := by
          rw [w108255]
          refine subset_closure ?_
          refine ⟨?_, ?_⟩
          · refine (Scheme.IdealSheafData.w987728 ..).2 ?_
            rw [w909957 y]
            exact hmem
          · intro hcon
            have w533221 := (Scheme.IdealSheafData.w987728 ..).1 hcon
            rw [w909957 y] at w533221
            exact w091212 w533221
        have hlen : i < (List.map
            (w138317 ((w663906 hres hno T j hj I₀ E₀ s hpr).map n)
              ((w663906 hres hno T j hj I₀ E₀ s hpr).center n))
            ((w663906 hres hno T j hj I₀ E₀ s hpr).w512112 E₀ n)).length := by
          rw [List.length_map]
          exact hi
        have hentry : (List.map
              (w138317 ((w663906 hres hno T j hj I₀ E₀ s hpr).map n)
                ((w663906 hres hno T j hj I₀ E₀ s hpr).center n))
              ((w663906 hres hno T j hj I₀ E₀ s hpr).w512112 E₀ n))[i]'hlen
            = w138317 ((w663906 hres hno T j hj I₀ E₀ s hpr).map n)
                ((w663906 hres hno T j hj I₀ E₀ s hpr).center n)
                (((w663906 hres hno T j hj I₀ E₀ s hpr).w512112 E₀ n)[i]'hi) := by
          simp
        have hfin := w167438
          (List.map (w138317 ((w663906 hres hno T j hj I₀ E₀ s hpr).map n)
            ((w663906 hres hno T j hj I₀ E₀ s hpr).center n))
            ((w663906 hres hno T j hj I₀ E₀ s hpr).w512112 E₀ n))
          [w642662 ((w663906 hres hno T j hj I₀ E₀ s hpr).map n)
            ((w663906 hres hno T j hj I₀ E₀ s hpr).center n)] j i hlen hij
        rw [hentry] at hfin
        show ⇑(w217601 hres hno T j hj I₀ E₀ s hpr (n + 1)) y ∈
          w049427 ((w663906 hres hno T j hj I₀ E₀ s hpr).w512112 E₀ (n + 1)) j
        rw [w389887.w107889]
        exact hfin w424931
      · have w739702 : D = w642662 (s.w058096 n) (s.center n) := by
          simpa using hD'
        subst w739702
        rw [w319826] at hxD
        have w648890 : ⇑(s.w058096 n) x ∈ (((s.center n).support) : Set _) :=
          (Scheme.IdealSheafData.w987728 ..).1 hxD
        have w992553 : j < (List.map
            (w138317 ((w663906 hres hno T j hj I₀ E₀ s hpr).map n)
              ((w663906 hres hno T j hj I₀ E₀ s hpr).center n))
            ((w663906 hres hno T j hj I₀ E₀ s hpr).w512112 E₀ n)).length := by
          rw [List.length_map, w389887.w190400]
          omega
        have hmem : ⇑(w217601 hres hno T j hj I₀ E₀ s hpr (n + 1)) x ∈
            ((w642662 ((w663906 hres hno T j hj I₀ E₀ s hpr).map n)
              ((w663906 hres hno T j hj I₀ E₀ s hpr).center n)).support : Set _) := by
          rw [w319826]
          refine (Scheme.IdealSheafData.w987728 ..).2 ?_
          rw [w909957 x]
          exact (Set.ext_iff.1 w221870 (⇑(s.w058096 n) x)).2 w648890
        show ⇑(w217601 hres hno T j hj I₀ E₀ s hpr (n + 1)) x ∈
          w049427 ((w663906 hres hno T j hj I₀ E₀ s hpr).w512112 E₀ (n + 1)) j
        rw [w389887.w107889]
        exact w718923 _ _ j w992553 hmem

private theorem w432876 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (w838976 T j hj).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (w062960 : (w663906 hres hno T j hj (w411859 T) (w207566 T) s hpr).w817765
      T.w011900 T.ideal T.mult T.boundary) (t : ℕ) :
    (w448227 hres hno T j hj s hpr w062960).boundary t =
      (w663906 hres hno T j hj (w411859 T) (w207566 T) s hpr).w512112 T.boundary t :=
  w389887.w660008 _ _ _ _ _ w062960 t

private theorem w934541 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : w718279 (𝟙 T.scheme) (w411115 T j hj))
    (s : (w410139 T j hj).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (w062960 : (w389887.w705578 (w411115 T j hj) hb
        (w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr)).w817765
      T.w011900 T.ideal T.mult T.boundary) (t : ℕ) :
    (w119922 hres hno T j hj hb s hpr w062960).boundary t =
      (w389887.w705578 (w411115 T j hj) hb
        (w663906 hres hno T j hj (w006557 T j hj)
          (w969189 T j hj) s hpr)).w512112 T.boundary t :=
  w389887.w660008 _ _ _ _ _ w062960 t

private theorem w290017 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : w718279 (𝟙 T.scheme) (w411115 T j hj))
    (s : (w410139 T j hj).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916) (t : ℕ) :
    (w389887.w705578 (w411115 T j hj) hb
        (w663906 hres hno T j hj (w006557 T j hj)
          (w969189 T j hj) s hpr)).w512112 T.boundary (t + 1) =
      (w663906 hres hno T j hj (w006557 T j hj)
        (w969189 T j hj) s hpr).w512112 (w969189 T j hj) t := by
  induction t with
  | zero =>
      rw [w822531, w389887.w388749]
  | succ m ih =>
      rw [w389887.w107889, ih, w389887.w107889, w389887.w492542,
        w389887.w004547]
      rfl

theorem w528682 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (w838976 T j hj).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (w062960 : (w663906 hres hno T j hj (w411859 T) (w207566 T) s hpr).w817765
      T.w011900 T.ideal T.mult T.boundary) (t : ℕ) (ht : t < s.length) :
    w570236.w157866 s t ⊆
      ⇑(w217601 hres hno T j hj (w411859 T) (w207566 T) s hpr t) ⁻¹'
        w570236.w354560 (w448227 hres hno T j hj s hpr w062960) j t := by
  have w493937 : w207566 T = T.boundary := by simp [w367353]
  have w618255 : j < (w207566 T).length := by
    rw [w493937]
    exact hj
  have w137697 := w346763 hres hno T j hj (w411859 T) (w207566 T)
    s hpr w618255 t (le_of_lt ht)
  have h1 : (w448227 hres hno T j hj s hpr w062960).boundary t =
      (w663906 hres hno T j hj (w411859 T) (w207566 T) s hpr).w512112
        (w207566 T) t := by
    rw [w432876]
    exact congrArg
      (fun E => (w663906 hres hno T j hj (w411859 T) (w207566 T) s hpr).w512112 E t)
      w493937.symm
  have w181343 : w570236.w354560 (w448227 hres hno T j hj s hpr w062960) j t
      = w049427 ((w663906 hres hno T j hj (w411859 T) (w207566 T) s hpr).w512112
          (w207566 T) t) j :=
    (w924902 _ j t).trans (congrArg (fun L => w049427 L j) h1)
  rw [w181343]
  exact w137697

theorem w555562 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : w718279 (𝟙 T.scheme) (w411115 T j hj))
    (s : (w410139 T j hj).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (w062960 : (w389887.w705578 (w411115 T j hj) hb
        (w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr)).w817765
      T.w011900 T.ideal T.mult T.boundary) (t : ℕ) (ht : t < s.length) :
    w570236.w157866 s t ⊆
      ⇑(w217601 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr t) ⁻¹'
        w570236.w354560 (w119922 hres hno T j hj hb s hpr w062960) j (t + 1) := by
  have w618255 : j < (w969189 T j hj).length := by
    show j < (List.map (w138317 (𝟙 T.scheme) (w411115 T j hj))
      (List.map (fun D => D.comap (𝟙 T.scheme)) T.boundary) ++
      [w642662 (𝟙 T.scheme) (w411115 T j hj)]).length
    simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
    omega
  have w137697 := w346763 hres hno T j hj (w006557 T j hj)
    (w969189 T j hj) s hpr w618255 t (le_of_lt ht)
  have h1 : (w119922 hres hno T j hj hb s hpr w062960).boundary (t + 1) =
      (w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr).w512112
        (w969189 T j hj) t := by
    rw [w934541, w290017]
  have w181343 : w570236.w354560 (w119922 hres hno T j hj hb s hpr w062960) j (t + 1)
      = w049427 ((w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj)
          s hpr).w512112 (w969189 T j hj) t) j :=
    (w924902 _ j (t + 1)).trans (congrArg (fun L => w049427 L j) h1)
  rw [w181343]
  exact w137697

end w027093

end w947660

end
