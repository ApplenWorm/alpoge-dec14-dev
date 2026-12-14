import Mathlib
import R.M25534
import R.M66304
import R.M82921
import R.M97060
import R.M72361
import R.M29553
import R.M80962
import R.M91027
import R.M20857
import R.M40691
import R.M10244
import R.M51575
import R.M76172
import R.M65616
import R.M14553
import R.M67829
import R.M19742
import R.M71623
import R.M68970
import R.M53264
import R.M03029
import R.M28606
import R.M88987
import R.M49967
import R.M19847
import R.M99152
import R.M95436
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

namespace w027093

private theorem w818346 {X : Scheme.{u}} (L : List X.IdealSheafData)
    (D : X.IdealSheafData) (hD : D = ⊤) : w265407 (L ++ [D]) = w265407 L := by
  subst hD
  unfold w265407
  simp [List.filter_append]

private theorem w484425 {X : Scheme.{u}} (I : X.IdealSheafData) (g : X ⟶ X)
    (hg : g = CategoryTheory.CategoryStruct.id X) : I.comap g = I := by
  subst hg
  exact Scheme.IdealSheafData.comap_id I

private theorem w732713 {X : Scheme.{u}} (L : List X.IdealSheafData) :
    List.map (fun D => D.comap (CategoryTheory.CategoryStruct.id X)) L = L := by
  induction L with
  | nil => rfl
  | cons a l ih =>
      rw [List.map_cons, ih]
      exact congrArg (fun D => D :: l) (Scheme.IdealSheafData.comap_id a)

private theorem w805782 {A B C E : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ E)
    (D : E.IdealSheafData) :
    D.comap (CategoryTheory.CategoryStruct.comp f (CategoryTheory.CategoryStruct.comp g h))
      = ((D.comap h).comap g).comap f := by
  rw [Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp]

private theorem w313636 {A B C E : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ E)
    (L : List E.IdealSheafData) :
    List.map (fun D => D.comap f)
        (List.map (fun D => D.comap g) (List.map (fun D => D.comap h) L))
      = List.map (fun D => ((D.comap h).comap g).comap f) L := by
  induction L with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, ih]

private theorem w896226 {A B C : Scheme.{u}} (e : A ≅ B) (V : B.Opens)
    (g : B ⟶ C) :
    Scheme.Hom.ker (CategoryTheory.CategoryStruct.comp (Scheme.Opens.ι (e.hom ⁻¹ᵁ V))
        (CategoryTheory.CategoryStruct.comp e.hom g))
      = Scheme.Hom.ker (CategoryTheory.CategoryStruct.comp (Scheme.Opens.ι V) g) := by
  have : IsIso (e.hom ∣_ V) := inferInstance
  have h1 : CategoryTheory.CategoryStruct.comp (Scheme.Opens.ι (e.hom ⁻¹ᵁ V))
      (CategoryTheory.CategoryStruct.comp e.hom g)
      = CategoryTheory.CategoryStruct.comp (e.hom ∣_ V)
        (CategoryTheory.CategoryStruct.comp (Scheme.Opens.ι V) g) := by
    rw [← CategoryTheory.Category.assoc (e.hom ∣_ V) (Scheme.Opens.ι V) g, morphismRestrict_ι,
      CategoryTheory.Category.assoc]
  rw [h1]
  exact Scheme.Hom.ker_comp_of_isIso ..

private theorem w577955 {X : Scheme.{u}} (Z J Z' J' : X.IdealSheafData)
    (w512847 : Z' = Z) (w513829 : J' = J) :
    Scheme.Hom.ker (CategoryTheory.CategoryStruct.comp
        (Scheme.Opens.ι ((TopologicalSpace.Opens.map J'.subschemeι.base).obj Z'.support.compl))
        J'.subschemeι)
      = Scheme.Hom.ker (CategoryTheory.CategoryStruct.comp
        (Scheme.Opens.ι ((TopologicalSpace.Opens.map J.subschemeι.base).obj Z.support.compl))
        J.subschemeι) := by
  subst w512847
  subst w513829
  rfl

private def w485251 (T : w933046.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    (w410139 T j hj).scheme ⟶ T.scheme :=
  (T.boundary.get ⟨j, hj⟩).subschemeι

private theorem w171010 (T : w933046.{u}) (j : ℕ)
    (hj : j < T.boundary.length) :
    w006557 T j hj =
      v224228 ((T.ideal.comap (CategoryTheory.CategoryStruct.id T.scheme)).comap
          (CategoryTheory.CategoryStruct.id T.scheme))
        (w642662 (CategoryTheory.CategoryStruct.id T.scheme) (w411115 T j hj)) T.mult :=
  rfl

private theorem w290588 (T : w933046.{u}) (j : ℕ)
    (hj : j < T.boundary.length) :
    w969189 T j hj =
      List.map (w138317 (CategoryTheory.CategoryStruct.id T.scheme) (w411115 T j hj))
          (List.map (fun D => D.comap (CategoryTheory.CategoryStruct.id T.scheme)) T.boundary) ++
        [w642662 (CategoryTheory.CategoryStruct.id T.scheme) (w411115 T j hj)] :=
  rfl

private theorem w588354 (T : w933046.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    (w410139 T j hj).boundary =
      List.map (fun D => D.comap (w485251 T j hj))
        (List.take (T.boundary.length - 1) ((w969189 T j hj).eraseIdx j)) :=
  rfl

private theorem w404005 {X : Scheme.{u}} (I Z J : X.IdealSheafData)
    (m : ℕ) (w513829 : Z ^ m * J = I) (f g : X ⟶ X)
    (hf : f = CategoryTheory.CategoryStruct.id X)
    (hg : g = CategoryTheory.CategoryStruct.id X) :
    w642662 f Z ^ m * J = (I.comap g).comap f := by
  have h1 : w642662 f Z = Z := by
    rw [w319826]
    exact w484425 Z f hf
  have h2 : (I.comap g).comap f = I := by
    rw [w484425 I g hg]
    exact w484425 I f hf
  rw [h1, h2]
  exact w513829

private theorem w899218 {X : Scheme.{u}} (I Z : X.IdealSheafData)
    (m : ℕ) (h : ((Z.support : Set ↥X)) ⊆ w185976 I m) (g : X ⟶ X)
    (hg : g = CategoryTheory.CategoryStruct.id X) :
    ((Z.support : Set ↥X)) ⊆ w185976 (I.comap g) m := by
  rw [w484425 I g hg]
  exact h

private theorem w464702 (T : w933046.{u}) (j : ℕ)
    (hj : j < T.boundary.length) :
    w006557 T j hj = v224228 T.ideal (w411115 T j hj) T.mult := by
  have h1 : (T.ideal.comap (CategoryTheory.CategoryStruct.id T.scheme)).comap
      (CategoryTheory.CategoryStruct.id T.scheme) = T.ideal := by
    rw [w484425 T.ideal (CategoryTheory.CategoryStruct.id T.scheme) rfl]
    exact w484425 T.ideal (CategoryTheory.CategoryStruct.id T.scheme) rfl
  have h2 : w642662 (CategoryTheory.CategoryStruct.id T.scheme) (w411115 T j hj)
      = w411115 T j hj := by
    rw [w319826]
    exact w484425 (w411115 T j hj) (CategoryTheory.CategoryStruct.id T.scheme) rfl
  rw [w171010, h1, h2]

private theorem w190146 (T : w933046.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (hfac : ∃ J, w411115 T j hj ^ T.mult * J = T.ideal) :
    w411115 T j hj ^ T.mult * w006557 T j hj = T.ideal := by
  rw [w464702]
  exact w925659 T.ideal (w411115 T j hj) T.mult hfac

private theorem w638818 (T : w933046.{u})
    [AlgebraicGeometry.Smooth T.w011900] [AlgebraicGeometry.LocallyOfFiniteType T.w011900]
    (w472461 : ∀ x : ↥T.scheme, w900427 T.ideal x ≤ (T.mult : ℕ∞))
    (w766263 : w308203 T.base T.w011900 T.ideal T.mult)
    (j : ℕ) (hj : j < T.boundary.length)
    (hfac : ∃ J, w411115 T j hj ^ T.mult * J = T.ideal) :
    w308203 T.base T.w011900 (w006557 T j hj) T.mult :=
  w842809 T.base T.w011900 (w411115 T j hj) T.ideal (w006557 T j hj) T.mult
    (w190146 T j hj hfac).symm w472461 w766263

private theorem w518092 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (w053637 T j hj I₀ E₀).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916) (t : ℕ) :
    w186301 hres hno T j hj I₀ E₀ s hpr t =
      CategoryTheory.CategoryStruct.comp ((w663906 hres hno T j hj I₀ E₀ s hpr).proj t)
        T.w011900 :=
  rfl

private def w192508 (T : w933046.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    ((w410139 T j hj).scheme).Opens :=
  (TopologicalSpace.Opens.map (w485251 T j hj).base).obj (w411115 T j hj).support.compl

private def w991313 (T : w933046.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (s : (w410139 T j hj).v623521) : (s.tow129261.v482225 0).Opens :=
  s.isoZero.hom ⁻¹ᵁ w192508 T j hj

private theorem w188348 (T : w933046.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (s : (w410139 T j hj).v623521) (x : ↥(s.tow129261.v482225 0)) :
    x ∈ (w991313 T j hj s : Set ↥(s.tow129261.v482225 0)) ↔
      (w485251 T j hj (s.isoZero.hom x)) ∉ ((w411115 T j hj).support : Set ↥T.scheme) :=
  Iff.rfl

private theorem w200367 (T : w933046.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (s : (w410139 T j hj).v623521)
    (hopen : IsOpen (⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹'
      ((w411115 T j hj).support : Set ↥T.scheme))) :
    IsClosed ((w991313 T j hj s : Set ↥(s.tow129261.v482225 0))) := by
  have h1 : ((w991313 T j hj s : Set ↥(s.tow129261.v482225 0)))
      = (⇑s.isoZero.hom ⁻¹' (⇑(w485251 T j hj) ⁻¹'
          ((w411115 T j hj).support : Set ↥T.scheme)))ᶜ := rfl
  rw [h1]
  exact (hopen.preimage (Scheme.Hom.continuous s.isoZero.hom)).isClosed_compl

private theorem w553965 (T : w933046.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (s : (w410139 T j hj).v623521)
    (w472461 : ∀ x : ↥T.scheme, w900427 T.ideal x ≤ (T.mult : ℕ∞))
    (hfac : ∃ J, w411115 T j hj ^ T.mult * J = T.ideal) :
    (((s.ideal 0).support : Set ↥(s.tow129261.v482225 0))) ⊆
      ((w991313 T j hj s : Set ↥(s.tow129261.v482225 0))) := by
  intro x hx
  have w625320 : T.ideal = w411115 T j hj ^ T.mult * w006557 T j hj :=
    (w190146 T j hj hfac).symm
  have h1 : s.ideal 0 = ((w410139 T j hj).ideal).comap s.isoZero.hom := s.w263128
  rw [h1] at hx
  have h2 : s.isoZero.hom x ∈ (((w410139 T j hj).ideal).support : Set _) :=
    (Scheme.IdealSheafData.w987728 ..).1 hx
  have h3 : w485251 T j hj (s.isoZero.hom x) ∈ ((w006557 T j hj).support : Set _) :=
    (Scheme.IdealSheafData.w987728 ..).1 h2
  have hfin : (w485251 T j hj (s.isoZero.hom x))
      ∉ ((w411115 T j hj).support : Set ↥T.scheme) := by
    intro hmem
    exact w487060 (w411115 T j hj) T.ideal
      (w006557 T j hj) T.mult w625320 w472461 hmem h3
  exact (w188348 T j hj s x).mpr hfin

private theorem w370878 (T : w933046.{u}) [AlgebraicGeometry.IsNoetherian T.scheme]
    (j : ℕ) (hj : j < T.boundary.length)
    (hb : w718279 (CategoryTheory.CategoryStruct.id T.scheme) (w411115 T j hj))
    (w554389 : w059955 T.w011900 T.boundary)
    (w937731 : w537593 T.w011900 (w411115 T j hj) T.boundary) :
    w059955 T.w011900 (w969189 T j hj) := by
  have hE : w059955 T.w011900
      (List.map (fun D => D.comap (CategoryTheory.CategoryStruct.id T.scheme)) T.boundary) := by
    rw [w732713]
    exact w554389
  have w459613 : w537593 T.w011900 (w411115 T j hj)
      (List.map (fun D => D.comap (CategoryTheory.CategoryStruct.id T.scheme)) T.boundary) := by
    rw [w732713]
    exact w937731
  have h := w183168 T.w011900
    (CategoryTheory.CategoryStruct.id T.scheme) (w411115 T j hj)
    (List.map (fun D => D.comap (CategoryTheory.CategoryStruct.id T.scheme)) T.boundary) hb hE w459613
  rw [CategoryTheory.Category.id_comp] at h
  rw [w290588]
  exact h

private theorem w135098 (T : w933046.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    j < (w969189 T j hj).length := by
  rw [w290588, List.length_append, List.length_map, List.length_map,
    List.length_singleton]
  omega

private theorem w895736 (T : w933046.{u}) (j : ℕ)
    (hj : j < T.boundary.length) :
    w969189 T j hj =
      List.map (w138317 (CategoryTheory.CategoryStruct.id T.scheme) (w411115 T j hj))
          T.boundary ++
        [w642662 (CategoryTheory.CategoryStruct.id T.scheme) (w411115 T j hj)] := by
  rw [w290588, w732713]

private theorem w331065 (T : w933046.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    j < (List.map (w138317 (CategoryTheory.CategoryStruct.id T.scheme)
      (w411115 T j hj)) T.boundary).length := by
  rw [List.length_map]
  exact hj

private theorem w834134 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (w410139 T j hj).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916) :
    w478324 T j hj (w006557 T j hj) (w969189 T j hj) s hres hno hpr
        (w991313 T j hj s) 0 =
      CategoryTheory.CategoryStruct.comp (Scheme.Opens.ι (w991313 T j hj s))
        (CategoryTheory.CategoryStruct.comp s.isoZero.hom (w485251 T j hj)) := by
  have e0 := w501677 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr
  rw [w474858]
  exact congrArg (fun g => CategoryTheory.CategoryStruct.comp
    (Scheme.Opens.ι (w991313 T j hj s)) g) e0

private theorem w517578 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (w410139 T j hj).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (D : T.scheme.IdealSheafData) :
    D.comap (w478324 T j hj (w006557 T j hj) (w969189 T j hj) s hres hno hpr
        (w991313 T j hj s) 0) =
      ((D.comap (w485251 T j hj)).comap s.isoZero.hom).comap
        (Scheme.Opens.ι (w991313 T j hj s)) := by
  refine Eq.trans (congrArg (fun f => D.comap f)
    (w834134 hres hno T j hj s hpr)) ?_
  exact w805782 (Scheme.Opens.ι (w991313 T j hj s)) s.isoZero.hom (w485251 T j hj) D

private theorem w187676 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (w410139 T j hj).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916) :
    (w969189 T j hj)[j]'(w135098 T j hj) =
      Scheme.Hom.ker (w478324 T j hj (w006557 T j hj) (w969189 T j hj) s hres hno
        hpr (w991313 T j hj s) 0) := by
  have hL : (w969189 T j hj)[j]'(w135098 T j hj)
      = w138317 (CategoryTheory.CategoryStruct.id T.scheme) (w411115 T j hj)
          (T.boundary.get ⟨j, hj⟩) := by
    simp only [w895736 T j hj, List.get_eq_getElem]
    rw [List.getElem_append_left (w331065 T j hj), List.getElem_map]
  have hA : w138317 (CategoryTheory.CategoryStruct.id T.scheme) (w411115 T j hj)
        (T.boundary.get ⟨j, hj⟩)
      = Scheme.Hom.ker (CategoryTheory.CategoryStruct.comp
          (Scheme.Opens.ι (w192508 T j hj)) (w485251 T j hj)) := by
    rw [w213005, w946048, w195687]
    exact w577955 (w411115 T j hj) (T.boundary.get ⟨j, hj⟩)
      ((w411115 T j hj).comap (CategoryTheory.CategoryStruct.id T.scheme))
      ((T.boundary.get ⟨j, hj⟩).comap (CategoryTheory.CategoryStruct.id T.scheme))
      (Scheme.IdealSheafData.comap_id _) (Scheme.IdealSheafData.comap_id _)
  have w441061 : Scheme.Hom.ker (w478324 T j hj (w006557 T j hj) (w969189 T j hj) s
        hres hno hpr (w991313 T j hj s) 0)
      = Scheme.Hom.ker (CategoryTheory.CategoryStruct.comp
          (Scheme.Opens.ι (w192508 T j hj)) (w485251 T j hj)) := by
    refine Eq.trans (congrArg (fun f => Scheme.Hom.ker f)
      (w834134 hres hno T j hj s hpr)) ?_
    exact w896226 s.isoZero (w192508 T j hj) (w485251 T j hj)
  rw [hL, hA]
  exact w441061.symm

private theorem w359556 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (w410139 T j hj).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916) :
    w265407 (List.map (fun D => D.comap (w478324 T j hj (w006557 T j hj)
          (w969189 T j hj) s hres hno hpr (w991313 T j hj s) 0))
        ((w969189 T j hj).eraseIdx j)) =
      w265407 (List.map (fun D => D.comap (Scheme.Opens.ι (w991313 T j hj s)))
        (s.boundary 0)) := by
  have hsplit : (w969189 T j hj).eraseIdx j
      = (List.map (w138317 (CategoryTheory.CategoryStruct.id T.scheme)
            (w411115 T j hj)) T.boundary).eraseIdx j ++
        [w642662 (CategoryTheory.CategoryStruct.id T.scheme) (w411115 T j hj)] := by
    rw [w895736 T j hj,
      List.eraseIdx_append_of_lt_length (w331065 T j hj)]
  have hlen : ((List.map (w138317 (CategoryTheory.CategoryStruct.id T.scheme)
      (w411115 T j hj)) T.boundary).eraseIdx j).length = T.boundary.length - 1 := by
    rw [List.length_eraseIdx_of_lt (w331065 T j hj), List.length_map]
  have w967991 : List.take (T.boundary.length - 1) ((w969189 T j hj).eraseIdx j)
      = (List.map (w138317 (CategoryTheory.CategoryStruct.id T.scheme)
          (w411115 T j hj)) T.boundary).eraseIdx j := by
    rw [hsplit]
    exact List.take_left' hlen
  have hb : (w410139 T j hj).boundary =
      List.map (fun D => D.comap (w485251 T j hj))
        ((List.map (w138317 (CategoryTheory.CategoryStruct.id T.scheme)
          (w411115 T j hj)) T.boundary).eraseIdx j) := by
    rw [w588354, w967991]
  have hB0 : s.boundary 0 = List.map (fun D => D.comap s.isoZero.hom)
      (List.map (fun D => D.comap (w485251 T j hj))
        ((List.map (w138317 (CategoryTheory.CategoryStruct.id T.scheme)
          (w411115 T j hj)) T.boundary).eraseIdx j)) := by
    have h0 : s.boundary 0
        = List.map (fun D => D.comap s.isoZero.hom) (w410139 T j hj).boundary := s.boundary_zero
    rw [h0]
    exact congrArg (fun L => List.map (fun D => D.comap s.isoZero.hom) L) hb
  have w632791 : List.map (fun D => D.comap (Scheme.Opens.ι (w991313 T j hj s)))
        (s.boundary 0)
      = List.map (fun D : T.scheme.IdealSheafData =>
          ((D.comap (w485251 T j hj)).comap s.isoZero.hom).comap
            (Scheme.Opens.ι (w991313 T j hj s)))
          ((List.map (w138317 (CategoryTheory.CategoryStruct.id T.scheme)
            (w411115 T j hj)) T.boundary).eraseIdx j) := by
    rw [hB0]
    exact w313636 (Scheme.Opens.ι (w991313 T j hj s)) s.isoZero.hom
      (w485251 T j hj) _
  have w578022 : (((w642662 (CategoryTheory.CategoryStruct.id T.scheme)
        (w411115 T j hj)).comap (w485251 T j hj)).comap s.isoZero.hom).comap
        (Scheme.Opens.ι (w991313 T j hj s)) = ⊤ := by
    rw [w319826, Scheme.IdealSheafData.comap_id]
    exact (w947660.w914894
      (((w411115 T j hj).comap (w485251 T j hj)).comap s.isoZero.hom)
      (w991313 T j hj s)).mpr
      (fun x hx hmem => ((w188348 T j hj s x).mp hx)
        ((Scheme.IdealSheafData.w987728 ..).1
          ((Scheme.IdealSheafData.w987728 ..).1 hmem)))
  have w990265 : (fun D : T.scheme.IdealSheafData =>
        D.comap (w478324 T j hj (w006557 T j hj) (w969189 T j hj) s hres hno hpr
          (w991313 T j hj s) 0))
      = (fun D : T.scheme.IdealSheafData =>
        ((D.comap (w485251 T j hj)).comap s.isoZero.hom).comap
          (Scheme.Opens.ι (w991313 T j hj s))) :=
    funext (fun D => w517578 hres hno T j hj s hpr D)
  have key : w265407 (List.map (fun D : T.scheme.IdealSheafData =>
        ((D.comap (w485251 T j hj)).comap s.isoZero.hom).comap
          (Scheme.Opens.ι (w991313 T j hj s)))
        ((w969189 T j hj).eraseIdx j))
      = w265407 (List.map (fun D => D.comap (Scheme.Opens.ι (w991313 T j hj s)))
          (s.boundary 0)) := by
    have h1 : List.map (fun D : T.scheme.IdealSheafData =>
          ((D.comap (w485251 T j hj)).comap s.isoZero.hom).comap
            (Scheme.Opens.ι (w991313 T j hj s)))
          ((w969189 T j hj).eraseIdx j)
        = List.map (fun D : T.scheme.IdealSheafData =>
            ((D.comap (w485251 T j hj)).comap s.isoZero.hom).comap
              (Scheme.Opens.ι (w991313 T j hj s)))
            ((List.map (w138317 (CategoryTheory.CategoryStruct.id T.scheme)
              (w411115 T j hj)) T.boundary).eraseIdx j)
          ++ [(((w642662 (CategoryTheory.CategoryStruct.id T.scheme)
              (w411115 T j hj)).comap (w485251 T j hj)).comap s.isoZero.hom).comap
              (Scheme.Opens.ι (w991313 T j hj s))] := by
      simp only [hsplit, List.map_append, List.map_cons, List.map_nil]
    rw [h1, w818346 _ _ w578022]
    exact congrArg w265407 w632791.symm
  refine Eq.trans (congrArg (fun f => w265407
    (List.map f ((w969189 T j hj).eraseIdx j))) w990265) ?_
  exact key

theorem w379123 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.w011900]
    [AlgebraicGeometry.LocallyOfFiniteType T.w011900] [CharZero T.base]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (w053637 T j hj I₀ E₀).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (U₀ : (s.tow129261.v482225 0).Opens)
    (w766263 : w308203 T.base T.w011900 I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (w053637 T j hj I₀ E₀).v225906) (hlift : w374531.{u})
    (hU : IsClosed ((U₀ : Set ↥(s.tow129261.v482225 0))))
    (hsupp : (((s.ideal 0).support : Set ↥(s.tow129261.v482225 0))) ⊆
      (U₀ : Set ↥(s.tow129261.v482225 0)))
    (w636585 : w059955 T.w011900 E₀) (w618255 : j < E₀.length)
    (w515234 : E₀[j] = Scheme.Hom.ker (w478324 T j hj I₀ E₀ s hres hno hpr U₀ 0))
    (hcmp : w265407
        (List.map (fun D => D.comap (w478324 T j hj I₀ E₀ s hres hno hpr U₀ 0))
          (E₀.eraseIdx j)) =
      w265407 (List.map (fun D => D.comap U₀.ι) (s.boundary 0)))
    (t : ℕ) (ht : t ≤ s.length) :
    w745360 hres hno T j hj I₀ E₀ s hpr U₀ t := by
  induction t with
  | zero => exact w046672 hres hno T j hj I₀ E₀ s hpr U₀ w636585 w618255 w515234 hcmp
  | succ n ih =>
      exact w745360.v639272 (ih (Nat.le_of_succ_le ht)) w766263 hm hV hlift hU hsupp
        (Nat.lt_of_succ_le ht)

theorem w797117 (hres : w818840.{u})
    (hno : w662383.{u}) (hlift : w374531.{u})
    (T : w933046.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.v225906)
    (w472461 : ∀ x : ↥T.scheme, w900427 T.ideal x ≤ (T.mult : ℕ∞))
    (w766263 : ∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType T.w011900],
      w308203 T.base T.w011900 T.ideal T.mult)
    (j : ℕ) (hj : j < T.boundary.length)
    (w880133 : w411115 T j hj ≠ ⊤)
    (hb : w718279 (CategoryTheory.CategoryStruct.id T.scheme) (w411115 T j hj))
    (w338228 : (w410139 T j hj).v225906)
    (s : (w410139 T j hj).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (w216696 : AlgebraicGeometry.Smooth
      (CategoryTheory.CategoryStruct.comp (w411115 T j hj).subschemeι T.w011900))
    (w937731 : w537593 T.w011900 (w411115 T j hj) T.boundary)
    (w186209 : ((w411115 T j hj).support : Set ↥T.scheme) ⊆ w185976 T.ideal T.mult)
    (hfac : ∃ J, w411115 T j hj ^ T.mult * J = T.ideal)
    (hopen : IsOpen (⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹'
      ((w411115 T j hj).support : Set ↥T.scheme))) :
    ∃ U₀ : (s.tow129261.v482225 0).Opens,
      IsClosed ((U₀ : Set ↥(s.tow129261.v482225 0))) ∧
      (((s.ideal 0).support : Set ↥(s.tow129261.v482225 0)) ⊆
        (U₀ : Set ↥(s.tow129261.v482225 0))) ∧
      (∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType T.w011900],
        w308203 T.base T.w011900 (w006557 T j hj) T.mult) ∧
      (∀ [w184197 : AlgebraicGeometry.Smooth T.w011900]
         [w778092 : AlgebraicGeometry.LocallyOfFiniteType T.w011900]
         [w850754 : CharZero T.base],
        ∀ t ≤ s.length,
          w745360 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr U₀ t) := by
  obtain ⟨_, _, _, hm, _, w805141, w554389⟩ := id hV
  refine ⟨w991313 T j hj s, w200367 T j hj s hopen,
    w553965 T j hj s w472461 hfac, ?_, ?_⟩
  · intro w520583
    have : AlgebraicGeometry.Smooth T.w011900 := w805141
    exact w638818 T w472461 w766263 j hj hfac
  · intro w378534 w520583 w252774 t ht
    have : AlgebraicGeometry.Smooth T.w011900 := w378534
    have : AlgebraicGeometry.LocallyOfFiniteType T.w011900 := w520583
    have : CharZero T.base := w252774
    exact w379123 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr
      (w991313 T j hj s) (w638818 T w472461 w766263 j hj hfac) hm w338228 hlift
      (w200367 T j hj s hopen) (w553965 T j hj s w472461 hfac)
      (w370878 T j hj hb w554389 w937731) (w135098 T j hj)
      (w187676 hres hno T j hj s hpr)
      (w359556 hres hno T j hj s hpr) t ht

theorem w835107 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : w718279 (CategoryTheory.CategoryStruct.id T.scheme) (w411115 T j hj))
    (s : (w410139 T j hj).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916) :
    (w389887.w705578 (w411115 T j hj) hb
          (w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr)).w152738
        T.ideal T.mult 1 =
      (w006557 T j hj).comap
        (w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj)
          s hpr).isoZero.hom := by
  rw [w389887.w865336, w389887.w987355, w389887.w879913,
    w389887.w991095, w389887.w017171]
  exact (Scheme.IdealSheafData.comap_id (w006557 T j hj)).symm

theorem w822531 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : w718279 (CategoryTheory.CategoryStruct.id T.scheme) (w411115 T j hj))
    (s : (w410139 T j hj).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916) :
    (w389887.w705578 (w411115 T j hj) hb
          (w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr)).w512112
        T.boundary 1 =
      List.map
        (fun D => D.comap
          (w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr).isoZero.hom)
        (w969189 T j hj) := by
  rw [w389887.w107889, w389887.w388749, w389887.w879913,
    w389887.w991095, w389887.w017171]
  exact (w732713 (w969189 T j hj)).symm

theorem w647986 (hres : w818840.{u})
    (hno : w662383.{u}) (hlift : w374531.{u})
    (T : w933046.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.v225906)
    (w472461 : ∀ x : ↥T.scheme, w900427 T.ideal x ≤ (T.mult : ℕ∞))
    (w766263 : ∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType T.w011900],
      w308203 T.base T.w011900 T.ideal T.mult)
    (j : ℕ) (hj : j < T.boundary.length)
    (w512847 : w411115 T j hj ≠ ⊤)
    (hb : w718279 (CategoryTheory.CategoryStruct.id T.scheme) (w411115 T j hj))
    (w338228 : (w410139 T j hj).v225906)
    (s : (w410139 T j hj).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (w387345 : AlgebraicGeometry.Smooth
      (CategoryTheory.CategoryStruct.comp (w411115 T j hj).subschemeι T.w011900))
    (w937731 : w537593 T.w011900 (w411115 T j hj) T.boundary)
    (hsup : ((w411115 T j hj).support : Set ↥T.scheme) ⊆ w185976 T.ideal T.mult)
    (hfac : ∃ J, w411115 T j hj ^ T.mult * J = T.ideal)
    (hopen : IsOpen (⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹'
      ((w411115 T j hj).support : Set ↥T.scheme))) :
    (w389887.w705578 (w411115 T j hj) hb
        (w663906 hres hno T j hj (w006557 T j hj)
          (w969189 T j hj) s hpr)).w817765 T.w011900 T.ideal T.mult T.boundary := by
  obtain ⟨U₀, w260919, w837293, w464004, hinv⟩ :=
    w797117 hres hno hlift T hV w472461 w766263 j hj w512847 hb w338228 s hpr w387345 w937731
      hsup hfac hopen
  obtain ⟨hch, hft, _, hm, _, w805141, _⟩ := id hV
  have : CharZero T.base := hch
  have : AlgebraicGeometry.LocallyOfFiniteType T.w011900 := hft
  have : AlgebraicGeometry.Smooth T.w011900 := w805141
  obtain ⟨w362008, w856554⟩ := hfac
  have w051208 := w835107 hres hno T j hj hb s hpr
  have w677251 := w822531 hres hno T j hj hb s hpr
  have h0 : CategoryTheory.CategoryStruct.comp
      ((w389887.w705578 (w411115 T j hj) hb
        (w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr)).proj 0)
      T.w011900 = T.w011900 := by
    rw [w389887.w535508]
    exact CategoryTheory.Category.id_comp T.w011900
  have hlen : (w389887.w705578 (w411115 T j hj) hb
      (w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr)).length
      = s.length + 1 := by
    rw [w389887.w357920, w380489]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [hlen] at hi
    cases i with
    | zero =>
        refine ⟨w362008, ?_⟩
        rw [w389887.w991095, w389887.w017171,
          w389887.w987355, w389887.w879913]
        exact w404005 T.ideal (w411115 T j hj) w362008 T.mult w856554 _ _
          rfl rfl
    | succ n =>
        have hn : n < s.length := Nat.lt_of_succ_lt_succ hi
        rw [w389887.w492542, w389887.w004547,
          w389887.w754226 (w411115 T j hj) hb
            (w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr)
            T.ideal (w006557 T j hj) T.mult w051208 n]
        exact (hinv (n + 1) hn).w868302 n (Nat.lt_succ_self n)
  · intro i hi
    rw [hlen] at hi
    cases i with
    | zero =>
        rw [w389887.w017171, w389887.w987355,
          w389887.w879913]
        exact w899218 T.ideal (w411115 T j hj) T.mult hsup _ rfl
    | succ n =>
        have hn : n < s.length := Nat.lt_of_succ_lt_succ hi
        rw [w389887.w004547,
          w389887.w754226 (w411115 T j hj) hb
            (w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr)
            T.ideal (w006557 T j hj) T.mult w051208 n]
        exact (hinv n (Nat.le_of_lt hn)).w819951 w464004 hm w338228 w260919
          w837293 hn
  · intro i hi
    rw [hlen] at hi
    cases i with
    | zero =>
        rw [h0]
        exact w387345
    | succ n =>
        have hn : n < s.length := Nat.lt_of_succ_lt_succ hi
        rw [w389887.w004547, w389887.w643841]
        exact w865422 hres hno T j hj (w006557 T j hj)
          (w969189 T j hj) s hpr n hn
  · intro i hi
    rw [hlen] at hi
    cases i with
    | zero =>
        have w055743 : (w389887.w705578 (w411115 T j hj) hb
            (w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr)).w512112
            T.boundary 0 = T.boundary := by
          rw [w389887.w388749, w389887.w879913]
          exact w732713 T.boundary
        rw [h0, w055743]
        exact w937731
    | succ n =>
        have hn : n < s.length := Nat.lt_of_succ_lt_succ hi
        have h4 := (hinv n (Nat.le_of_lt hn)).w288112 hlift hm w338228 w260919 w837293 hn
        rw [w518092] at h4
        rw [w389887.w004547, w389887.w643841,
          w389887.w280985 (w411115 T j hj) hb
            (w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr)
            T.boundary (w969189 T j hj) w677251 n]
        exact h4

theorem w692504 (hres : w818840.{u})
    (hno : w662383.{u}) (hlift : w374531.{u})
    (T : w933046.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.v225906)
    (w472461 : ∀ x : ↥T.scheme, w900427 T.ideal x ≤ (T.mult : ℕ∞))
    (w766263 : ∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType T.w011900],
      w308203 T.base T.w011900 T.ideal T.mult)
    (j : ℕ) (hj : j < T.boundary.length)
    (w512847 : w411115 T j hj ≠ ⊤)
    (hb : w718279 (CategoryTheory.CategoryStruct.id T.scheme) (w411115 T j hj))
    (w338228 : (w410139 T j hj).v225906)
    (s : (w410139 T j hj).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (w387345 : AlgebraicGeometry.Smooth
      (CategoryTheory.CategoryStruct.comp (w411115 T j hj).subschemeι T.w011900))
    (w937731 : w537593 T.w011900 (w411115 T j hj) T.boundary)
    (hsup : ((w411115 T j hj).support : Set ↥T.scheme) ⊆ w185976 T.ideal T.mult)
    (hfac : ∃ J, w411115 T j hj ^ T.mult * J = T.ideal)
    (hopen : IsOpen (⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹'
      ((w411115 T j hj).support : Set ↥T.scheme)))
    (t : ℕ) (ht : t ≤ s.length) :
    ((w389887.w705578 (w411115 T j hj) hb
            (w663906 hres hno T j hj (w006557 T j hj)
              (w969189 T j hj) s hpr)).w152738 T.ideal T.mult (t + 1)).comap
        (w217601 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr t) =
      s.ideal t := by
  obtain ⟨_, _, _, _, hinv⟩ :=
    w797117 hres hno hlift T hV w472461 w766263 j hj w512847 hb w338228 s hpr w387345 w937731
      hsup hfac hopen
  obtain ⟨hch, hft, _, _, _, w805141, _⟩ := id hV
  have : CharZero T.base := hch
  have : AlgebraicGeometry.LocallyOfFiniteType T.w011900 := hft
  have : AlgebraicGeometry.Smooth T.w011900 := w805141
  rw [w389887.w754226 (w411115 T j hj) hb
      (w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr)
      T.ideal (w006557 T j hj) T.mult
      (w835107 hres hno T j hj hb s hpr) t]
  exact (hinv t ht).w120385 ht

end w027093

end w947660

end
