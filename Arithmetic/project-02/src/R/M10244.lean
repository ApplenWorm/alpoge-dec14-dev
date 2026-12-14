import Mathlib
import R.M92452
import R.M25534
import R.M66304
import R.M29553
import R.M91027
import R.M49707
import R.M28606
import R.M88987
import R.M49967
import R.M19847
import R.M99152
import R.M95436
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

open scoped Classical

noncomputable section

namespace w947660

namespace w389887

def w490637 {X : Scheme.{u}} (d : w389887 X) : ℕ → Scheme.{u}
  | 0 => X
  | (n + 1) => d.obj n

def v182147 {X : Scheme.{u}} (d : w389887 X) :
    (i : ℕ) → d.w490637 (i + 1) ⟶ d.w490637 i
  | 0 => d.isoZero.hom
  | (n + 1) => d.map n

def w727891 {X : Scheme.{u}} (d : w389887 X) (Z : X.IdealSheafData) :
    (i : ℕ) → (d.w490637 i).IdealSheafData
  | 0 => Z
  | (n + 1) => d.center n

theorem w633415 {X : Scheme.{u}} (Z : X.IdealSheafData)
    (w512847 : w718279 (𝟙 X) Z) (d : w389887 X) (i : ℕ) (hi : i < d.length + 1) :
    w718279 (d.v182147 i) (d.w727891 Z i) := by
  cases i with
  | zero =>
      have h := w512847.w361433 d.isoZero
      rw [Category.comp_id] at h
      exact h
  | succ n =>
      exact d.w422292 n (by omega)

def w705578 {X : Scheme.{u}} (Z : X.IdealSheafData) (w512847 : w718279 (𝟙 X) Z)
    (d : w389887 X) : w389887 X where
  length := d.length + 1
  obj := d.w490637
  map := d.v182147
  isoZero := Iso.refl X
  center := d.w727891 Z
  w422292 := fun i hi => w633415 Z w512847 d i hi

section w890463

variable {X : Scheme.{u}} (Z : X.IdealSheafData) (w512847 : w718279 (𝟙 X) Z) (d : w389887 X)

@[simp] theorem w357920 : (w705578 Z w512847 d).length = d.length + 1 := rfl

@[simp] theorem w406811 : (w705578 Z w512847 d).obj 0 = X := rfl

@[simp] theorem w107255 (n : ℕ) : (w705578 Z w512847 d).obj (n + 1) = d.obj n := rfl

@[simp] theorem w991095 : (w705578 Z w512847 d).map 0 = d.isoZero.hom := rfl

@[simp] theorem w492542 (n : ℕ) : (w705578 Z w512847 d).map (n + 1) = d.map n := rfl

@[simp] theorem w879913 : (w705578 Z w512847 d).isoZero = Iso.refl X := rfl

@[simp] theorem w017171 : (w705578 Z w512847 d).center 0 = Z := rfl

@[simp] theorem w004547 (n : ℕ) : (w705578 Z w512847 d).center (n + 1) = d.center n := rfl

end w890463

def w467916 {S : Scheme.{u}} (d : w389887 S) : Prop :=
  ∀ i, i < d.length → ∀ W ∈ irreducibleComponents ↥(d.obj i),
    ¬ W ⊆ ((d.center i).support : Set ↥(d.obj i))

end w389887

namespace w027093

def w662096 (T : w933046.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    Set ↥(T.boundary.get ⟨j, hj⟩).subscheme :=
  {x | connectedComponent x ⊆
    ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' w185976 T.ideal T.mult}

noncomputable def w411115 (T : w933046.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    T.scheme.IdealSheafData :=
  if h : IsOpen {x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
      connectedComponent x ⊆
        ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' w185976 T.ideal T.mult} then
    Scheme.Hom.ker
      (@AlgebraicGeometry.Scheme.Opens.ι (T.boundary.get ⟨j, hj⟩).subscheme
          ⟨{x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
              connectedComponent x ⊆
                ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' w185976 T.ideal T.mult}, h⟩ ≫
        (T.boundary.get ⟨j, hj⟩).subschemeι)
  else ⊤

theorem w670516 (T : w933046.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (h : IsOpen {x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
      connectedComponent x ⊆
        ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' w185976 T.ideal T.mult}) :
    w411115 T j hj =
      Scheme.Hom.ker
        (@AlgebraicGeometry.Scheme.Opens.ι (T.boundary.get ⟨j, hj⟩).subscheme
            ⟨{x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
                connectedComponent x ⊆
                  ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' w185976 T.ideal T.mult}, h⟩ ≫
          (T.boundary.get ⟨j, hj⟩).subschemeι) := dif_pos h

theorem w173681 (T : w933046.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (h : ¬ IsOpen {x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
      connectedComponent x ⊆
        ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' w185976 T.ideal T.mult}) :
    w411115 T j hj = ⊤ := by
  exact dif_neg h

noncomputable def w053637 (T : w933046.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData) : w933046.{u} :=
  T.subst (T.boundary.get ⟨j, hj⟩).subscheme
    ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.w011900)
    (I₀.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
    (((E₀.eraseIdx j).take (T.boundary.length - 1)).map
      (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι))

noncomputable def v478784 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    (alg : ∀ S : w933046.{u}, S.dim < T.dim → S.v623521) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (pre : w389887 T.scheme → w389887 T.scheme) : T.v623521 :=
  if hdn : (w053637 T j hj I₀ E₀).dim < T.dim ∧
      AlgebraicGeometry.IsNoetherian T.scheme then
    letI := hdn.2
    if hpr : (w519411.w673309
        (alg (w053637 T j hj I₀ E₀) hdn.1)).tow389887.w467916 then
      if w062960 : (pre (w146290 (T.boundary.get ⟨j, hj⟩).subschemeι
          (w519411.w673309 (alg (w053637 T j hj I₀ E₀) hdn.1)).tow389887
          hres hno hpr)).w817765 T.w011900 T.ideal T.mult T.boundary then
        ((pre (w146290 (T.boundary.get ⟨j, hj⟩).subschemeι
            (w519411.w673309 (alg (w053637 T j hj I₀ E₀) hdn.1)).tow389887
            hres hno hpr)).w796055 T.w011900 T.ideal T.mult T.boundary w062960).w134221
      else w035775 T.w011900 T.ideal T.mult T.boundary
    else w035775 T.w011900 T.ideal T.mult T.boundary
  else w035775 T.w011900 T.ideal T.mult T.boundary

theorem w517707 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    (alg : ∀ S : w933046.{u}, S.dim < T.dim → S.v623521) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (pre : w389887 T.scheme → w389887 T.scheme)
    [AlgebraicGeometry.IsNoetherian T.scheme]
    (hdim : (w053637 T j hj I₀ E₀).dim < T.dim)
    (hpr : (w519411.w673309
      (alg (w053637 T j hj I₀ E₀) hdim)).tow389887.w467916)
    (w062960 : (pre (w146290 (T.boundary.get ⟨j, hj⟩).subschemeι
        (w519411.w673309 (alg (w053637 T j hj I₀ E₀) hdim)).tow389887
        hres hno hpr)).w817765 T.w011900 T.ideal T.mult T.boundary) :
    v478784 hres hno T alg j hj I₀ E₀ pre =
      ((pre (w146290 (T.boundary.get ⟨j, hj⟩).subschemeι
          (w519411.w673309 (alg (w053637 T j hj I₀ E₀) hdim)).tow389887
          hres hno hpr)).w796055 T.w011900 T.ideal T.mult T.boundary w062960).w134221 := by
  have h1 : (w053637 T j hj I₀ E₀).dim < T.dim ∧
      AlgebraicGeometry.IsNoetherian T.scheme := ⟨hdim, inferInstance⟩
  exact (dif_pos h1).trans ((dif_pos hpr).trans (dif_pos w062960))

theorem w105523 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    (alg : ∀ S : w933046.{u}, S.dim < T.dim → S.v623521) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (pre : w389887 T.scheme → w389887 T.scheme)
    (h : ¬ ((w053637 T j hj I₀ E₀).dim < T.dim ∧
      AlgebraicGeometry.IsNoetherian T.scheme)) :
    v478784 hres hno T alg j hj I₀ E₀ pre =
      w035775 T.w011900 T.ideal T.mult T.boundary := by
  unfold v478784
  exact dif_neg h

theorem w737776 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    (alg : ∀ S : w933046.{u}, S.dim < T.dim → S.v623521) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (pre : w389887 T.scheme → w389887 T.scheme)
    [AlgebraicGeometry.IsNoetherian T.scheme]
    (hdim : (w053637 T j hj I₀ E₀).dim < T.dim)
    (hpr : ¬ (w519411.w673309
      (alg (w053637 T j hj I₀ E₀) hdim)).tow389887.w467916) :
    v478784 hres hno T alg j hj I₀ E₀ pre =
      w035775 T.w011900 T.ideal T.mult T.boundary := by
  have hdn : (w053637 T j hj I₀ E₀).dim < T.dim ∧
      AlgebraicGeometry.IsNoetherian T.scheme := ⟨hdim, inferInstance⟩
  have w713911 : ¬ (w519411.w673309
      (alg (w053637 T j hj I₀ E₀) hdn.1)).tow389887.w467916 := hpr
  unfold v478784
  rw [dif_pos hdn, dif_neg w713911]

theorem w817896 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    (alg : ∀ S : w933046.{u}, S.dim < T.dim → S.v623521) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (pre : w389887 T.scheme → w389887 T.scheme)
    [AlgebraicGeometry.IsNoetherian T.scheme]
    (hdim : (w053637 T j hj I₀ E₀).dim < T.dim)
    (hpr : (w519411.w673309
      (alg (w053637 T j hj I₀ E₀) hdim)).tow389887.w467916)
    (w062960 : ¬ (pre (w146290 (T.boundary.get ⟨j, hj⟩).subschemeι
        (w519411.w673309 (alg (w053637 T j hj I₀ E₀) hdim)).tow389887
        hres hno hpr)).w817765 T.w011900 T.ideal T.mult T.boundary) :
    v478784 hres hno T alg j hj I₀ E₀ pre =
      w035775 T.w011900 T.ideal T.mult T.boundary := by
  have h1 : (w053637 T j hj I₀ E₀).dim < T.dim ∧
      AlgebraicGeometry.IsNoetherian T.scheme := ⟨hdim, inferInstance⟩
  exact (dif_pos h1).trans ((dif_pos hpr).trans (dif_neg w062960))

noncomputable def v791119 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    (alg : ∀ S : w933046.{u}, S.dim < T.dim → S.v623521) (j : ℕ) : T.v623521 :=
  if hj : j < T.boundary.length then
    if w185976 T.ideal T.mult = (∅ : Set ↥T.scheme) then
      w035775 T.w011900 T.ideal T.mult T.boundary
    else
      if w411115 T j hj = ⊤ then
        v478784 hres hno T alg j hj (T.ideal.comap (𝟙 T.scheme))
          (T.boundary.map (fun D => D.comap (𝟙 T.scheme))) id
      else
        if hb : w718279 (𝟙 T.scheme) (w411115 T j hj) then
          v478784 hres hno T alg j hj
            (v224228 ((T.ideal.comap (𝟙 T.scheme)).comap (𝟙 T.scheme))
              (w642662 (𝟙 T.scheme) (w411115 T j hj)) T.mult)
            ((T.boundary.map (fun D => D.comap (𝟙 T.scheme))).map
                (w138317 (𝟙 T.scheme) (w411115 T j hj)) ++
              [w642662 (𝟙 T.scheme) (w411115 T j hj)])
            (w389887.w705578 (w411115 T j hj) hb)
        else w035775 T.w011900 T.ideal T.mult T.boundary
  else w035775 T.w011900 T.ideal T.mult T.boundary

theorem w745722 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    (alg : ∀ S : w933046.{u}, S.dim < T.dim → S.v623521) (j : ℕ)
    (hj : ¬ j < T.boundary.length) :
    v791119 hres hno T alg j = w035775 T.w011900 T.ideal T.mult T.boundary := by
  unfold v791119
  exact dif_neg hj

theorem w506201 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    (alg : ∀ S : w933046.{u}, S.dim < T.dim → S.v623521) (j : ℕ)
    (hj : j < T.boundary.length) (hcs : w185976 T.ideal T.mult = (∅ : Set ↥T.scheme)) :
    v791119 hres hno T alg j = w035775 T.w011900 T.ideal T.mult T.boundary := by
  unfold v791119
  rw [dif_pos hj, if_pos hcs]

theorem w393729 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    (alg : ∀ S : w933046.{u}, S.dim < T.dim → S.v623521) (j : ℕ)
    (hj : j < T.boundary.length) (hcs : w185976 T.ideal T.mult ≠ (∅ : Set ↥T.scheme))
    (w512847 : w411115 T j hj = ⊤) :
    v791119 hres hno T alg j =
      v478784 hres hno T alg j hj (T.ideal.comap (𝟙 T.scheme))
        (T.boundary.map (fun D => D.comap (𝟙 T.scheme))) id := by
  unfold v791119
  rw [dif_pos hj, if_neg hcs, if_pos w512847]

theorem w425198 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    (alg : ∀ S : w933046.{u}, S.dim < T.dim → S.v623521) (j : ℕ)
    (hj : j < T.boundary.length) (hcs : w185976 T.ideal T.mult ≠ (∅ : Set ↥T.scheme))
    (w512847 : w411115 T j hj ≠ ⊤) (hb : w718279 (𝟙 T.scheme) (w411115 T j hj)) :
    v791119 hres hno T alg j =
      v478784 hres hno T alg j hj
        (v224228 ((T.ideal.comap (𝟙 T.scheme)).comap (𝟙 T.scheme))
          (w642662 (𝟙 T.scheme) (w411115 T j hj)) T.mult)
        ((T.boundary.map (fun D => D.comap (𝟙 T.scheme))).map
            (w138317 (𝟙 T.scheme) (w411115 T j hj)) ++
          [w642662 (𝟙 T.scheme) (w411115 T j hj)])
        (w389887.w705578 (w411115 T j hj) hb) := by
  unfold v791119
  rw [dif_pos hj, if_neg hcs, if_neg w512847, dif_pos hb]

theorem w137673 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    (alg : ∀ S : w933046.{u}, S.dim < T.dim → S.v623521) (j : ℕ)
    (hj : j < T.boundary.length) (hcs : w185976 T.ideal T.mult ≠ (∅ : Set ↥T.scheme))
    (w512847 : w411115 T j hj ≠ ⊤) (hb : ¬ w718279 (𝟙 T.scheme) (w411115 T j hj)) :
    v791119 hres hno T alg j = w035775 T.w011900 T.ideal T.mult T.boundary := by
  unfold v791119
  rw [dif_pos hj, if_neg hcs, if_neg w512847, dif_neg hb]

noncomputable def w347334 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    (alg : ∀ S : w933046.{u}, S.dim < T.dim → S.v623521) (j : ℕ) : T.v623521 :=
  v791119 hres hno T alg j

theorem w004870 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    (alg : ∀ S : w933046.{u}, S.dim < T.dim → S.v623521) (j : ℕ) :
    w347334 hres hno T alg j = v791119 hres hno T alg j := rfl

end w027093

end w947660
