import Mathlib
import R.M25534
import R.M66304
import R.M29553
import R.M91027
import R.M49707
import R.M10244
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

namespace w027093

noncomputable abbrev w411859 (T : w933046.{u}) : T.scheme.IdealSheafData :=
  T.ideal.comap (𝟙 T.scheme)

noncomputable abbrev w207566 (T : w933046.{u}) : List T.scheme.IdealSheafData :=
  T.boundary.map (fun D => D.comap (𝟙 T.scheme))

@[simp]
theorem w367353 (T : w933046.{u}) : w207566 T = T.boundary := by
  simp [w207566]

noncomputable abbrev w006557 (T : w933046.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    T.scheme.IdealSheafData :=
  v224228 ((T.ideal.comap (𝟙 T.scheme)).comap (𝟙 T.scheme))
    (w642662 (𝟙 T.scheme) (w411115 T j hj)) T.mult

noncomputable abbrev w969189 (T : w933046.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    List T.scheme.IdealSheafData :=
  (T.boundary.map (fun D => D.comap (𝟙 T.scheme))).map
      (w138317 (𝟙 T.scheme) (w411115 T j hj)) ++
    [w642662 (𝟙 T.scheme) (w411115 T j hj)]

noncomputable def w078667 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    (alg : ∀ S : w933046.{u}, S.dim < T.dim → S.v623521) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (hdn : (w053637 T j hj I₀ E₀).dim < T.dim ∧ AlgebraicGeometry.IsNoetherian T.scheme)
    (hpr : (w519411.w673309
      (alg (w053637 T j hj I₀ E₀) hdn.1)).tow389887.w467916) :
    w389887 T.scheme :=
  letI := hdn.2
  w146290 (T.boundary.get ⟨j, hj⟩).subschemeι
    (w519411.w673309 (alg (w053637 T j hj I₀ E₀) hdn.1)).tow389887
    hres hno hpr

theorem w584428 (T : w933046.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (h : IsOpen {x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
      connectedComponent x ⊆
        ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' w185976 T.ideal T.mult}) :
    w411115 T j hj =
      Scheme.Hom.ker
        (@AlgebraicGeometry.Scheme.Opens.ι (T.boundary.get ⟨j, hj⟩).subscheme
            ⟨{x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
                connectedComponent x ⊆
                  ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' w185976 T.ideal T.mult}, h⟩ ≫
          (T.boundary.get ⟨j, hj⟩).subschemeι) :=
  w670516 T j hj h

theorem w515640 (T : w933046.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (h : ¬ IsOpen {x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
      connectedComponent x ⊆
        ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' w185976 T.ideal T.mult}) :
    w411115 T j hj = ⊤ :=
  w173681 T j hj h

theorem w866883 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    (alg : ∀ S : w933046.{u}, S.dim < T.dim → S.v623521) (j : ℕ) (hj : j < T.boundary.length)
    (hcs : w185976 T.ideal T.mult ≠ (∅ : Set ↥T.scheme))
    (w512847 : w411115 T j hj = ⊤)
    (hdn : (w053637 T j hj (w411859 T) (w207566 T)).dim < T.dim ∧
      AlgebraicGeometry.IsNoetherian T.scheme)
    (hpr : (w519411.w673309 (alg (w053637 T j hj (w411859 T)
      (w207566 T)) hdn.1)).tow389887.w467916)
    (w062960 : (w078667 hres hno T alg j hj (w411859 T) (w207566 T) hdn hpr).w817765
      T.w011900 T.ideal T.mult T.boundary) :
    v791119 hres hno T alg j =
      ((w078667 hres hno T alg j hj (w411859 T) (w207566 T) hdn hpr).w796055
        T.w011900 T.ideal T.mult T.boundary w062960).w134221 := by
  have := hdn.2
  refine (w393729 hres hno T alg j hj hcs w512847).trans ?_
  exact w517707 hres hno T alg j hj (w411859 T) (w207566 T) id
    hdn.1 hpr w062960

theorem w702528 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    (alg : ∀ S : w933046.{u}, S.dim < T.dim → S.v623521) (j : ℕ) (hj : j < T.boundary.length)
    (hcs : w185976 T.ideal T.mult ≠ (∅ : Set ↥T.scheme))
    (w512847 : w411115 T j hj ≠ ⊤)
    (hb : w718279 (𝟙 T.scheme) (w411115 T j hj))
    (hdn : (w053637 T j hj (w006557 T j hj) (w969189 T j hj)).dim < T.dim ∧
      AlgebraicGeometry.IsNoetherian T.scheme)
    (hpr : (w519411.w673309
      (alg (w053637 T j hj (w006557 T j hj) (w969189 T j hj))
        hdn.1)).tow389887.w467916)
    (w062960 : (w389887.w705578 (w411115 T j hj) hb
        (w078667 hres hno T alg j hj (w006557 T j hj) (w969189 T j hj)
          hdn hpr)).w817765 T.w011900 T.ideal T.mult T.boundary) :
    v791119 hres hno T alg j =
      ((w389887.w705578 (w411115 T j hj) hb
          (w078667 hres hno T alg j hj (w006557 T j hj) (w969189 T j hj)
            hdn hpr)).w796055
        T.w011900 T.ideal T.mult T.boundary w062960).w134221 := by
  have := hdn.2
  refine (w425198 hres hno T alg j hj hcs w512847 hb).trans ?_
  exact w517707 hres hno T alg j hj (w006557 T j hj) (w969189 T j hj)
    (w389887.w705578 (w411115 T j hj) hb) hdn.1 hpr w062960

end w027093

end w947660
