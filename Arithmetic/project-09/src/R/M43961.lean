import Mathlib
import R.M25534
import R.M66304
import R.M29553
import R.M55916
import R.M91027
import R.M40691
import R.M10244
import R.M51575
import R.M76172
import R.M03029
import R.M28606
import R.M88987
import R.M49967
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace w947660

namespace w027093

theorem w263353
    {S X : Scheme.{u}} (ι : S ⟶ X) [AlgebraicGeometry.IsClosedImmersion ι]
    (J : X.IdealSheafData) (m : ℕ) (h : w185976 (J.comap ι) m = ∅) :
    w185976 J m ∩ (↑(Scheme.Hom.ker ι).support : Set ↥X) = ∅ := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hx w441061
  have w005232 : IsClosed (Set.range ⇑ι.base) :=
    (AlgebraicGeometry.Scheme.Hom.isClosedEmbedding ι).isClosed_range
  have hx1 : x ∈ closure (Set.range ⇑ι.base) := by
    rw [Scheme.Hom.support_ker ι] at w441061
    exact w441061
  rw [w005232.closure_eq] at hx1
  obtain ⟨y, hy⟩ := hx1
  have hxo : (m : ℕ∞) ≤ w900427 J x := hx
  have h3 : (m : ℕ∞) ≤ w900427 (J.comap ι) y := by
    refine le_trans ?_ (w924105 ι J y)
    rw [hy]
    exact hxo
  have h4 : y ∈ w185976 (J.comap ι) m := h3
  rw [h] at h4
  exact h4

theorem w794767
    (hres : w818840.{u}) (hno : w662383.{u})
    (T : w933046.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length) (s : (w838976 T j hj).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (w157548 : ∀ i < s.length,
      ∃ B : ((w663906 hres hno T j hj (w411859 T) (w207566 T) s hpr).obj
          (i + 1)).IdealSheafData,
        w642662
            ((w663906 hres hno T j hj (w411859 T) (w207566 T) s hpr).map i)
            ((w663906 hres hno T j hj (w411859 T) (w207566 T) s hpr).center i) ^ T.mult *
            B =
          (((w663906 hres hno T j hj (w411859 T) (w207566 T) s hpr).w152738
              (w411859 T) T.mult i).comap
            ((w663906 hres hno T j hj (w411859 T) (w207566 T) s hpr).map i)))
    (hempty : w185976 (s.ideal s.length) T.mult = ∅) :
    w185976
          ((w663906 hres hno T j hj (w411859 T) (w207566 T) s hpr).w152738
            T.ideal T.mult s.length)
          T.mult ∩
        (↑(Scheme.Hom.ker
              (w217601 hres hno T j hj (w411859 T) (w207566 T) s hpr
                s.length)).support :
          Set ↥((w663906 hres hno T j hj (w411859 T) (w207566 T) s hpr).obj s.length)) =
      ∅ := by
  have w759487 : w411859 T = T.ideal := by
    show T.ideal.comap (CategoryStruct.id T.scheme) = T.ideal
    simp
  have hcomap := w424231 hres hno T j hj (w411859 T) (w207566 T)
    s hpr s.length le_rfl w157548
  have w541956 :
      (w663906 hres hno T j hj (w411859 T) (w207566 T) s hpr).w152738
          T.ideal T.mult s.length =
        (w663906 hres hno T j hj (w411859 T) (w207566 T) s hpr).w152738
          (w411859 T) T.mult s.length :=
    congrArg
      (fun I => (w663906 hres hno T j hj (w411859 T) (w207566 T) s hpr).w152738
        I T.mult s.length) w759487.symm
  refine w263353
    (w217601 hres hno T j hj (w411859 T) (w207566 T) s hpr s.length) _ T.mult ?_
  rw [w541956, hcomap]
  exact hempty

theorem w883531
    (hres : w818840.{u}) (hno : w662383.{u})
    (T : w933046.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length)
    (hb : w718279 (CategoryStruct.id T.scheme) (w411115 T j hj))
    (s : (w410139 T j hj).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (w157548 : ∀ i < s.length,
      ∃ B : ((w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr).obj
          (i + 1)).IdealSheafData,
        w642662
            ((w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr).map i)
            ((w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr).center i) ^
              T.mult * B =
          (((w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr).w152738
              (w006557 T j hj) T.mult i).comap
            ((w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr).map i)))
    (w313712 :
      (w389887.w705578 (w411115 T j hj) hb
            (w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr)).w152738
          T.ideal T.mult 1 =
        (w006557 T j hj).comap
          (w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr).isoZero.hom)
    (hempty : w185976 (s.ideal s.length) T.mult = ∅) :
    w185976
          ((w389887.w705578 (w411115 T j hj) hb
                (w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s
                  hpr)).w152738
            T.ideal T.mult (s.length + 1))
          T.mult ∩
        (↑(Scheme.Hom.ker
              (w217601 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr
                s.length)).support :
          Set ↥((w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr).obj
            s.length)) =
      ∅ := by
  have h1 := w389887.w754226 (w411115 T j hj) hb
    (w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr)
    T.ideal (w006557 T j hj) T.mult w313712 s.length
  have h2 := w424231 hres hno T j hj (w006557 T j hj)
    (w969189 T j hj) s hpr s.length le_rfl w157548
  refine w263353
    (w217601 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr s.length)
    _ T.mult ?_
  rw [h1, h2]
  exact hempty

end w027093

end w947660
