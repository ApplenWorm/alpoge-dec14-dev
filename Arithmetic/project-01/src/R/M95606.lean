import Mathlib
import R.M25534
import R.M66304
import R.M09965
import R.M97060
import R.M97966
import R.M26590
import R.M29553
import R.M17658
import R.M80962
import R.M10244
import R.M51575
import R.M14553
import R.M28606
import R.M88987
import R.M49967
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

namespace w389887

private theorem w328400 {X : Scheme.{u}} (d : w389887 X)
    (K A : X.IdealSheafData) (m l : ℕ) (hbase : K ^ m ≤ A ^ (m - l)) (t : ℕ)
    (ht : t ≤ d.length)
    (w408388 : ∀ i < t, ∃ B : (d.obj (i + 1)).IdealSheafData,
      w642662 (d.map i) (d.center i) ^ m * B = (d.w152738 A m i).comap (d.map i))
    (w198326 : ∀ i < t, ∃ B : (d.obj (i + 1)).IdealSheafData,
      w642662 (d.map i) (d.center i) ^ (m - l) * B =
        (d.w152738 K (m - l) i).comap (d.map i)) :
    d.w152738 K (m - l) t ^ m ≤ d.w152738 A m t ^ (m - l) := by
  revert ht w408388 w198326
  induction t with
  | zero =>
      intro _ _ _
      rw [w389887.w987355, w389887.w987355,
        ← Scheme.IdealSheafData.w074049, ← Scheme.IdealSheafData.w074049]
      exact Scheme.IdealSheafData.comap_mono (f := d.isoZero.hom) hbase
  | succ n ih =>
      intro ht w408388 w198326
      have hn : n < d.length := lt_of_lt_of_le (Nat.lt_succ_self n) ht
      have w846563 : w700544 (w642662 (d.map n) (d.center n)) :=
        w861720 (d.w422292 n hn)
      exact w045323 d K A m l n w846563
        (w198326 n (Nat.lt_succ_self n)) (w408388 n (Nat.lt_succ_self n))
        (ih (le_of_lt hn) (fun i hi => w408388 i (Nat.lt_succ_of_lt hi))
          (fun i hi => w198326 i (Nat.lt_succ_of_lt hi)))

theorem w500180 {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}}
    (d : w389887 X) (p : X ⟶ Spec (CommRingCat.of k)) (A : X.IdealSheafData) (n t : ℕ)
    (ht : t < d.length) [AlgebraicGeometry.IsLocallyNoetherian (d.obj (t + 1))]
    [AlgebraicGeometry.Smooth (d.proj t ≫ p)]
    (E : List (d.obj t).IdealSheafData)
    (hE : w537593 (d.proj t ≫ p) (d.center t) E)
    (w472461 : ↑(d.center t).support ⊆ w185976 (d.w152738 A n t) n) :
    ∃ B : (d.obj (t + 1)).IdealSheafData,
      w642662 (d.map t) (d.center t) ^ n * B = (d.w152738 A n t).comap (d.map t) := by
  have hle : d.w152738 A n t ≤ d.center t ^ n :=
    w545916 (d.proj t ≫ p) (d.center t) (d.w152738 A n t) E hE n w472461
  obtain ⟨B, hB, -⟩ :=
    w374717 (d.map t) (d.center t) (d.w152738 A n t) n
      (d.w422292 t ht) hle
  exact ⟨B, hB⟩

end w389887

namespace w027093

theorem w332584
    (hres : w818840.{u}) (hno : w662383.{u})
    (T : w933046.{u}) [AlgebraicGeometry.IsNoetherian T.scheme]
    [AlgebraicGeometry.LocallyOfFiniteType T.w011900]
    (j : ℕ) (hj : j < T.boundary.length) (I₀ : T.scheme.IdealSheafData)
    (E₀ : List T.scheme.IdealSheafData) (s : (w053637 T j hj I₀ E₀).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (w766263 : w308203 T.base T.w011900 I₀ T.mult)
    (l : ℕ) (hl : l < T.mult) (t : ℕ) (ht : t ≤ s.length)
    (w408388 : ∀ i < t, ∃ B : ((w663906 hres hno T j hj I₀ E₀ s hpr).obj (i + 1)).IdealSheafData,
      w642662 ((w663906 hres hno T j hj I₀ E₀ s hpr).map i)
          ((w663906 hres hno T j hj I₀ E₀ s hpr).center i) ^ T.mult * B =
        ((w663906 hres hno T j hj I₀ E₀ s hpr).w152738 I₀ T.mult i).comap
          ((w663906 hres hno T j hj I₀ E₀ s hpr).map i))
    (w162165 : ∀ i < t, ∃ B : ((w663906 hres hno T j hj I₀ E₀ s hpr).obj (i + 1)).IdealSheafData,
      w642662 ((w663906 hres hno T j hj I₀ E₀ s hpr).map i)
          ((w663906 hres hno T j hj I₀ E₀ s hpr).center i) ^ (T.mult - l) * B =
        (w972738 hres hno T j hj I₀ E₀ s hpr l i).comap
          ((w663906 hres hno T j hj I₀ E₀ s hpr).map i)) :
    w972738 hres hno T j hj I₀ E₀ s hpr l t ^ T.mult ≤
      (w663906 hres hno T j hj I₀ E₀ s hpr).w152738 I₀ T.mult t ^ (T.mult - l) := by
  have ht' : t ≤ (w663906 hres hno T j hj I₀ E₀ s hpr).length := by
    rw [w380489 hres hno T j hj I₀ E₀ s hpr]
    exact ht
  exact w389887.w328400 (w663906 hres hno T j hj I₀ E₀ s hpr)
    (w636749 T.base T.w011900 l I₀) I₀ T.mult l
    (w308203.v049081 T.base T.w011900 w766263 hl) t ht' w408388 w162165

end w027093

end w947660

end
