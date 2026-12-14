import Mathlib
import R.M25534
import R.M26590
import R.M29553
import R.M76352
import R.M74765
import R.M55916
import R.M95754
import R.M17658
import R.M91027
import R.M14553

universe u

open AlgebraicGeometry CategoryTheory

namespace w947660

section GoingUp

variable (k : Type u) [Field k] [CharZero k] {X S : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (ι : S ⟶ X) [AlgebraicGeometry.IsClosedImmersion ι]
    [AlgebraicGeometry.Smooth (ι ≫ p)]

theorem w546477
    (m : ℕ) (hm : 1 ≤ m) (A : X.IdealSheafData) (K : ℕ → X.IdealSheafData)
    (hdom : w636749 k p (m - 1) A
      ≤ ⨆ l ≤ m - 1, w376506 k p ι.ker (m - 1 - l) (K l))
    (w766263 : ∀ l < m, K l ^ m ≤ A ^ (m - l))
    (y : S) (hy : y ∈ w185976 (A.comap ι) m) :
    ι.base y ∈ w185976 A m := by
  have hsupp : ι.base y ∈
      (⨆ l ≤ m - 1, w376506 k p ι.ker (m - 1 - l) (K l)).support := by
    refine w120193 (m - 1)
      (fun l => w376506 k p ι.ker (m - 1 - l) (K l)) (ι.base y) ?_
    intro l hl
    have hlm : l < m := by omega
    have hml : 1 ≤ m - l := by omega
    apply (Scheme.IdealSheafData.w987728).mp
    refine Scheme.IdealSheafData.support_antitone
      (w650178 k p ι (K l) (m - 1 - l)) ?_
    have w462571 : ((K l).comap ι) ^ m ≤ (A.comap ι) ^ (m - l) := by
      have h1 : (K l ^ m).comap ι ≤ (A ^ (m - l)).comap ι :=
        Scheme.IdealSheafData.comap_mono ι (w766263 l hlm)
      rwa [Scheme.IdealSheafData.w074049, Scheme.IdealSheafData.w074049] at h1
    have hy2 : y ∈ w185976 ((K l).comap ι) (m - l) :=
      w237408 k (ι ≫ p) ((K l).comap ι) (A.comap ι) l m hlm w462571 hy
    have w424931 := w094262 k (ι ≫ p) ((K l).comap ι) hml
    rw [← w424931] at hy2
    have w354342 : m - 1 - l = m - l - 1 := by omega
    rw [w354342]
    exact hy2
  rw [← w094262 k p A hm]
  exact Scheme.IdealSheafData.support_antitone hdom hsupp

end GoingUp

end w947660
