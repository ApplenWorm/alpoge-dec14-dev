import Mathlib
import R.M09175
import R.M29553
import R.M55916
import R.M85040
import R.M29989
import R.M58775
import R.M47130
import R.M04054
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace w947660

namespace w266125

theorem w130050
    (hinv : w863653.{u}) (P : ℕ → Prop) (A : ℕ → w015599.{u})
    (T : w933046.{u}) (h : v724991 P T)
    (Y : Scheme.{u}) (φ : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth φ]
    (n : w129261 Y) (hn : n.length = 0)
    (hempty : w185976 (T.ideal.comap φ) T.mult = (∅ : Set ↥Y)) :
    w543961 φ n (w871997 hinv A T).tow129261 := by
  have : CharZero T.base := h.valid.charZero
  have : AlgebraicGeometry.Smooth T.w011900 := h.valid.smooth
  refine w285850 φ n
    (w871997 hinv A T).tow129261 hn ?_
  intro i hi ψ hψ
  refine w764008 ψ ((w871997 hinv A T).tow129261.center i) ?_
  intro y hy
  have hmem : ((w871997 hinv A T).tow129261.w011900 i).base (ψ.base y)
      ∈ w185976 T.ideal T.mult :=
    w394482.w594257 T h.valid (w871997 hinv A T) i hi
      (ψ.base y) hy
  have hfy : φ.base y ∈ w185976 T.ideal T.mult := by
    have h1 : φ.base y
        = ((w871997 hinv A T).tow129261.w011900 i).base (ψ.base y) := by
      rw [← hψ]
      rfl
    rw [h1]
    exact hmem
  have hcs := w193103 T.base T.w011900 φ T.ideal T.mult
  rw [hempty] at hcs
  have hy2 : y ∈ (∅ : Set ↥Y) := by
    rw [hcs]
    exact hfy
  exact hy2.elim

theorem w672563
    (hinv : w863653.{u}) (P : ℕ → Prop) (A : ℕ → w015599.{u})
    (B : w015599.{u})
    (w361756 : w309387 hinv P A) (w931129 : w846678 hinv P A B)
    (T : w933046.{u}) (h : v724991 P T)
    (Y : Scheme.{u}) (φ : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth φ]
    (n : w129261 Y) (hn : n.length = 0)
    (hempty : w185976 (T.ideal.comap φ) T.mult = (∅ : Set ↥Y)) :
    w543961 φ n (w871997 hinv A T).tow129261 :=
  w130050 hinv P A T h Y φ n hn hempty

end w266125

end w947660
