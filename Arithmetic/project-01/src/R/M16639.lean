import Mathlib
import R.M25534
import R.M98547
import R.M26566
import R.M97060
import R.M72361
import R.M91027
import R.M89387
import R.M07460
import R.M19847
import R.M99152
import R.M94005
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

private theorem w462832 {X Y : Scheme.{u}} (e : X ≅ Y) :
    w217395 X = w217395 Y := by
  have f : ↥X ≃ₜ ↥Y := TopCat.homeoOfIso (Scheme.forgetToTop.mapIso e)
  rw [w778006, w778006, w914059 f]

theorem w581410 : w896550.{u} := by
  intro T hT s i
  induction i with
  | zero =>
      intro _
      exact le_of_eq (w462832 s.tow129261.isoZero)
  | succ n ih =>
      intro hi
      have hlt : n < s.tow129261.length := hi
      have hn : n ≤ s.tow129261.length := Nat.le_of_lt hlt
      have hvalid := w933046.v225906.v538031 w653086 hT s n hn
      have hft : AlgebraicGeometry.LocallyOfFiniteType (s.w468724 n) :=
        hvalid.w921582
      have hqc : AlgebraicGeometry.QuasiCompact (s.w468724 n) :=
        hvalid.w004176
      have w937731 : w537593 (s.w468724 n) (s.tow129261.center n) (s.boundary n) := by
        rw [w570236.w636240]
        exact s.w164846 n hlt
      have hb : w217395 (s.tow129261.v482225 (n + 1)) ≤ w217395 (s.tow129261.v482225 n) :=
        w430467 (s.w468724 n) (s.tow129261.w058096 n)
          (s.tow129261.center n) (s.boundary n) w937731
          (s.tow129261.w836267 n hlt)
      exact le_trans hb (ih hn)

private theorem w987380 {X : Scheme.{u}} (E : List X.IdealSheafData) :
    w933046.w063304 E = w265407 E := by
  unfold w933046.w063304 w265407
  apply List.filter_congr
  intro D _
  simp

namespace w933046

theorem w855075 : w933046.w488972.{u} := by
  intro T E hV w214820
  have w387345 : AlgebraicGeometry.Smooth T.w011900 := hV.smooth
  have h : w265407 T.boundary = w265407 E := by
    rw [← w987380, ← w987380]
    exact (w933046.w384787 T.boundary E).mp w214820
  exact ⟨hV.charZero, hV.w921582, hV.w388907, hV.one_le_mult,
    hV.w004176, hV.smooth,
    w949399 T.w011900 T.boundary E h hV.w240350⟩

end w933046

end w947660

end
