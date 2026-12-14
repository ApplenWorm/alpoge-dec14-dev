import Mathlib
import R.M25534
import R.M91027
import R.M56247
import R.M32825
import R.M59391
import R.M73022
import R.M10244
import R.M51575
import R.M76172
import R.M28606
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace w947660

theorem w551950
    (w429827 : ∀ (S : w933046.{u}) (F : List S.scheme.IdealSheafData), S.v225906 →
      w933046.w189128 S.boundary F → (S.w430183 F).v225906)
    (T : w933046.{u}) (E' : List T.scheme.IdealSheafData)
    (w550553 : w933046.w189128 T.boundary E')
    (hV : (T.w430183 E').v225906) : T.v225906 := by
  have w796412 : w933046.w189128 (T.w430183 E').boundary T.boundary := w550553.symm
  have h := w429827 (T.w430183 E') T.boundary hV w796412
  have he : (T.w430183 E').w430183 T.boundary = T := w933046.w964544 T
  rwa [he] at h

private theorem w067109 (S : w933046.{u})
    (E' : List S.scheme.IdealSheafData) (j : ℕ) (w618255 : j < E'.length)
    (hj : j < S.boundary.length)
    (w515234 : E'.get ⟨j, w618255⟩ = S.boundary.get ⟨j, hj⟩) :
    w027093.w411115 (S.w430183 E') j w618255 = w027093.w411115 S j hj := by
  rw [w027093.w883702 (S.w430183 E') j w618255,
    w027093.w883702 S j hj]
  exact congrArg (fun D => w027093.w977266 S.ideal S.mult D) w515234

private theorem w859679 (S : w933046.{u}) :
    w027093.w411859 S = S.ideal := by
  unfold w027093.w411859
  simp [Scheme.IdealSheafData.comap_id]

theorem w997930
    {hres : w818840.{u}} {hno : w662383.{u}}
    (w828552 : w676715 hres hno)
    (w429827 : ∀ (S : w933046.{u}) (F : List S.scheme.IdealSheafData), S.v225906 →
      w933046.w189128 S.boundary F → (S.w430183 F).v225906) :
    ∀ (T : w933046.{u}), T.v225906 →
      ∀ (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
        (E' : List (T.v288993 K f).scheme.IdealSheafData),
        w933046.w189128 (T.v288993 K f).boundary E' →
        ∀ (j : ℕ) (hj : j < T.boundary.length) (w618255 : j < E'.length),
          List.take (j + 1) E' = List.take (j + 1) (T.v288993 K f).boundary →
          ((T.v288993 K f).w430183 E').v225906 →
            w027093.w411115 ((T.v288993 K f).w430183 E') j w618255 =
              (w027093.w411115 T j hj).comap (w164210 T K f) := by
  intro T hV K iK w666945 f E' w550553 j hj w618255 w967991 hV'
  have w245832 : (T.v288993 K f).v225906 :=
    w551950 w429827 (T.v288993 K f) E' w550553 hV'
  have hj' : j < (T.v288993 K f).boundary.length := by
    have h := congrArg List.length w967991
    rw [List.length_take, List.length_take] at h
    omega
  have w515234 : E'.get ⟨j, w618255⟩ = (T.v288993 K f).boundary.get ⟨j, hj'⟩ :=
    w249057 E' (T.v288993 K f).boundary j w967991 w618255 hj'
  rw [w067109 (T.v288993 K f) E' j w618255 hj' w515234]
  exact w828552.w838070 T hV K f w245832 j hj hj'

theorem w196013 :
    ∀ (T : w933046.{u}) (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
      (E' : List (T.v288993 K f).scheme.IdealSheafData),
      w027093.w411859 ((T.v288993 K f).w430183 E') =
        (w027093.w411859 T).comap (w164210 T K f) := by
  intro T K iK w666945 f E'
  rw [w859679, w859679, w933046.w312385]
  exact w933046.w013492 T K f

end w947660
