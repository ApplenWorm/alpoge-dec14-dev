import P.M42898
import P.M37572
import P.M69720

namespace w439130.E.v798222
open w439130 w439130.E w439130.v896959

theorem w341237 : w928481 := by
  have hC := w236205 w391620 w179588
  refine ⟨(v100079 (w004186 2) (v100079 (w004186 2) (w947723 (w040872 (w004186 100000) Computable.id) (w004186 100000)))).of_eq fun m => rfl,
    fun D P hD hP => ?_⟩
  have w125084 : Computable (w815907 D P) :=
    (hP.comp (w040872 (w040872 (w004186 2) Computable.id) (hD.comp (w040872 (w004186 20) (v100079 Computable.id (w004186 4)))))).of_eq
      fun k => rfl
  have w173639 : Computable (w305122 (w815907 D P)) := (w040872 (w947723 (w125084.comp hC) (w004186 1)) hC).of_eq fun k => rfl
  exact (v100079 (w040872 (w040872 (w004186 (10 ^ 4)) (v100079 Computable.id (w004186 8)))
    (w947723 (w173639.comp (w040872 (w004186 1000) (v100079 Computable.id (w004186 8)))) (w004186 1))) (w004186 2)).of_eq fun k => rfl

end w439130.E.v798222
