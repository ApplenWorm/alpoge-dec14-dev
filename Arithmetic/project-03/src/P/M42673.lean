import P.M15157
import P.M34617

namespace v790910

open w217432 Filter Topology CategoryTheory AlgebraicGeometry Limits w412742 w041941 Matrix TensorProduct w505485
open Algebra.TensorProduct (productMap includeLeft includeRight)

theorem w674088 : w822407 := fun _ X => by
  obtain ⟨C⟩ := w219878 X
  exact ⟨⟨C.U, C.s, fun σ => (C.w739279 σ).imp fun _ h => h.1⟩⟩

theorem w413205 : w971377 := fun _ _ _ _ _ _ h => (w505485.v044035 h).1

end v790910
