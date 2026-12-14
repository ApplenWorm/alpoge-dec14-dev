import P.M55269
import P.M80299
import P.M35005
import P.M72002

set_option autoImplicit false
noncomputable section
namespace w228282
open Matrix Complex w810138 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem w932977 (h5 : w008834) (w004267 : w149117) : w883798 := w875297 h5 w004267
theorem w193895 (G : w486896) (l : w326116) (k : w582045) (b : w920562) (a : w350316) (p : w780877) (s : w703110) : w166946 :=
  w123244 G l k b a.w063728 p (v951689 G l k b s)
theorem w040057 : (w008834 → w149117 → w883798) ∧ (v804937 → w819929 → w907858 → w008834 → w116636 → SL → w296086) ∧
    ∀ (_ : w486896) (_ : w326116) (_ : w582045) (_ : w920562), w780877 ∧ w303248 ∧ w160539 ∧ (w350316 → w703110 → w166946 ∧ (w943397 → w226838)) :=
  ⟨w875297, w527488, fun G l k b => ⟨w697751 G k b, w880196 G l k b, w894360 G l b (w697751 G k b) (w880196 G l k b),
    fun a s => ⟨w193895 G l k b a (w697751 G k b) s, w495463 G l k b (w697751 G k b) (w193895 G l k b a (w697751 G k b) s)⟩⟩⟩
end w228282
