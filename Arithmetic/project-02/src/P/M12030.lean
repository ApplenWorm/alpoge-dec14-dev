import P.M76554
import P.M88914
import P.M70303
import P.M15377
import P.M29224

namespace w439130.w705092
open V.w618655

theorem w595772 (n : ℕ) : w906611 (n + 1) = w126701 (w906611 n) := Function.iterate_succ_apply' _ _ _

theorem w097608 : w589158 := by
  rw [w589158, w595772 21, w595772 20]
  exact ⟨w109543 _ (w109543 _ Cone.w101212), fun _ _ pos le =>
    w541206.w006659 v746865.w477828 w541206.v228379.w960936 w541206.v357201.1 w541206.w382262
      w541206.v357201.2.1 Cone.w289661 (Cone.w894687 _ fun _ => le_rfl) pos le⟩

theorem w313817 : w064392 := w541206.w038741 v746865.w477828 w097608.2

end w439130.w705092
