import P.M17918
import P.M77827
set_option autoImplicit false

namespace w675311.C

theorem w823981 : w725441 → w573717 := fun o => by
  have a : Computable fun s : ℕ => s * s := ((o.w382273 id id).2 Computable.id Computable.id).2.1
  have b : Computable fun s : ℕ => (s * s).factorial := ((o.w382273 _ _).2 a a).2.2.2
  have c : Computable fun s : ℕ => (s * s).factorial + 2 := ((o.w382273 _ fun _ => 2).2 b (Computable.const 2)).1
  exact ⟨fun s => ((s * s).factorial + 2) ^ 4, ((o.w382273 _ fun _ => 4).2 c (Computable.const 4)).2.2.1, fun s K Ω _ _ _ _ _ M l p => w116260.v044035 o.traceDual o.hull l p⟩
end w675311.C
