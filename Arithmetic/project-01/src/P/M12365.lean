import P.M38924
import P.M42673

namespace w595962

open w807688

theorem w939134 {K : w870640} (X : w589644 K) (σ : K →+* ℂ) :
    ∃ (U : _) (t : Fin (dim X) → _) (u : _ →+ w300491 X σ), w236420 (U := U) t u := by
  obtain ⟨c⟩ := v790910.w674088 K ⟨X.X, X.grp, X.proper, X.integral⟩
  obtain ⟨u, h⟩ := c.exp σ
  exact ⟨c.U, c.t, u, h.1, h.2, h.3, h.4⟩

end w595962
