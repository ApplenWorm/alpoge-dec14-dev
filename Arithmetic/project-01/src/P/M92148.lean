import P.M46280
import P.M29564
import P.M69575
import P.M41256
import P.M39478
import P.M27204
import P.M33288
import P.M31490
import P.M72094
import P.M68036
import P.M97644
import P.M82562

namespace w595962

variable {β : ℕ → ℕ}

theorem w411605.w019748 (h : w411605 β) (hβ : Computable β) : w116828 β :=
  w605175 hβ w842965 w800117 (w445874 hβ h) (w814164 w447356)

theorem w411605.w350224 (h : w411605 β) (hβ : Computable β) : w873559 β :=
  w970397 hβ w283376 w952398 h

theorem w411605.w932219 (h : w411605 β) (hβ : Computable β) : w955349 β :=
  w372502 hβ w700985 w842965 (h.w019748 hβ) (w760632 hβ (h.w350224 hβ))
    w209785

theorem w169275 (h : w313156.v878938 ∨ w439130.w611278.w566884) : w827521 :=
  have ⟨_, _, h, level⟩ := w792528 h
  w187686 fun b => (w301603 h level b).w932219 (.const b)

theorem w128457 (h : w313156.w547078) : w195256 :=
  w112841 ((w090409 h).w932219 .id)

end w595962
