import P.M74246
import P.M08194
import P.M41443
import P.M17294
import P.M37072

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w816080
open w357961 w357961.w075803 w903466 w439130.E.v208099 w439130.E.v307400
open w439130.G (w036615 w536022)

theorem w787507 {T : w673368} {s : w560388.w816080} {m : ℕ} (hyp : w541061.v724991 T s m) :
    T.n ≤ m ∧ 0 < T.n ∧ 100 ≤ 100 * m ^ 3 ∧ T.n ≤ 100 * m ^ 3 := by
  have nm : T.n ≤ m := hyp.wf.card.2.1.trans hyp.k
  have m1 : 1 ≤ m := hyp.wf.card.2.2.trans_le hyp.k
  have n0 : 0 < T.n := let ⟨l⟩ := hyp.wf.ne; (hyp.wf.dep l).1.trans_le (hyp.wf.dep l).2
  have w894543 : m ≤ m ^ 3 := Nat.le_self_pow (by norm_num) m
  exact ⟨nm, n0, by omega, by omega⟩

end w439130.E.w816080
