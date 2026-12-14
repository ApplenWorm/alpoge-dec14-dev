import P.M14127
import P.M86864
import P.M86570

namespace w630365

open w439130.V.w618655 w439130.w276051 w595962

def w977179 : Prop := w194368 ∧ (w382763 fun g d => _root_.ack 9 (g + d + 5)) ∧
  (w893907 fun g d => _root_.ack 9 (g + d + 5)) ∧ w577163 fun g d => _root_.ack 9 (g + d + 5)

theorem w130254 (h : v240081.v918386) : w977179 := by
  obtain ⟨w395860, named, sizes, mono⟩ := h
  have good := w742008.w147045
  have low := w742008.w375972 4
  generalize w742008.v440608 = K at good low
  obtain ⟨a, b, c, -⟩ := named (fun t n => w126701 K (n + t)) (fun t n => w126701 K (n + t)) (w635382.w290733 good)
  have le (g d : ℕ) := ((sizes _ _).2 (w126701 K) good.w126701 (fun t n => (congrArg (w126701 K) (add_comm n t)).le)
    (fun t n => (congrArg (w126701 K) (add_comm n t)).le) g d).trans (low _)
  exact ⟨w395860, (mono _ _ le).1 a, (mono _ _ le).2.1 b, (mono _ _ le).2.2.1 c⟩

end w630365
