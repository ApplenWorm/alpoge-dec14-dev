import P.M31974
import P.M30113
import P.M22150

namespace w403962.w820376.w057328

theorem w527064 (p : ℕ) [Fact p.Prime] : w448165 p := by
  intro s l hl
  obtain ⟨x, hx0, hx1, hx⟩ := w506519.w660812
    (N := p ^ 2 ^ l) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  obtain ⟨w019127, w272961⟩ := w506519.w169771 p (s := s) (m := 2 ^ l) hx1
  exact ⟨x, hx0, hx1, hx, w019127, w272961, fun i y =>
    ⟨w506519.w641083 p s l hx i y,
      w506519.w367169 p s l hl hx1 hx i y⟩⟩

theorem w293588 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] :
    w970494 p K :=
  w506519.w145213 p K

end w403962.w820376.w057328
