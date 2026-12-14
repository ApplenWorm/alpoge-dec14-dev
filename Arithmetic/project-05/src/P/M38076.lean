import P.M51804

namespace w439130.v262029.w451509.w139836.w042895
open w439130.w000119 w439130.E.w980052

theorem w173302 (hD : w348103) (hK : w249072) (hS : w993966) (hT : w481224)
    (hB : w490228) {q : ℕ} (hq : 3 ≤ q) (d t : ℕ) :
    w747988 d q t ≤ w351061.w719260 9 (d + 50 * (q + 6) ^ 2 * (t + 2)) := by
  have h := hD d q t hq
  exact (hT d q t hq (hS d q t hq h (hK d q t hq h))).trans (w834081 9 (hB d q t))

theorem w044380 (hD : w348103) (hK : w249072) (hS : w993966) (hT : w481224)
    (hB : w490228) (hM : w391830) {q : ℕ} (hq : 3 ≤ q) (d t : ℕ)
    (hF : w706379 d q (1 / (t + 1)) (w747988 d q t)) :
    w706379 d q (1 / (t + 1)) (w351061.w719260 9 (d + 50 * (q + 6) ^ 2 * (t + 2)) : ℕ) :=
  hM _ _ _ _ _ (Nat.cast_le.2 (w173302 hD hK hS hT hB hq d t)) hF

end w439130.v262029.w451509.w139836.w042895
