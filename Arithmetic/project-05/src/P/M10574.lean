import P.M42110

namespace w439130.v262029.w451509.w139836.w042895
open w439130.w000119 w439130.E.w980052 w439130.v298554

theorem w323219 (hD : w348103) (hK : w249072) (hS : w993966) (hB : w490228)
    (hA : w788431) (hT : w729233) {q : ℕ} (hq : 3 ≤ q) (d t : ℕ) :
    w187636 w761092 d q t ≤ w351061.w719260 3 (4 * (d + 50 * (q + 6) ^ 2 * (t + 2))) := by
  have h := hD d q t hq
  refine (hT d q t hq h (hA d q t hq h) (hS d q t hq h (hK d q t hq h))).trans (w834081 3 ?_)
  have := hB d q t
  omega

theorem w774057 (hD : w348103) (hK : w249072) (hS : w993966) (hB : w490228) (hM : w391830)
    (hF : w619467) (hA : w788431) (hT : w729233) (hC : w877623 v285448 w761092) {q : ℕ}
    (hq : 3 ≤ q) (d t : ℕ) :
    w706379 d q (1 / (t + 1)) (w351061.w719260 3 (4 * (d + 50 * (q + 6) ^ 2 * (t + 2))) : ℕ) :=
  hM _ _ _ _ _ (Nat.cast_le.2 (w323219 hD hK hS hB hA hT hq d t)) (hF _ hC d q t hq)

end w439130.v262029.w451509.w139836.w042895
