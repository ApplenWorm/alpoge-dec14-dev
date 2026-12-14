module
public import P.M21334
public import P.M40234

@[expose] public section

namespace w439130.w000119.v692232

theorem w151361 (hA : w144068) (hC : w874774)
    (w570170 : ∀ q l : ℕ, w343242 2 q (w606390 q) (w671148 q l) l)
    (w655704 : ∀ m N : ℕ, 2 * m + 3 ≤ N → w311432 m N ((N + 1) ^ (4 * m + 2))) (q : ℕ) :
    w316428 q (w697493 q) (w671148 q) (w634447 q) := fun l =>
  hC q (w606390 q + 2) (w671148 q l) l (w634447 q l) (hA q (w606390 q) (w671148 q l) l (w570170 q l))
    (w655704 _ _ (by nlinarith [Nat.zero_le ((w671148 q l + 1) ^ 2 * (l + w606390 q))]))

end w439130.w000119.v692232
