import P.M98374
import P.M01867

namespace w439130.w611278.w361020

open w439130.w276051.w524217 w439130.w611278.w960567

theorem w278899 {r : ℕ} (hr : 6 ≤ r) (g n : ℕ) :
    w047943 g n ≤ w945811 r (g + n) :=
  (w928706 g n).trans (ack_mono_left _ hr)

theorem w118484 {r : ℕ} (hr : 16 ≤ r) (g n M d : ℕ) :
    w067644 g n M d ≤ w945811 r (g + n + M + d) :=
  (w706366 g n M d).trans (ack_mono_left _ hr)

end w439130.w611278.w361020
